import Canon.Lemmas.FurtherTheory.DefectColours.Values

/-!
# What a picture shows where a sphere is attached

A sphere attached to a ball, around a hole or as its outer boundary, has its lines where the
picture of the ball shows lines. So a ball with a given picture exists only if its spheres are put
where the picture expects them.

## Main results

* `FurtherTheory.DefectColours.low_firstHole`, `low_secondHole`: around the two holes.
* `FurtherTheory.DefectColours.exists_low_outer`: on the outer boundary.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.ColourModel

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} [DrawsLines glyph]
  (P : Presentation glyph) {a b : D.Label 3} {f g : SurfaceWord A.data a b}
  {X X' : StepSequence G f g} {S : Set (Fin 3 → ℝ)} {μ : (Fin 3 → ℝ) → Mark D.Label}
  {nrm : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- A line of an object sits where the picture shows a line, if its vertex goes to one of a
line. -/
theorem low_of_sitsAt {N : DefectObj D} {Q : StratifiedComplex D.Label 0} (φ : Q.PictureIso S μ nrm)
    {m : ℕ → ℕ} (hm : ∀ v, IsLow N.complex {v} → IsLow Q {m v}) {x : N.complex.Space}
    (hx : IsLow N.complex (N.complex.support x.1)) {r : Fin 3 → ℝ} (hr : φ.SitsAt m x r) :
    ((μ r).stratum.1 : ℕ) ≤ 1 := by
  obtain ⟨y, hy, rfl⟩ := hr
  obtain ⟨v, hv⟩ := exists_eq_singleton_of_isLow hx
  have hvm : v ∈ N.complex.support x.1 := by simp [hv]
  have hv0 : x.1 v ≠ 0 := (mem_filter.1 hvm).2
  have hne : ∀ p, y.1 p ≠ 0 ↔ p = m v := fun p => by
    rw [hy, hv]
    by_cases h : p = m v
    · subst h
      simpa [markPoint, filter_singleton] using hv0
    · simp [markPoint, filter_singleton, h, Ne.symm h]
  have hs : Q.support y.1 = {m v} := by
    ext p
    rw [StratifiedComplex.support, mem_filter, mem_singleton, ← hne p]
    exact ⟨fun h => h.2, fun h => ⟨by_contra fun h' => h (y.2.2.1 _ h'), h⟩⟩
  exact ((isLow_iff φ y).1 (hs ▸ hm v (hv ▸ hx))).2

variable {T N : DefectObj D} {o : Fin 3 → ℝ}

/-- Around the first hole of a ball the picture shows the lines of the sphere that fills it. -/
theorem low_firstHole {V : DefectBordism ((P.sphere X X').tensor T) N}
    (φ : V.complex.PictureIso S μ nrm)
    (h : φ.FillsHole (P.sphereChart X X') (fun v => V.inMap (firstSummand v)) o) :
    (∀ j : Fin X.gens.length,
        ((μ (stubAt X (o 0) (o 1) j (o 2 + 1 / 4))).stratum.1 : ℕ) ≤ 1) ∧
      ∀ j : Fin X'.gens.length,
        ((μ (stubAt X' (o 0) (o 1) j (o 2 + 3 / 4))).stratum.1 : ℕ) ≤ 1 := by
  have hm : ∀ v, IsLow (P.sphere X X').complex {v} →
      IsLow V.complex {V.inMap (firstSummand v)} := fun v hv => by
    have hl : IsLow ((P.sphere X X').tensor T).complex {firstSummand v} :=
      image_singleton (fun x => 2 * x) v ▸
        (hv.map (injOn_two_mul _)).of_sub (Sub.union_left _ _)
    rw [← image_singleton]
    exact (isLow_congr (V.label_in _ hl.mem_faces)).2 hl
  have hs := sitsAt_hole P φ X X' h
  exact ⟨fun j => low_of_sitsAt φ hm (isLow_linePoint P X X' _) (hs.1 j),
    fun j => low_of_sitsAt φ hm (isLow_linePoint P X X' _) (hs.2 j)⟩

/-- So it does around the second hole. -/
theorem low_secondHole {V : DefectBordism (T.tensor (P.sphere X X')) N}
    (φ : V.complex.PictureIso S μ nrm)
    (h : φ.FillsHole (P.sphereChart X X') (fun v => V.inMap (secondSummand v)) o) :
    (∀ j : Fin X.gens.length,
        ((μ (stubAt X (o 0) (o 1) j (o 2 + 1 / 4))).stratum.1 : ℕ) ≤ 1) ∧
      ∀ j : Fin X'.gens.length,
        ((μ (stubAt X' (o 0) (o 1) j (o 2 + 3 / 4))).stratum.1 : ℕ) ≤ 1 := by
  have hm : ∀ v, IsLow (P.sphere X X').complex {v} →
      IsLow V.complex {V.inMap (secondSummand v)} := fun v hv => by
    have hl : IsLow (T.tensor (P.sphere X X')).complex {secondSummand v} :=
      image_singleton (fun x => 2 * x + 1) v ▸
        (hv.map (injOn_two_mul_add_one _)).of_sub
          (Sub.union_right_of_disjoint (disjoint_map_two _ _))
    rw [← image_singleton]
    exact (isLow_congr (V.label_in _ hl.mem_faces)).2 hl
  have hs := sitsAt_hole P φ X X' h
  exact ⟨fun j => low_of_sitsAt φ hm (isLow_linePoint P X X' _) (hs.1 j),
    fun j => low_of_sitsAt φ hm (isLow_linePoint P X X' _) (hs.2 j)⟩

/-- On the outer boundary of a ball the picture shows the lines of the outer sphere. -/
theorem exists_low_outer {M : DefectObj D} {V : DefectBordism M (P.sphere X X')}
    {size : Fin 3 → ℝ} (φ : V.complex.PictureIso S μ nrm)
    (h : φ.IsOuterBoundary (P.sphereChart X X') V.outMap size) (j : Fin X.gens.length) :
    ∃ r, ((μ r).stratum.1 : ℕ) ≤ 1 := by
  obtain ⟨r, hr, -⟩ := h.exists_sitsAt (linePoint P X X' (.inl j))
  refine ⟨r, low_of_sitsAt φ (fun v hv => ?_) (isLow_linePoint P X X' _) hr⟩
  rw [← image_singleton]
  exact (isLow_congr (V.label_out _ hv.mem_faces)).2 hv

end FurtherTheory.DefectColours

end

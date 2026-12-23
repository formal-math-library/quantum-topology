import Canon.DefectTQFT.Gray.Presentation
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.FurtherNotions.BulkLines.Duals
import Canon.Lemmas.FurtherNotions.BulkLines.LineEnds

/-!
# The points of the sphere of a line alone in a bulk

A decorated surface given by a picture has as many points with a given line label as the picture
shows. On the sphere between a generator alone in a bulk and the empty diagram this is the point of
the generator.

## Main results

* `FurtherNotions.BulkLines.pointCount_eq_ncard`: the points are those of a picture.
* `FurtherNotions.BulkLines.pointCount_sphere_nil`, `FurtherNotions.BulkLines.pointCount_nil_sphere`: the
  points of the spheres of one generator alone in a bulk.
-/

noncomputable section

universe u

open DefectTQFT DefectTQFT.StratifiedComplex

namespace FurtherNotions.BulkLines

variable {D : DefectTQFT.DefectData.{u} 3}

/-- The points with a line label are those of a picture. -/
theorem pointCount_eq_ncard {M : DefectObj D} {S : Set (Fin 3 → ℝ)}
    {mark : (Fin 3 → ℝ) → Mark D.Label} {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : M.complex.PictureIso S mark normal) (x : D.Label 1) :
    pointCount x M = {q | q ∈ S ∧ (mark q).stratum = ⟨1, x⟩}.ncard := by
  have hsupp {v : ℕ} (hv : v ∈ M.complex.vertices) :
      M.complex.support (Pi.single v 1) = {v} := by
    ext w
    rw [support, Finset.mem_filter, Finset.mem_singleton, Pi.single_apply]
    refine ⟨fun h => by_contra fun hne => h.2 (if_neg hne), ?_⟩
    rintro rfl
    exact ⟨M.complex.finite_vertices.mem_toFinset.2 hv, by simp⟩
  refine Set.ncard_congr (fun v hv => (φ.toHomeomorph
    ⟨Pi.single v 1, single_mem_points (linePoints_subset x M hv)⟩).1) ?_ ?_ ?_
  · intro v hv
    refine ⟨Subtype.prop _, Option.some_inj.1 ((φ.labelAt_eq _).symm.trans ?_)⟩
    rw [labelAt, hsupp (linePoints_subset x M hv)]
    exact hv
  · intro v w hv hw h
    have := congrArg Subtype.val (φ.toHomeomorph.injective (Subtype.ext h))
    simpa [Pi.single_apply] using congrFun this v
  · rintro q ⟨hq, hx⟩
    obtain ⟨p, hp⟩ := φ.toHomeomorph.surjective ⟨q, hq⟩
    have hl : M.complex.label (M.complex.support p.1) = some ⟨1, x⟩ := by
      rw [← hx, show q = (φ.toHomeomorph p).1 by rw [hp]]
      exact φ.labelAt_eq p
    have hc := M.complex.card_le hl
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (le_antisymm (Nat.le_of_add_le_add_right hc)
      (nonempty_of_mem_faces p.2.2.2.1).card_pos)
    rw [hv] at hl
    refine ⟨v, hl, ?_⟩
    have hpv : (⟨Pi.single v 1, single_mem_points (linePoints_subset x M hl)⟩ : M.complex.Space) =
        p := Subtype.ext (eq_single_of_support_eq p.2 hv).symm
    rw [hpv, hp]

variable {A : AdjacencyReading D} {a : A.data.D3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G}

/-- On the sphere over a generator alone in a bulk there is one point, at the bottom. -/
theorem sphereMark_singleton_nil (l : G (SurfaceWord.id a) (SurfaceWord.id a)) (q : Fin 3 → ℝ) :
    sphereMark glyph (StepSequence.ofList [l]) .nil q =
      if q = ![1 / 2, 1 / 2, 0] then glyph l else .bulk a := by
  have h : q = ![1 / 2, 1 / 2, 0] ↔ (q 0 = 1 / 2 ∧ q 1 = 1 / 2) ∧ q 2 = 0 := by
    refine ⟨fun e => by simp [e], fun e => ?_⟩
    ext i
    fin_cases i
    exacts [e.1.1, e.1.2, e.2]
  have hn (x y : ℝ) : (StepSequence.nil (G := G) (f := SurfaceWord.id a)).drawing glyph x y =
      .bulk a := drawing_id x
  simp only [sphereMark, drawing_ofList_singleton, drawing_id, hn, h]
  split_ifs <;> first | rfl | (exfalso; simp_all)

/-- On the sphere under a generator alone in a bulk there is one point, at the top. -/
theorem sphereMark_nil_singleton (l : G (SurfaceWord.id a) (SurfaceWord.id a)) (q : Fin 3 → ℝ) :
    sphereMark glyph .nil (StepSequence.ofList [l]) q =
      if q = ![1 / 2, 1 / 2, 1] then glyph l else .bulk a := by
  have h : q = ![1 / 2, 1 / 2, 1] ↔ (q 0 = 1 / 2 ∧ q 1 = 1 / 2) ∧ q 2 = 1 := by
    refine ⟨fun e => by simp [e], fun e => ?_⟩
    ext i
    fin_cases i
    exacts [e.1.1, e.1.2, e.2]
  have hn (x y : ℝ) : (StepSequence.nil (G := G) (f := SurfaceWord.id a)).drawing glyph x y =
      .bulk a := drawing_id x
  simp only [sphereMark, drawing_ofList_singleton, drawing_id, hn, h]
  split_ifs <;> first | rfl | (exfalso; simp_all)

open Classical in
/-- A picture with one marked point in a bulk has at most this point on lines. -/
theorem pointCount_of_mark {M : DefectObj D} {mark : (Fin 3 → ℝ) → Mark D.Label}
    {normal : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} (φ : M.complex.PictureIso cubeBoundary mark normal)
    {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) {m : Mark D.Label}
    (hm : ∀ q, mark q = if q = p then m else .bulk a) (x : D.Label 1) :
    pointCount x M = if m.stratum = ⟨1, x⟩ then 1 else 0 := by
  have hb : (Mark.bulk (L := D.Label) a).stratum ≠ ⟨1, x⟩ := fun h => by
    have := congrArg (fun y : Σ i, D.Label i => (y.1 : ℕ)) h
    simp [Mark.stratum] at this
  rw [pointCount_eq_ncard φ]
  split_ifs with h
  · rw [Set.ncard_eq_one]
    refine ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hp, by rw [hm, if_pos rfl, h]⟩, fun q hq => ?_⟩⟩
    by_contra hne
    exact hb (by rw [← hq.2, hm, if_neg hne])
  · convert Set.ncard_empty (Fin 3 → ℝ)
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
    rw [Set.mem_ofPred_eq, hm] at hq
    split_ifs at hq
    exacts [h hq.2, hb hq.2]

variable (σ : FurtherTheory.SphereChoice glyph) (l : G (SurfaceWord.id a) (SurfaceWord.id a))

open Classical in
/-- The points of the sphere over a generator alone in a bulk. -/
theorem pointCount_sphere_nil (x : D.Label 1) :
    pointCount x (σ.sphere (StepSequence.ofList [l]) .nil) =
      if (glyph l).stratum = ⟨1, x⟩ then 1 else 0 :=
  pointCount_of_mark (σ.sphereChart _ _)
    ⟨fun i => by fin_cases i <;> norm_num, 2, Or.inl rfl⟩ (sphereMark_singleton_nil l) x

open Classical in
/-- The points of the sphere under a generator alone in a bulk. -/
theorem pointCount_nil_sphere (x : D.Label 1) :
    pointCount x (σ.sphere .nil (StepSequence.ofList [l])) =
      if (glyph l).stratum = ⟨1, x⟩ then 1 else 0 :=
  pointCount_of_mark (σ.sphereChart _ _)
    ⟨fun i => by fin_cases i <;> norm_num, 2, Or.inr rfl⟩ (sphereMark_nil_singleton l) x

end FurtherNotions.BulkLines

end

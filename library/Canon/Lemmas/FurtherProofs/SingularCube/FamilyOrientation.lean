/-
The orientations of the families of cobordisms between the vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.CrossingBalls
import Canon.Lemmas.FurtherProofs.SingularCube.MovedPieces
import Canon.Lemmas.FurtherProofs.SingularCube.PieceFunctions

/-!
# Orientations of the families of a cube of resolutions

The almost complex structure of a pair of vertices is moved along with the pieces of the cobordism.
The moved structures depend continuously on the times of the pieces, and they orient the family.

## Main results

* `isAlmostComplex_movedComplex`, `movedComplex_ends`: the moved almost complex structures.
* `isOrientation`: they orient the family of a pair of vertices.
-/

open Set SingularInstanton TranslationFamily
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### Moving pieces -/

section Pieces

variable {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)} {x : ℍ[ℝ]} {V₁ V₀ : Set ℍ[ℝ]}

/-- In the ball `B i` the time is moved by `τ i`. -/
theorem movedTime_of_mem (hd : (I : Set (Fin N)).PairwiseDisjoint B) {i : Fin N} (hi : i ∈ I)
    (hx : x ∈ B i) (τ : Fin N → ℝ) (t : ℝ) : movedTime B I τ t x = t - τ i := by
  rw [movedTime, Finset.sum_eq_single i (fun j hj hji => indicator_of_notMem
    (disjoint_left.1 (hd hi hj hji.symm) hx) _) fun h => absurd hi h, indicator_of_mem hx]

/-- Off the balls the time is not moved. -/
theorem movedTime_of_notMem (hx : ∀ i ∈ I, x ∉ B i) (τ : Fin N → ℝ) (t : ℝ) :
    movedTime B I τ t x = t := by
  rw [movedTime, Finset.sum_eq_zero fun i hi => indicator_of_notMem (hx i hi) _, sub_zero]

/-- A field with moved pieces is the old one before and after all pieces. -/
theorem movedGram_ends (hd : (I : Set (Fin N)).PairwiseDisjoint B) {J : Gram4}
    (hst : IsStaticOff B I J) (hV₁ : ∀ x ∈ V₁, ‖x‖ = 1) (hV₀ : ∀ x ∈ V₀, ‖x‖ = 1)
    (h₁ : ∀ t ≤ 0, ∀ x ∈ V₁, J t x = J 0 x) (h₀ : ∀ t, 1 ≤ t → ∀ x ∈ V₀, J t x = J 1 x)
    (τ : Fin N → ℝ) (t : ℝ) :
    ((∀ i ∈ I, t ≤ τ i) → ∀ x ∈ V₁, movedGram B I J τ t x = J 0 x) ∧
      ((∀ i ∈ I, τ i + 1 ≤ t) → ∀ x ∈ V₀, movedGram B I J τ t x = J 1 x) := by
  refine ⟨fun ht x hx => ?_, fun ht x hx => ?_⟩ <;>
    change J (movedTime B I τ t x) x = _ <;>
    by_cases hb : ∃ i ∈ I, x ∈ B i
  · obtain ⟨i, hi, hxi⟩ := hb
    rw [movedTime_of_mem hd hi hxi, h₁ _ (sub_nonpos.2 (ht i hi)) x hx]
  · push Not at hb
    exact hst _ _ x (hV₁ x hx) hb
  · obtain ⟨i, hi, hxi⟩ := hb
    rw [movedTime_of_mem hd hi hxi, h₀ _ (by linarith [ht i hi]) x hx]
  · push Not at hb
    exact hst _ _ x (hV₀ x hx) hb

end Pieces

/-! ### The pieces of a cube -/

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u : Fin P.numCrossings → Fin 2} {x : ℍ[ℝ]}

/-- The ball of a crossing. -/
abbrev pieceBall (i : Fin P.numCrossings) : Set ℍ[ℝ] := crossingBalls X.chart {i}

/-- The surface of a pair of vertices, with the cylinder over the Hopf link. -/
abbrev pairSurface (h : u < v) : Set (ℝ × ℍ[ℝ]) :=
  hopfSurface (X.surface v u h.le).carrier (X.ball u)

/-- A point lies in none of the balls where two vertices differ. -/
theorem notMem_crossingBalls_iff : x ∉ crossingBalls X.chart {i | v i ≠ u i} ↔
    ∀ i ∈ differing v u, x ∉ pieceBall X i := by
  simp [crossingBalls, differing]

theorem pairwiseDisjoint_pieceBall (I : Finset (Fin P.numCrossings)) :
    (I : Set (Fin P.numCrossings)).PairwiseDisjoint (pieceBall X) :=
  fun _ _ _ _ hij => disjoint_crossingBall X hij

/-- The surface of a pair of vertices does not depend on the time off the balls where they
differ. -/
theorem isStaticOff_pairSurface (h : u < v) :
    IsStaticOff (pieceBall X) (differing v u) fun t x => (t, x) ∈ pairSurface X h :=
  fun t t' _ _ hx => propext
    ((mem_hopfSurface_iff X h.le ((notMem_crossingBalls_iff X).2 hx) t).trans
      (mem_hopfSurface_iff X h.le ((notMem_crossingBalls_iff X).2 hx) t').symm)

/-- The almost complex structure of a pair of vertices does not depend on the time off the balls
where they differ. -/
theorem isStaticOff_complex (h : u < v) :
    IsStaticOff (pieceBall X) (differing v u) (X.complex v u h.le).toFun := fun t t' x hn hx => by
  rw [X.complex_product v u h.le t x hn ((notMem_crossingBalls_iff X).2 hx),
    X.complex_product v u h.le t' x hn ((notMem_crossingBalls_iff X).2 hx)]

/-- The almost complex structure of a pair of vertices with moved pieces. -/
abbrev movedComplex (h : u < v) (τ : Fin P.numCrossings → ℝ) : Gram4 :=
  movedGram (pieceBall X) (differing v u) (X.complex v u h.le).toFun τ

/-- The moved surfaces are complex curves of the moved almost complex structures. -/
theorem isAlmostComplex_movedComplex (h : u < v) (τ : Fin P.numCrossings → ℝ) :
    IsAlmostComplex (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (movedComplex X h τ) :=
  isAlmostComplex_movedGram (X.complex v u h.le).isAlmostComplex (isStaticOff_pairSurface X h)
    (isStaticOff_complex X h) (fun i _ => isClosed_crossingBall X i)
    (pairwiseDisjoint_pieceBall X _)

/-- Before and after all pieces the moved almost complex structure is the old one. -/
theorem movedComplex_ends (h : u < v) (τ : Fin P.numCrossings → ℝ) (t : ℝ) :
    ((∀ i ∈ differing v u, t ≤ τ i) → ∀ x ∈ Metric.sphere (0 : ℍ[ℝ]) 1,
      movedComplex X h τ t x = (X.complex v u h.le).toFun 0 x) ∧
    ((∀ i ∈ differing v u, τ i + 1 ≤ t) → ∀ x ∈ Metric.sphere (0 : ℍ[ℝ]) 1,
      movedComplex X h τ t x = (X.complex v u h.le).toFun 1 x) :=
  movedGram_ends (pairwiseDisjoint_pieceBall X _) (isStaticOff_complex X h)
    (fun _ => mem_sphere_zero_iff_norm.1) (fun _ => mem_sphere_zero_iff_norm.1)
    (fun t ht x hx => (X.complex v u h.le).invariant.1 t ht x (mem_sphere_zero_iff_norm.1 hx))
    (fun t ht x hx => (X.complex v u h.le).invariant.2 t ht x (mem_sphere_zero_iff_norm.1 hx)) τ t

/-- A moved almost complex structure is the old one at the time that a partition of unity moves. -/
theorem movedComplex_apply (h : u < v) {ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : Fin P.numCrossings → ℝ) (t : ℝ)
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    movedComplex X h τ t x = (X.complex v u h.le).toFun (t - displacement ψ τ x) x := by
  change (X.complex v u h.le).toFun (movedTime _ _ τ t x) x = _
  by_cases hb : ∃ i ∈ differing v u, x ∈ pieceBall X i
  · obtain ⟨i, hi, hxi⟩ := hb
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) hi hxi, displacement, hψ.isolate hi hxi]
  · push Not at hb
    exact isStaticOff_complex X h _ _ x hx hb

/-- **The orientations of the families.**  The almost complex structures of a pair of vertices that
are moved with the pieces orient the family of cobordisms. -/
theorem isOrientation (h : u < v) :
    ContinuousOn (fun p : parameterSpace (differing v u) × ℝ × ℍ[ℝ] =>
      movedComplex X h p.1 p.2.1 p.2.2) {p | ‖p.2.2‖ = 1} ∧
    ∀ τ : parameterSpace (differing v u), TranslationFamily.IsOrientation (movedComplex X h τ)
      (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (lower (differing v u) (differing_nonempty h) τ)
      (upper (differing v u) (differing_nonempty h) τ)
      (by exact X.field v) (by exact X.field u) := by
  set J := X.complex v u h.le
  have hn := differing_nonempty h
  refine ⟨?_, fun τ => ⟨isAlmostComplex_movedComplex X h τ, fun x hx => ?_⟩⟩
  · obtain ⟨ψ, hψ⟩ := exists_isPartition hn (fun i _ => isClosed_crossingBall X i)
      (pairwiseDisjoint_pieceBall X (differing v u))
    have h1 : Continuous fun p : parameterSpace (differing v u) × ℝ × ℍ[ℝ] =>
        (p.2.1 - displacement ψ p.1 p.2.2, p.2.2) :=
      ((continuous_fst.comp continuous_snd).sub (continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).mul
          ((hψ.contDiff i).continuous.comp (continuous_snd.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd)
    have h2 : ContinuousOn (fun p : ℝ × ℍ[ℝ] => J.toFun p.1 p.2) {p | ‖p.2‖ = 1} := by
      refine ContinuousOn.congr (f := fun p : ℝ × ℍ[ℝ] => J.toFun p.1 (‖p.2‖⁻¹ • p.2))
        (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
          (J.isAlmostComplex.contDiffOn μ ν).continuousOn.mono fun p hp => ?_) fun p hp => ?_
      · exact norm_ne_zero_iff.1 ((show ‖p.2‖ = 1 from hp) ▸ one_ne_zero)
      · simp [show ‖p.2‖ = 1 from hp]
    exact (h2.comp h1.continuousOn fun p hp => hp).congr fun p hp =>
      movedComplex_apply X h hψ _ _ hp
  · have hx' : x ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := mem_sphere_zero_iff_norm.2 hx
    have h1 (t : ℝ) (ht : t ≤ lower (differing v u) hn τ) : movedComplex X h τ t x = J.toFun 0 x :=
      (movedComplex_ends X h τ t).1 (fun i hi => ht.trans (Finset.inf'_le _ hi)) x hx'
    have h0 (t : ℝ) (ht : upper (differing v u) hn τ ≤ t) : movedComplex X h τ t x = J.toFun 1 x :=
      (movedComplex_ends X h τ t).2 (fun i hi => (add_le_add_left (Finset.le_sup' _ hi) 1).trans ht)
        x hx'
    obtain ⟨r, hr, h₁⟩ := J.field₁ x hx
    obtain ⟨s, hs, h₀⟩ := J.field₀ x hx
    exact ⟨⟨r, hr, fun t ht => ⟨(h1 t ht).trans (h1 _ le_rfl).symm, fun k => (h1 t ht) ▸ h₁ k⟩⟩,
      s, hs, fun t ht => ⟨(h0 t ht).trans (h0 _ le_rfl).symm, fun k => (h0 t ht) ▸ h₀ k⟩⟩

end FurtherProofs.SingularCube

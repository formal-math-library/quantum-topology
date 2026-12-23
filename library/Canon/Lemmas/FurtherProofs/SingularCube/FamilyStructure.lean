/-
Structures on the families of cobordisms between the vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyOrientation
import Canon.Lemmas.FurtherProofs.SingularCube.Vertices

/-!
# Families of cobordisms of a cube of resolutions

Between two vertices of a cube of resolutions the cobordism is a product off the balls of the
crossings where they differ.  Its pieces in these balls are moved in time by a partition of unity,
which carries the model connection along.

## Main results

* `isFamilyStructure`: the family of metrics of the cobordism of a pair of vertices.
* `isSingularModelAlong_movedModel`, `movedModel_ends`: the moved model connections.
-/

open Set Filter Topology SingularInstanton TranslationFamily FurtherProofs.SingularCobordism
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### Moving pieces by functions -/

section Partition

variable {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)} {ψ : Fin N → ℍ[ℝ] → ℝ}
  {S : Set (ℝ × ℍ[ℝ])} {x : ℍ[ℝ]} {A : PairPath}

/-- The surface whose pieces are moved is the image of the surface under a shear. -/
theorem shearSet_displacement (hψ : IsPartition B I ψ) (hd : (I : Set (Fin N)).PairwiseDisjoint B)
    (hS : ∀ p ∈ S, ‖p.2‖ = 1) (hst : IsStaticOff B I fun t x => (t, x) ∈ S) (τ : Fin N → ℝ) :
    shearSet (displacement ψ τ) S = movedSurface B I S τ := by
  ext ⟨t, x⟩
  change (t - displacement ψ τ x, x) ∈ S ↔ (movedTime B I τ t x, x) ∈ S
  by_cases h : ∃ i ∈ I, x ∈ B i
  · obtain ⟨i, hi, hx⟩ := h
    rw [movedTime_of_mem hd hi hx, displacement, hψ.isolate hi hx]
  · push Not at h
    by_cases hx : ‖x‖ = 1
    · exact iff_of_eq (hst _ _ x hx h)
    · exact ⟨fun h => absurd (hS _ h) hx, fun h => absurd (hS _ h) hx⟩

/-- The time by which the partition moves a point is at least the times of all pieces are. -/
theorem le_displacement (hψ : IsPartition B I ψ) {τ : Fin N → ℝ} {t : ℝ} (h : ∀ i ∈ I, t ≤ τ i)
    (x : ℍ[ℝ]) : t ≤ displacement ψ τ x := by
  calc t = ∑ i, t * ψ i x := by rw [← Finset.mul_sum, hψ.sum_eq_one, mul_one]
    _ ≤ ∑ i, τ i * ψ i x := Finset.sum_le_sum fun i _ => by
      by_cases hi : i ∈ I
      · exact mul_le_mul_of_nonneg_right (h i hi) (hψ.nonneg i x)
      · simp [hψ.eq_zero i hi]

/-- The time by which the partition moves a point is at most that of the last piece. -/
theorem displacement_le (hψ : IsPartition B I ψ) {τ : Fin N → ℝ} {t : ℝ} (h : ∀ i ∈ I, τ i ≤ t)
    (x : ℍ[ℝ]) : displacement ψ τ x ≤ t := by
  calc ∑ i, τ i * ψ i x ≤ ∑ i, t * ψ i x := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ I
        · exact mul_le_mul_of_nonneg_right (h i hi) (hψ.nonneg i x)
        · simp [hψ.eq_zero i hi]
    _ = t := by rw [← Finset.mul_sum, hψ.sum_eq_one, mul_one]

/-- The displacement is smooth. -/
theorem contDiff_displacement (hψ : IsPartition B I ψ) (τ : Fin N → ℝ) :
    ContDiff ℝ ∞ (displacement ψ τ) :=
  ContDiff.sum fun i _ => contDiff_const.mul (hψ.contDiff i)

variable {V₁ V₀ : Set ℍ[ℝ]}

/-- The connection that is moved by the displacement is the old one before and after all pieces. -/
theorem slide_displacement_ends (hψ : IsPartition B I ψ) {M₁ M₀ : Form} (h : HoldsAtEnds A
      (fun A => ∀ x ∈ V₁, A.1 x = 0 ∧ ∀ k, A.2 k x = M₁ k x)
      fun A => ∀ x ∈ V₀, A.1 x = 0 ∧ ∀ k, A.2 k x = M₀ k x) (τ : Fin N → ℝ) (t : ℝ) :
    ((∀ i ∈ I, t ≤ τ i) → ∀ x ∈ V₁, (slide (displacement ψ τ) A t).1 x = 0 ∧
      ∀ k, (slide (displacement ψ τ) A t).2 k x = M₁ k x) ∧
    ((∀ i ∈ I, τ i + 1 ≤ t) → ∀ x ∈ V₀, (slide (displacement ψ τ) A t).1 x = 0 ∧
      ∀ k, (slide (displacement ψ τ) A t).2 k x = M₀ k x) := by
  refine ⟨fun ht x hx => ?_, fun ht x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 _ (sub_nonpos.2 (le_displacement hψ ht x)) x hx
    simp only [slide, h1, h2, smul_zero, sub_zero, implies_true, and_self]
  · obtain ⟨h1, h2⟩ := h.2 (t - displacement ψ τ x) (by
      linarith [displacement_le hψ (t := t - 1) (fun i hi => le_sub_iff_add_le.2 (ht i hi)) x]) x hx
    simp only [slide, h1, h2, smul_zero, sub_zero, implies_true, and_self]

end Partition

/-! ### The pieces of a cube -/

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u w : Fin P.numCrossings → Fin 2} {x : ℍ[ℝ]} {t : ℝ}

/-- The sheet of a pair of vertices does not depend on the time. -/
theorem mem_sheet_iff (h : u ≤ v) (t t' : ℝ) :
    (t, x) ∈ (X.cobordism v u h).sheet ↔ (t', x) ∈ (X.cobordism v u h).sheet := by
  rw [X.sheet_eq]
  rfl

/-- The complement of the surface and the sheet of a pair of vertices is a product off the
pieces. -/
theorem mem_sliceComplement_iff (h : u < v) (t : ℝ) (x : ℍ[ℝ]) :
    ((t ≤ 0 ∨ ∀ i ∈ differing v u, x ∉ pieceBall X i) →
      (x ∈ sliceComplement (pairSurface X h) (X.cobordism v u h.le).sheet t ↔
        x ∈ (X.ball v).arcLink.complement)) ∧
    (1 ≤ t → (x ∈ sliceComplement (pairSurface X h) (X.cobordism v u h.le).sheet t ↔
      x ∈ (X.ball u).arcLink.complement)) := by
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rcases ht with ht | ht
    · rw [← (X.cobordism v u h.le).complement_of_nonpos ht]
    · rw [← (X.cobordism v u h.le).complement_of_nonpos le_rfl]
      refine and_congr_right fun hx => and_congr (not_congr ?_)
        (not_congr (mem_sheet_iff X h.le _ _))
      exact iff_of_eq (isStaticOff_pairSurface X h _ _ x hx ht)
  · rw [← (X.cobordism v u h.le).complement_of_one_le ht]

/-- The model connection of a pair of vertices whose pieces are moved by a partition of unity. -/
abbrev movedModel (h : u < v) (ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ) (τ : Fin P.numCrossings → ℝ) :
    PairPath := slide (displacement ψ τ) (X.cobordism v u h.le).model

variable {X} in
/-- The image of the surface and the sheet under the displacement. -/
theorem shearSet_sheet (h : u ≤ v) (f : ℍ[ℝ] → ℝ) :
    shearSet f (X.cobordism v u h).sheet = (X.cobordism v u h).sheet :=
  Set.ext fun p => mem_sheet_iff X h (p.1 - f p.2) p.1

/-- **The moved model connections** are model connections of the moved surfaces. -/
theorem isSingularModelAlong_movedModel (h : u < v) {ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : Fin P.numCrossings → ℝ) :
    IsSingularModelAlong (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (X.cobordism v u h.le).sheet (movedModel X h ψ τ) := by
  set c := X.cobordism v u h.le
  rw [← shearSet_displacement hψ (pairwiseDisjoint_pieceBall X _) c.isSurface.1
    (isStaticOff_pairSurface X h), ← shearSet_sheet h.le (displacement ψ τ)]
  exact c.isSingularModelAlong.shear c.isSurface.isClosed c.isSheet.1
    (fun p hp => hp.elim (c.isSurface.1 p) (c.isSheet.2.1 p)) (contDiff_displacement hψ τ)

/-- Before and after all pieces the moved model connection is that of the vertex. -/
theorem movedModel_ends (h : u < v) {ψ : Fin P.numCrossings → ℍ[ℝ] → ℝ}
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : Fin P.numCrossings → ℝ) (t : ℝ) :
    ((∀ i ∈ differing v u, t ≤ τ i) → ∀ x ∈ (X.ball v).arcLink.complement,
      (movedModel X h ψ τ t).1 x = 0 ∧ ∀ k, (movedModel X h ψ τ t).2 k x = X.model v k x) ∧
    ((∀ i ∈ differing v u, τ i + 1 ≤ t) → ∀ x ∈ (X.ball u).arcLink.complement,
      (movedModel X h ψ τ t).1 x = 0 ∧ ∀ k, (movedModel X h ψ τ t).2 k x = X.model u k x) :=
  slide_displacement_ends hψ (X.cobordism v u h.le).model_ends τ t

/-- **The metrics** with moved pieces are orbifold metrics along the moved surfaces. -/
theorem isOrbifoldMetricAlong_pair (h : u < v) (τ : Fin P.numCrossings → ℝ) :
    IsOrbifoldMetricAlong (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (movedGram (pieceBall X) (differing v u) (X.cobordism v u h.le).metric τ) :=
  isOrbifoldMetricAlong_movedGram (X.cobordism v u h.le).isOrbifoldMetricAlong
    (X.cobordism v u h.le).isSurface.1 (isStaticOff_pairSurface X h)
    (fun _ _ _ hx hb hS => metric_static X h.le hx ((notMem_crossingBalls_iff X).2 hb) hS)
    (fun i _ => isClosed_crossingBall X i) (pairwiseDisjoint_pieceBall X _)

end FurtherProofs.SingularCube

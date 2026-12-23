import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Phase

/-!
# Entries of the matrices of one arc

A point of the slice of one arc is a matrix of trace zero, given by three entries.

## Main definitions and results

* `FurtherNotions.AbouzaidSmith.Sphere.entries`: the entries as coordinates.
* `FurtherNotions.AbouzaidSmith.Sphere.mem_fibre_iff`, `FurtherNotions.AbouzaidSmith.Sphere.mem_sphere_iff`: the fibre over
  the symmetric points, and the sphere of Hermitian matrices in it.
-/

open Set EmbeddedKahler SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The entries of a matrix of the slice of one arc: the one above the diagonal, the one below it,
and the first one on it. -/
def entries : Slice 1 ≃L[ℂ] ℂ × ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.1 (0, 0, 1), v.1 (0, 1, 0), v.1 (0, 0, 0))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨WithLp.toLp 2 fun p => ![![w.2.2, w.1], ![w.2.1, -w.2.2]] p.2.1 p.2.2,
        fun i _ => by simp⟩
      left_inv := fun v => by
        ext ⟨i, a, b⟩
        obtain rfl := Subsingleton.elim i 0
        have h := v.2 0 rfl
        fin_cases a <;> fin_cases b <;> simp
        exact (eq_neg_of_add_eq_zero_right h).symm
      right_inv := fun w => rfl }

theorem entries_apply (v : Slice 1) :
    entries v = (v.1 (0, 0, 1), v.1 (0, 1, 0), v.1 (0, 0, 0)) := rfl

theorem entry_one_one (v : Slice 1) : v.1 (0, 1, 1) = -v.1 (0, 0, 0) :=
  eq_neg_of_add_eq_zero_right (v.2 0 rfl)

/-- The Hermitian inner product in the entries. -/
theorem inner_eq (v w : Slice 1) : ⟪v, w⟫_ℂ = conj (entries v).1 * (entries w).1 +
    conj (entries v).2.1 * (entries w).2.1 + 2 * (conj (entries v).2.2 * (entries w).2.2) := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fin.sum_univ_two, entries_apply]
  have h1 := entry_one_one v
  have h2 := entry_one_one w
  simp only [Fin.isValue] at h1 h2 ⊢
  rw [h1, h2]
  simp
  ring

/-- The symplectic form in the entries. -/
theorem symplecticForm_eq (v w : Slice 1) : symplecticForm v w =
    (conj (entries v).1 * (entries w).1).im + (conj (entries v).2.1 * (entries w).2.1).im +
      2 * (conj (entries v).2.2 * (entries w).2.2).im := by
  rw [symplecticForm, inner_eq]
  simp

/-- The fibre over the symmetric points is a quadric. -/
theorem mem_fibre_iff {Q : Slice 1} : Q ∈ fibre 1 (fun k => (symmetricPoints 1 k : ℂ)) ↔
    (entries Q).2.2 ^ 2 + (entries Q).1 * (entries Q).2.1 = 1 := by
  rw [fibre_one, quadric, mem_ofPred_eq, quad_adjointMap]
  simp only [symmetricPoints, entries_apply]
  norm_num

/-- The sphere of Hermitian matrices. -/
abbrev roundSphere : Set (Slice 1) := realSphere adjointMap 2

/-- Hermitian matrices. -/
theorem adjointMap_eq_iff {Q : Slice 1} : adjointMap Q = Q ↔
    (entries Q).2.1 = conj (entries Q).1 ∧ (entries Q).2.2.im = 0 := by
  rw [← entries.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
  simp only [entries_apply, adjointMap_apply, ← Complex.conj_eq_iff_im]
  refine ⟨fun h => h.2.imp_left Eq.symm, fun h => ⟨?_, h.1.symm, h.2⟩⟩
  rw [h.1, Complex.conj_conj]

/-- The sphere of Hermitian matrices in this fibre. -/
theorem mem_sphere_iff {Q : Slice 1} : Q ∈ roundSphere ↔
    ((entries Q).2.1 = conj (entries Q).1 ∧ (entries Q).2.2.im = 0) ∧
      (entries Q).2.2 ^ 2 + (entries Q).1 * (entries Q).2.1 = 1 := by
  rw [roundSphere, realSphere, mem_ofPred_eq, adjointMap_eq_iff, quad_adjointMap]
  refine and_congr_right fun _ => ?_
  simp only [entries_apply]
  norm_num

/-- The tangent vectors of this sphere. -/
theorem mem_tangent_sphere_iff {Q v : Slice 1} (hQ : Q ∈ roundSphere) :
    v ∈ tangent (roundSphere) Q ↔
      ((entries v).2.1 = conj (entries v).1 ∧ (entries v).2.2.im = 0) ∧
        (entries Q).2.2.re * (entries v).2.2.re +
          ((entries Q).1 * conj (entries v).1).re = 0 := by
  rw [tangent_realSphere two_pos hQ]
  change _ ∧ _ ↔ _
  rw [adjointMap_eq_iff, inner_eq]
  refine and_congr_right fun hv => ?_
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_sphere_iff.1 hQ
  rw [hv.1, h1, Complex.ext_iff]
  simp [h2, hv.2]
  constructor
  · rintro ⟨h, -⟩
    linarith
  · exact fun h => ⟨by linarith, by ring⟩

end FurtherNotions.AbouzaidSmith.Sphere

/-
Bilinear maps on the top summands of two pairs of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.TopForms
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Bilinear maps on top summands

A gluing of two pieces gives a bilinear map of their groups, and cutting it open gives numbers, the
products of the values of forms. So the map is injective on the tensor product of the top summands,
and its image is everything that forms on them detect.

## Main results

* `FurtherProofs.InstantonKnot.injOn_lift_of_apply_eq`: a bilinear map with a left inverse.
* `FurtherProofs.InstantonKnot.finrank_le_of_apply_eq_zero`: a space which forms detect.
-/

open scoped TensorProduct
open Set Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A B V : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] [AddCommGroup B]
  [Module ℂ B] [FiniteDimensional ℂ B] [AddCommGroup V] [Module ℂ V]

/-- Finitely many forms detect the elements of a subspace. -/
private theorem exists_forms (U : Submodule ℂ A) :
    ∃ φ : Fin (finrank ℂ U) → Dual ℂ A, ∀ x ∈ U, (∀ i, φ i x = 0) → x = 0 := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨fun i => (finBasis ℂ U).coord i ∘ₗ p, fun x hx h => ?_⟩
  have h1 : p x = ⟨x, hx⟩ := DFunLike.congr_fun hp ⟨x, hx⟩
  refine congrArg Subtype.val ((finBasis ℂ U).ext_elem (x := ⟨x, hx⟩) (y := 0) fun i => ?_)
  rw [← h1, map_zero]
  exact h i

/-- **A space of bilinear forms** that depend on subspaces only. -/
theorem finrank_le_of_apply_eq_zero {U : Submodule ℂ A} {W : Submodule ℂ B} {T : Submodule ℂ V}
    {w : V →ₗ[ℂ] Dual ℂ A →ₗ[ℂ] Dual ℂ B →ₗ[ℂ] ℂ}
    (h : ∀ z ∈ T, (∀ φ ψ, w z φ ψ = 0) → z = 0)
    (hwA : ∀ z ∈ T, ∀ ψ, ∃ x ∈ U, ∀ φ, w z φ ψ = φ x)
    (hwB : ∀ z ∈ T, ∀ φ, ∃ y ∈ W, ∀ ψ, w z φ ψ = ψ y) :
    finrank ℂ T ≤ finrank ℂ U * finrank ℂ W := by
  obtain ⟨φ, hφ⟩ := exists_forms U
  obtain ⟨ψ, hψ⟩ := exists_forms W
  let F : T →ₗ[ℂ] Fin (finrank ℂ U) → Fin (finrank ℂ W) → ℂ :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      (LinearMap.applyₗ (ψ j)) ∘ₗ (LinearMap.applyₗ (φ i)) ∘ₗ w ∘ₗ T.subtype
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨z, hz⟩ h0
    have h1 (i j) : w z (φ i) (ψ j) = 0 := congrFun (congrFun h0 i) j
    refine Subtype.ext (h z hz fun φ' ψ' => ?_)
    obtain ⟨y, hy, hwy⟩ := hwB z hz φ'
    rw [hwy, hψ y hy fun j => ?_, map_zero]
    obtain ⟨x, hx, hwx⟩ := hwA z hz (ψ j)
    rw [← hwy, hwx, hφ x hx fun i => (hwx _).symm.trans (h1 i j), map_zero]
  refine (LinearMap.finrank_le_finrank_of_injective hF).trans_eq ?_
  simp [Module.finrank_pi_fintype]

/-- **A bilinear map with a left inverse** on the top summands, up to numbers that depend on the
degrees. -/
theorem injOn_lift_of_apply_eq {RA PA : End ℂ A} {RB PB : End ℂ B}
    {partA : ZMod 2 → Submodule ℂ A} {partB : ZMod 2 → Submodule ℂ B} {g : ℤ}
    (hA : Commute RA PA) (hB : Commute RB PB)
    (hcA : IsCompl (partA 0) (partA 1)) (hcB : IsCompl (partB 0) (partB 1))
    (hRA : ∀ p, ∀ x ∈ partA p, RA x ∈ partA p) (hPA : ∀ p, ∀ x ∈ partA p, PA x ∈ partA p)
    (hRB : ∀ p, ∀ x ∈ partB p, RB x ∈ partB p) (hPB : ∀ p, ∀ x ∈ partB p, PB x ∈ partB p)
    {m : A →ₗ[ℂ] B →ₗ[ℂ] V} {w : V →ₗ[ℂ] Dual ℂ A →ₗ[ℂ] Dual ℂ B →ₗ[ℂ] ℂ}
    {c : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂ} (hc : ∀ p q p' q', c p q p' q' ≠ 0)
    (h : ∀ p q p' q', ∀ x ∈ topEigenspace RA PA g, ∀ y ∈ topEigenspace RB PB g, x ∈ partA p →
      y ∈ partB q → ∀ (φ : Dual ℂ A) (ψ : Dual ℂ B), (∀ v ∈ partA (p' + 1), φ v = 0) →
      (∀ v ∈ partB (q' + 1), ψ v = 0) → w (m x y) φ ψ = c p q p' q' * (φ x * ψ y)) :
    InjOn (TensorProduct.lift m) (Submodule.map₂ (TensorProduct.mk ℂ A B)
      (topEigenspace RA PA g) (topEigenspace RB PB g)) := by
  classical
  obtain ⟨α, _, a, d, S, ha, had, haS, haS', -, -⟩ := exists_basis_topEigenspace hA hcA hRA hPA g
  obtain ⟨β, _, b, e, S', hb, hbe, hbS, hbS', -, -⟩ := exists_basis_topEigenspace hB hcB hRB hPB g
  refine fun z hz z' hz' hzz => sub_eq_zero.1 ?_
  have hz0 := sub_mem hz hz'
  rw [← sub_eq_zero, ← map_sub] at hzz
  generalize z - z' = t at hz0 hzz
  -- the coordinates off the top summands vanish
  have h1 (i j) (hij : i ∉ S ∨ j ∉ S') : (a.tensorProduct b).repr t (i, j) = 0 := by
    have h2 : Submodule.map₂ (TensorProduct.mk ℂ A B) (topEigenspace RA PA g)
        (topEigenspace RB PB g) ≤ LinearMap.ker ((a.tensorProduct b).coord (i, j)) := by
      refine Submodule.map₂_le.2 fun x hx y hy => LinearMap.mem_ker.2 ?_
      rw [TensorProduct.mk_apply, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply]
      rcases hij with hi | hj
      · exact smul_eq_zero_of_right _ (haS' x hx i hi)
      · exact smul_eq_zero_of_left (hbS' y hy j hj) _
    exact h2 hz0
  refine (a.tensorProduct b).ext_elem fun ⟨k, l⟩ => ?_
  rw [map_zero]
  by_cases hkl : k ∈ S ∧ l ∈ S'
  · have h3 : w (TensorProduct.lift m t) (a.coord k) (b.coord l) =
        (a.tensorProduct b).repr t (k, l) * c (d k) (e l) (d k) (e l) := by
      have h4 (i j) (hi : i ∈ S) (hj : j ∈ S') : w (TensorProduct.lift m (a.tensorProduct b (i, j)))
          (a.coord k) (b.coord l) =
            c (d i) (e j) (d k) (e l) * (a.repr (a i) k * b.repr (b j) l) := by
        rw [Basis.tensorProduct_apply, TensorProduct.lift.tmul]
        exact h _ _ _ _ _ (haS i hi) _ (hbS j hj) (ha i) (hb j) _ _ (had k) (hbe l)
      conv_lhs => rw [← (a.tensorProduct b).sum_repr t]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine (Finset.sum_eq_single (k, l) (fun x _ hx => ?_) (by simp)).trans ?_
      · by_cases hx' : x.1 ∈ S ∧ x.2 ∈ S'
        · rw [h4 _ _ hx'.1 hx'.2, a.repr_self, b.repr_self, Finsupp.single_apply,
            Finsupp.single_apply]
          split_ifs with h5 h6
          · exact absurd (Prod.ext h5 h6) hx
          all_goals simp
        · rw [h1 x.1 x.2 (not_and_or.1 hx'), zero_mul]
      · rw [h4 k l hkl.1 hkl.2]
        simp
    rw [hzz] at h3
    simpa [hc] using h3
  · exact h1 k l (not_and_or.1 hkl)

end FurtherProofs.InstantonKnot

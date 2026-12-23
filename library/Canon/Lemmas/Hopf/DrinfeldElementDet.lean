/-
The determinant of the Drinfeld element of a finite-dimensional quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# Determinants of the Drinfeld element

Let `A` be a finite-dimensional Hopf algebra over a field, of dimension `N`, and `ρ` a
representation on `V`. The map `x ⊗ v ↦ ∑ x₁ ⊗ x₂ v` intertwines the left action on the first
factor of `A ⊗ V` with the tensor product action. With the hexagon identity it follows that the
image of a universal R-matrix in any `End (V ⊗ W)` has determinant an `N`-th root of unity, and
with `Δ u R₂₁ R = u ⊗ u` that `det (ρ u) ^ (N ^ 2) = 1` for the Drinfeld element `u`.

* `Hopf.pairRep`: the action of `A ⊗ B` on `V ⊗ W`.
* `Hopf.IsUniversalRMatrix.det_pairRep_pow`: `det (R | V ⊗ W) ^ N = 1`.
* `Hopf.IsUniversalRMatrix.det_apply_drinfeldElement_pow`: `det (ρ u) ^ (N ^ 2) = 1`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

section PairRep

variable {k A B V W : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- The action of `A ⊗ B` on `V ⊗ W` given by representations of `A` on `V` and of `B` on `W`. -/
noncomputable def pairRep (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) :
    A ⊗[k] B →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)).comp
    (Algebra.TensorProduct.map ρ σ)

/-- `a ⊗ b` acts as `ρ a ⊗ σ b`. -/
@[simp]
theorem pairRep_tmul (ρ : A →ₐ[k] Module.End k V) (σ : B →ₐ[k] Module.End k W) (a : A) (b : B) :
    pairRep ρ σ (a ⊗ₜ[k] b) = TensorProduct.map (ρ a) (σ b) := rfl

end PairRep

/-- `det (f ⊗ g) = det f ^ dim W * det g ^ dim V`. -/
theorem det_tensorProduct_map {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (f : Module.End k V) (g : Module.End k W) :
    LinearMap.det (TensorProduct.map f g) =
      LinearMap.det f ^ Module.finrank k W * LinearMap.det g ^ Module.finrank k V := by
  classical
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  rw [← LinearMap.det_toMatrix (b.tensorProduct c), TensorProduct.toMatrix_map b c b c,
    Matrix.det_kronecker, LinearMap.det_toMatrix, LinearMap.det_toMatrix, Fintype.card_fin,
    Fintype.card_fin]

/-- Conjugate endomorphisms have equal determinants. -/
theorem det_linearEquiv_conj {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (e : M ≃ₗ[k] N) (f : Module.End k M) :
    LinearMap.det (e.conj f) = LinearMap.det f :=
  LinearMap.det_conj f e

/-- If an invertible endomorphism `F` of `(A ⊗ V) ⊗ W` times `G` is conjugate to `F`, and `G` is
`g` on the last two factors, then `det g ^ dim A = 1`. -/
theorem det_pow_finrank_eq_one {k A V W : Type*} [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (T : (A ⊗[k] V) ⊗[k] W ≃ₗ[k] (A ⊗[k] V) ⊗[k] W)
    {F G : Module.End k ((A ⊗[k] V) ⊗[k] W)} {g : Module.End k (V ⊗[k] W)} (hF : IsUnit F)
    (hFG : F * G = T.conj F)
    (hG : G = (TensorProduct.assoc k A V W).symm.conj (TensorProduct.map LinearMap.id g)) :
    LinearMap.det g ^ Module.finrank k A = 1 := by
  have h1 : LinearMap.det F * LinearMap.det G = LinearMap.det F := by
    rw [← map_mul, hFG, det_linearEquiv_conj]
  have h2 := (IsUnit.map LinearMap.det hF).mul_eq_left.1 h1
  rw [hG, det_linearEquiv_conj, det_tensorProduct_map, LinearMap.det_id, one_pow, one_mul] at h2
  exact h2

section Twist

variable {k A V : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] [AddCommGroup V] [Module k V]

/-- For a linear map `f : A → End V`, the endomorphism `x ⊗ v ↦ ∑ x₁ ⊗ f x₂ v` of `A ⊗ V`. -/
noncomputable def legTwist (f : A →ₗ[k] Module.End k V) : A ⊗[k] V →ₗ[k] A ⊗[k] V :=
  (TensorProduct.lift f).lTensor A ∘ₗ (TensorProduct.assoc k A A V).toLinearMap ∘ₗ
    (comul (R := k) (A := A)).rTensor V

/-- The value of `legTwist` on `x ⊗ v` for a chosen expression of `Δ x`. -/
theorem legTwist_tmul (f : A →ₗ[k] Module.End k V) {x : A} {ι : Type*} (s : Finset ι)
    (l r : ι → A) (hx : ∑ i ∈ s, l i ⊗ₜ[k] r i = comul x) (v : V) :
    legTwist f (x ⊗ₜ[k] v) = ∑ i ∈ s, l i ⊗ₜ[k] f (r i) v := by
  simp [legTwist, ← hx, TensorProduct.sum_tmul]

/-- `legTwist f ∘ legTwist g = legTwist (f * g)` for the convolution product. -/
theorem legTwist_comp (f g : A →ₗ[k] Module.End k V) :
    legTwist f ∘ₗ legTwist g = legTwist (toConv f * toConv g).ofConv := by
  refine TensorProduct.ext' fun x v => ?_
  have h := congrArg
    ((TensorProduct.lift f ∘ₗ (LinearMap.applyₗ v ∘ₗ g).lTensor A).lTensor A)
    (sum_tmul_tmul_eq (ℛ k x) (fun i => ℛ k ((ℛ k x).left i)) (fun i => ℛ k ((ℛ k x).right i)))
  simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, TensorProduct.lift.tmul,
    LinearMap.applyₗ_apply_apply] at h
  rw [LinearMap.comp_apply, legTwist_tmul g _ _ _ (ℛ k x).eq, map_sum,
    legTwist_tmul _ _ _ _ (ℛ k x).eq]
  refine (Finset.sum_congr rfl fun i _ => legTwist_tmul f _ _ _
    (ℛ k ((ℛ k x).left i)).eq _).trans (h.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [(ℛ k ((ℛ k x).right i)).convMul_apply, LinearMap.sum_apply, TensorProduct.tmul_sum]
  rfl

/-- The intertwiner `x ⊗ v ↦ ∑ x₁ ⊗ x₂ v` of `A ⊗ V`, as a linear equivalence; its inverse is
`x ⊗ v ↦ ∑ x₁ ⊗ S x₂ v`. -/
noncomputable def legTwistEquiv (ρ : A →ₐ[k] Module.End k V) : A ⊗[k] V ≃ₗ[k] A ⊗[k] V :=
  LinearEquiv.ofLinearMap (legTwist ρ.toLinearMap) (legTwist (ρ.toLinearMap ∘ₗ antipode k))
    (by
      rw [legTwist_comp, toConv_mul_comp_antipode]
      refine TensorProduct.ext' fun x v => ?_
      rw [legTwist_tmul _ _ _ _ (ℛ k x).eq, LinearMap.id_apply]
      simp only [LinearMap.convOne_def, LinearMap.comp_apply, Algebra.linearMap_apply,
        Module.algebraMap_end_apply, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      have h := congrArg (TensorProduct.rid k A) (sum_tmul_counit_eq (ℛ k x))
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h)
    (by
      rw [legTwist_comp, toConv_comp_antipode_mul]
      refine TensorProduct.ext' fun x v => ?_
      rw [legTwist_tmul _ _ _ _ (ℛ k x).eq, LinearMap.id_apply]
      simp only [LinearMap.convOne_def, LinearMap.comp_apply, Algebra.linearMap_apply,
        Module.algebraMap_end_apply, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      congr 1
      have h := congrArg (TensorProduct.rid k A) (sum_tmul_counit_eq (ℛ k x))
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using h)

/-- `legTwistEquiv` conjugates the left action on the first factor to the tensor product of the
regular representation and `ρ`. -/
theorem legTwistEquiv_conj (ρ : A →ₐ[k] Module.End k V) (a : A) :
    (legTwistEquiv ρ).conj (TensorProduct.map (Algebra.lmul k A a) LinearMap.id) =
      tensorRep (Algebra.lmul k A) ρ a := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨y, rfl⟩ := (legTwistEquiv ρ).surjective z
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  refine LinearMap.congr_fun (?_ : legTwist ρ.toLinearMap ∘ₗ _ =
    tensorRep (Algebra.lmul k A) ρ a ∘ₗ legTwist ρ.toLinearMap) y
  refine TensorProduct.ext' fun x v => ?_
  have hΔ : ∑ p ∈ (ℛ k a).index ×ˢ (ℛ k x).index,
      ((ℛ k a).left p.1 * (ℛ k x).left p.2) ⊗ₜ[k] ((ℛ k a).right p.1 * (ℛ k x).right p.2) =
      comul (R := k) (a * x) := by
    rw [Bialgebra.comul_mul, ← (ℛ k a).eq, ← (ℛ k x).eq, Finset.sum_mul_sum, Finset.sum_product]
    simp
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', legTwist_tmul _ _ _ _ hΔ, LinearMap.comp_apply,
    legTwist_tmul _ _ _ _ (ℛ k x).eq, tensorRep_eq_sum, map_sum, Finset.sum_product_right]
  simp

end Twist

section Det

variable {k A V W : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- In `End (V ⊗ W)` the image of a universal R-matrix has determinant an `N`-th root of unity,
`N` the dimension of the Hopf algebra. -/
theorem IsUniversalRMatrix.det_pairRep_pow {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    LinearMap.det (pairRep ρ σ R) ^ Module.finrank k A = 1 := by
  let L := Algebra.lmul k A
  set Φ := pairRep (pairRep L ρ) σ with hΦ
  have hconj : ∀ X : A ⊗[k] A, Φ ((comul (R := k) (A := A)).rTensor A X) =
      (TensorProduct.congr (legTwistEquiv ρ) (LinearEquiv.refl k W)).conj (Φ (leg13 k X)) := by
    intro X
    induction X with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      have h := legTwistEquiv_conj ρ a
      refine TensorProduct.ext' fun z w => ?_
      obtain ⟨y, rfl⟩ := (legTwistEquiv ρ).surjective z
      have hy := LinearMap.congr_fun h (legTwistEquiv ρ y)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at hy
      rw [LinearEquiv.conj_apply_apply]
      simp only [hΦ, LinearMap.rTensor_tmul, leg13, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply, pairRep_tmul,
        TensorProduct.congr_symm_tmul, LinearEquiv.symm_apply_apply, TensorProduct.map_tmul,
        TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.refl_symm, map_one,
        Module.End.one_eq_id, hy, L]
      rfl
  have hleg : ∀ X : A ⊗[k] A, Φ (leg23 k X) =
      (TensorProduct.assoc k A V W).symm.conj
        (TensorProduct.map LinearMap.id (pairRep ρ σ X)) := by
    intro X
    induction X with
    | zero => simp
    | add s t hs ht => simp only [map_add, TensorProduct.map_add_right, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext_threefold fun x v w => ?_
      simp [hΦ, leg23]
  refine det_pow_finrank_eq_one (TensorProduct.congr (legTwistEquiv ρ) (LinearEquiv.refl k W))
    ((hR.isUnit.map (leg13 k)).map Φ) ?_ (hleg R)
  rw [← map_mul, ← hR.comul_fst]
  exact hconj R

omit [FiniteDimensional k A] [FiniteDimensional k V] [FiniteDimensional k W] in
/-- The determinant of the flipped R-matrix in `End (V ⊗ W)` is that of the R-matrix in
`End (W ⊗ V)`. -/
theorem det_pairRep_comm (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (X : A ⊗[k] A) :
    LinearMap.det (pairRep ρ σ (TensorProduct.comm k A A X)) = LinearMap.det (pairRep σ ρ X) := by
  have h : pairRep ρ σ (TensorProduct.comm k A A X) =
      (TensorProduct.comm k W V).conj (pairRep σ ρ X) := by
    induction X with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      refine TensorProduct.ext' fun v w => ?_
      simp [LinearEquiv.conj_apply]
  rw [h, det_linearEquiv_conj]

/-- **The Drinfeld element has roots of unity as determinants.** For a universal R-matrix of a
Hopf algebra of dimension `N` and a finite-dimensional representation `ρ`, the Drinfeld element
`u` satisfies `det (ρ u) ^ (N ^ 2) = 1`. -/
theorem IsUniversalRMatrix.det_apply_drinfeldElement_pow {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (ρ : A →ₐ[k] Module.End k V) :
    LinearMap.det (ρ (drinfeldElement k R)) ^ (Module.finrank k A ^ 2) = 1 := by
  let L := Algebra.lmul k A
  set u := drinfeldElement k R with hu
  set N := Module.finrank k A
  have h := congrArg (fun z => LinearMap.det (pairRep L ρ z)) hR.comul_drinfeldElement_mul
  simp only [map_mul, pairRep_tmul, det_tensorProduct_map, det_pairRep_comm, ← hu] at h
  have hT : LinearMap.det (pairRep L ρ (comul (R := k) u)) =
      LinearMap.det (L u) ^ Module.finrank k V := by
    change LinearMap.det (tensorRep L ρ u) = _
    rw [← legTwistEquiv_conj, det_linearEquiv_conj,
      det_tensorProduct_map, LinearMap.det_id,
      one_pow, mul_one]
  have hne : IsUnit (LinearMap.det (L u) ^ Module.finrank k V) :=
    (IsUnit.map (LinearMap.det (M := A)) (hR.isUnit_drinfeldElement.map L)).pow _
  rw [hT] at h
  have h1 := hne.mul_left_cancel h
  rw [sq, pow_mul, ← h1, mul_pow, hR.det_pairRep_pow ρ L, hR.det_pairRep_pow L ρ, mul_one]

end Det

end Hopf

/-
The universal R-matrix braids the h-adic weight representations of every Cartan datum.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Semisimple
import Mathlib.LinearAlgebra.Contraction

/-!
# The braiding of the h-adic weight representations of a Cartan datum

For every Cartan datum the weight representations over `ℂ⟦X⟧` are a braided category with the
braiding of the universal R-matrix, in exactly one way.

A morphism `M ⊗ N ⟶ P` is adjoint to a morphism `M ⟶ P ⊗ N*`. If a highest weight vector `v`
generates `M`, such a morphism is fixed by the image of `v`, which may be any highest weight
vector of the same weight. The linear map `w ↦ q ^ (μ, m) w ⊗ v`, for `w` of weight `m`, commutes
with the `E i` and shifts the weights by the weight `μ` of `v`, so it is such a vector of
`(N ⊗ M) ⊗ N*`, and its morphism `M ⊗ N ⟶ N ⊗ M` is the braiding. Every representation is a sum of
generated ones.

## Main results

* `FurtherTheory.FockRosly.exists_isPartialBraiding`: any two representations have a braiding.
* `FurtherTheory.FockRosly.existsUnique_braidedCategory`: the representations are a braided
  category with the braiding of the universal R-matrix in exactly one way.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep DefectTQFT.FockRosly

noncomputable section

namespace FurtherTheory.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section HomOfTensor

variable (P N : HadicWeightRep Λ B α)

/-- An element of `P ⊗ N*` as a linear map from `N` to `P`. -/
def homOfTensor : P.M ⊗[ℂ⟦X⟧] (dual N).M ≃ₗ[ℂ⟦X⟧] (N.M →ₗ[ℂ⟦X⟧] P.M) :=
  TensorProduct.comm ℂ⟦X⟧ P.M (dual N).M ≪≫ₗ dualTensorHomEquiv ℂ⟦X⟧ N.M P.M

variable {P N} (z : P.M ⊗[ℂ⟦X⟧] (dual N).M) (w : N.M)

/-- The action of the Cartan subalgebra on linear maps. -/
theorem homOfTensor_H (x : 𝔥) : homOfTensor P N (tensorH P (dual N) x z) w =
    P.H x (homOfTensor P N z w) - homOfTensor P N z (N.H x w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | tmul p φ =>
    let φ' : Module.Dual ℂ⟦X⟧ N.M := φ
    change φ' w • P.H x p + (-φ' (N.H x w)) • p = P.H x (φ' w • p) - φ' (N.H x w) • p
    rw [map_smul, neg_smul, sub_eq_add_neg]

/-- The action of the `K μ` on linear maps. -/
theorem homOfTensor_K (μ : Module.Dual ℂ 𝔥) : homOfTensor P N (tensorK P (dual N) μ z) w =
    P.K μ (homOfTensor P N z (N.K (-μ) w)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul p φ =>
    let φ' : Module.Dual ℂ⟦X⟧ N.M := φ
    change φ' (N.K (-μ) w) • P.K μ p = P.K μ (φ' (N.K (-μ) w) • p)
    rw [map_smul]

/-- The action of the `E i` on linear maps. -/
theorem homOfTensor_E (i : ι) : homOfTensor P N (tensorE P (dual N) i z) w =
    P.E i (homOfTensor P N z (N.K (-α i) w)) - homOfTensor P N z (N.E i (N.K (-α i) w)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | tmul p φ =>
    let φ' : Module.Dual ℂ⟦X⟧ N.M := φ
    change φ' (N.K (-α i) w) • P.E i p + (-φ' (N.E i (N.K (-α i) w))) • p =
      P.E i (φ' (N.K (-α i) w) • p) - φ' (N.E i (N.K (-α i) w)) • p
    rw [map_smul, neg_smul, sub_eq_add_neg]

/-- The action of the `F i` on linear maps. -/
theorem homOfTensor_F (i : ι) : homOfTensor P N (tensorF P (dual N) i z) w =
    P.F i (homOfTensor P N z w) - P.K (-α i) (homOfTensor P N z (N.K (α i) (N.F i w))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]; abel
  | tmul p φ =>
    let φ' : Module.Dual ℂ⟦X⟧ N.M := φ
    change φ' w • P.F i p + (-φ' (N.K (α i) (N.F i w))) • P.K (-α i) p =
      P.F i (φ' w • p) - P.K (-α i) (φ' (N.K (α i) (N.F i w)) • p)
    rw [map_smul, map_smul, neg_smul, sub_eq_add_neg]

/-- A linear map that commutes with the `E i` and shifts the weights by `μ` is a highest weight
vector of weight `μ`. -/
theorem isHighest_symm {μ : Module.Dual ℂ 𝔥} {f : N.M →ₗ[ℂ⟦X⟧] P.M}
    (hH : ∀ x w, P.H x (f w) = f (N.H x w) + C (μ x) • f w)
    (hE : ∀ i w, P.E i (f w) = f (N.E i w)) :
    IsHighest (P ⊗ dual N) μ ((homOfTensor P N).symm f) := by
  have hf : ∀ w, homOfTensor P N ((homOfTensor P N).symm f) w = f w :=
    LinearMap.congr_fun ((homOfTensor P N).apply_symm_apply f)
  refine ⟨mem_weightSpace.2 fun x => (homOfTensor P N).injective (LinearMap.ext fun w => ?_),
    fun i => (homOfTensor P N).injective (LinearMap.ext fun w => ?_)⟩
  · refine (homOfTensor_H _ w x).trans (Eq.trans ?_ (LinearMap.congr_fun
      (map_smul (homOfTensor P N) (C (μ x)) ((homOfTensor P N).symm f)) w).symm)
    rw [LinearMap.smul_apply, hf, hf, hH, add_sub_cancel_left]
  · refine (homOfTensor_E _ w i).trans (Eq.trans ?_ (LinearMap.congr_fun
      (map_zero (homOfTensor P N)) w).symm)
    rw [hf, hf, hE, sub_self, LinearMap.zero_apply]

end HomOfTensor

variable {M N : HadicWeightRep Λ B α} {μ : Module.Dual ℂ 𝔥} {v : M.M}

/-- The Cartan swap of a highest weight vector is a highest weight vector of the same weight. -/
theorem isHighest_cartanSwap (hv : IsHighest M μ v) : IsHighest ((N ⊗ M) ⊗ dual N) μ
    ((homOfTensor (N ⊗ M) N).symm (cartanSwap M N ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v)) := by
  refine isHighest_symm (P := N ⊗ M) (fun x w => ?_) fun i w => ?_
  · have h := LinearMap.congr_fun (cartanSwap_comp_tensorH M N x) (v ⊗ₜ[ℂ⟦X⟧] w)
    have e : tensorH M N x (v ⊗ₜ[ℂ⟦X⟧] w) =
        v ⊗ₜ[ℂ⟦X⟧] N.H x w + C (μ x) • (v ⊗ₜ[ℂ⟦X⟧] w) := by
      change M.H x v ⊗ₜ[ℂ⟦X⟧] w + v ⊗ₜ[ℂ⟦X⟧] N.H x w = _
      rw [mem_weightSpace.1 hv.mem x, smul_tmul', add_comm]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, e, map_add, map_smul] at h
    exact h.symm
  · have h := LinearMap.congr_fun (cartanSwap_comp_tensorEInv M N i) (v ⊗ₜ[ℂ⟦X⟧] w)
    simp only [tensorEInv, LinearMap.comp_apply, LinearMap.add_apply, map_tmul, hv.E_eq_zero,
      zero_tmul, zero_add, Module.End.one_apply] at h
    exact h.symm

/-- The morphism `M ⊗ N ⟶ P` adjoint to a morphism `M ⟶ P ⊗ N*`. -/
def adjoint {P : HadicWeightRep Λ B α} (g : M ⟶ P ⊗ dual N) : M ⊗ N ⟶ P where
  hom := TensorProduct.lift ((homOfTensor P N).toLinearMap ∘ₗ g.hom)
  comm_H x := TensorProduct.ext' fun u w => by
    have hu := LinearMap.congr_fun (g.comm_H x) u
    have h := homOfTensor_H (P := P) (g.hom u) w x
    change homOfTensor P N (g.hom (M.H x u)) w + homOfTensor P N (g.hom u) (N.H x w) =
      P.H x (homOfTensor P N (g.hom u) w)
    rw [← sub_add_cancel (P.H x _) (homOfTensor P N (g.hom u) (N.H x w)), ← h]
    exact congrArg (fun z => homOfTensor P N z w + homOfTensor P N (g.hom u) (N.H x w)) hu
  comm_E i := TensorProduct.ext' fun u w => by
    have hu := LinearMap.congr_fun (g.comm_E i) u
    have h := homOfTensor_E (P := P) (g.hom u) (N.K (α i) w) i
    have hK : N.K (-α i) (N.K (α i) w) = w := by
      rw [← Module.End.mul_apply, ← K_add, neg_add_cancel, K_zero, Module.End.one_apply]
    rw [hK] at h
    change homOfTensor P N (g.hom (M.E i u)) (N.K (α i) w) + homOfTensor P N (g.hom u) (N.E i w) =
      P.E i (homOfTensor P N (g.hom u) w)
    rw [← sub_add_cancel (P.E i _) (homOfTensor P N (g.hom u) (N.E i w)), ← h]
    exact congrArg (fun z => homOfTensor P N z (N.K (α i) w) +
      homOfTensor P N (g.hom u) (N.E i w)) hu
  comm_F i := TensorProduct.ext' fun u w => by
    have hu := LinearMap.congr_fun (g.comm_F i) u
    have hu' := LinearMap.congr_fun (g.comm_K (-α i)) u
    have h := homOfTensor_F (P := P) (g.hom u) w i
    have h' := homOfTensor_K (P := P) (g.hom u) (N.F i w) (-α i)
    rw [neg_neg] at h'
    change homOfTensor P N (g.hom (M.F i u)) w +
      homOfTensor P N (g.hom (M.K (-α i) u)) (N.F i w) = P.F i (homOfTensor P N (g.hom u) w)
    rw [← sub_add_cancel (P.F i _) (P.K (-α i) (homOfTensor P N (g.hom u) (N.K (α i) (N.F i w)))),
      ← h, ← h']
    exact congrArg₂ (fun z z' => homOfTensor P N z w + homOfTensor P N z' (N.F i w)) hu hu'

/-- **A highest weight vector that generates `M` gives a braiding of `M` with any `N`.** -/
theorem exists_isPartialBraiding_of_isGeneratedBy (hg : IsGeneratedBy M μ v) (hv : v ≠ 0)
    (N : HadicWeightRep Λ B α) : ∃ f, IsPartialBraiding M N Set.univ f := by
  obtain ⟨g, hgv⟩ := hg.exists_hom hv (isHighest_cartanSwap (N := N) hg.toIsHighest)
  let f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M := (adjoint g).hom
  have hval : ∀ w, f (v ⊗ₜ[ℂ⟦X⟧] w) = cartanSwap M N (v ⊗ₜ[ℂ⟦X⟧] w) := fun w =>
    (congrArg (fun z => homOfTensor (N ⊗ M) N z w) hgv).trans
      (LinearMap.congr_fun ((homOfTensor (N ⊗ M) N).apply_symm_apply _) w)
  refine ⟨f, (adjoint g).comm_H, fun i _ => (adjoint g).comm_E i,
    fun i _ => (adjoint g).comm_F i, fun l m u w hu hs hw => ?_⟩
  rcases eq_or_ne l μ with rfl | hl
  · obtain ⟨c, rfl⟩ := hg.exists_eq_smul hu
    rw [← smul_tmul', map_smul, map_smul, hval]
  · rw [hg.eq_zero_of_ne hl ⟨hu, fun i => hs i trivial⟩, zero_tmul, map_zero, map_zero]

/-- The value of a sum of morphisms. -/
theorem sum_hom_apply {J : Type} [Fintype J] {P Q : HadicWeightRep Λ B α} (F : J → (P ⟶ Q))
    (x : P.M) : (∑ j, F j).hom x = ∑ j, (F j).hom x :=
  map_sum ({ toFun := fun a : P ⟶ Q => a.hom x
             map_zero' := rfl
             map_add' := fun _ _ => rfl } : (P ⟶ Q) →+ Q.M) F Finset.univ

/-- **Any two representations have a braiding.** -/
theorem exists_isPartialBraiding (M N : HadicWeightRep Λ B α) :
    ∃ f, IsPartialBraiding M N Set.univ f := by
  obtain ⟨J, _, μ, i, p, hsum, -, -⟩ := exists_decomposition M
  choose f hf using fun j => exists_isPartialBraiding_of_isGeneratedBy
    (isGeneratedBy_highestVec (μ j)) (highestVec_ne_zero (μ j)) N
  let F : J → (M ⊗ N ⟶ N ⊗ M) := fun j =>
    p j ▷ N ≫ ⟨f j, (hf j).comm_H, fun a => (hf j).comm_E a trivial,
      fun a => (hf j).comm_F a trivial⟩ ≫ N ◁ i j
  refine ⟨(∑ j, F j).hom, (∑ j, F j).comm_H, fun a _ => (∑ j, F j).comm_E a,
    fun a _ => (∑ j, F j).comm_F a, fun l m u w hu hs hw => ?_⟩
  have hF : ∀ j, (F j).hom (u ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] (i j).hom ((p j).hom u)) := fun j => by
    have hu' := IsHighest.map ⟨hu, fun a => hs a _root_.trivial⟩ (p j)
    have e := ((hf j).apply_singular l m _ w hu'.mem (fun a _ => hu'.E_eq_zero a) hw).trans
      (cartanSwap_tmul hu'.mem hw)
    refine (congrArg (TensorProduct.map LinearMap.id (i j).hom) e).trans ?_
    rw [map_smul, map_tmul, LinearMap.id_apply]
  have hu1 : ∑ j, (i j).hom ((p j).hom u) = u :=
    (sum_hom_apply (fun j => p j ≫ i j) u).symm.trans (congrArg (fun g : M ⟶ M => g.hom u) hsum)
  have hsw : ∑ j, (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] (i j).hom ((p j).hom u)) =
      cartanSwap M N (u ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [← Finset.smul_sum, ← tmul_sum, hu1, cartanSwap_tmul hu hw]
  exact (sum_hom_apply F _).trans ((Finset.sum_congr rfl fun j _ => hF j).trans hsw)

/-- A braiding given by the universal R-matrix is unique. -/
theorem eq_of_isRMatrixBraiding {c c' : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c)
    (hc' : IsRMatrixBraiding c') : c = c' :=
  hom_ext_of_singular fun l m v w hv hE hw =>
    (hc.1 l m v w hv hE hw).trans (hc'.1 l m v w hv hE hw).symm

variable (Λ B α) in
/-- **The h-adic weight representations of a Cartan datum are a braided category in exactly one way
with the braiding of the universal R-matrix.** -/
theorem existsUnique_braidedCategory :
    ∃! b : BraidedCategory (HadicWeightRep Λ B α),
      ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (b.braiding M N).hom := by
  obtain ⟨b, hb⟩ := exists_braidedCategory (Λ := Λ) (B := B) (α := α) exists_isPartialBraiding
  refine ⟨b, hb, fun b' hb' => ?_⟩
  have h : b'.braiding = b.braiding := funext fun M => funext fun N =>
    Iso.ext (eq_of_isRMatrixBraiding (hb' M N) (hb M N))
  cases b
  cases b'
  congr

end FurtherTheory.FockRosly

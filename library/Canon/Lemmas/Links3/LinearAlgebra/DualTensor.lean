import Canon.Lemmas.LinearAlgebra.TensorGrading
import Canon.Lemmas.Links3.LinearAlgebra.DualGrading
import Mathlib.LinearAlgebra.Contraction

/-!
# The canonical element of `V^* ⊗ V`

For a finitely generated projective module `V` the tensors in `V^* ⊗ V` are the endomorphisms of
`V`, and the identity is the canonical element. When `V` is graded it has degree `0`. -/

namespace Published3

open TensorProduct Module

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The endomorphism of the tensor `(Aᵀ ⊗ B) t` is `B φ A`, where `φ` is that of the tensor `t`. -/
theorem dualTensorHom_map_dualMap (A B : Module.End k V) (t : Dual k V ⊗[k] V) :
    dualTensorHom k V V (TensorProduct.map A.dualMap B t) = B ∘ₗ dualTensorHom k V V t ∘ₗ A := by
  induction t with
  | zero => simp
  | tmul f v => ext w; simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, LinearMap.add_comp, LinearMap.comp_add]

/-- A condition for the evaluation `V^* ⊗ V ⟶ k` to vanish on the image of an operator. -/
theorem contractLeft_comp_eq_zero {A A' : Module.End k (Dual k V)} {B B' : Module.End k V}
    (h : ∀ f v, A f (B v) + A' f (B' v) = 0) :
    contractLeft k V ∘ₗ (TensorProduct.map A B + TensorProduct.map A' B') = 0 :=
  TensorProduct.ext' fun f v => by simpa using h f v

/-- A condition for the evaluation `V ⊗ V^* ⟶ k` to vanish on the image of an operator. -/
theorem contractRight_comp_eq_zero {A A' : Module.End k (Dual k V)} {B B' : Module.End k V}
    (h : ∀ f v, A f (B v) + A' f (B' v) = 0) :
    contractRight k V ∘ₗ (TensorProduct.map B A + TensorProduct.map B' A') = 0 :=
  TensorProduct.ext' fun v f => by simpa using h f v

section Canonical

variable [Module.Finite k V] [Projective k V]

variable (k V) in
/-- The canonical element of `V^* ⊗ V`, for a finitely generated projective module `V`: the tensor
`∑ f_i ⊗ v_i` with `∑ f_i(w) v_i = w` for every vector `w`. -/
noncomputable def canonicalTensor : Dual k V ⊗[k] V :=
  (dualTensorHomEquiv k V V).symm LinearMap.id

/-- The canonical element is the tensor of the identity. -/
theorem dualTensorHom_canonicalTensor : dualTensorHom k V V (canonicalTensor k V) = LinearMap.id :=
  (dualTensorHomEquiv k V V).apply_symm_apply LinearMap.id

/-- Two tensors in `V^* ⊗ V` with the same endomorphism are equal. -/
theorem dualTensorHom_injective : Function.Injective (dualTensorHom k V V) :=
  (dualTensorHomEquiv k V V).injective

/-- In a basis the canonical element is the sum of the coordinates tensored with the basis vectors.
-/
theorem canonicalTensor_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι k V) :
    canonicalTensor k V = ∑ i, b.coord i ⊗ₜ[k] b i := by
  refine dualTensorHom_injective ?_
  rw [dualTensorHom_canonicalTensor, map_sum]
  exact LinearMap.ext fun v => by simp [b.sum_repr]

/-- A condition for an operator to vanish on the canonical element. -/
theorem map_comp_canonicalTensor {P P' : Module.End k (Dual k V)} {A A' B B' : Module.End k V}
    (hP : P = A.dualMap) (hP' : P' = A'.dualMap) (h : B * A + B' * A' = 0) :
    (TensorProduct.map P B + TensorProduct.map P' B') ∘ₗ
      LinearMap.toSpanSingleton k _ (canonicalTensor k V) = 0 := by
  subst hP hP'
  refine LinearMap.ext_ring (dualTensorHom_injective ?_)
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one, LinearMap.add_apply, map_add,
    dualTensorHom_map_dualMap, dualTensorHom_map_dualMap, dualTensorHom_canonicalTensor,
    LinearMap.zero_apply, map_zero]
  exact h

/-- A condition for an operator to vanish on the canonical element of `V ⊗ V^*`. -/
theorem map_comp_comm_canonicalTensor {P P' : Module.End k (Dual k V)} {A A' B B' : Module.End k V}
    (hP : P = A.dualMap) (hP' : P' = A'.dualMap) (h : B * A + B' * A' = 0) :
    (TensorProduct.map B P + TensorProduct.map B' P') ∘ₗ
      LinearMap.toSpanSingleton k _ (TensorProduct.comm k _ _ (canonicalTensor k V)) = 0 := by
  have e : ∀ t : Dual k V ⊗[k] V, (TensorProduct.map B P + TensorProduct.map B' P')
      (TensorProduct.comm k _ _ t) = TensorProduct.comm k _ _
        ((TensorProduct.map P B + TensorProduct.map P' B') t) := fun t => by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_comm, map_comm, map_add]
  refine LinearMap.ext_ring ?_
  have h0 := LinearMap.congr_fun (map_comp_canonicalTensor hP hP' h) 1
  rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply_one] at h0 ⊢
  rw [e, h0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- The canonical element of a graded module has degree `0`. -/
theorem canonicalTensor_mem {X : Type*} [AddCommGroup X] {W : X → Submodule k V} (hi : iSupIndep W)
    (hs : ⨆ x, W x = ⊤) : canonicalTensor k V ∈
      Submodule.tensorGrading (fun x => (⨆ y ≠ -x, W y).dualAnnihilator) W 0 := by
  obtain ⟨s, p, hpW, hp, hp', hsum⟩ := exists_projections hi hs
  have e : canonicalTensor k V =
      ∑ x ∈ s, TensorProduct.map (p x).dualMap (p x) (canonicalTensor k V) := by
    refine dualTensorHom_injective ?_
    rw [map_sum, dualTensorHom_canonicalTensor]
    refine (hsum.symm.trans (Finset.sum_congr rfl fun x _ => ?_) : (1 : Module.End k V) = _)
    rw [dualTensorHom_map_dualMap, dualTensorHom_canonicalTensor]
    exact LinearMap.ext fun v => (hp' x _ (hpW x v)).symm
  rw [e]
  refine sum_mem fun x _ => ?_
  generalize canonicalTensor k V = t
  induction t with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f v =>
    rw [map_tmul, ← neg_add_cancel x]
    refine Submodule.tmul_mem_tensorGrading ((Submodule.mem_dualAnnihilator _).2 ?_) (hpW x v)
    rw [neg_neg]
    have hle : (⨆ y ≠ x, W y) ≤ LinearMap.ker ((p x).dualMap f) := iSup₂_le fun y hy w hw => by
      rw [LinearMap.mem_ker, LinearMap.dualMap_apply, hp x y hy w hw, map_zero]
    exact fun w hw => hle hw
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

end Canonical

/-- The first zigzag for a tensor in `V ⊗ V^*`. -/
theorem contractLeft_assoc_symm (f : Dual k V) (t : Dual k V ⊗[k] V) :
    (contractLeft k V).rTensor (Dual k V) ((TensorProduct.assoc k _ _ _).symm
      (f ⊗ₜ TensorProduct.comm k _ _ t)) = 1 ⊗ₜ (f ∘ₗ dualTensorHom k V V t) := by
  induction t with
  | zero => simp
  | tmul g v =>
    have e : f ∘ₗ dualTensorHom k V V (g ⊗ₜ v) = f v • g := by ext w; simp [mul_comm]
    rw [e]
    simp [smul_tmul']
  | add s t hs ht => simp only [map_add, tmul_add, hs, ht, LinearMap.comp_add]

/-- The second zigzag for a tensor in `V ⊗ V^*`. -/
theorem contractLeft_assoc (t : Dual k V ⊗[k] V) (w : V) :
    (contractLeft k V).lTensor V (TensorProduct.assoc k _ _ _ (TensorProduct.comm k _ _ t ⊗ₜ w)) =
      dualTensorHom k V V t w ⊗ₜ 1 := by
  induction t with
  | zero => simp
  | tmul g v => simp [smul_tmul]
  | add s t hs ht => simp only [map_add, add_tmul, hs, ht, LinearMap.add_apply]

/-- The first zigzag for a tensor in `V^* ⊗ V`. -/
theorem contractRight_assoc_symm (w : V) (t : Dual k V ⊗[k] V) :
    (contractRight k V).rTensor V ((TensorProduct.assoc k _ _ _).symm (w ⊗ₜ t)) =
      1 ⊗ₜ dualTensorHom k V V t w := by
  induction t with
  | zero => simp
  | tmul g v => simp [smul_tmul']
  | add s t hs ht => simp only [map_add, tmul_add, hs, ht, LinearMap.add_apply]

/-- The second zigzag for a tensor in `V^* ⊗ V`. -/
theorem contractRight_assoc (t : Dual k V ⊗[k] V) (f : Dual k V) :
    (contractRight k V).lTensor (Dual k V) (TensorProduct.assoc k _ _ _ (t ⊗ₜ f)) =
      (f ∘ₗ dualTensorHom k V V t) ⊗ₜ 1 := by
  induction t with
  | zero => simp
  | tmul g v =>
    have e : f ∘ₗ dualTensorHom k V V (g ⊗ₜ v) = f v • g := by ext w; simp [mul_comm]
    rw [e]
    simp [smul_tmul]
  | add s t hs ht => simp only [map_add, add_tmul, hs, ht, LinearMap.comp_add]

end Published3

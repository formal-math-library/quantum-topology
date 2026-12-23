/-
Tensors whose slices lie in given subspaces.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Families of tensors and their slices

Let `V` and `W` be vector spaces with jointly injective linear maps `p i : V → X i` and
`q j : W → Y j`, where `V` and the spaces `Y j` are finite-dimensional.

* `FurtherTheorems.CentreMonoidality.eq_zero_of_map_eq_zero`: an element of `V ⊗ W` is determined by
  its images in the spaces `X i ⊗ Y j`.
* `FurtherTheorems.CentreMonoidality.exists_forall_map_eq`: a family of elements of the spaces
  `X i ⊗ Y j` comes from `V ⊗ W` when the families obtained by applying a functional to one factor
  come from `V` and from `W`.
-/

noncomputable section

open TensorProduct Module

namespace FurtherTheorems.CentreMonoidality

variable {k V W X Y Z : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]

/-- The slice of a tensor along a functional on the second factor. -/
def sliceLeft (f : Dual k Y) : X ⊗[k] Y →ₗ[k] X :=
  (TensorProduct.rid k X).toLinearMap ∘ₗ f.lTensor X

/-- The slice of a tensor along a functional on the first factor. -/
def sliceRight (f : Dual k X) : X ⊗[k] Y →ₗ[k] Y :=
  (TensorProduct.lid k Y).toLinearMap ∘ₗ f.rTensor Y

/-- The slice of a pure tensor. -/
@[simp]
theorem sliceLeft_tmul (f : Dual k Y) (x : X) (y : Y) : sliceLeft f (x ⊗ₜ[k] y) = f y • x := by
  simp [sliceLeft]

/-- The slice of a pure tensor. -/
@[simp]
theorem sliceRight_tmul (f : Dual k X) (x : X) (y : Y) : sliceRight f (x ⊗ₜ[k] y) = f x • y := by
  simp [sliceRight]

/-- Slices along the second factor commute with maps of the first factor. -/
theorem sliceLeft_map (f : Dual k Y) (a : V →ₗ[k] X) (b : W →ₗ[k] Y) (t : V ⊗[k] W) :
    sliceLeft f (TensorProduct.map a b t) = a (sliceLeft (f ∘ₗ b) t) := by
  induction t with
  | zero => simp
  | tmul v w => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- Slices along the first factor commute with maps of the second factor. -/
theorem sliceRight_map (f : Dual k X) (a : V →ₗ[k] X) (b : W →ₗ[k] Y) (t : V ⊗[k] W) :
    sliceRight f (TensorProduct.map a b t) = b (sliceRight (f ∘ₗ a) t) := by
  induction t with
  | zero => simp
  | tmul v w => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The two slices of a tensor pair to the same scalar. -/
theorem apply_sliceLeft (f : Dual k X) (g : Dual k Y) (t : X ⊗[k] Y) :
    f (sliceLeft g t) = g (sliceRight f t) := by
  induction t with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A tensor is determined by its slices along the second factor. -/
theorem ext_sliceLeft {s t : X ⊗[k] Y} (h : ∀ f : Dual k Y, sliceLeft f s = sliceLeft f t) :
    s = t := by
  classical
  let b := Basis.ofVectorSpace k Y
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply]
  exact h (b.coord i)

/-- A tensor is determined by its slices along the first factor. -/
theorem ext_sliceRight {s t : X ⊗[k] Y} (h : ∀ f : Dual k X, sliceRight f s = sliceRight f t) :
    s = t := by
  classical
  let b := Basis.ofVectorSpace k X
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (b.coord i)

section Families

variable {I J : Type*} {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
  {Y : J → Type*} [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)] {p : ∀ i, V →ₗ[k] X i}
  {q : ∀ j, W →ₗ[k] Y j}

/-- The functionals that factor through one of finitely many jointly injective maps span the dual of
a finite-dimensional space. -/
theorem dual_induction [Module.Finite k V] (hp : ∀ v, (∀ i, p i v = 0) → v = 0)
    {P : Dual k V → Prop} (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : k) f, P f → P (c • f)) (h : ∀ i (f : Dual k (X i)), P (f ∘ₗ p i))
    (f : Dual k V) : P f := by
  let S : Submodule k (Dual k V) := Submodule.span k {g | ∃ i, ∃ f : Dual k (X i), g = f ∘ₗ p i}
  have hS : S = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)]
    have : S.dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun v hv => hp v fun i => ?_
      refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => ?_
      exact (Submodule.mem_dualCoannihilator v).1 hv _ (Submodule.subset_span ⟨i, f, rfl⟩)
    rw [this, Submodule.dualAnnihilator_bot]
  have hf : f ∈ S := hS ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨i, f, rfl⟩ := hg; exact h i f
  | zero => exact h0
  | add f g _ _ hf hg => exact hadd f g hf hg
  | smul c f _ hf => exact hsmul c f hf

/-- A tensor is zero when its images under jointly injective maps of the factors are zero. -/
theorem eq_zero_of_map_eq_zero [Module.Finite k V] (hp : ∀ v, (∀ i, p i v = 0) → v = 0)
    (hq : ∀ w, (∀ j, q j w = 0) → w = 0) (t : V ⊗[k] W)
    (h : ∀ i j, TensorProduct.map (p i) (q j) t = 0) : t = 0 := by
  refine ext_sliceRight fun f => ?_
  rw [map_zero]
  refine dual_induction (p := p) hp (P := fun f => sliceRight f t = 0) ?_ ?_ ?_ ?_ f
  · simp [sliceRight]
  · intro f g hf hg
    have : sliceRight (Y := W) (f + g) = sliceRight f + sliceRight g := by ext; simp [add_smul]
    rw [this, LinearMap.add_apply, hf, hg, add_zero]
  · intro c f hf
    have : sliceRight (Y := W) (c • f) = c • sliceRight f := by ext; simp [mul_smul]
    rw [this, LinearMap.smul_apply, hf, smul_zero]
  · exact fun i f => hq _ fun j => by rw [← sliceRight_map, h, map_zero]

/-- A family of tensors whose slices come from two spaces comes from the tensor product of these
spaces. -/
theorem exists_forall_map_eq [Module.Finite k V] [∀ j, Module.Finite k (Y j)]
    (hp : ∀ v, (∀ i, p i v = 0) → v = 0) (t : ∀ i j, X i ⊗[k] Y j)
    (h₁ : ∀ j (f : Dual k (Y j)), ∃ v, ∀ i, p i v = sliceLeft f (t i j))
    (h₂ : ∀ i (f : Dual k (X i)), ∃ w, ∀ j, q j w = sliceRight f (t i j)) :
    ∃ s : V ⊗[k] W, ∀ i j, TensorProduct.map (p i) (q j) s = t i j := by
  choose v hv using h₁
  have hp' : ∀ v v', (∀ i, p i v = p i v') → v = v' := fun v v' h =>
    sub_eq_zero.1 (hp _ fun i => by rw [map_sub, h, sub_self])
  have hadd : ∀ j (f g : Dual k (Y j)), v j (f + g) = v j f + v j g := fun j f g =>
    hp' _ _ fun i => by
      have : sliceLeft (X := X i) (f + g) = sliceLeft f + sliceLeft g := by ext; simp [add_smul]
      rw [map_add, hv, hv, hv, this, LinearMap.add_apply]
  have hsmul : ∀ j (c : k) (f : Dual k (Y j)), v j (c • f) = c • v j f := fun j c f =>
    hp' _ _ fun i => by
      have : sliceLeft (X := X i) (c • f) = c • sliceLeft f := by ext; simp [mul_smul]
      rw [map_smul, hv, hv, this, LinearMap.smul_apply]
  let V' : ∀ j, Dual k (Y j) →ₗ[k] V := fun j => ⟨⟨v j, hadd j⟩, hsmul j⟩
  -- a functional on `V` gives a family of elements of the spaces `Y j`
  have hw : ∀ f : Dual k V, ∃ w, ∀ j (g : Dual k (Y j)), g (q j w) = f (v j g) :=
    dual_induction (p := p) hp ⟨0, by simp⟩
      (fun f g ⟨w, hw⟩ ⟨w', hw'⟩ => ⟨w + w', fun j g => by simp [hw, hw']⟩)
      (fun c f ⟨w, hw⟩ => ⟨c • w, fun j g => by simp [hw]⟩)
      (fun i f => by
        obtain ⟨w, hw⟩ := h₂ i f
        exact ⟨w, fun j g => by rw [hw, LinearMap.comp_apply, hv, apply_sliceLeft]⟩)
  choose w hw using hw
  let b := Basis.ofVectorSpace k V
  refine ⟨∑ a, b a ⊗ₜ w (b.coord a), fun i j => ext_sliceLeft fun f => ?_⟩
  rw [← hv j f i, map_sum, map_sum]
  conv_rhs => rw [← b.sum_repr (v j f), map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TensorProduct.map_tmul, sliceLeft_tmul, hw, map_smul]
  rfl

end Families

end FurtherTheorems.CentreMonoidality

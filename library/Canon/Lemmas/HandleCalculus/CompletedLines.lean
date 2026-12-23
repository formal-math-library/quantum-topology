/-
Lines and pure tensors in Cauchy complete linear categories.
-/
import Canon.TensorCat.DeligneIdempotent
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lines and pure tensors

In a completed product with the category of vector spaces, the pure tensor of two objects with
a line of endomorphisms is not zero, and an object whose pure tensors with the line see all their
endomorphisms through the second factor has only scalars as endomorphisms.  An object whose
endomorphisms are the scalars has no two copies of itself as a direct summand.

* `HandleCalculus.id_pure_line_ne_zero`, `HandleCalculus.bijective_smul_id_of_pure_line`,
  `HandleCalculus.no_retract_double`.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace HandleCalculus

variable {k : Type u} [Field k] {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E]

/-- The identity of the pure tensor of two lines is not zero. -/
theorem id_pure_line_ne_zero {T : ModuleCat.{u} k × ModuleCat.{u} k ⥤ E}
    (h : TensorCat.IsKaroubiDeligneProduct k T) :
    𝟙 (T.obj (ModuleCat.of k k, ModuleCat.of k k)) ≠ 0 := by
  intro hz
  obtain ⟨e, he⟩ := h.exists_homEquiv (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k)
    (ModuleCat.of k k)
  have h0 : (𝟙 (ModuleCat.of k k) ⊗ₜ[k] 𝟙 (ModuleCat.of k k) :
      (ModuleCat.of k k ⟶ ModuleCat.of k k) ⊗[k] (ModuleCat.of k k ⟶ ModuleCat.of k k)) = 0 :=
    e.injective ((he _ _).trans ((T.map_id _).trans (hz.trans (map_zero e).symm)))
  let ev : (ModuleCat.of k k ⟶ ModuleCat.of k k) →ₗ[k] k :=
    { toFun := fun f => f.hom 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := congrArg (TensorProduct.lid k k ∘ TensorProduct.map ev ev) h0
  simp [ev] at h1

variable {U : Type v} [Category.{u} U] [Preadditive U] [Linear k U]

/-- If every endomorphism of `u ⊠ k` is `𝟙 ⊠ f` for exactly one `f`, then the endomorphisms of
`u` are the scalars. -/
theorem bijective_smul_id_of_pure_line {T : U × ModuleCat.{u} k ⥤ E}
    (h : TensorCat.IsKaroubiDeligneProduct k T) (z : U)
    (hb : Function.Bijective fun f : ModuleCat.of k k ⟶ ModuleCat.of k k =>
      T.map (Prod.mkHom (𝟙 z) f)) :
    Function.Bijective fun a : k => a • 𝟙 z := by
  obtain ⟨e, he⟩ := h.exists_homEquiv z z (ModuleCat.of k k) (ModuleCat.of k k)
  let ev : (ModuleCat.of k k ⟶ ModuleCat.of k k) →ₗ[k] k :=
    { toFun := fun f => f.hom 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  constructor
  · intro a b hab
    change a • 𝟙 z = b • 𝟙 z at hab
    have := hb.1 (a₁ := a • 𝟙 _) (a₂ := b • 𝟙 _)
      (by simp only [← he, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hab])
    simpa [ev] using congrArg ev this
  · intro g
    obtain ⟨f, hf⟩ := hb.2 (e (g ⊗ₜ[k] 𝟙 _))
    simp only [← he] at hf
    have h1 := congrArg (TensorProduct.rid k (z ⟶ z) ∘ TensorProduct.map LinearMap.id ev)
      (e.injective hf)
    refine ⟨ev f, ?_⟩
    simpa [ev] using h1

/-- An object with scalar endomorphisms has no two copies of itself as a direct summand. -/
theorem no_retract_double [HasBinaryBiproducts E] {z : E}
    (hz : Function.Bijective fun a : k => a • 𝟙 z) (s : z ⊞ z ⟶ z) (r : z ⟶ z ⊞ z)
    (hsr : s ≫ r = 𝟙 _) : False := by
  obtain ⟨a, ha⟩ := hz.2 (biprod.inl ≫ s)
  obtain ⟨b, hb⟩ := hz.2 (biprod.inr ≫ s)
  obtain ⟨c, hc⟩ := hz.2 (r ≫ biprod.fst)
  obtain ⟨d, hd⟩ := hz.2 (r ≫ biprod.snd)
  dsimp only at ha hb hc hd
  have key : ∀ (i : z ⟶ z ⊞ z) (p : z ⊞ z ⟶ z) (x y : k), x • 𝟙 z = i ≫ s →
      y • 𝟙 z = r ≫ p → (x * y) • 𝟙 z = i ≫ p := fun i p x y hx hy => by
    conv_rhs => rw [← Category.comp_id i, ← hsr, ← Category.assoc, ← hx, Category.assoc, ← hy]
    simp [smul_smul, mul_comm]
  have h11 : a * c = 1 := hz.1 (by simp [key _ _ _ _ ha hc])
  have h22 : b * d = 1 := hz.1 (by simp [key _ _ _ _ hb hd])
  have h12 : a * d = 0 := hz.1 (by simp [key _ _ _ _ ha hd])
  rcases mul_eq_zero.1 h12 with h' | h' <;> simp [h'] at h11 h22

end HandleCalculus

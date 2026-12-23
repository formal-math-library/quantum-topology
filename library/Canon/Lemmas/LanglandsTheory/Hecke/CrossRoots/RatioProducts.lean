import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootFamilies
import Mathlib.LinearAlgebra.Contraction

/-!
# Products and composites of ratios of roots

For a map from a chain with roots on the curve to a chain on discs, the product of two ratios of
roots over one run and the composite of ratios over two runs in succession are bilinear and their
values span.

## Main results

* `LanglandsTheory.exists_productRatio`, `LanglandsTheory.exists_composeRatio_tensor`
* `LanglandsTheory.composeRatio_assoc`, `LanglandsTheory.composeRatio_swap`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Lines

variable {R : Type u} [CommRing R] {M₀ M₁ M₂ N₀ N₁ : Type u} [AddCommGroup M₀] [Module R M₀]
  [Module.Invertible R M₀] [AddCommGroup M₁] [Module R M₁] [Module.Invertible R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]

/-- Two endomorphisms of an invertible module commute. -/
theorem endomorphism_comm (f g : M₀ →ₗ[R] M₀) (x : M₀) : f (g x) = g (f x) := by
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one R M₀
  have key : ∀ z, f z = (∑ i, ξ i (f (e i))) • z := fun z => by
    have hz : z = ∑ i, ξ i z • e i := by
      simp only [dual_smul_comm (ξ _) z, ← Finset.sum_smul, he, one_smul]
    conv_lhs => rw [hz]
    rw [map_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, dual_smul_comm]
  rw [key, key, map_smul]

/-- Composites through an invertible module span the maps out of an invertible one. -/
theorem surjective_composition :
    Function.Surjective (TensorProduct.lift
      ((LinearMap.llcomp R M₀ M₁ M₂).flip : (M₀ →ₗ[R] M₁) →ₗ[R] (M₁ →ₗ[R] M₂) →ₗ[R] _)) := by
  intro f
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one R M₀
  obtain ⟨m, η, d, hd⟩ := exists_sum_dual_eq_one R M₁
  refine ⟨∑ i, ∑ j, (ξ i).smulRight (d j) ⊗ₜ (η j).smulRight (f (e i)),
    LinearMap.ext fun x => ?_⟩
  have hx : ∑ i, ξ i x • e i = x := by
    simp only [dual_smul_comm (ξ _) x, ← Finset.sum_smul, he, one_smul]
  conv_rhs => rw [← hx, map_sum]
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.sum_apply, LinearMap.flip_apply,
    LinearMap.llcomp_apply, LinearMap.smulRight_apply, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← Finset.sum_smul, hd, one_smul]

omit [AddCommGroup M₂] [Module R M₂] [Module.Invertible R M₁] in
/-- Pairs of maps of invertible modules give the maps between their squares. -/
theorem exists_squareProduct {s : M₀ →ₗ[R] M₀ →ₗ[R] N₀}
    (hs : Function.Bijective (TensorProduct.lift s)) {t : M₁ →ₗ[R] M₁ →ₗ[R] N₁}
    (ht : Function.Surjective (TensorProduct.lift t)) :
    ∃ P : (M₀ →ₗ[R] M₁) ⊗[R] (M₀ →ₗ[R] M₁) →ₗ[R] (N₀ →ₗ[R] N₁),
      Function.Surjective P ∧ ∀ u v x y, P (u ⊗ₜ v) (s x y) = t (u x) (v y) := by
  let e := LinearEquiv.ofBijective _ hs
  refine ⟨LinearMap.lcomp R N₁ e.symm.toLinearMap ∘ₗ
    LinearMap.llcomp R (M₀ ⊗[R] M₀) (M₁ ⊗[R] M₁) N₁ (TensorProduct.lift t) ∘ₗ
      (homTensorHomEquiv R M₀ M₀ M₁ M₁).toLinearMap, fun f => ?_, fun u v x y => ?_⟩
  · obtain ⟨g, hg⟩ := Module.projective_lifting_property (TensorProduct.lift t)
      (f ∘ₗ e.toLinearMap) ht
    refine ⟨(homTensorHomEquiv R M₀ M₀ M₁ M₁).symm g, LinearMap.ext fun z => ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.lcomp_apply, LinearMap.llcomp_apply]
    exact (LinearMap.congr_fun hg (e.symm z)).trans (congrArg f (e.apply_symm_apply z))
  · have hx : e.symm (s x y) = x ⊗ₜ[R] y :=
      e.injective ((e.apply_symm_apply _).trans (TensorProduct.lift.tmul x y).symm)
    simp [hx]

end Lines

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A : RootedGlobalChain.{u, w} L}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A.chain B)

omit [Algebra.FiniteType k H] in
/-- The ratios of roots of a run form an invertible module. -/
theorem invertible_rootRatio (D : RootSet B.chain.operation) :
    Module.Invertible A.chain.algebra (f.RootRatio D) :=
  invertible_linearMap (M := A.rootModule (f.cutBefore D)) (M' := A.rootModule (f.cutAfter D))

omit [Algebra.FiniteType k H] in
/-- The product of two ratios of roots is bilinear in them and every ratio of the line is a sum
of products. -/
theorem exists_productRatio (D : RootSet B.chain.operation) :
    ∃ P : f.RootRatio D ⊗[A.chain.algebra] f.RootRatio D →ₗ[A.chain.algebra]
        f.LineRatio L D.before D.after rfl rfl,
      Function.Surjective P ∧ ∀ u v, f.IsRatioProduct D u v (P (u ⊗ₜ v)) := by
  let s : A.rootModule (f.cutBefore D) →ₗ[A.chain.algebra] A.rootModule (f.cutBefore D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutBefore D) := A.square (f.cutBefore D)
  let t : A.rootModule (f.cutAfter D) →ₗ[A.chain.algebra] A.rootModule (f.cutAfter D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := A.square (f.cutAfter D)
  have hs : Function.Surjective (TensorProduct.lift s) := A.square_surjective _
  obtain ⟨P, hP, hP'⟩ := exists_squareProduct (s := s) (t := t)
    (Module.Invertible.bijective_of_surjective hs) (A.square_surjective _)
  exact ⟨P, hP, hP'⟩

/-- Composition of ratios of two runs in succession is bilinear and surjective. -/
theorem exists_composeRatio_tensor {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    ∃ c : f.RootRatio D₁ ⊗[A.chain.algebra] f.RootRatio D₂ →ₗ[A.chain.algebra] f.RootRatio D₃,
      Function.Surjective c ∧ ∀ u v, c (u ⊗ₜ v) = f.composeRatio h u v := by
  let b : f.RootRatio D₁ →ₗ[A.chain.algebra] f.RootRatio D₂ →ₗ[A.chain.algebra] f.RootRatio D₃ :=
    LinearMap.mk₂ A.chain.algebra (f.composeRatio h)
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
  refine ⟨TensorProduct.lift b, fun g => ?_, fun u v => rfl⟩
  let g' : A.rootModule (f.cutBefore D₁) →ₗ[A.chain.algebra] A.rootModule (f.cutAfter D₂) :=
    A.rootCast (f.cutAfter_split h).symm ∘ₗ g ∘ₗ A.rootCast (f.cutBefore_split h).symm
  let M₀ := A.rootModule (f.cutBefore D₁)
  let M₁ := A.rootModule (f.cutBefore D₂)
  let M₂ := A.rootModule (f.cutAfter D₂)
  let c₀ : (M₀ →ₗ[A.chain.algebra] M₁) ⊗[A.chain.algebra] (M₁ →ₗ[A.chain.algebra] M₂)
      →ₗ[A.chain.algebra] (M₀ →ₗ[A.chain.algebra] M₂) :=
    TensorProduct.lift (LinearMap.llcomp A.chain.algebra M₀ M₁ M₂).flip
  obtain ⟨t, ht⟩ : ∃ t, c₀ t = g' := surjective_composition (R := A.chain.algebra) g'
  have key : ∀ t, ∃ s, ∀ x, TensorProduct.lift b s x =
      A.rootCast (f.cutAfter_split h) (c₀ t (A.rootCast (f.cutBefore_split h) x)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, fun x => by simp⟩
    | add a b ha hb =>
      obtain ⟨sa, hsa⟩ := ha
      obtain ⟨sb, hsb⟩ := hb
      exact ⟨sa + sb, fun x => by simp [hsa, hsb]⟩
    | tmul p q =>
      refine ⟨(A.rootCast (f.cut_split h).symm ∘ₗ p) ⊗ₜ q, fun x => ?_⟩
      simp [b, c₀, CrossChain.composeRatio, RootedGlobalChain.rootCast_rootCast]
      rfl
  obtain ⟨s, hs⟩ := key t
  refine ⟨s, LinearMap.ext fun x => (hs x).trans ?_⟩
  rw [ht]
  refine (A.rootCast_rootCast _ _ _).trans ?_
  exact congrArg g (A.rootCast_rootCast _ _ x)

/-- The two ways to compose three ratios agree. -/
theorem composeRatio_assoc {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet B.chain.operation}
    (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
    (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D) (u₁ : f.RootRatio D₁)
    (u₂ : f.RootRatio D₂) (u₃ : f.RootRatio D₃) :
    f.composeRatio h (f.composeRatio h₁₂ u₁ u₂) u₃ =
      f.composeRatio h' u₁ (f.composeRatio h₂₃ u₂ u₃) :=
  LinearMap.ext fun x => by
    simp [CrossChain.composeRatio, RootedGlobalChain.rootCast_rootCast]

omit [Algebra.FiniteType k H] in
/-- Two maps of roots through equal cuts commute. -/
theorem rootCast_comm {a a' b b' p q : GlobalCut A.chain.operation} (e₁ : p = a) (e₂ : b = a')
    (e₃ : b' = q) (e₁' : p = a') (e₂' : b' = a) (e₃' : b = q)
    (u : A.rootModule a →ₗ[A.chain.algebra] A.rootModule b)
    (v : A.rootModule a' →ₗ[A.chain.algebra] A.rootModule b') (x : A.rootModule p) :
    A.rootCast e₃' (u (A.rootCast e₂' (v (A.rootCast e₁' x)))) =
      A.rootCast e₃ (v (A.rootCast e₂ (u (A.rootCast e₁ x)))) := by
  subst e₁ e₁'
  subst e₂ e₂'
  subst e₃
  exact endomorphism_comm u v x

/-- Ratios over two runs of which neither is before the other compose in either order. -/
theorem composeRatio_swap {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (h' : RootSet.IsSplit D₂ D₁ D₃) (u : f.RootRatio D₁)
    (v : f.RootRatio D₂) : f.composeRatio h' v u = f.composeRatio h u v :=
  LinearMap.ext fun x => rootCast_comm (f.cutBefore_split h) (f.cut_split h) (f.cutAfter_split h)
    (f.cutBefore_split h') (f.cut_split h') (f.cutAfter_split h') u v x

end LanglandsTheory

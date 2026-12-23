/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThomValues
import Canon.Lemmas.KTheory.Spinors.LinesSymbol

/-!
# Thom homomorphisms of sums of lines are injective

When a representation with spinors is in coordinates a sum of lines of characters with the sum of
the squares as its form, a twisted class whose image under the Thom homomorphism is zero is
zero: the algebra of products maps to the functions on the one-point compactification of the
representation with values in the normed algebra of sections, where the product becomes the
exterior product with the class of the Clifford symbol.

## Main results

* `KTheory.CompactOperatorBundle.eq_zero_of_isThomImage_zero`: the injectivity.
* `KTheory.CompactOperatorBundle.isThomImage_left_unique`: a class is determined by its image.
-/

noncomputable section

open Topology
open scoped OnePoint

namespace KTheory

/-- Constants and scalar functions form a commuting pair in this order too. -/
theorem isCommutingPair_constAlgHom {G R : Type*} [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [NormedRing R] [NormedAlgebra ℂ R]
    (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) :
    IsCommutingPair σ (onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
      (onePointAction X σ hσ) (constAlgHom (X := X)) (scalarFun R X) :=
  have h := isCommutingPair_scalarFun X σ hσ
  ⟨fun a b => (h.commute b a).symm, h.equivariant_right, h.equivariant_left⟩

/-- A map that takes two commuting maps to the constants and to the scalar functions takes their
product to an exterior product. -/
theorem map_cross_eq_exteriorMul {G A B D R X : Type*} [Group G] [TopologicalSpace G]
    [Semiring A] [Algebra ℂ A] [Semiring B] [Algebra ℂ B] [Semiring D] [Algebra ℂ D]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [NormedRing R]
    [NormedAlgebra ℂ R] {α : G →* (A →ₐ[ℂ] A)} {β : G →* (B →ₐ[ℂ] B)} {δ : G →* (D →ₐ[ℂ] D)}
    {σ : G →* (R →ₐ[ℂ] R)} (i : CommutingMaps α β δ) (φ : D →ₐ[ℂ] C(OnePoint X, R))
    {hσ : ∀ g, Continuous (σ g)} (hφ : ∀ g d, φ (δ g d) = onePointAction X σ hσ g (φ d))
    (l : A →ₐ[ℂ] R) (hl : ∀ g a, l (α g a) = σ g (l a)) (r : B →ₐ[ℂ] C(OnePoint X, ℂ))
    (hr : ∀ g b, r (β g b) =
      onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (r b))
    (hfl : ∀ a, φ (i.left a) = constAlgHom (l a)) (hfr : ∀ b, φ (i.right b) = scalarFun R X (r b))
    (x : equivariantK0 α) (y : equivariantK0 β) :
    equivariantK0.map φ hφ (equivariantK0.cross i x y) =
      exteriorMul X σ hσ (equivariantK0.map r hr y) (equivariantK0.map l hl x) := by
  have h := i.isCommutingPair
  have h₁ : IsCommutingPair α β (onePointAction X σ hσ) (φ.comp i.left) (φ.comp i.right) :=
    ⟨fun a b => (h.commute a b).map φ,
      fun g a => (congrArg φ (h.equivariant_left g a)).trans (hφ g _),
      fun g b => (congrArg φ (h.equivariant_right g b)).trans (hφ g _)⟩
  have hl' : φ.comp i.left = (constAlgHom (X := X)).comp l := AlgHom.ext hfl
  have hr' : φ.comp i.right = (scalarFun R X).comp r := AlgHom.ext hfr
  have h₂ : IsCommutingPair α β (onePointAction X σ hσ) ((constAlgHom (X := X)).comp l)
      ((scalarFun R X).comp r) := hl' ▸ hr' ▸ h₁
  rw [CommutingMaps.cross_eq_k0Product, map_k0Product h φ hφ h₁, k0Product_congr hl' hr' h₁ h₂,
    ← k0Product_map (isCommutingPair_constAlgHom X σ hσ) l hl r hr h₂]
  exact k0Product_comm (isCommutingPair_scalarFun X σ hσ) (isCommutingPair_constAlgHom X σ hσ) _ _

namespace CompactOperatorBundle

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y]

section Normed

variable (σ : CompactOperatorBundle G Y H P)

/-- The sections with a unit adjoined are the normed algebra. -/
theorem toNormed_bijective : Function.Bijective σ.toNormed := by
  refine ⟨fun a b h => ?_, fun r => ?_⟩
  · have h' := congrArg σ.scalarAndValues h
    rw [scalarAndValues_toNormed, scalarAndValues_toNormed, Prod.ext_iff] at h'
    refine Unitization.ext h'.1 (Subtype.ext (funext fun p => ?_))
    have hp := congrFun h'.2 p
    rwa [show a.fst = b.fst from h'.1, add_right_inj] at hp
  · let s : σ.sectionAlgebra :=
      ⟨(WithLp.ofLp r).snd, (WithLp.ofLp r).snd.isSection⟩
    refine ⟨Unitization.inl (WithLp.ofLp r).fst + Unitization.inr s,
      σ.scalarAndValues_injective ?_⟩
    rw [scalarAndValues_toNormed, scalarAndValues_apply]
    simp [s]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The identification with the normed algebra commutes with the actions. -/
theorem toNormed_action (g : G) (a : Unitization ℂ σ.sectionAlgebra) :
    σ.toNormed (σ.action g a) = σ.sectionsAction.l1Action g (σ.toNormed a) := by
  refine σ.scalarAndValues_injective ?_
  rw [scalarAndValues_toNormed, scalarAndValues_apply]
  refine Prod.ext ?_ (funext fun p => ?_) <;>
    simp [AlgAction.unitAction_apply, ofLp_toNormed, sectionsAction, sectionsOf, action, translate,
      Unitization.algebraMap_eq_inl]
  rfl

/-- The identification with the normed algebra is injective on classes. -/
theorem map_toNormed_injective :
    Function.Injective (equivariantK0.map σ.toNormed σ.toNormed_action) := by
  let e := AlgEquiv.ofBijective σ.toNormed σ.toNormed_bijective
  have he : ∀ g r, e.symm.toAlgHom (σ.sectionsAction.l1Action g r) =
      σ.action g (e.symm.toAlgHom r) := fun g r => σ.toNormed_bijective.1 <| by
    rw [toNormed_action]
    exact (e.apply_symm_apply _).trans (congrArg _ (e.apply_symm_apply r).symm)
  refine Function.LeftInverse.injective (g := equivariantK0.map e.symm.toAlgHom he) fun x => ?_
  exact (k0_map_map_eq _ _ _ he (AlgHom.id ℂ _) (fun _ _ => rfl) e.symm_apply_apply x).trans
    (k0_map_id (fun _ _ => rfl) x)

end Normed

variable [IsTopologicalGroup G] [CompactSpace G] (τ : CompactOperatorBundle G X H P)
  (f : EquivariantMap G Y X) {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The functions of a Thom product are the exterior product with the class of the symbol. -/
theorem map_thomValues_cross (x : equivariantK0 (τ.pullback f).action) :
    equivariantK0.map (τ.thomValues f V) (τ.thomValues_action f V)
        (equivariantK0.cross (τ.scalarPairing f).commutingMaps x S.thomClass) =
      exteriorMul V (τ.pullback f).sectionsAction.l1Action
        (τ.pullback f).sectionsAction.continuous_l1Action
        (equivariantK0.map (scalarValues G V) scalarValues_action S.thomClass)
        (equivariantK0.map (τ.pullback f).toNormed (τ.pullback f).toNormed_action x) := by
  exact map_cross_eq_exteriorMul _ (τ.thomValues f V) (τ.thomValues_action f V)
    (τ.pullback f).toNormed (τ.pullback f).toNormed_action (scalarValues G V) scalarValues_action
    (τ.thomValues_left f V) (τ.thomValues_right f V) x S.thomClass

variable {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} (e : V ≃L[ℝ] (Fin n → ℂ))
  (he : ∀ (g : G) v i, e (g • v) i = (χ i g : ℂ) * e v i) (hq : ∀ v, q v = linesNorm (e v))

include e he hq

/-- **The Thom homomorphism of a sum of lines is injective.** -/
theorem eq_zero_of_isThomImage_zero {x : equivariantK0 (τ.pullback f).action}
    (h : τ.IsThomImage f S x 0) : x = 0 := by
  have h' : equivariantK0.cross (τ.scalarPairing f).commutingMaps x S.thomClass = 0 :=
    h.map_eq_cross.symm.trans (map_zero _)
  have h₀ := τ.map_thomValues_cross f S x
  rw [h', map_zero] at h₀
  refine (injective_iff_map_eq_zero _).1 (τ.pullback f).map_toNormed_injective x ?_
  exact (injective_iff_map_eq_zero _).1
    (S.exteriorMul_thomClass_injective e he hq _ _) _ h₀.symm

/-- Classes with the same image under the Thom homomorphism of a sum of lines are equal. -/
theorem isThomImage_left_unique {x x' : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action}
    (h : τ.IsThomImage f S x z) (h' : τ.IsThomImage f S x' z) : x = x' := by
  refine sub_eq_zero.1 (τ.eq_zero_of_isThomImage_zero f S e he hq ?_)
  rw [sub_eq_add_neg, ← add_neg_cancel z]
  exact h.add_left h'.neg_left

end CompactOperatorBundle

end KTheory

end

/-
Frames of spaces of morphisms and the official dual bases for the trace pairing.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Frame
import Canon.Published2.TracePairing.DualBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Frames of spaces of morphisms

The proofs expand the morphisms of a spherical fusion category in frames
(`CraneYetter.Bridge.Frame`): a family of morphisms with a family of morphisms the other way, for
instance a basis and its dual basis with zeros added.  Officially there are dual bases for the trace
pairing.  A frame is a pair of families with the same sum of tensors as a pair of dual bases, and
the frames with linearly independent vectors are the pairs of dual bases.

## Main definitions and results

* `Published2.Links.Frame.frameEquiv`: frames by their tensors.
* `Published2.Links.Frame.linearIndependent_vec_iff`: the frames that are dual bases.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum CraneYetter.Bridge
open scoped TensorProduct

namespace Published2.Links.Frame

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {X Y : C} {κ ι : Type*} [Fintype κ]
  [Fintype ι] [DecidableEq ι] {b : Module.Basis ι k (X ⟶ Y)} {b' : Module.Basis ι k (Y ⟶ X)}

/-- Dual bases are a frame. -/
noncomputable def ofDualBases (h : TracePairing.IsDualFamily (fun X => traceScalar k X) b b') :
    Frame k X Y ι where
  vec := b
  dual := b'
  expand f := by
    have key : ∀ i, traceScalar k X (f ≫ b' i) = b.repr f i := fun i => by
      conv_lhs => rw [← b.sum_repr f]
      simp only [Preadditive.sum_comp, map_sum, Linear.smul_comp, map_smul, h _ i, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [key]
    exact b.sum_repr f

/-- The map `v ⊗ u ↦ tr (f ≫ u) • v` for a morphism `f`. -/
noncomputable def expansion (f : X ⟶ Y) : (X ⟶ Y) ⊗[k] (Y ⟶ X) →ₗ[k] (X ⟶ Y) :=
  TensorProduct.lift ((LinearMap.lsmul k (X ⟶ Y)).flip.compl₂
    ((traceScalar k X).comp (Linear.leftComp k X f)))

theorem expansion_tmul (f v : X ⟶ Y) (u : Y ⟶ X) :
    expansion (k := k) f (v ⊗ₜ u) = traceScalar k X (f ≫ u) • v := rfl

/-- **Frames by their tensors.**  Frames are the pairs of families with the same sum of tensors as
two official dual bases. -/
noncomputable def frameEquiv (h : TracePairing.IsDualFamily (fun X => traceScalar k X) b b') :
    Frame k X Y κ ≃ {e : (κ → (X ⟶ Y)) × (κ → (Y ⟶ X)) //
      ∑ i, e.1 i ⊗ₜ[k] e.2 i = ∑ j, b j ⊗ₜ[k] b' j} where
  toFun F := ⟨(F.vec, F.dual), by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero, map_sum, map_sum]
    exact F.contract_eq (ofDualBases h) ((TensorProduct.mk k _ _).compr₂ φ)⟩
  invFun e := ⟨e.1.1, e.1.2, fun f => by
    have h1 := congrArg (expansion f) e.2
    simp only [map_sum, expansion_tmul] at h1
    exact h1.trans ((ofDualBases h).expand f)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The frames that are dual bases** are those whose vectors are linearly independent. -/
theorem linearIndependent_vec_iff (F : Frame k X Y ι) : LinearIndependent k F.vec ↔
    ∃ (b : Module.Basis ι k (X ⟶ Y)) (b' : Module.Basis ι k (Y ⟶ X)),
      TracePairing.IsDualFamily (fun X => traceScalar k X) b b' ∧ b = F.vec ∧ b' = F.dual := by
  constructor
  · intro hF
    let b : Module.Basis ι k (X ⟶ Y) := .mk hF fun f _ => by
      rw [← F.expand f]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hb : ⇑b = F.vec := Module.Basis.coe_mk _ _
    have hδ : TracePairing.IsDualFamily (fun X => traceScalar k X) b (traceDual b) := fun i j => by
      rw [← homTracePairing_apply, traceDual, pairing_apply_pairingDualBasis, b.repr_self,
        Finsupp.single_apply]
    refine ⟨b, traceDual b, hδ, hb, funext fun j => ?_⟩
    rw [← F.expand_dual (traceDual b j), ← hb]
    simp [hδ _ j]
  · rintro ⟨b, b', -, hb, -⟩
    exact hb ▸ b.linearIndependent

end Published2.Links.Frame

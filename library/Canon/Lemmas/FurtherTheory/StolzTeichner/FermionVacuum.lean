import Canon.FurtherTheory.StolzTeichner.FermionicTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.GermPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.TwistAlgebra

/-!
# The vacuum of an identity bordism

In a fermionic twist the vacuum of the identity bordism of a collar is the unit of the algebra of
the collar.

## Main results

* `FurtherTheory.Twist.isBimodule`: the bimodules of a twist.
* `FurtherTheory.Fermion.vacuum_refl`: the vacuum of an identity bordism is the unit.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

variable {S : CSManifold.{u}}

namespace Twist

variable (T : Twist.{u} 𝓘(ℝ, Unit) Unit) {A₀ A₁ : Collar.OverPoint S}

/-- The algebras of the collars of a bordism act on its family of vector spaces. -/
theorem isBimodule (B : Bordism.Over A₀ A₁) :
    IsBimodule (T.glue (.reflRight (refl A₀))) (T.one A₀) (T.glue (.reflRight (refl A₁)))
      (T.one A₁) (T.glue (.reflRight B)) (T.glue (.reflLeft B)) := by
  have h := fun Y : Collar S => Bordism.outgoing_refl_comp Y
  refine ⟨fun x => ⟨?_, ?_⟩, fun a b x => ?_, fun x a b => ?_, fun a x b => ?_⟩
  · exact (congrArg (fun e => (T.glue (.reflRight B)).app ⊤ e x)
      ((T.obj (refl A₁)).restrict_refl ⊤ _).symm).trans (T.one_glue (.reflRight B) rfl ⊤ x)
  · exact (congrArg ((T.glue (.reflLeft B)).app ⊤ x)
      ((T.obj (refl A₀)).restrict_refl ⊤ _).symm).trans (T.glue_one (.reflLeft B) rfl ⊤ x)
  · refine (T.glue_assoc (.reflRight B) (.reflRight B) (.reflRight (refl A₁)) (.reflRight B)
      (Germ.id_comp _) ((Germ.id_comp _).trans (Germ.comp_id _).symm) ?_ ⊤ x b a).symm
    exact (Germ.comp_id _).symm.trans (congrArg (Germ.comp _) (h A₁.1).symm)
  · refine T.glue_assoc (.reflRight (refl A₀)) (.reflLeft B) (.reflLeft B) (.reflLeft B)
      (Germ.comp_id _) ?_ (Germ.id_comp _).symm ⊤ b a x
    exact (congrArg (Germ.comp _) (h A₀.1)).trans ((Germ.comp_id _).trans (Germ.id_comp _).symm)
  · exact T.glue_assoc (.reflLeft B) (.reflRight B) (.reflRight B) (.reflLeft B)
      (Germ.id_comp _) rfl (Germ.id_comp _).symm ⊤ b x a

variable (A : Collar.OverPoint S)

/-- The unit of the algebra of a collar commutes with the boundary values of spinors. -/
theorem isVacuum_one (j : A.1.core.oddFunctions ⊤ →ₗ[ℂ] (T.obj (refl A)).sections ⊤) (c : ℂ) :
    (Bordism.refl A.1).IsVacuum j j (T.glue (.reflRight (refl A))) (T.glue (.reflLeft (refl A))) 0
      (c • T.one A) := by
  refine ⟨?_, fun a₁ a₀ ⟨_, _, _, _, h₁, h₀⟩ => ?_⟩
  · rw [HasDegree, map_smul, T.parity_one, pow_zero, one_smul]
  · obtain rfl : a₁ = a₀ := Subtype.ext (Germ.IsPullback.unique h₁ h₀)
    rw [reflLeft_refl, pow_zero, one_smul, map_smul, map_smul, LinearMap.smul_apply, T.mul_one,
      T.one_mul]

end Twist

namespace Fermion

variable {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (F : Fermion T) (hS : S.IsPoint) (A : Collar.OverPoint S)

/-- The bimodule of a bordism is its Fock module. -/
theorem isFockModule_vacuum {A₀ A₁ : Collar.OverPoint S} {B : Bordism.Over A₀ A₁} {k : ℕ}
    (hk : finrank ℂ B.closedSpinors = k) :
    B.IsFockModule (T.glue (.reflRight (refl A₀))) (T.one A₀) (F.spinor hS A₀)
      (T.glue (.reflRight (refl A₁))) (T.one A₁) (F.spinor hS A₁) (T.glue (.reflRight B))
      (T.glue (.reflLeft B)) (F.vacuum hS B k hk) :=
  F.isFockModule hS (.reflRight _) (.reflRight _) (.reflRight B) (.reflLeft B) rfl rfl rfl rfl k hk

/-- The vacuum of an identity bordism is the unit. -/
theorem vacuum_refl (h : finrank ℂ (refl A).toBordism.closedSpinors = 0) :
    F.vacuum hS (refl A) 0 h (.constOfIsEmpty ℂ _ _ 1) = T.one A := by
  set v := F.vacuum hS (refl A) 0 h (.constOfIsEmpty ℂ _ _ 1)
  let m := (T.glue (.reflRight (refl A))).app ⊤
  have hv : m v v = v := F.glue_vacuum hS (.reflRight (refl A)) (.reflRight _) rfl 0 h h h ![] _
    fun a a' M _ _ => (Matrix.det_isEmpty (A := M)).symm
  obtain ⟨L, ⟨h₁, -, h₂⟩, -⟩ := (F.isFockModule_vacuum hS h).2.2.2.2.2 _ _ (T.isBimodule (refl A))
    ((LinearMap.toSpanSingleton ℂ _ (T.one A)).comp
      AlternatingMap.constLinearEquivOfIsEmpty.symm.toLinearMap) fun d =>
        T.isVacuum_one A (F.spinor hS A) _
  have h₃ : m v (L.app ⊤ (T.one A)) = T.one A := by
    refine (h₁ v _).symm.trans ((congrArg (L.app ⊤) (T.mul_one A v)).trans ((h₂ _).trans ?_))
    exact one_smul ℂ _
  rw [← h₃]
  have h₄ := (T.isBimodule (refl A)).2.1 v v (L.app ⊤ (T.one A))
  exact (T.mul_one A v).symm.trans ((congrArg (m v) h₃.symm).trans (h₄.symm.trans
    (congrArg (fun x => m x _) hv)))

end Fermion

end FurtherTheory

end

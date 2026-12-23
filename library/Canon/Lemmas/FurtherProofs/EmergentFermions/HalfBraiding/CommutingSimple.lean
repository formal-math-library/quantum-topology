/-
1-morphisms that commute with the simple endomorphisms of the unit.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.SumNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint

/-!
# 1-morphisms that commute with the simple endomorphisms of the unit

The endomorphisms of the unit with which a 1-morphism between half-braided objects commutes are
closed under isomorphisms and sums. So in a fusion 2-category a 1-morphism that commutes with the
simple ones commutes with all of them.

* `FurtherProofs.EmergentFermions.CommutesWith.of_simple`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.CommutesWith

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {a a' : M}
  {h : TwoHalfBraiding MC a} {h' : TwoHalfBraiding MC a'} {f : a ⟶ a'}

/-- A 1-morphism that commutes with an endomorphism of the unit commutes with isomorphic ones. -/
theorem of_iso {p q : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (e : p ≅ q)
    (H : CommutesWith (fun r => r = p) h.squares h'.squares f) :
    CommutesWith (fun r => r = q) h.squares h'.squares f := by
  obtain ⟨γ, hγ⟩ := H
  refine ⟨γ, fun r hr => ?_⟩
  have hγ := hγ p rfl
  subst hr
  simp only [tensorInterchange_symm_eq] at hγ ⊢
  simp only [tensorInterchange_eq] at hγ ⊢
  exact Pseudofunctor.StrongTrans.commutes_of_iso (θ := tensorEndLeft f ≫ h'.braid)
    (θ' := h.braid ≫ tensorEndRight f) e hγ

/-- Every 1-morphism between half-braided objects commutes with the identity of the unit. -/
theorem id_unit : CommutesWith (fun r => r = 𝟙 MC.tensorUnit.unit) h.squares h'.squares f := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit (nonempty_app_lApp_iso h)
  obtain ⟨φ'⟩ := nonempty_iso_passUnit (nonempty_app_lApp_iso h')
  refine ⟨passUnitCell φ φ' f, fun r hr => ?_⟩
  subst hr
  rw [tensorInterchange_symm_eq, tensorInterchange_eq]
  exact Pseudofunctor.StrongTrans.commutes_id (θ := tensorEndLeft f ≫ h'.braid)
    (θ' := h.braid ≫ tensorEndRight f) (passUnitCell φ φ' f).hom

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- **What commutes with the simple endomorphisms of the unit** commutes with all of them. -/
theorem of_simple (hC : IsFusionTwoCategory k MC)
    (H : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, Simple p →
      CommutesWith (fun q => q = p) h.squares h'.squares f) :
    CommutesWith ⊤ h.squares h'.squares f := by
  have := hC.isLinear.toLocallyLinear
  have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MC.tensorUnit.unit
    MC.tensorUnit.unit).1
  obtain ⟨γ, -⟩ := H (𝟙 _) hC.simple_unit
  refine ⟨γ, fun p _ => ?_⟩
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject p
  have hγ j := (H (S j) (hS j)).natural (nonempty_app_lApp_iso h) γ (S j) rfl
  simp only [tensorInterchange_symm_eq] at hγ ⊢
  simp only [tensorInterchange_eq] at hγ ⊢
  let t := (tensorEndLeft f ≫ h'.braid).app MC.tensorUnit.unit
  let G : (p ⟶ p) →+ (MC.tensorHom (𝟙 a) p ≫ t ⟶ MC.tensorHom (𝟙 a) p ≫ t) :=
    .mk' (fun η => leftMap₂ a η ▷ t) fun η η' => by
      have h₁ := hC.isLinear.map₂_add_smul_right (𝟙 (𝟙 a)) η η' 1
      rw [one_smul, one_smul] at h₁
      exact (congrArg (· ▷ t) h₁).trans (LocallyLinear.add_whiskerRight (k := k) _ _ _)
  have hG : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 p := by
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using
      congrArg (fun f => e.inv ≫ f ≫ e.hom) (IsBilimit.total hb)
  refine Pseudofunctor.StrongTrans.commutes_of_sum (θ := tensorEndLeft f ≫ h'.braid)
    (θ' := h.braid ≫ tensorEndRight f) (A := γ.hom) (B := γ.hom) (s := Finset.univ)
    (fun j => e.inv ≫ b.π j) (fun j => b.ι j ≫ e.hom) ?_ fun j _ => hγ j
  exact (map_sum G _ _).symm.trans ((congrArg G hG).trans ((congrArg (· ▷ t)
    (leftMap₂_id _ _)).trans (id_whiskerRight _ _)))

end FurtherProofs.EmergentFermions.CommutesWith

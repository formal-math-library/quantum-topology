import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ActionFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ActionTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Parity

/-!
# Point particles of a Drinfeld centre

The endomorphisms of the unit of a Drinfeld centre are those of a half-braided object over the unit
of the fusion 2-category. When a finite supergroup acts on the endomorphisms below such that these
are the equivariant ones, they are the representations of the supergroup.

## Main result

* `FurtherProofs.EmergentFermions.hasPointParticles_of_equivariantization`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion MonoidalCategory
open Functor.LaxMonoidal

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Let the endomorphisms of the unit of a fusion 2-category be the super vector spaces. If those of
a half-braided object over the unit are the endomorphisms below with an action of a finite
supergroup, then the Drinfeld centre has the representations of this supergroup as its point
particles. -/
theorem hasPointParticles_of_equivariantization (hD : IsFusionTwoCategory ℂ MD)
    {S₂ : FiniteSupergroup.{0}} (hS₂ : S₂.IsFermionic) (hS₂' : Nat.card S₂.carrier = 2)
    (h₂ : HasPointParticles ℂ MD S₂) {S : FiniteSupergroup.{0}} {A : TopologicalOrder}
    (hA : IsLinearDrinfeldCentre A.braiding ℂ MD)
    (h : ∀ X : HalfBraided MD, (∃ e : X.obj ⟶ MD.tensorUnit.unit, Bicategory.IsEquivalence e) →
      ∃ p : ∀ f : EndMonoidal X.obj, f ⟶ f,
        IsParity p ∧
        Nonempty (Equivariantization ((HalfBraided.forget MD).endFunctor X) S.carrier S.parity
          p)) :
    HasPointParticles ℂ A.monoidal S := by
  obtain ⟨-, -, K, hK, hl⟩ := hA
  obtain ⟨θ', e₂, he₂, hlin, hswap⟩ := h₂
  obtain ⟨θ⟩ := nonempty_unitorsIso A.monoidal
  let I := A.monoidal.tensorUnit.unit
  let X : HalfBraided MD := (CentralHomomorphism.toHalfBraided K).obj I
  obtain ⟨p, hp, ⟨t⟩⟩ := h X ⟨K.ι.inv, K.ι.hom, ⟨K.ι.counit.symm⟩, ⟨K.ι.unit.symm⟩⟩
  let Q₁ := (CentralHomomorphism.toHalfBraided K).endFunctor I
  have : Q₁.IsEquivalence := hK.isEquivalence_lift I I
  have : LocallyLinear ℂ D := hD.isLinear.toLocallyLinear
  have hι : K.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence K.ι
  have hιl : K.ι.endFunctor.Additive := ⟨fun {f g η η'} => by
    change K.ι.hom ◁ (η + η') ▷ K.ι.inv = K.ι.hom ◁ η ▷ K.ι.inv + K.ι.hom ◁ η' ▷ K.ι.inv
    rw [LocallyLinear.add_whiskerRight (k := ℂ), LocallyLinear.whiskerLeft_add (k := ℂ)]⟩
  have hιs : K.ι.endFunctor.Linear ℂ := ⟨fun {f g} η r => by
    change K.ι.hom ◁ (r • η) ▷ K.ι.inv = r • K.ι.hom ◁ η ▷ K.ι.inv
    rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]⟩
  have he₂i : e₂.inverse.Additive := Functor.additive_of_preserves_binary_products e₂.inverse
  have he₂a : e₂.functor.Additive := by
    have : e₂.symm.functor.Additive := he₂i
    exact e₂.symm.inverse_additive
  let m : (K.ι.endFunctor ⋙ e₂.functor).Monoidal := inferInstance
  have me : (K.ι.endFunctor ⋙ e₂.functor).IsEquivalence := inferInstance
  have ma : (K.ι.endFunctor ⋙ e₂.functor).Additive := inferInstance
  let Q₂ : EndMonoidal ((HalfBraided.forget MD).obj X) ⥤ FDRep ℂ S₂.carrier :=
    K.ι.endFunctor ⋙ e₂.functor
  let _ : Q₂.Monoidal := m
  have : Q₂.IsEquivalence := me
  have : Q₂.Additive := ma
  have hH (h : S₂.carrier) : h = 1 ∨ h = S₂.parity := or_iff_not_imp_left.2 fun h1 =>
    ((Nat.card_eq_two_iff' 1).1 hS₂').unique h1 hS₂
  have hp' := isParity_parity (k := ℂ) S₂.parity_mem_center hH
  have hF := TensorCat.fdRep_isFusion ℂ S₂.carrier
  have hp₂ : IsParity (C := EndMonoidal ((HalfBraided.forget MD).obj X)) p := hp
  obtain ⟨t₂⟩ := (t.precomp Q₁).nonempty_comp Q₂ hp'.natural (hp₂.map_eq hp' ℂ Q₂)
  have hf : ((HalfBraided.forget MD).endFunctor X).Faithful := ⟨fun h => Subtype.ext h⟩
  have hl₀ := hl.linear I I
  have hW : ((Q₁ ⋙ (HalfBraided.forget MD).endFunctor X) ⋙ Q₂).Linear ℂ := ⟨fun {f g} η r => by
    change e₂.functor.map (K.ι.endFunctor.map ((K.toPseudofunctor.mapFunctor I I).map (r • η))) =
      r • e₂.functor.map (K.ι.endFunctor.map ((K.toPseudofunctor.mapFunctor I I).map η))
    rw [Functor.map_smul, hιs.map_smul, hlin.map_smul]⟩
  refine (exists_equivalence_of_equivariantization S₂.parity_mem_center hS₂ hH
    S.parity_mem_center S.parity_mul_self t₂
    (β := fun f g => (A.monoidal.tensorUnit.endSwap θ f g).hom) fun f g => ?_).elim
      fun e he => ⟨θ, e, he⟩
  let Φ := K.toPseudofunctor.endFunctor I ⋙ K.ι.endFunctor
  have hμ (f g : EndMonoidal I) : μ ((Q₁ ⋙ (HalfBraided.forget MD).endFunctor X) ⋙ Q₂) f g =
      μ e₂.functor (Φ.obj f) (Φ.obj g) ≫ e₂.functor.map (μ Φ f g) :=
    (congrArg (fun m => (μ e₂.functor _ _ ≫ e₂.functor.map (μ K.ι.endFunctor _ _)) ≫
      e₂.functor.map (K.ι.endFunctor.map m)) (Category.id_comp (K.mapComp f g).inv)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (e₂.functor.map_comp _ _).symm))
  have h1 : μ Φ f g ≫ Φ.map (A.monoidal.tensorUnit.endSwap θ f g).hom =
      (MD.tensorUnit.endSwap θ' (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f :=
    UnitBraiding.map_endSwap K.toMonoidalHomomorphism θ' f g
  have h2 := hswap (Φ.obj f) (Φ.obj g)
  have h3 : (μ e₂.functor (Φ.obj f) (Φ.obj g) ≫ e₂.functor.map (μ Φ f g)) ≫
      e₂.functor.map (Φ.map (A.monoidal.tensorUnit.endSwap θ f g).hom) =
        FDRep.superBraiding S₂.parity S₂.parity_mem_center (e₂.functor.obj (Φ.obj f))
          (e₂.functor.obj (Φ.obj g)) ≫ μ e₂.functor (Φ.obj g) (Φ.obj f) ≫
            e₂.functor.map (μ Φ g f) := by
    rw [Category.assoc, ← e₂.functor.map_comp, h1, e₂.functor.map_comp, reassoc_of% h2]
  rw [hμ, hμ]
  exact h3

end FurtherProofs.EmergentFermions

end

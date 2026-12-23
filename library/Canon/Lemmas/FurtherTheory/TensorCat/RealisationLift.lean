/-
Realised lifts are determined up to isomorphism of monoidal functors.
-/
import Canon.Lemmas.CategoricalGroup.Lifts
import Canon.Lemmas.FurtherTheory.TensorCat.RealisationUnit
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartTransport
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct

/-!
# Realisations and isomorphisms of lifts

The lifts that one extension realises form one isomorphism class of monoidal functors.

* `FurtherTheory.GradedExtension.nonempty_realisation_of_iso`: a functor isomorphic to a realised
  lift is realised.
* `FurtherTheory.GradedExtension.nonempty_iso_of_realisation`: two lifts realised by one extension
  are isomorphic as monoidal functors.
-/

noncomputable section

namespace FurtherTheory.GradedExtension

open TensorCat TensorCat.GradedExtension CategoryTheory MonoidalCategory IsCategoricalGroup

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable {S : BrauerPicardPresentation k C P} {T T' : MonoidalFunctor (Discrete G) P}
  {E : GradedExtension C G}

/-- A realisation compares the product of two values of the lift, followed by the tensorator and
the identification, with the tensor product. -/
theorem nonempty_tensorComparison (R : E.Realisation S T) (g h : G) :
    Nonempty (Comparison (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)) (R.comp g) (R.comp h)
      (S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫ R.comp (g * h))) :=
  nonempty_comparison_of_exists (R.exists_tensor g h)

/-- Fully faithful functors onto the components with comparisons of the products of a lift are a
realisation of it. -/
theorem nonempty_realisation_of_comparisons
    (a : ∀ g, (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.toBimod)
    (hf : ∀ g, (a g).toFunctor.Full) (hf' : ∀ g, (a g).toFunctor.Faithful)
    (he : ∀ g x, E.grading.component g x ↔ (a g).toFunctor.essImage x)
    (κ : ∀ g h, Nonempty (Comparison (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)) (a g) (a h)
      (S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom ≫ a (g * h)))) :
    Nonempty (E.Realisation S T) := by
  refine ⟨{
    comp := a
    comp_full := hf
    comp_faithful := hf'
    comp_essImage := he
    exists_tensor := fun g h => ?_ }⟩
  obtain ⟨c⟩ := κ g h
  refine ⟨c.iso, fun {u u' v v'} f f' => ?_, c.balancing, c.left, c.right⟩
  refine Eq.trans ?_ (congrArg _ (MonoidalCategory.tensorHom_def (C := E.total.carrier) _ _).symm)
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (c.naturality_right u' f')).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (c.naturality_left f v)).trans ?_)
  exact Category.assoc _ _ _

/-- A monoidal functor isomorphic to a realised lift is realised by the same extension. -/
theorem nonempty_realisation_of_iso (e : T ≅ T') (R : E.Realisation S T') :
    Nonempty (E.Realisation S T) := by
  let θ : ∀ g, T.obj ⟨g⟩ ⟶ T'.obj ⟨g⟩ := fun g => (isoApp e g).hom
  refine nonempty_realisation_of_comparisons (fun g => S.map (θ g) ≫ R.comp g) (fun g => ?_)
    (fun g => ?_) (fun g x => ?_) fun g h => ?_
  · have := (S.map_isEquiv (θ g)).2
    have := R.comp_full g
    exact inferInstanceAs ((S.map (θ g)).toFunctor ⋙ (R.comp g).toFunctor).Full
  · have := (S.map_isEquiv (θ g)).2
    have := R.comp_faithful g
    exact inferInstanceAs ((S.map (θ g)).toFunctor ⋙ (R.comp g).toFunctor).Faithful
  · have := (S.map_isEquiv (θ g)).2
    refine (R.comp_essImage g x).trans ⟨fun ⟨u, ⟨i⟩⟩ => ⟨(S.map (θ g)).toFunctor.objPreimage u,
      ⟨(R.comp g).toFunctor.mapIso ((S.map (θ g)).toFunctor.objObjPreimageIso u) ≪≫ i⟩⟩,
        fun ⟨u, ⟨i⟩⟩ => ⟨_, ⟨i⟩⟩⟩
  · obtain ⟨κ⟩ := nonempty_tensorComparison R g h
    obtain ⟨j, hj⟩ := S.map_tensor (θ g) (θ h)
    let f := (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom
    let f' := (Functor.Monoidal.μIso T'.toFunctor ⟨g⟩ ⟨h⟩).hom
    have he : f ≫ θ (g * h) = (θ g ⊗ₘ θ h) ≫ f' := functorFamily_isoApp e g h
    obtain ⟨c₁⟩ := S.map_comp f (θ (g * h))
    obtain ⟨c₂⟩ := S.map_comp (θ g ⊗ₘ θ h) f'
    exact ⟨(κ.precomp hj).transport (Iso.refl _) (Iso.refl _)
      ((Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso (c₂.symm ≪≫ eqToIso (congrArg S.map he.symm) ≪≫ c₁) _ ≪≫
          Bicategory.associator _ _ _)⟩

/-- Two lifts realised by one extension are isomorphic as monoidal functors. -/
theorem nonempty_iso_of_realisation [IsCategoricalGroup P] (R : E.Realisation S T) (R' :
    E.Realisation S T') :
    Nonempty (T ≅ T') := by
  have : ∀ g, (intoTotal (R.comp g)).Full := R.comp_full
  have : ∀ g, (intoTotal (R.comp g)).Faithful := R.comp_faithful
  have : ∀ g, (intoTotal (R'.comp g)).Full := R'.comp_full
  have : ∀ g, (intoTotal (R'.comp g)).Faithful := R'.comp_faithful
  choose H hH φ using fun g =>
    exists_equiv_comp_iso (R.comp g) (R'.comp g) (R.comp_essImage g) (R'.comp_essImage g)
  choose θ hθ using fun g => S.map_surjective (H g) ⟨hH g, hH g⟩
  have ψ : ∀ g, Nonempty (R.comp g ≅ S.map (θ g) ≫ R'.comp g) := fun g =>
    ⟨(φ g).some ≪≫ Bicategory.whiskerRightIso (hθ g).some.symm _⟩
  refine ⟨isoOfComponents T T' (fun g => asIso (θ g)) fun g h => ?_⟩
  let f := (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom
  obtain ⟨κ₁⟩ := nonempty_tensorComparison R g h
  obtain ⟨κ⟩ := R'.nonempty_comparison (rfl : g * h = g * h)
  obtain ⟨c₁⟩ := S.map_comp f (θ (g * h))
  let X := S.map (f ≫ θ (g * h))
  let κ₀ : Comparison (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)) (S.map (θ g) ≫ R'.comp g)
      (S.map (θ h) ≫ R'.comp h) (X ≫ R'.comp (g * h)) :=
    κ₁.transport (ψ g).some (ψ h).some (Bicategory.whiskerLeftIso _ (ψ (g * h)).some ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso c₁.symm _)
  have hX : (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).IsInduced
      (Realisation.liftComposite S T' (rfl : g * h = g * h)) (S.map (θ g)) (S.map (θ h)) X :=
    ⟨fun u v => (intoTotal (R'.comp (g * h))).preimageIso (κ₀.iso u v ≪≫ (κ.iso _ _).symm),
      Comparison.isInducedIso_of_comparison κ κ₀ fun u v => by
        rw [Functor.preimageIso_hom, Functor.map_preimage]
        exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (κ.iso _ _).inv_hom_id).trans (Category.comp_id _))⟩
  have hY := IsInducedFunctor.comp (S.map_tensor (θ g) (θ h))
    (Realisation.isInduced_liftComposite (S := S) (T := T') (rfl : g * h = g * h))
  obtain ⟨e⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso hX hY
    (Bicategory.rightUnitor _).symm (Bicategory.rightUnitor _).symm
  obtain ⟨c₂⟩ := S.map_comp (θ g ⊗ₘ θ h) (Realisation.tensoratorTo T' (rfl : g * h = g * h))
  have key := S.map_injective ⟨e ≪≫ c₂.symm⟩
  exact key.trans (congrArg (_ ≫ ·) (by simp [Realisation.tensoratorTo]; rfl))

end FurtherTheory.GradedExtension

end

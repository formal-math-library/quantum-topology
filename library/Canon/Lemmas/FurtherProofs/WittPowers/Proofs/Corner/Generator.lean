/-
Finite equivalences from a bimodule category with a generator.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Indecomposable
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.MoritaFinite
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Translation

/-!
# Bimodule categories with a generator

Let every object `m` of a finite semisimple bimodule category be `J m ⊙ₗ g` for a module functor `J`
to the algebra that acts on the left.  Whether the bimodule category is a finite equivalence is then
decided by the right action on `g`.

## Main results

* `FurtherProofs.WittPowers.existsUnique_of_generator`: morphisms between right actions.
* `FurtherProofs.WittPowers.areFiniteEquivalent_of_generator`: the criterion.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear
open BraidedDualizability.Objects

namespace FurtherProofs.WittPowers

open Canon

universe w v u₁ u₂ u₃

section Generator

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₃} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- A natural transformation between right actions that is linear on the left is given by its value
at a generator. -/
theorem existsUnique_of_generator {g : M}
    (hgen : ∀ m : M, ∃ c : C, Nonempty (Retract m (c ⊙ₗ g))) {d d' : D}
    (hg : Function.Bijective fun f : d ⟶ d' => g ⊴ᵣ f)
    (α : MonoidalRightAction.actionRight M d ⟶ MonoidalRightAction.actionRight M d')
    (hα : ∀ (c : C) (m : M), (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ α.app m =
      α.app (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom) :
    ∃! f : d ⟶ d', ∀ m, α.app m = m ⊴ᵣ f := by
  obtain ⟨β, hβ⟩ : ∃ β : ∀ m : M, m ⊙ᵣ d ⟶ m ⊙ᵣ d', ∀ m, α.app m = β m := ⟨α.app, fun _ => rfl⟩
  have hn : ∀ {m m' : M} (t : m ⟶ m'), t ⊵ᵣ d ≫ β m' = β m ≫ t ⊵ᵣ d' := fun {m m'} t => by
    rw [← hβ, ← hβ]
    exact α.naturality t
  have hα' : ∀ (c : C) (m : M), (BimoduleCategory.middle k c m d).hom ≫ c ⊴ₗ β m =
      β (c ⊙ₗ m) ≫ (BimoduleCategory.middle k c m d').hom := fun c m => by
    rw [← hβ, ← hβ]
    exact hα c m
  simp only [hβ]
  obtain ⟨f, hf⟩ := hg.2 (β g)
  have hf' : g ⊴ᵣ f = β g := hf
  refine ⟨f, fun m => ?_, fun f' h => hg.1 ((h g).symm.trans hf.symm)⟩
  obtain ⟨c, ⟨r⟩⟩ := hgen m
  have h₁ : β (c ⊙ₗ g) = (c ⊙ₗ g) ⊴ᵣ f := by
    rw [← cancel_mono (BimoduleCategory.middle k c g d').hom, ← hα', ← hf',
      BimoduleCategory.middle_naturality_right]
  have h₂ := hn r.r
  rw [h₁, MonoidalRightAction.action_exchange] at h₂
  have h₃ := r.i ⊵ᵣ d ≫= h₂
  rwa [← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, r.retract,
    MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.id_comp] at h₃

end Generator

attribute [local instance] TensorCatBimodule.preservesColimits_right

variable {k : Type w} [Field k] [CharZero k] {A B : BraidedTensorCat.{w, w, w + 1} k}
  {C D : CentralAlgebra A B} (M : CenteredBimodule C D)

/-- A finite semisimple bimodule between multifusion algebras is a finite equivalence if it has a
generator `g`, every object being `J m ⊙ₗ g` for a module functor `J`, whose morphisms and whose
images under compact-preserving module endofunctors are those of the right action. -/
theorem areFiniteEquivalent_of_generator (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (hM : M.IsFiniteSemisimple) (J : M.carrier ⥤ C.carrier) [J.LeftLinear C.carrier]
    {g : M.carrier} (hg0 : ¬ IsZero g) (s : ∀ m, J.obj m ⊙ₗ g ≅ m)
    (hs : ∀ {m m' : M.carrier} (f : m ⟶ m'), J.map f ⊵ₗ g ≫ (s m').hom = (s m).hom ≫ f)
    (hl : ∀ (c : C.carrier) (m : M.carrier), μₗ J c m ⊵ₗ g ≫ (s (c ⊙ₗ m)).hom =
      (αₗ c (J.obj m) g).hom ≫ c ⊴ₗ (s m).hom)
    (hg : ∀ d d' : D.carrier, IsFinitelyPresentable.{w} d → IsFinitelyPresentable.{w} d' →
      Function.Bijective fun f : d ⟶ d' => g ⊴ᵣ f)
    (hend : ∀ F : CocontinuousModuleFunctor k C.carrier M.carrier M.carrier,
      IsCompactPreserving F.obj.functor → ∃ d : D.carrier,
        Nonempty (F.obj.functor.obj g ≅ g ⊙ᵣ d))
    (hunit : ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, (∀ X, leftScalar e X = rightScalar e X) →
      ∃ a : k, a • 𝟙 (𝟙_ C.carrier) = e) :
    AreFiniteEquivalent C D := by
  refine areFiniteEquivalent_of_morita M hC hD hM (fun d d' hd hd' α hα =>
    existsUnique_of_generator (C := C.carrier) (fun m => ⟨J.obj m, ⟨Retract.ofIso (s m).symm⟩⟩)
      (hg d d' hd hd') α hα) (fun F hF => ?_) ?_
  · obtain ⟨d, ⟨e⟩⟩ := hend F hF
    obtain ⟨i⟩ := nonempty_iso_translation J s hs hl F e
    exact ⟨d, ⟨Retract.ofIso i⟩⟩
  · obtain ⟨iC, hC'⟩ := hC
    obtain ⟨iM, hM'⟩ := hM
    let _ := iC.abelian
    let _ := iM.abelian
    exact exists_retract_unit_of_indecomposable M.isCocontinuousLinear_left'
      M.isCocontinuousLinear_left hunit ⟨g, hg0⟩

end FurtherProofs.WittPowers

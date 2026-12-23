/-
Twisted equivalences are equivalences out of the twisted extension.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwistEquiv
import Canon.Lemmas.TensorCat.Picard.LiftedExtensionEquivalence

/-!
# The twisted extension and twisted equivalences

* `FurtherTheory.CrossedTwist.twistSelfEquiv`: the identity functor is a twisted equivalence from
  an extension to its twist.
* `FurtherTheory.CrossedTwist.nonempty_twistEquiv_iff`: a twisted equivalence from `E` to `E'`
  exists exactly when the twist of `E` is equivalent to `E'`.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, v, u} k}
  [BraidedCategory C.carrier] {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L) {ω : G → G → G → kˣ} (hω : IsNormalizedMulCocycle₃ ω)

open Classical in
/-- The identity functor with identity tensorator, to the twist. -/
def twistTensorator :
    BraidedGCrossed.Tensorator ω E.extension.total.crossed
      (E.cocycleTwist ω hω).extension.total.crossed where
  functor := 𝟭 E.extension.total.carrier
  additive := inferInstanceAs (𝟭 E.extension.total.carrier).Additive
  linear := inferInstanceAs ((𝟭 E.extension.total.carrier).Linear k)
  isEquivalence := inferInstanceAs (𝟭 E.extension.total.carrier).IsEquivalence
  map_component _ _ h := h
  tensorIso X Y := Iso.refl (X ⊗ Y : E.extension.total.carrier)
  tensorIso_naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  tensorIso_assoc {g h l X Y Z} hX hY hZ := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ ((ω g h l : k) • (α_ X Y Z).hom) =
      (E.extension.total.crossed.grading.twistAssociator ω X Y Z).hom ≫
        X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))
    rw [Grading.twistAssociator_hom_of_mem _ _ hX hY hZ]
    simp

/-- **The identity functor is a twisted equivalence to the twist.** -/
def twistSelfEquiv : LiftedExtension.TwistEquiv ω E (E.cocycleTwist ω hω) :=
  LiftedExtension.TwistEquiv.ofTensorator (twistTensorator E hω)
    (e := fun g => Iso.refl (E.extension.total.crossed.action.F g))
    (fun g X hX Y => by
      change (E.extension.total.crossed.braiding g X hX Y).hom ≫ 𝟙 _ ≫ 𝟙 _ ▷ X =
        𝟙 _ ≫ (E.extension.total.crossed.braiding g X hX Y).hom
      simp)
    (Functor.rightUnitor _)
    (fun b b' => (Category.id_comp _).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ μ E.incl b b')
        (id_tensorHom_id (E.incl.obj b) (E.incl.obj b'))).trans (Category.id_comp _)).symm))
    (fun g b => by
      change ((E.liftIso g).hom.app b).hom ≫ 𝟙 _ =
        𝟙 _ ≫ (E.extension.total.crossed.action.F g).map (𝟙 _) ≫ ((E.liftIso g).hom.app b).hom
      simp
      exact (Category.id_comp _).symm)

variable {E hω}

include hω in
/-- **A twisted equivalence is an equivalence out of the twisted extension**, and conversely. -/
theorem nonempty_twistEquiv_iff {E' : LiftedExtension L} :
    Nonempty (LiftedExtension.TwistEquiv ω E E') ↔ (E.cocycleTwist ω hω).IsEquivalent E' := by
  classical
  have anchor : ∀ F : LiftedExtension L,
      Nonempty (∀ g, Grading.Anchor k F.extension.total.crossed.grading g) := fun F => by
    have := F.extension.total.isFusion
    exact F.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
      F.extension.isFaithful
  constructor
  · rintro ⟨T⟩
    have hi : IsNormalizedMulCocycle₃ (fun g h l => (ω g h l)⁻¹) :=
      ⟨hω.1.inv, fun g h => by simp [hω.2]⟩
    let F := (E.cocycleTwist ω hω).cocycleTwist _ hi
    obtain ⟨a⟩ := anchor F
    obtain ⟨a'⟩ := anchor E'
    have h₁ : E.IsEquivalent F :=
      ((twistSelfEquiv E hω).trans (twistSelfEquiv (E.cocycleTwist ω hω) hi)).isEquivalent
        (fun g h l => mul_inv_cancel _) a
    obtain ⟨T₁⟩ := h₁.symm.nonempty_twistEquiv
    exact (((twistSelfEquiv (E.cocycleTwist ω hω) hi).trans T₁).trans T).isEquivalent
      (fun g h l => by simp) a'
  · intro h
    obtain ⟨T⟩ := h.nonempty_twistEquiv
    have e : (fun g h l => ω g h l * (1 : kˣ)) = ω := by simp
    exact ⟨e ▸ (twistSelfEquiv E hω).trans T⟩

end FurtherTheory.CrossedTwist

end

/-
The functional of the square out of the regular boundary of graded vector spaces.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularClasses
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularLabels
import Canon.Lemmas.Grothendieck.VecGGroupRing
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.TwistedGroupCategory

/-!
# The functional of the regular boundary

The composite of the regular boundary of `C ⊠ Cᵐᵒᵖ` with the evaluation is `C`, and for
`C = Vec_G^ω` the part of degree one is a functional on it of which every functional is a left
translate, on which the two translations by one object agree.

* `FusionFieldTheory.Boundary.exists_hom_vect`: right exact linear functors between bimodule
  categories over vector spaces are bimodule functors.
* `FusionFieldTheory.Boundary.exists_regularFunctional`: the functional.
-/

open CategoryTheory MonoidalCategory Module TensorCat TensorCat.FinBimodCat TensorCat.VecG
open scoped MonoidalLeftAction MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w

/-- A right exact linear functor between bimodule categories with vector spaces on both sides is
a bimodule functor. -/
theorem exists_hom_vect {k : Type w} [Field k] {M N : FinBimodCat k (vect k) (vect k)}
    (F : M.carrier ⥤ N.carrier) (hF : IsRightExactLinear k F) :
    ∃ f : M ⟶ N, f.toFunctor = F := by
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
  have hM : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M.carrier) := M.leftAction_bilinear
  have hN : IsRightExactBilinear k
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N.carrier) := N.leftAction_bilinear
  let r : F.LeftLinear (FGModuleCat.{w} k) := CommModules.leftLinearOfScalar hM hN hF
    (FiniteModules.map_leftScalar_of_isRightExactLinear hM hN hF)
    (isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
      fgModuleCat_nonempty_rigidCategory)
  let _ : F.LeftLinear (vect k).carrier := r
  exact Dualizable.exists_hom_vect_right F hF

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ) {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {Q : FinBimodCat k (vect k) (vect k)}

/-- **The functional of the regular boundary.** The composite with the evaluation is `Vec_G^ω`,
translations acting on the two sides and endofunctors of the evaluation as themselves; the part of
degree one on it is a functional of which every functional is a left translate and on which left
and right translations by one object agree. The identification is `x ↦ 𝟙 ⊠ x` on objects. -/
theorem exists_regularFunctional (cQ : Composite (vectRegular E) P.evaluation Q) :
    ∃ (Ψ : VecG k ω ≌ Q.carrier) (L₀ : Q ⟶ FinBimodCat.regular (vect k)),
      (∀ x : VecG k ω, Nonempty (Ψ.functor.obj x ≅
        Dualizable.pureTensor cQ (𝟙_ E.carrier) (x : P.evaluation.carrier))) ∧
      (∀ {f : vectRegular E ⟶ vectRegular E} {H : Q ⟶ Q},
          cQ.IsInduced cQ f (𝟙 P.evaluation) H → ∀ a b : VecG k ω,
          Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
            P.functor.obj (a, MonoidalOpposite.mop b)) →
          ∀ x, Nonempty (H.toFunctor.obj (Ψ.functor.obj x) ≅ Ψ.functor.obj ((a ⊗ x) ⊗ b))) ∧
      (∀ {g : P.evaluation ⟶ P.evaluation} {H : Q ⟶ Q},
          cQ.IsInduced cQ (𝟙 (vectRegular E)) g H → ∀ x : VecG k ω,
          Nonempty (H.toFunctor.obj (Ψ.functor.obj x) ≅ Ψ.functor.obj (g.toFunctor.obj x))) ∧
      (∀ x, Nonempty (L₀.toFunctor.obj (Ψ.functor.obj x) ≅ (degreeOne k ω).obj x)) ∧
      (∀ L : Q ⟶ FinBimodCat.regular (vect k), ∃ Y : VecG k ω, ∀ f H,
        cQ.IsInduced cQ f (𝟙 P.evaluation) H →
          Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
            P.functor.obj (Y, MonoidalOpposite.mop (𝟙_ (VecG k ω)))) →
          Nonempty (L ≅ H ≫ L₀)) ∧
      ∀ (g : VecG k ω) f f' H H', cQ.IsInduced cQ f (𝟙 P.evaluation) H →
        cQ.IsInduced cQ f' (𝟙 P.evaluation) H' →
        Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (g, MonoidalOpposite.mop (𝟙_ (VecG k ω)))) →
        Nonempty (f'.toFunctor.obj (𝟙_ E.carrier) ≅
          P.functor.obj (𝟙_ (VecG k ω), MonoidalOpposite.mop g)) →
        Nonempty (H' ≫ L₀ ≅ H ≫ L₀) := by
  obtain ⟨Φ, hΦ, h⟩ := Dualizable.exists_equivalence_composite_vectRegular cQ
  let Ψ : VecG k ω ≌ Q.carrier := Φ
  have hΨ : IsRightExactLinear k Ψ.functor := hΦ
  have h' : ∀ n : P.evaluation.carrier,
      Nonempty (Φ.functor.obj n ≅ Dualizable.pureTensor cQ (𝟙_ E.carrier) n) := fun n =>
    ⟨Φ.functor.mapIso (λₗ n).symm ≪≫ (h _ _).some⟩
  have hact : ∀ {f : vectRegular E ⟶ vectRegular E} {H : Q ⟶ Q},
      cQ.IsInduced cQ f (𝟙 P.evaluation) H → ∀ a b : VecG k ω,
      Nonempty (f.toFunctor.obj (𝟙_ E.carrier) ≅ P.functor.obj (a, MonoidalOpposite.mop b)) →
      ∀ x, Nonempty (H.toFunctor.obj (Ψ.functor.obj x) ≅ Ψ.functor.obj ((a ⊗ x) ⊗ b)) := by
    intro f H hH a b ⟨e⟩ x
    obtain ⟨i⟩ := nonempty_induced_pure_unit_iso cQ cQ hH (x : P.evaluation.carrier) e
    exact ⟨_root_.CategoryTheory.Functor.mapIso H.toFunctor (h' x).some ≪≫ i ≪≫
      (h' _).some.symm ≪≫
      Φ.functor.mapIso (P.evaluationIso (a, MonoidalOpposite.mop b) (x : P.evaluation.carrier))⟩
  have hend : ∀ {g : P.evaluation ⟶ P.evaluation} {H : Q ⟶ Q},
      cQ.IsInduced cQ (𝟙 (vectRegular E)) g H → ∀ x : VecG k ω,
      Nonempty (H.toFunctor.obj (Ψ.functor.obj x) ≅ Ψ.functor.obj (g.toFunctor.obj x)) := by
    intro g H hH x
    obtain ⟨i⟩ := nonempty_induced_pure_unit_iso cQ cQ hH (x : P.evaluation.carrier)
      (b := 𝟙_ E.carrier) (Iso.refl _)
    exact ⟨_root_.CategoryTheory.Functor.mapIso H.toFunctor (h' x).some ≪≫ i ≪≫
      (h' _).some.symm ≪≫ Φ.functor.mapIso (λₗ (g.toFunctor.obj x))⟩
  obtain ⟨hΨ₁, hΨ₂, -⟩ := hΨ
  have : Ψ.inverse.Additive := Ψ.inverse_additive
  have : Ψ.inverse.Linear k := Ψ.inverseLinear k
  have : IsSemisimple (VecG k ω) := VecG.isSemisimple k ω
  have : Ψ.symm.functor.Additive := Ψ.inverse_additive
  have : Ψ.symm.functor.Linear k := Ψ.inverseLinear k
  have : IsLocallyFinite k (FGModuleCat.{0} k) := (vect k).isFiniteAbelian.toIsLocallyFinite
  have hD : IsRightExactLinear k (degreeOne k ω) :=
    ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩
  obtain ⟨L₀, hL₀⟩ := exists_hom_vect (N := FinBimodCat.regular (vect k))
    (Ψ.inverse ⋙ degreeOne k ω) ((isRightExactLinear_of_equivalence (k := k) Ψ.symm).comp hD)
  have hval : ∀ x, Nonempty (L₀.toFunctor.obj (Ψ.functor.obj x) ≅ (degreeOne k ω).obj x) :=
    fun x => ⟨eqToIso (congrArg (fun F => F.obj (Ψ.functor.obj x)) hL₀) ≪≫
      (degreeOne k ω).mapIso (Ψ.unitIso.app x).symm⟩
  -- functors out of the composite are isomorphic as soon as their values at lines are
  have hiso : ∀ L L' : Q ⟶ FinBimodCat.regular (vect k),
      (∀ g : G, finrank k ((show FGModuleCat.{0} k from
          L.toFunctor.obj (Ψ.functor.obj (single k ω g)))) =
        finrank k ((show FGModuleCat.{0} k from
          L'.toFunctor.obj (Ψ.functor.obj (single k ω g))))) →
      Nonempty (L ≅ L') := by
    intro L L' hg
    let F : VecG k ω ⥤ FGModuleCat.{0} k := Ψ.functor ⋙ L.toFunctor
    let F' : VecG k ω ⥤ FGModuleCat.{0} k := Ψ.functor ⋙ L'.toFunctor
    obtain ⟨hA, hB, -⟩ := IsRightExactLinear.comp ⟨hΨ₁, hΨ₂, inferInstance⟩ L.isRightExactLinear
    obtain ⟨hA', hB', -⟩ :=
      IsRightExactLinear.comp ⟨hΨ₁, hΨ₂, inferInstance⟩ L'.isRightExactLinear
    have : F.Additive := hA
    have : F.Linear k := hB
    have : F'.Additive := hA'
    have : F'.Linear k := hB'
    obtain ⟨θ⟩ := (nonempty_iso_iff_finrank_single F F').2 hg
    let τ : L.toFunctor ≅ L'.toFunctor := (Ψ.invFunIdAssoc L.toFunctor).symm ≪≫
      Functor.isoWhiskerLeft Ψ.inverse θ ≪≫ Ψ.invFunIdAssoc L'.toFunctor
    exact ⟨{ hom := ⟨τ.hom, isBimoduleTransformation_vect τ.hom⟩
             inv := ⟨τ.inv, isBimoduleTransformation_vect τ.inv⟩
             hom_inv_id := BimoduleFunctor.hom_ext τ.hom_inv_id
             inv_hom_id := BimoduleFunctor.hom_ext τ.inv_hom_id }⟩
  have hdim : ∀ (H : Q ⟶ Q) (x y : VecG k ω),
      Nonempty (H.toFunctor.obj (Ψ.functor.obj x) ≅ Ψ.functor.obj y) →
      finrank k ((show FGModuleCat.{0} k from (H ≫ L₀).toFunctor.obj (Ψ.functor.obj x))) =
        finrank k ((degreeOne k ω).obj y) := by
    intro H x y ⟨i⟩
    exact (fgModuleCat_nonempty_iso_iff_finrank_eq _ _).1
      ⟨L₀.toFunctor.mapIso i ≪≫ (hval y).some⟩
  refine ⟨Ψ, L₀, fun x => h' x, hact, hend, hval, fun L => ?_, fun g f f' H H' hH hH' hf hf' => ?_⟩
  · obtain ⟨Y, hY⟩ := exists_translate_degreeOne
      ((Ψ.functor ⋙ L.toFunctor : VecG k ω ⥤ FGModuleCat.{0} k))
    refine ⟨Y, fun f H hH hf => hiso _ _ fun g => ?_⟩
    obtain ⟨i⟩ := hact hH Y _ hf (single k ω g)
    refine (hY g).symm.trans (hdim H _ _ ⟨?_⟩).symm
    exact i ≪≫ Ψ.functor.mapIso (ρ_ (Y ⊗ single k ω g))
  · refine hiso _ _ fun x => ?_
    obtain ⟨i⟩ := hact hH g _ hf (single k ω x)
    obtain ⟨i'⟩ := hact hH' _ g hf' (single k ω x)
    exact (hdim H' _ _ ⟨i' ≪≫ Ψ.functor.mapIso (whiskerRightIso (λ_ (single k ω x)) g)⟩).trans
      ((finrank_degreeOne_tensor_comm _ _).trans
        (hdim H _ _ ⟨i ≪≫ Ψ.functor.mapIso (ρ_ (g ⊗ single k ω x))⟩).symm)

end FusionFieldTheory.Boundary

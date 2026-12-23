import Canon.Lemmas.FurtherTheory.DerivedGeometry.QCAffine.Evaluation
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.SheafValues
import Canon.Models.FurtherTheory.QCAffine.SimplicialAlgebras

/-!
# Sheaves at a simplicial point

Sheaves on a point of a family of symmetric monoidal infinity-categories are the member of the
family there.  If the points of a prestack have an initial one, then restriction to any presentation
of that point by a simplicial algebra is an equivalence from the sheaves on the prestack.

## Main results

* `FurtherTheorems.PerfectTransforms.isPullback_pointValue`: sheaves on a point.
* `FurtherTheorems.PerfectTransforms.isEquivalence_restriction_of_isStronglyInitial_point`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheorems.PerfectTransforms

section Point

variable {E S : SSet.{u}} (q : E ⟶ S ⊗ NFin.{u}) (w : (Δ[0] : SSet.{u}) ⟶ S)

/-- The value of sheaves on a point. -/
def pointValue : sheaves q w ⟶ E :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sheafValues q w

/-- The value of sheaves on a point determines the values. -/
theorem snd_pointValue : snd _ _ ≫ pointValue q w = sheafValues q w := by
  have e : snd Δ[0] (sheaves q w) ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (sheaves q w)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  rw [pointValue, ← Category.assoc, e, Category.id_comp]

/-- **Sheaves on a point** are the objects of the family there. -/
theorem isPullback_pointValue [Quasicategory (S ⊗ NFin.{u})] (hq : InnerFibration q) :
    IsPullback (pointValue q w) (sheavesProj q w) q
      (lift (SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm 0))) (NDelta.cut.{u} 1)) := by
  have hw {Z : SSet.{u}} (n : Z ⟶ NDelta.{u} 1) : w ⊗ₘ (n ≫ NDelta.cut.{u} 1) = snd _ _ ≫
      n ≫ lift (SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm 0))) (NDelta.cut.{u} 1) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    have e : w = SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [← const_comp, stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 _), Category.id_comp]
    rw [tensorHom_fst, Category.assoc, Category.assoc, lift_fst, comp_const, comp_const]
    exact (congrArg (fst _ _ ≫ ·) e).trans (comp_const _ _)
  have key {Z : SSet.{u}} (φ : Z ⟶ E) (n : Z ⟶ NDelta.{u} 1) (hφ : φ ≫ q = n ≫ lift (SSet.const
      (w.app _ (stdSimplex.obj₀Equiv.symm 0))) (NDelta.cut.{u} 1)) :
      ∃ h : Z ⟶ sheaves q w, h ≫ pointValue q w = φ ∧ h ≫ sheavesProj q w = n := by
    obtain ⟨h, h₁, h₂⟩ := exists_sheaves (q := q) (w := w) (snd _ _ ≫ φ) n
      (by rw [Category.assoc, hφ, ← hw]) fun e z => by
        have h := isCoCartesianEdge_σ hq (φ.app _ z)
        rw [← σ_naturality_apply] at h
        exact h
    refine ⟨h, ?_, h₂⟩
    rw [pointValue, comp_lift_const_assoc, h₁, lift_snd_assoc, Category.id_comp]
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (key s.fst s.snd s.condition).choose)
    (fun s => (key s.fst s.snd s.condition).choose_spec.1)
    (fun s => (key s.fst s.snd s.condition).choose_spec.2) fun s m h₁ h₂ => ?_⟩⟩
  · rw [pointValue, Category.assoc, sheafValues_comp, hw, lift_snd_assoc, Category.id_comp]
  · have h := (key s.fst s.snd s.condition).choose_spec
    refine sheaves_hom_ext ?_ (h₂.trans h.2.symm)
    rw [← snd_pointValue, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc, h₁, h.1]

end Point

variable {k : Type u} [CommRing k]

/-- **Restriction of sheaves to a presentation of an initial point** is an equivalence. -/
theorem isEquivalence_restriction_of_isStronglyInitial_point {T : Prestack k}
    {y : (simplicialPointsOf T : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y.1.1)
    {w : (Δ[0] : SSet.{u + 1}) ⟶ nerve (SimplicialObject (CommAlgCat.{u} k))}
    (hw : SSet.const y ≫ simplicialPointsOf.algebra T = w)
    {c : sheaves (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra T) ⟶
      sheaves (simplicialModuleFamilyProj k) w}
    (hc : Δ[0] ◁ c ≫ sheafValues (simplicialModuleFamilyProj k) w =
      SSet.const y ▷ _ ≫ sheafValues (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra T))
    (hp : c ≫ sheavesProj _ _ = sheavesProj _ _) : IsEquivalence c := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  let b := (simplicialPointsOf.algebra T).app _ y
  have hb : w.app _ (stdSimplex.obj₀Equiv.symm 0) = b := by
    rw [← hw, const_comp, const_app_zero]
  have sq := isPullback_pointValue (simplicialModuleFamilyProj k) w hq.1.1
  have hcut : NDelta.cut.{u + 1} 1 ≫ lift (SSet.const b) (𝟙 NFin.{u + 1}) =
      lift (SSet.const (w.app _ (stdSimplex.obj₀Equiv.symm 0))) (NDelta.cut 1) := by
    rw [comp_lift, comp_const, Category.comp_id, hb]
  have sqb := isPullback_familyFibre (simplicialModuleFamilyProj k) b
  rw [← hcut] at sq
  let i := sqb.lift (pointValue _ w) (sheavesProj _ w ≫ NDelta.cut 1) (sq.w.trans
    (Category.assoc _ _ _).symm)
  have hY : IsPullback i (sheavesProj _ w) (familyFibreProj (simplicialModuleFamilyProj k) b)
      (NDelta.cut 1) := IsPullback.of_right (by rwa [sqb.lift_fst]) (sqb.lift_snd _ _ _) sqb
  have he := (FurtherTheory.QCAffine.isEquivalence_qcEvaluation_of_isStronglyInitial_point
    (FurtherTheory.QCAffine.isLocalizationAt_ofSimplicialAlgebraFunctor k) T y
      hy).isEquivalenceOver (isSymmetricMonoidal_qcProj hq T).isCoCartesianFibration
        (hq.2 b).isCoCartesianFibration (qcEvaluation_proj T y)
  have := (isSymmetricMonoidal_qcProj hq T).isCoCartesianFibration.1
  have := (hq.2 b).isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u + 1} 1) := inferInstanceAs (Quasicategory (nerve _))
  let f : sheaves (simplicialModuleFamilyProj k) (simplicialPointsOf.algebra T) ⟶
    (QCTensor T : SSet.{u + 1}) := pullback.fst (qcProj T) (NDelta.cut 1)
  have hf : c ≫ i = f ≫ qcEvaluation T y := by
    refine sqb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, sqb.lift_fst, qcEvaluation_ι, pointValue,
        comp_lift_const_assoc, hc, lift_whiskerRight_assoc, const_comp, const_app_zero, sheafValues,
        ← comp_lift_const_assoc]
      rfl
    · rw [Category.assoc, Category.assoc, sqb.lift_snd, reassoc_of% hp, qcEvaluation_proj]
      exact pullback.condition.symm
  exact he.isEquivalence_baseChange (IsPullback.of_hasPullback (qcProj T) (NDelta.cut 1)) hY hf hp

end FurtherTheorems.PerfectTransforms

end

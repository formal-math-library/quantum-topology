import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineSquare
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingEquivalence
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.ActsInvertibly

/-!
# Maps into objects that vanish at infinity extend from the chart

On a glued pair shaped like a projective line call an object zero at infinity if the coordinate of
the second chart acts invertibly on its value there.  Restriction to the first chart is then
bijective on the maps from any object into it: this holds for the two twists by the Čech
description of maps out of them, and these generate.

## Main results

* `LanglandsTheory.LineStep.bijective_map_of_localizesAt`: morphisms out of a localised object.
* `LanglandsTheory.LineStep.bijective_map_of_isTwist`: maps out of a twist.
* `LanglandsTheory.LineStep.homBijectiveInto_localAtInfinity`: maps out of every object.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

section Into

variable {C C₀ : Type*} [Category* C] [Category* C₀] (R : C ⥤ C₀) (W : ObjectProperty C)

/-- The objects from which `R` is bijective on morphisms into the objects of `W`. -/
def homBijectiveInto : ObjectProperty C :=
  fun A => ∀ Y, W Y → Function.Bijective (R.map : (A ⟶ Y) → _)

instance : (homBijectiveInto R W).IsClosedUnderIsomorphisms where
  of_iso e h Y hY := R.map_bijective_of_iso e (Iso.refl Y) (h Y hY)

/-- The property is closed under the colimits that `R` preserves. -/
theorem isClosedUnderColimitsOfShape_homBijectiveInto (J : Type*) [Category* J]
    [PreservesColimitsOfShape J R] :
    (homBijectiveInto R W).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun X hX Y hY => ?_⟩
  obtain ⟨hX⟩ := hX
  have hc := isColimitOfPreserves R hX.isColimit
  refine ⟨fun f g h => hX.isColimit.hom_ext fun j => (hX.prop_diag_obj j Y hY).1 ?_, fun φ => ?_⟩
  · rw [R.map_comp, R.map_comp, h]
  · choose f hf using fun j => (hX.prop_diag_obj j Y hY).2 (R.map (hX.ι.app j) ≫ φ)
    refine ⟨hX.isColimit.desc ⟨Y, ⟨f, fun i j a => ?_⟩⟩, hc.hom_ext fun j => ?_⟩
    · refine (hX.prop_diag_obj i Y hY).1 ?_
      dsimp
      rw [comp_id, R.map_comp, hf j, hf i, ← assoc, ← R.map_comp, hX.w a]
    · exact (R.map_comp _ _).symm.trans
        ((congrArg R.map (hX.isColimit.fac _ j)).trans (hf j))

variable [HasShift C ℤ] [HasShift C₀ ℤ] [R.CommShift ℤ] [W.IsClosedUnderIsomorphisms]
  [W.IsStableUnderShift ℤ]

omit [W.IsClosedUnderIsomorphisms] in
/-- The property passes to translates. -/
theorem homBijectiveInto_shift {A : C} (h : homBijectiveInto R W A) (m : ℤ) :
    homBijectiveInto R W (A⟦m⟧) := fun Y hY =>
  R.map_bijective_of_iso (Iso.refl _) ((shiftFunctorCompIsoId C (-m) m (neg_add_cancel m)).app Y)
    (R.map_bijective_shift (h (Y⟦-m⟧) (W.le_shift (-m) _ hY)) m)

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive C₀] [HasZeroObject C₀]
  [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀] [R.IsTriangulated]

instance : (homBijectiveInto R W).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ _ =>
    ⟨fun _ _ _ => (isZero_zero C).eq_of_src _ _,
      fun _ => ⟨0, (R.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun _ h => homBijectiveInto_shift R W h m⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ Y hY =>
    R.map_bijective_obj₂_left hT (h₁ Y hY) (homBijectiveInto_shift R W h₁ 1 Y hY).2 (h₃ Y hY)
      (homBijectiveInto_shift R W h₃ (-1) Y hY).1

end Into

/-- A functor localising at `a` is bijective on the morphisms out of the source into an object on
which `a` acts invertibly. -/
theorem bijective_map_of_localizesAt {E E' : Type*} [Category* E] [Category* E'] [Preadditive E]
    [Preadditive E'] {B : E ⥤ E'} [B.Additive] {O : E} {a : End O} (hB : B.LocalizesAt a) {N : E}
    (h : Function.Bijective fun x : O ⟶ N => (a : O ⟶ O) ≫ x) :
    Function.Bijective (B.map : (O ⟶ N) → _) := by
  have := hB.isIso
  have hpow : ∀ m : ℕ, Function.Bijective fun x : O ⟶ N => (a ^ m : End O) ≫ x := fun m => by
    induction m with
    | zero => exact ⟨fun x y e => by simpa [End.one_def] using e,
        fun y => ⟨y, by simp [End.one_def]⟩⟩
    | succ m ih =>
      have e : (fun x : O ⟶ N => (a ^ (m + 1) : End O) ≫ x) =
          (fun x : O ⟶ N => (a : O ⟶ O) ≫ x) ∘ fun x => (a ^ m : End O) ≫ x := by
        funext x
        rw [pow_succ, End.mul_def, assoc]
        rfl
      exact e ▸ h.comp ih
  refine ⟨fun x y hxy => sub_eq_zero.1 ?_, fun g => ?_⟩
  · obtain ⟨m, hm⟩ := hB.exists_pow_comp_eq_zero (x - y)
      (by rw [B.map_sub, hxy, sub_self])
    exact (hpow m).1 (hm.trans comp_zero.symm)
  · obtain ⟨m, f, hf⟩ := hB.exists_map_eq g
    obtain ⟨f', rfl⟩ := (hpow m).2 f
    have := B.isIso_map_pow a m
    exact ⟨f', (cancel_epi (B.map (a ^ m : End O))).1
      ((B.map_comp _ _).symm.trans hf.symm)⟩

variable {C : Type*} [Category* C] [Preadditive C]
  {C₀ : Type*} [Category* C₀] [Preadditive C₀] {C₁ : Type*} [Category* C₁] [Preadditive C₁]
  {C₀₁ : Type*} [Category* C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type*} [Category* E₀] [Preadditive E₀] {E₁ : Type*} [Category* E₁] [Preadditive E₁]
  {E₀₁ : Type*} [Category* E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}
  [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive]
  [Q₀₁.Additive] [S₀.Additive] [S₁.Additive]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [S₁.IsTriangulated]
  {P : GluedPair R₀ R₁ S₀ S₁} {ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀} {ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁}

omit [S₀.CommShift ℤ] [R₁.Additive] in
/-- **Maps out of a twist** are those on the first chart, as soon as the classes on the second
chart of the target and its previous translate are those on the intersection. -/
theorem bijective_map_of_isTwist {O₀ : E₀} {O₁ : E₁} {τ : B₀.obj O₀ ⟶ B₁.obj O₁} [IsIso τ]
    {G : C} {g₀ : O₀ ⟶ Q₀.obj (R₀.obj G)} {g₁ : O₁ ⟶ Q₁.obj (R₁.obj G)}
    (hG : P.IsTwist ν₀ ν₁ τ G g₀ g₁) {Y : C}
    (hY : Function.Bijective (B₁.map : (O₁ ⟶ Q₁.obj (R₁.obj Y)) → _))
    (hY' : Function.Surjective (B₁.map : (O₁ ⟶ Q₁.obj (R₁.obj (Y⟦(-1 : ℤ)⟧))) → _)) :
    Function.Bijective (R₀.map : (G ⟶ Y) → _) := by
  refine ⟨fun f f' hf => sub_eq_zero.1 ?_, fun v => ?_⟩
  · have h₀ : R₀.map (f - f') = 0 := by rw [R₀.map_sub, hf, sub_self]
    generalize f - f' = d at h₀ ⊢
    have e₀ : g₀ ≫ Q₀.map (R₀.map d) = 0 := by rw [h₀, Q₀.map_zero, comp_zero]
    have e := (P.chartDifference_comp ν₀ ν₁ τ g₀ g₁ d).trans
      ((congrArg (· ≫ _) hG.agree).trans zero_comp)
    rw [e₀, GluedPair.chartDifference_apply, B₁.map_comp, B₀.map_zero, zero_comp, zero_sub,
      neg_eq_zero, Preadditive.IsIso.comp_left_eq_zero, ← B₁.map_comp] at e
    have e₁ : g₁ ≫ Q₁.map (R₁.map d) = 0 := hY.1 (e.trans (B₁.map_zero _ _).symm)
    refine hG.eq_zero_of_classes d e₀ e₁ fun y => ?_
    obtain ⟨x, hx⟩ := hY' (-(inv τ ≫ y))
    refine ⟨(0, x), ?_⟩
    rw [GluedPair.chartDifference_apply, hx, B₀.map_zero, zero_comp, zero_sub,
      Preadditive.comp_neg, neg_neg, IsIso.hom_inv_id_assoc]
  · obtain ⟨x₁, hx⟩ := hY.2 (inv τ ≫ B₀.map (g₀ ≫ Q₀.map v) ≫ (P.chartIso ν₀ ν₁ Y).hom)
    obtain ⟨ψ, hψ, -⟩ := hG.exists_of_chartDifference_eq_zero (g₀ ≫ Q₀.map v) x₁ (by
      rw [GluedPair.chartDifference_apply, hx, IsIso.hom_inv_id_assoc, sub_self])
    exact ⟨ψ, (hG.universal₀ _).1 hψ⟩

variable {D : Type*} [Category* D] [Preadditive D] {F : D ⥤ C} [F.Additive] {U : D}
  {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)} [IsIso (B₀.map t)]
  {G G' : C} {η : G' ⟶ F.obj U}
  [HasShift E₁ ℤ] [HasZeroObject E₁] [∀ n : ℤ, (shiftFunctor E₁ n).Additive]
  [Pretriangulated E₁] [Q₁.CommShift ℤ] [Q₁.IsTriangulated]
  [CategoryTheory.IsTriangulated C] [HasCoproducts.{w} C] [HasCoproducts.{w} C₀]
  [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁] [HasCoproducts.{w} E₀] [HasCoproducts.{w} E₁]
  [HasCoproducts.{w} E₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀₁]
  [LocallySmall.{w} E₀] [LocallySmall.{w} E₁] [LocallySmall.{w} E₀₁]

variable (R₁ Q₁ s) in
/-- The objects on whose value at the second chart the coordinate acts invertibly: they vanish at
infinity. -/
abbrev localAtInfinity : ObjectProperty C := (actsInvertibly s).inverseImage (R₁ ⋙ Q₁)

omit [Q₁.IsTriangulated] in
/-- **Maps into an object vanishing at infinity extend from the first chart.** -/
theorem homBijectiveInto_localAtInfinity (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : GluedPair.IsLineGenerators P ν₀ ν₁ F t G G' η)
    (hC : GluedPair.IsCompactDetecting.{w} (Q₁ := Q₁) U P ν₀ F) (A : C) :
    homBijectiveInto R₀ (localAtInfinity R₁ Q₁ s) A := by
  obtain ⟨k, k', hs⟩ := hG.compact_and_small hL hC
  have twist : ∀ {τ : B₀.obj ((F ⋙ R₀ ⋙ Q₀).obj U) ⟶ B₁.obj ((F ⋙ R₁ ⋙ Q₁).obj U)} [IsIso τ]
      {H : C} {g₀ g₁}, P.IsTwist ν₀ ν₁ τ H g₀ g₁ →
      homBijectiveInto R₀ (localAtInfinity R₁ Q₁ s) H := fun {τ _ H g₀ g₁} hH Y hY =>
    bijective_map_of_isTwist hH
      (bijective_map_of_localizesAt hL.localizes₁
        (bijective_comp_of_iso s ((shiftFunctorZero E₁ ℤ).app _) (hY 0)))
      (bijective_map_of_localizesAt hL.localizes₁
        (bijective_comp_of_iso s (((R₁ ⋙ Q₁).commShiftIso (-1 : ℤ)).app Y).symm (hY (-1)))).2
  let T : ULift.{w} (Fin 2) → C := fun i => ![G, G'] i.down
  have : ∀ J : Type w,
      (homBijectiveInto R₀ (localAtInfinity R₁ Q₁ s)).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => isClosedUnderColimitsOfShape_homBijectiveInto _ _ (Discrete J)
  refine CompactLocalizing.prop_of_compact_generators _ T (fun i n => ?_) (fun i => ?_)
    (fun X hX => hG.isZero hL hC.detect₀ hC.detect₁ X (hX ⟨0⟩) (hX ⟨1⟩)) A
  · refine CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((CompactThick.factorsFiniteSums.{w} C).le_shift n _ ?_)
    obtain ⟨i⟩ := i
    fin_cases i
    · exact k
    · exact k'
  · obtain ⟨_, _, h⟩ := hG.twist₀
    obtain ⟨_, _, h', -⟩ := hG.twist₁
    obtain ⟨i⟩ := i
    fin_cases i
    · exact twist h
    · exact twist h'

end LanglandsTheory.LineStep

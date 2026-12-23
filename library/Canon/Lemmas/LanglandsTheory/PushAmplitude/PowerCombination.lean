import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.FiveLemma
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Arrows out of the image of a generator as combinations of powers

Let `L : C ⥤ D` be a functor and `E` an endomorphism of `L G`.  Arrows `x i : G ⟶ Y`, almost all
zero, give the arrow `∑ i, E ^ i ≫ L (x i) : L G ⟶ L Y`.  For exact `L` which preserves coproducts
and compact `G` and `L G` the objects at all shifts of which this is bijective form a localising
subcategory; so it is bijective everywhere as soon as it is so at the shifts of a generator `G`,
and then also for the shifts of `G` in place of `G`.

## Main results

* `LanglandsTheory.bijective_powerCombination`: bijectivity from the generator.
* `LanglandsTheory.bijective_powerCombination_shift`: the same for the shifts of the generator.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject

namespace LanglandsTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (L : C ⥤ D) [L.Additive] {G : C} (E : End (L.obj G))

/-- Almost all zero arrows out of `G` combined with the powers of an endomorphism of `L G`. -/
def powerCombination (Y : C) : (ℕ →₀ (G ⟶ Y)) →+ (L.obj G ⟶ L.obj Y) :=
  Finsupp.liftAddHom fun i =>
    AddMonoidHom.mk' (fun x : G ⟶ Y => (E ^ i : End (L.obj G)) ≫ L.map x) fun x y => by
      rw [L.map_add, Preadditive.comp_add]

variable {L E} in
theorem powerCombination_single {Y : C} (i : ℕ) (x : G ⟶ Y) :
    powerCombination L E Y (Finsupp.single i x) = (E ^ i : End (L.obj G)) ≫ L.map x :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- Composition with an arrow, on the coefficients. -/
def mapCoefficients (G : C) {Y Z : C} (f : Y ⟶ Z) : (ℕ →₀ (G ⟶ Y)) →+ (ℕ →₀ (G ⟶ Z)) :=
  Finsupp.mapRange.addMonoidHom (Preadditive.rightComp G f)

theorem mapCoefficients_apply {Y Z : C} (f : Y ⟶ Z) (c : ℕ →₀ (G ⟶ Y)) (i : ℕ) :
    mapCoefficients G f c i = c i ≫ f := rfl

/-- The combination is natural in the target. -/
theorem powerCombination_comp {Y Z : C} (f : Y ⟶ Z) (c : ℕ →₀ (G ⟶ Y)) :
    powerCombination L E Y c ≫ L.map f = powerCombination L E Z (mapCoefficients G f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, Preadditive.add_comp, ha, hb]
  | single i x =>
    rw [show mapCoefficients G f (Finsupp.single i x) = Finsupp.single i (x ≫ f) from
        Finsupp.mapRange_single (hf := map_zero _), powerCombination_single,
      powerCombination_single, L.map_comp, assoc]

/-- Bijectivity of the combination passes to isomorphic targets. -/
theorem bijective_powerCombination_of_iso {Y Z : C} (e : Y ≅ Z)
    (h : Function.Bijective (powerCombination L E Y)) :
    Function.Bijective (powerCombination L E Z) := by
  constructor
  · intro a b hab
    have h' : ∀ c, mapCoefficients G e.hom (mapCoefficients G e.inv c) = c := fun c => by
      ext i
      rw [mapCoefficients_apply, mapCoefficients_apply, assoc, e.inv_hom_id, comp_id]
    rw [← h' a, ← h' b]
    refine congrArg _ (h.1 ?_)
    rw [← powerCombination_comp, ← powerCombination_comp, hab]
  · intro g
    obtain ⟨c, hc⟩ := h.2 (g ≫ L.map e.inv)
    exact ⟨mapCoefficients G e.hom c, by
      rw [← powerCombination_comp, hc, assoc, ← L.map_comp, e.inv_hom_id, L.map_id, comp_id]⟩

section Shift

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [L.CommShift ℤ]

/-- The endomorphism of the image of a shift of `G` corresponding to `E`. -/
def shiftedEnd (n : ℤ) : End (L.obj (G⟦n⟧)) :=
  ((L.commShiftIso n).app G).symm.conj ((shiftFunctor D n).mapEnd _ E)

omit [L.Additive] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] in
theorem shiftedEnd_pow (n : ℤ) (i : ℕ) :
    shiftedEnd L E n ^ i =
      (L.commShiftIso n).hom.app G ≫ (shiftFunctor D n).map (E ^ i : End (L.obj G)) ≫
        (L.commShiftIso n).inv.app G := by
  rw [shiftedEnd, ← map_pow, ← map_pow]
  rfl

/-- The combinations for a shift of `G` are those for `G`, shifted. -/
theorem bijective_powerCombination_shift (n : ℤ)
    (h : ∀ Y, Function.Bijective (powerCombination L E Y)) (Y : C) :
    Function.Bijective (powerCombination L (shiftedEnd L E n) Y) := by
  let d : Y⟦-n⟧⟦n⟧ ≅ Y := (shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app Y
  refine bijective_powerCombination_of_iso L _ d ?_
  -- coefficients out of the shift are the shifted coefficients
  let Φ : (G ⟶ Y⟦-n⟧) →+ (G⟦n⟧ ⟶ Y⟦-n⟧⟦n⟧) := (shiftFunctor C n).mapAddHom
  have hΦ : Function.Bijective Φ :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C n)).map_bijective _ _
  have hΦ' : Function.Bijective (Finsupp.mapRange.addMonoidHom Φ :
      (ℕ →₀ (G ⟶ Y⟦-n⟧)) →+ (ℕ →₀ (G⟦n⟧ ⟶ Y⟦-n⟧⟦n⟧))) :=
    ⟨Finsupp.mapRange_injective _ (map_zero Φ) hΦ.1,
      Finsupp.mapRange_surjective _ (map_zero Φ) hΦ.2⟩
  have key : ∀ c, powerCombination L (shiftedEnd L E n) _ (Finsupp.mapRange.addMonoidHom Φ c) =
      (L.commShiftIso n).hom.app G ≫ (powerCombination L E (Y⟦-n⟧) c)⟦n⟧' ≫
        (L.commShiftIso n).inv.app (Y⟦-n⟧) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, ha, hb, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    | single i x =>
      have nat := (L.commShiftIso n).inv.naturality x
      dsimp at nat
      rw [show Finsupp.mapRange.addMonoidHom Φ (Finsupp.single i x) =
          Finsupp.single i ((shiftFunctor C n).map x) from Finsupp.mapRange_single (hf := map_zero _),
        powerCombination_single, powerCombination_single, shiftedEnd_pow, Functor.map_comp]
      simp only [assoc, nat]
  have hc : Function.Bijective fun g : L.obj G ⟶ L.obj (Y⟦-n⟧) =>
      (L.commShiftIso n).hom.app G ≫ g⟦n⟧' ≫ (L.commShiftIso n).inv.app (Y⟦-n⟧) := by
    refine Function.Bijective.comp (g := fun g => (L.commShiftIso n).hom.app G ≫ g ≫
      (L.commShiftIso n).inv.app (Y⟦-n⟧)) ?_
      ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D n)).map_bijective _ _)
    exact (Iso.homCongr ((L.commShiftIso n).app G).symm
      ((L.commShiftIso n).app (Y⟦-n⟧)).symm).bijective
  refine (hΦ'.of_comp_iff _).1 ?_
  rw [show _ ∘ _ = _ from funext key]
  exact hc.comp (h _)

end Shift

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [L.CommShift ℤ] [L.IsTriangulated]

/-- The objects at all shifts of which the combination is bijective. -/
def bijectiveCombination : ObjectProperty C :=
  fun Y => ∀ m : ℤ, Function.Bijective (powerCombination L E (Y⟦m⟧))

instance : (bijectiveCombination L E).IsClosedUnderIsomorphisms where
  of_iso e h m := bijective_powerCombination_of_iso L E ((shiftFunctor C m).mapIso e) (h m)

omit [L.CommShift ℤ] [L.IsTriangulated] in
/-- The coefficients of a distinguished triangle form an exact sequence. -/
theorem exact_mapCoefficients (T : Triangle C) (hT : T ∈ distTriang C) :
    Function.Exact (mapCoefficients G T.mor₁) (mapCoefficients G T.mor₂) := by
  classical
  intro c
  refine ⟨fun hc => ?_, ?_⟩
  · have hi : ∀ i, c i ≫ T.mor₂ = 0 := fun i => DFunLike.congr_fun hc i
    choose a ha using fun i => Triangle.coyoneda_exact₂ T hT (c i) (hi i)
    refine ⟨Finsupp.onFinset c.support (fun i => if i ∈ c.support then a i else 0)
      (fun i hi => by by_contra h; exact hi (if_neg h)), ?_⟩
    ext i
    rw [mapCoefficients_apply, Finsupp.onFinset_apply]
    split
    · exact (ha i).symm
    · rename_i h
      rw [zero_comp, Finsupp.notMem_support_iff.1 h]
  · rintro ⟨a, rfl⟩
    ext i
    rw [mapCoefficients_apply, mapCoefficients_apply, assoc,
      comp_distTriang_mor_zero₁₂ T hT, comp_zero]
    rfl

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [L.Additive] [L.CommShift ℤ] [L.IsTriangulated] [HasShift C ℤ] in
/-- The arrows into a distinguished triangle form an exact sequence. -/
theorem exact_rightComp (X : D) (T : Triangle D) (hT : T ∈ distTriang D) :
    Function.Exact (Preadditive.rightComp X T.mor₁) (Preadditive.rightComp X T.mor₂) := by
  intro f
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f hf
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    exact (assoc _ _ _).trans ((congrArg (g ≫ ·) (comp_distTriang_mor_zero₁₂ T hT)).trans comp_zero)

theorem bijectiveCombination_obj₃ (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : bijectiveCombination L E T.obj₁) (h₂ : bijectiveCombination L E T.obj₂) :
    bijectiveCombination L E T.obj₃ := by
  intro m
  -- it suffices to treat the shifted triangle `S`
  have hS := Triangle.shift_distinguished T hT m
  have e₁ : Function.Bijective (powerCombination L E ((shiftFunctor (Triangle C) m).obj T).obj₁) :=
    h₁ m
  have e₂ : Function.Bijective (powerCombination L E ((shiftFunctor (Triangle C) m).obj T).obj₂) :=
    h₂ m
  have e₁' : Function.Bijective
      (powerCombination L E ((((shiftFunctor (Triangle C) m).obj T).obj₁)⟦(1 : ℤ)⟧)) :=
    bijective_powerCombination_of_iso L E ((shiftFunctorAdd C m 1).app T.obj₁) (h₁ (m + 1))
  have e₂' : Function.Bijective
      (powerCombination L E ((((shiftFunctor (Triangle C) m).obj T).obj₂)⟦(1 : ℤ)⟧)) :=
    bijective_powerCombination_of_iso L E ((shiftFunctorAdd C m 1).app T.obj₂) (h₂ (m + 1))
  change Function.Bijective (powerCombination L E ((shiftFunctor (Triangle C) m).obj T).obj₃)
  revert hS e₁ e₂ e₁' e₂'
  generalize (shiftFunctor (Triangle C) m).obj T = S
  intro hS e₁ e₂ e₁' e₂'
  -- the image of the rotations
  have hR := rot_of_distTriang _ hS
  have hR' := rot_of_distTriang _ hR
  have image : ∀ (U : Triangle C), U ∈ distTriang C →
      Function.Exact (Preadditive.rightComp (L.obj G) (L.map U.mor₁))
        (Preadditive.rightComp (L.obj G) (L.map U.mor₂)) := fun U hU =>
    exact_rightComp _ _ (L.map_distinguished U hU)
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (mapCoefficients G S.mor₁) (mapCoefficients G S.mor₂)
    (mapCoefficients G S.mor₃) (mapCoefficients G (-(shiftFunctor C (1 : ℤ)).map S.mor₁))
    (Preadditive.rightComp (L.obj G) (L.map S.mor₁)) (Preadditive.rightComp _ (L.map S.mor₂))
    (Preadditive.rightComp _ (L.map S.mor₃))
    (Preadditive.rightComp _ (L.map (-(shiftFunctor C (1 : ℤ)).map S.mor₁)))
    (powerCombination L E _) (powerCombination L E _) (powerCombination L E _)
    (powerCombination L E _) (powerCombination L E _)
    (AddMonoidHom.ext fun c => powerCombination_comp L E _ c)
    (AddMonoidHom.ext fun c => powerCombination_comp L E _ c)
    (AddMonoidHom.ext fun c => powerCombination_comp L E _ c)
    (AddMonoidHom.ext fun c => powerCombination_comp L E _ c)
    (exact_mapCoefficients S hS) (exact_mapCoefficients _ hR) (exact_mapCoefficients _ hR')
    (image S hS) (image _ hR) (image _ hR') e₁.2 e₂ e₁' e₂'.1

instance : (bijectiveCombination L E).IsTriangulated := by
  have hz : ∀ {Y : C}, IsZero Y → Function.Bijective (powerCombination L E Y) := fun hY =>
    ⟨fun a b _ => Finsupp.ext fun i => hY.eq_of_tgt _ _,
      fun g => ⟨0, (L.map_isZero hY).eq_of_tgt _ _⟩⟩
  have : (bijectiveCombination L E).ContainsZero := ⟨⟨0, isZero_zero C, fun m =>
    hz ((shiftFunctor C m).map_isZero (isZero_zero C))⟩⟩
  have : (bijectiveCombination L E).IsStableUnderShift ℤ := ⟨fun n => ⟨fun Y h m =>
    bijective_powerCombination_of_iso L E ((shiftFunctorAdd C n m).app Y) (h (n + m))⟩⟩
  have : (bijectiveCombination L E).IsTriangulatedClosed₃ :=
    ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT => bijectiveCombination_obj₃ L E T hT
  have : (bijectiveCombination L E).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃
  exact {}

open Triangulated.CompactThick

variable [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) L]

variable (hG : factorsFiniteSums.{w} C G) (hLG : factorsFiniteSums.{w} D (L.obj G))

include hG hLG

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [L.CommShift ℤ] [L.IsTriangulated] in
/-- Bijectivity passes to coproducts. -/
theorem bijective_powerCombination_sigma {J : Type w} (Y : J → C)
    (h : ∀ j, Function.Bijective (powerCombination L E (Y j))) :
    Function.Bijective (powerCombination L E (∐ Y)) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc => Finsupp.ext fun i => ?_
    obtain ⟨s, hs⟩ := hG Y (c i)
    rw [← hs, sigmaRestrict, Preadditive.comp_sum, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h₀ : mapCoefficients G (sigmaProj Y j) c = 0 := (h j).1 (by
      rw [← powerCombination_comp, hc, zero_comp, map_zero])
    rw [← assoc, show c i ≫ sigmaProj Y j = 0 from DFunLike.congr_fun h₀ i, zero_comp]
  · intro g
    obtain ⟨s, hs⟩ := hLG (fun j => L.obj (Y j)) (g ≫ inv (sigmaComparison L Y))
    choose a ha using fun j => (h j).2
      ((g ≫ inv (sigmaComparison L Y)) ≫ sigmaProj (fun j => L.obj (Y j)) j)
    refine ⟨∑ j ∈ s, mapCoefficients G (Sigma.ι Y j) (a j), ?_⟩
    rw [← cancel_mono (inv (sigmaComparison L Y)), map_sum, Preadditive.sum_comp]
    refine Eq.trans ?_ hs
    rw [sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← powerCombination_comp, ha, ← ι_comp_sigmaComparison L Y j]
    simp only [assoc, IsIso.hom_inv_id, comp_id]

variable [LocallySmall.{w} C]

/-- **Bijectivity from a compact generator.** -/
theorem bijective_powerCombination [CategoryTheory.IsTriangulated C]
    (hc : ∀ n : ℤ, Triangulated.CompactLocalizing.finitelySupported.{w} C (G⟦n⟧))
    (hgen : ∀ X : C, (∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (h : ∀ m : ℤ, Function.Bijective (powerCombination L E (G⟦m⟧))) (Y : C) :
    Function.Bijective (powerCombination L E Y) := by
  have : ∀ J : Type w, (bijectiveCombination L E).IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => ⟨fun Z ⟨p⟩ m => by
      let K : J → C := fun j => (p.diag.obj ⟨j⟩)⟦m⟧
      let e : ∐ K ≅ Z⟦m⟧ := IsColimit.coconePointsIsoOfNatIso
        (colimit.isColimit (Discrete.functor K))
        (isColimitOfPreserves (shiftFunctor C m) p.isColimit) (Discrete.natIso fun _ => Iso.refl _)
      exact bijective_powerCombination_of_iso L E e
        (bijective_powerCombination_sigma L E hG hLG K fun j => p.prop_diag_obj ⟨j⟩ m)⟩
  have hY := Triangulated.CompactLocalizing.prop_of_compact_generators (bijectiveCombination L E)
    (fun _ : PUnit.{w + 1} => G) (fun _ => hc) (fun _ => h) (fun X hX => hgen X (hX PUnit.unit)) Y 0
  exact bijective_powerCombination_of_iso L E ((shiftFunctorZero C ℤ).app Y) hY

end LanglandsTheory

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LMLinear.CylinderIso
import Canon.Lemmas.InfinityCat.LMLinear.SegalLastPart
import Canon.Lemmas.InfinityCat.LMLinear.SegalSections
import Canon.Lemmas.InfinityCat.MarkedDescent.SplitSteps
import Canon.Lemmas.InfinityCat.ModuleCategory.LeftTensoredCylinder

/-!
# The coefficients of a left-tensored infinity-category

An infinity-category left tensored over a monoidal one over `N(Δᵒᵖ)` is given by a coCartesian
fibration over `N(Δᵒᵖ) × Δ¹`.  Its fibre over an object is the product of those over the letters of
the value of that object under the diagram of a left module.

## Main results

* `InfinityCat.LMLinear.splitsLetters`: the Segal condition from its two parts.
* `InfinityCat.LMLinear.exists_splitsLetters`: coefficients of a left-tensored infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open Supplements

namespace InfinityCat

namespace CutArrows

variable {X Y : SimplexCategoryᵒᵖ × Fin 2}

/-- The places of a fibre with one element. -/
theorem ends_of_fibre_eq (Φ : X ⟶ Y) {k : Fin (lcutGammaFunctor.obj Y).n}
    {i : Fin (lcutGammaFunctor.obj X).n}
    (h : (LM.Hom.toAss (lcutGammaFunctor.map Φ)).fibre k = [i]) :
    ends Φ k = i ∧ ends Φ (k + 1) = i + 1 := by
  have e := fibre_map_val Φ k
  rw [h] at e
  have h₁ := congrArg List.length e
  rw [List.length_map, List.length_range', List.length_singleton] at h₁
  rw [← h₁] at e
  have h₂ : (i : ℕ) = ends Φ k := by simpa using e
  omega

end CutArrows

namespace LMLinear

/-- An arrow of `Δᵒᵖ × [1]`, in the small category. -/
abbrev arrow {a b : SimplexCategory} (f : b ⟶ a) {i j : Fin 2} (h : i ≤ j) :
    AsSmall.up.{0, 0, u}.obj (op a, i) ⟶ AsSmall.up.obj (op b, j) :=
  AsSmall.up.map (Prod.mkHom f.op (homOfLE h))

/-- **The Segal condition from its two parts**: the elementary intervals split the fibre over
`([n], 1)`, and the arrow to `([n], 1)` and the last vertex split the fibre over `([n], 0)`. -/
theorem splitsLetters {E : SSet.{u}} {P : E ⟶ nerve (AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2))}
    (hP : IsCoCartesianFibration P)
    (h₁ : ∀ n : ℕ, SplitsFibreOver P fun j : Fin n =>
      nerve.edgeMk (arrow (SimplexCategory.mkOfSucc j) (le_refl 1)))
    (h₀ : ∀ n : ℕ, ∃ G H, IsAssociatedFunctor P (nerve.edgeMk (arrow (𝟙 ⦋n⦌) zero_le_one)) G ∧
      IsAssociatedFunctor P
        (nerve.edgeMk (arrow (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) (le_refl 0))) H ∧
      IsEquivalence (lift G H)) :
    CutArrows.SplitsLetters P := by
  intro x y a hy ha
  -- the ends of the legs
  have key {x y : SimplexCategoryᵒᵖ × Fin 2} (Φ : x ⟶ y) (hy : (lcutGammaFunctor.obj y).n = 1)
      {i : Fin (lcutGammaFunctor.obj x).n}
      (h : ∀ j, (LM.Hom.toAss (lcutGammaFunctor.map Φ)).fibre j = [i]) :
      CutArrows.ends Φ 0 = i ∧ CutArrows.ends Φ 1 = i + 1 :=
    CutArrows.ends_of_fibre_eq Φ (h ⟨0, hy ▸ zero_lt_one⟩)
  have eq (y : SimplexCategoryᵒᵖ × Fin 2) (hy : (lcutGammaFunctor.obj y).n = 1) :
      y = (op ⦋1⦌, 1) ∨ y = (op ⦋0⦌, 0) := by
    obtain ⟨b, ε⟩ := y
    have h := (CutArrows.length_obj _).symm.trans hy
    match ε with
    | 1 => exact .inl (Prod.ext (unop_injective (SimplexCategory.ext h)) rfl)
    | 0 => exact .inr (Prod.ext (unop_injective (SimplexCategory.ext (Nat.succ.inj h))) rfl)
  have split {n : ℕ} {z : Fin n → SimplexCategoryᵒᵖ × Fin 2} (b : ∀ i, (op ⦋n⦌, 1) ⟶ z i)
      (hz : ∀ i, z i = (op ⦋1⦌, 1)) (hb : ∀ i, CutArrows.ends (b i) 0 = i ∧
        CutArrows.ends (b i) 1 = i + 1) : SplitsFibreOver P fun i =>
      nerve.edgeMk ((AsSmall.up : _ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)).map (b i)) := by
    obtain rfl := funext hz
    obtain rfl : b = fun i => Prod.mkHom (SimplexCategory.mkOfSucc i).op (homOfLE (le_refl 1)) :=
      funext fun i => CutArrows.hom_ext fun k hk => by
        change k ≤ 1 at hk
        interval_cases k
        · exact (hb i).1
        · exact (hb i).2
    exact h₁ n
  obtain ⟨b, ε⟩ := x
  induction b using Opposite.rec with | _ b
  induction b using SimplexCategory.rec with | _ n
  match ε with
  | 1 =>
    exact split (n := n) a (fun i => (eq _ (hy i)).resolve_right fun h =>
      absurd ((leOfHom (a i).2).trans (congrArg Prod.snd h).le) (by decide : ¬ (1 : Fin 2) ≤ 0))
      fun i => key (a i) (hy i) (ha i)
  | 0 =>
    change Fin (n + 1) → _ at y
    obtain ⟨G, H, hG, hH, hE⟩ := h₀ n
    have hl : y (Fin.last n) = (op ⦋0⦌, 0) := (eq _ (hy _)).resolve_left fun h => by
      have e := (key _ (hy _) (ha (Fin.last n))).2
      have e' := CutArrows.ends_le_len (a (Fin.last n)) (i := 1) (by rw [h])
      change _ = n + 1 at e
      change _ ≤ n at e'
      omega
    have hs (i : Fin n) : y i.castSucc = (op ⦋1⦌, 1) := (eq _ (hy _)).resolve_right fun h => by
      have e := (key _ (hy _) (ha i.castSucc)).2
      have e' := CutArrows.ends_last (a i.castSucc)
      rw [show (y i.castSucc).1.unop.len = 0 by rw [h]] at e'
      exact i.isLt.ne (Nat.succ.inj (e.symm.trans e'))
    obtain ⟨H', hH', hE'⟩ : ∃ H', IsAssociatedFunctor P
        (nerve.edgeMk ((AsSmall.up : _ ⥤ AsSmall.{u} (SimplexCategoryᵒᵖ × Fin 2)).map
          (a (Fin.last n)))) H' ∧ IsEquivalence (lift G H') := by
      have e := (key _ (hy _) (ha (Fin.last n))).1
      generalize a (Fin.last n) = b at e
      generalize y (Fin.last n) = z at hl b e
      subst hl
      obtain rfl : b = Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op
          (homOfLE (le_refl 0)) := CutArrows.hom_ext fun k hk => by
        obtain rfl : k = 0 := Nat.le_zero.1 hk
        exact e
      exact ⟨H, hH, hE⟩
    exact SplitsFibreOver.of_last hP hG hH' hE'
      (split (fun i : Fin n => Prod.mkHom (a i.castSucc).1 (homOfLE (congrArg Prod.snd (hs i)).ge))
        hs fun i => key (a i.castSucc) (hy _) (ha i.castSucc)) fun i =>
          congrArg AsSmall.up.map (Prod.ext (Category.id_comp _) (Subsingleton.elim _ _))

/-- Arrows of `Δᵒᵖ × [1]` as edges of the cylinder. -/
theorem cylinderIso_inv_app_arrow {a b : SimplexCategory} (f : b ⟶ a) {i j : Fin 2} (h : i ≤ j) :
    cylinderIso.{u}.inv.app _ (nerve.edgeMk (arrow f h)).edge =
      (LeftActions.cylinderEdge (NDelta.edgeOf.{u} f) h).edge := by
  refine Prod.ext (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) (SSet.stdSimplex.ext _ _ fun k => ?_)
  change Fin 2 at k
  fin_cases k <;> rfl

/-- **The coefficients of a left-tensored infinity-category** `r`: a coCartesian fibration over
`N(Δᵒᵖ) × Δ¹` to which `r` is associated and which satisfies the Segal condition. -/
theorem exists_splitsLetters {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    (h : IsLeftTensored p r) :
    ∃ (E : SSet.{u}) (P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]), IsCoCartesianFibration P ∧
      IsAssociatedMap P p r ∧ CutArrows.SplitsLetters (P ≫ cylinderIso.hom) := by
  obtain ⟨-, E, P, hP, hr, h₁, h₀⟩ := isLeftTensored_iff_exists_coCartesianFibration.1 h
  have sq : IsPullback (𝟙 E) (P ≫ cylinderIso.hom) P cylinderIso.{u}.inv :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  refine ⟨E, P, hP, hr, splitsLetters (hP.of_isPullback sq)
    (fun n => .of_isPullback sq ((splitsFibreOver_lastPart hP h₁ n).of_eq ?_ fun i => ?_))
    fun n => exists_isAssociatedFunctor_pair_of_isPullback sq ?_ (cylinderIso_inv_app_arrow _ _)
      (h₀ n)⟩
  · exact Prod.ext (ComposableArrows.ext₀ rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  · refine (cylinderIso_inv_app_arrow _ _).trans
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun k => ?_))
    change Fin 2 at k
    fin_cases k <;> rfl
  · exact (cylinderIso_inv_app_arrow _ _).trans (Prod.ext (ComposableArrows.ext₁ rfl rfl rfl) rfl)

end LMLinear

end InfinityCat

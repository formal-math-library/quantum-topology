/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.LMLinear.CutWords
import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Inert arrows to the diagram of a left module are coreflective

Let `s` be an object of the category of operators of left modules.  Among the maps from `s` to the
values of the functor `lcutGammaFunctor` the inert ones form a coreflective part: every map is the
composite of an inert one with a map of the diagram, in a universal way.

## Main definitions and results

* `InfinityCat.CutArrows.IsInertArrow`, `InfinityCat.CutArrows.InertArrows`
* `InfinityCat.CutArrows.exists_inert_comp_map_eq`: the factorisation.
* `InfinityCat.CutArrows.exists_coreflection`, `InfinityCat.CutArrows.isLeftAdjoint_ι`
-/

open CategoryTheory Opposite Simplicial Limits

namespace InfinityCat.CutArrows

variable {s : LM}

/-- The maps from `s` to the diagram of a left module that are inert. -/
def IsInertArrow : ObjectProperty (StructuredArrow s lcutGammaFunctor) :=
  fun x => FinPointed.inert (LM.Hom.toAss x.hom).toFinPointed

theorem isInertArrow_iff (x : StructuredArrow s lcutGammaFunctor) :
    IsInertArrow x ↔ ∀ k, ∃ l, (LM.Hom.toAss x.hom).fibre k = [l] :=
  inert_iff _

/-- Every map from `s` to the diagram receives a universal map from an inert one. -/
theorem exists_coreflection (x : StructuredArrow s lcutGammaFunctor) :
    ∃ (y : StructuredArrow s lcutGammaFunctor) (θ : y ⟶ x), IsInertArrow y ∧
      ∀ z, IsInertArrow z → ∀ φ : z ⟶ x, ∃! u : z ⟶ y, u ≫ θ = φ := by
  obtain ⟨X, f, rfl⟩ := x.mk_surjective
  obtain ⟨e, he, he₀, her, hf⟩ := exists_fibre_eq (LM.Hom.toAss f)
  obtain ⟨k, hk⟩ := exists_map_word f
  let Y : SimplexCategoryᵒᵖ × Fin 2 := (op ⦋k⦌, X.2)
  obtain ⟨g, hg, hg'⟩ := exists_inert (x := lcutGammaFunctor.obj Y)
    (nodup_word (LM.Hom.toAss f)) (hk.trans (map_col Y).symm)
  have hX := length_obj X
  have hY : (lcutGammaFunctor.obj Y).n = k + if X.2 = 0 then 1 else 0 := length_obj Y
  have her' : e (lcutGammaFunctor.obj X).n = (lcutGammaFunctor.obj Y).n := by
    rw [her, ← hg, length_word hg']
  -- the map of the diagram
  obtain ⟨θ, hθ⟩ : ∃ θ : Y ⟶ X, ∀ i ≤ (lcutGammaFunctor.obj X).n, ends θ i = e i := by
    refine exists_hom (X := Y) (Y := X) le_rfl he ?_ fun h => ?_
    · change e _ ≤ k
      by_cases h : X.2 = 0
      · obtain ⟨i, hi, hi'⟩ := exists_fibre_ne_nil f h
        have h₁ := List.length_pos_iff.2 hi'
        have h₂ : e (i + 1) ≤ (word (LM.Hom.toAss f)).length := her ▸ he i.isLt
        rw [hf i, length_extract h₂, hi] at h₁
        rw [hi, ← her, her'] at h₂
        rw [if_pos h] at hY
        omega
      · rw [if_neg h] at hY hX
        rw [hX] at her'
        exact her'.le.trans hY.le
    · rw [if_pos h] at hY hX
      rw [hX] at her'
      exact her'.trans hY
  have hgf : g ≫ lcutGammaFunctor.map θ = f := by
    refine LM.Hom.ext (assHom_ext fun i => ?_)
    rw [fibre_comp hg', hg, hθ _ i.isLt.le, hθ _ i.isLt]
    exact (hf i).symm
  refine ⟨StructuredArrow.mk g, StructuredArrow.homMk θ hgf, (isInertArrow_iff _).2 hg',
    fun z hz φ => ?_⟩
  obtain ⟨Z, v, rfl⟩ := z.mk_surjective
  have hv : ∀ j, ∃ l, (LM.Hom.toAss v).fibre j = [l] := (isInertArrow_iff _).1 hz
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Z ⟶ X, φ.right = Φ := ⟨_, rfl⟩
  have hΦ' : v ≫ lcutGammaFunctor.map Φ = f := hΦ ▸ StructuredArrow.w φ
  -- the word of `f` is an interval of the word of `v`
  have h₁ : ∀ i : Fin (lcutGammaFunctor.obj X).n, (LM.Hom.toAss f).fibre i =
      (word (LM.Hom.toAss v)).extract (ends Φ i) (ends Φ (i + 1)) := fun i => by
    rw [← fibre_comp hv, hΦ']
  have h₂ : word (LM.Hom.toAss f) = (word (LM.Hom.toAss v)).extract (ends Φ 0)
      (ends Φ (lcutGammaFunctor.obj X).n) := flatMap_extract _ (monotone_ends Φ) _ h₁
  have h₃ : ∀ i ≤ (lcutGammaFunctor.obj X).n, ends Φ 0 + e i = ends Φ i := by
    intro i
    induction i with
    | zero => intro _; rw [he₀, Nat.add_zero]
    | succ i ih =>
      intro hi
      have h := congrArg List.length ((hf ⟨i, hi⟩).symm.trans (h₁ ⟨i, hi⟩))
      rw [length_extract (her ▸ he hi),
        length_extract ((ends_le Φ hi).trans (length_word hv).ge)] at h
      have := ih (by omega)
      have := he (Nat.le_add_right i 1)
      have := monotone_ends Φ (Nat.le_add_right i 1)
      simp only at h
      omega
  have h₄ : ends Φ 0 + (lcutGammaFunctor.obj Y).n = ends Φ (lcutGammaFunctor.obj X).n := by
    rw [← her', h₃ _ le_rfl]
  -- the universal map
  obtain ⟨U, hU⟩ : ∃ U : Z ⟶ Y, ∀ j ≤ (lcutGammaFunctor.obj Y).n, ends U j = ends Φ 0 + j := by
    refine exists_hom (X := Z) (Y := Y) (leOfHom Φ.2) (fun i j h => Nat.add_le_add_left h _)
      ?_ fun h => ?_
    · change ends Φ 0 + k ≤ Z.1.unop.len
      by_cases h : X.2 = 0
      · rw [if_pos h] at hY hX
        rw [hX, ends_last, hY] at h₄
        omega
      · rw [if_neg h] at hY hX
        rw [hX, hY] at h₄
        exact h₄.le.trans (ends_le_len Φ le_rfl)
    · change ends Φ 0 + (k + 1) = Z.1.unop.len + 1
      rw [if_pos h] at hY hX
      rwa [hX, ends_last, hY] at h₄
  have hvU : v ≫ lcutGammaFunctor.map U = g := by
    refine LM.Hom.ext (assHom_ext fun j => ?_)
    rw [fibre_comp hv, hU _ j.isLt.le, hU (j + 1) j.isLt, fibre_eq_extract hg', hg, h₂,
      extract_extract _ (by omega)]
  refine ⟨StructuredArrow.homMk U hvU, ?_, fun u hu => ?_⟩
  · refine StructuredArrow.hom_ext _ _ (Eq.trans ?_ hΦ.symm)
    refine hom_ext fun i hi => ?_
    have hi' : i ≤ (lcutGammaFunctor.obj X).n := by
      have : i ≤ X.1.unop.len := hi
      omega
    have h := hθ i hi'
    change ends (U ≫ θ) i = _
    rw [ends_comp, h, hU, h₃ i hi']
    exact her' ▸ he hi'
  · obtain ⟨V, hV⟩ : ∃ V : Z ⟶ Y, u.right = V := ⟨_, rfl⟩
    refine StructuredArrow.hom_ext _ _ (hV.trans ?_)
    have hV' : V ≫ θ = Φ := by
      rw [← hV, ← hΦ, ← hu]
      rfl
    have hvV : v ≫ lcutGammaFunctor.map V = g := hV ▸ StructuredArrow.w u
    have h₀ : ends V 0 = ends Φ 0 := by
      rw [← hV', ends_comp, hθ 0 (Nat.zero_le _), he₀]
    have h := ends_eq_add hv (hvV.symm ▸ hg')
    refine hom_ext fun j hj => ?_
    have hj' : j ≤ (lcutGammaFunctor.obj Y).n := by
      have : j ≤ k := hj
      omega
    exact (h j hj').trans ((congrArg (· + j) h₀).trans (hU j hj').symm)

/-- Every map from `s` to the diagram of a left module is an inert map followed by a map of the
diagram. -/
theorem exists_inert_comp_map_eq {X : SimplexCategoryᵒᵖ × Fin 2} (f : s ⟶ lcutGammaFunctor.obj X) :
    ∃ (Y : SimplexCategoryᵒᵖ × Fin 2) (g : s ⟶ lcutGammaFunctor.obj Y) (θ : Y ⟶ X),
      FinPointed.inert (LM.Hom.toAss g).toFinPointed ∧ g ≫ lcutGammaFunctor.map θ = f := by
  obtain ⟨y, θ, hy, -⟩ := exists_coreflection (StructuredArrow.mk f)
  exact ⟨y.right, y.hom, θ.right, hy, StructuredArrow.w θ⟩

variable (s) in
/-- The inert maps from `s` to the diagram of a left module, with all maps between them. -/
abbrev InertArrows : Type := (IsInertArrow (s := s)).FullSubcategory

variable (s) in
/-- The inclusion of the inert maps has a right adjoint. -/
theorem isLeftAdjoint_ι : (IsInertArrow (s := s)).ι.IsLeftAdjoint := by
  have : ∀ x, HasTerminal (CostructuredArrow (IsInertArrow (s := s)).ι x) := fun x => by
    obtain ⟨y, θ, hy, h⟩ := exists_coreflection x
    choose u hu hu' using h
    refine IsTerminal.hasTerminal (X := CostructuredArrow.mk (Y := (⟨y, hy⟩ : InertArrows s))
      (S := (IsInertArrow (s := s)).ι) θ) (IsTerminal.ofUniqueHom
        (fun z => CostructuredArrow.homMk (ObjectProperty.homMk (u _ z.left.property z.hom))
          (hu _ z.left.property z.hom)) fun z v => ?_)
    exact CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
      (hu' _ z.left.property z.hom _ (CostructuredArrow.w v)))
  exact isLeftAdjoint_of_costructuredArrowTerminals _

end InfinityCat.CutArrows

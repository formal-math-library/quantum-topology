/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.KanExtension.SplitLegs
import Canon.Lemmas.InfinityCat.LMLinear.CutCoreflection

/-!
# The letters of an inert arrow to the diagram of a left module

Let `s` be an object of the category of operators of left modules.  The inert maps from `s` to the
values of `lcutGammaFunctor` with one element are the letters of `s`.  An inert map to any value has
exactly one map to each letter of its word and no map to the other letters, so its letters are its
legs.

## Main definitions and results

* `InfinityCat.CutArrows.IsLetter`, `InfinityCat.CutArrows.letter`
* `InfinityCat.CutArrows.exists_areLegs`: the maps to its letters are the legs of an inert arrow.
* `InfinityCat.CutArrows.isEquivalence_letters`: the letters are a discrete category.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace InfinityCat.CutArrows

variable {s : LM}

/-- Into an inert arrow that is not empty there is at most one map from an inert arrow. -/
theorem hom_eq_of_isInertArrow {x y : StructuredArrow s lcutGammaFunctor} (hx : IsInertArrow x)
    (hy : IsInertArrow y) (hn : 0 < (lcutGammaFunctor.obj y.right).n) (f g : x ⟶ y) : f = g := by
  have hx' := (isInertArrow_iff x).1 hx
  have hy' := (isInertArrow_iff y).1 hy
  obtain ⟨l, hl⟩ := hy' ⟨0, hn⟩
  have key : ∀ f : x ⟶ y, (word (LM.Hom.toAss x.hom))[ends f.right 0]? = some l ∧
      ∀ j ≤ (lcutGammaFunctor.obj y.right).n, ends f.right j = ends f.right 0 + j := fun f => by
    have hf := StructuredArrow.w f
    have h := ends_eq_add hx' (Φ := f.right) (hf.symm ▸ hy')
    refine ⟨?_, h⟩
    rw [← hf, fibre_comp hx'] at hl
    have h₁ := h 1 hn
    have h₂ := congrArg (fun L => L[0]?) hl
    simp only [List.extract, zero_add, h₁, Nat.add_sub_cancel_left] at h₂
    simpa using h₂
  have h₀ : ends f.right 0 = ends g.right 0 := by
    refine (List.getElem?_inj ?_ (nodup_word _)).1 ((key f).1.trans (key g).1.symm)
    exact (List.getElem?_eq_some_iff.1 (key f).1).1
  refine StructuredArrow.hom_ext _ _ (hom_ext fun j hj => ?_)
  have hj' : j ≤ (lcutGammaFunctor.obj y.right).n := by
    have := length_obj y.right
    omega
  rw [(key f).2 j hj', (key g).2 j hj', h₀]

/-- An inert arrow maps to the letters of its word. -/
theorem exists_hom_letter {x y : StructuredArrow s lcutGammaFunctor} (hx : IsInertArrow x)
    (hn : (lcutGammaFunctor.obj y.right).n = 1) {i : Fin (lcutGammaFunctor.obj x.right).n}
    {k : Fin (lcutGammaFunctor.obj y.right).n} {l : Fin s.n}
    (hi : (LM.Hom.toAss x.hom).fibre i = [l]) (hk : (LM.Hom.toAss y.hom).fibre k = [l]) :
    ∃ f : x ⟶ y, ∀ j, (LM.Hom.toAss (lcutGammaFunctor.map f.right)).fibre j = [i] := by
  have hx' := (isInertArrow_iff x).1 hx
  have hX := length_obj x.right
  have hY := length_obj y.right
  have hc := (col_eq_m_iff x.right i).symm.trans
    ((iff_of_eq (congrArg (· = LM.Color.m)
      ((col_eq_of_fibre x.hom hi).symm.trans (col_eq_of_fibre y.hom hk)))).trans
      (col_eq_m_iff y.right k))
  have hi' := i.isLt
  have hk' := k.isLt
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : x.right ⟶ y.right,
      ∀ j ≤ (lcutGammaFunctor.obj y.right).n, ends Φ j = i + j := by
    by_cases h : y.right.2 = 0
    · rw [if_pos h] at hY
      obtain ⟨h₁, h₂⟩ := hc.2 ⟨h, by omega⟩
      exact exists_hom (h₁.trans h.symm).le (fun a b h => Nat.add_le_add_left h _) (by omega)
        fun _ => by omega
    · rw [if_neg h] at hY
      have h₀ : x.right.2 = 0 → (i : ℕ) ≠ x.right.1.unop.len := fun h' h'' => h (hc.1 ⟨h', h''⟩).1
      refine exists_hom (by omega) (fun a b h => Nat.add_le_add_left h _) ?_ fun h' => absurd h' h
      split_ifs at hX with h'
      · have := h₀ h'
        omega
      · omega
  have hj : ∀ j : Fin (lcutGammaFunctor.obj y.right).n, ends Φ j = i ∧ ends Φ (j + 1) = i + 1 :=
    fun j => by
      have := j.isLt
      rw [hΦ _ this.le, hΦ (j + 1) this]
      omega
  refine ⟨StructuredArrow.homMk Φ (LM.Hom.ext (assHom_ext fun j => ?_)), fun j => ?_⟩
  · rw [fibre_comp hx', (hj j).1, (hj j).2, ← fibre_eq_extract hx', hi, ← hk]
    exact congrArg _ (Fin.ext (by omega))
  · refine List.map_injective_iff.2 Fin.val_injective ((fibre_map_val Φ j).trans ?_)
    rw [(hj j).1, (hj j).2, Nat.add_sub_cancel_left]
    rfl

/-- The letters of an object under an inert arrow occur in its word. -/
theorem exists_fibre_eq_of_hom {x y : StructuredArrow s lcutGammaFunctor} (hx : IsInertArrow x)
    (f : x ⟶ y) {k : Fin (lcutGammaFunctor.obj y.right).n} {l : Fin s.n}
    (hk : (LM.Hom.toAss y.hom).fibre k = [l]) : ∃ i, (LM.Hom.toAss x.hom).fibre i = [l] := by
  have h : l ∈ (LM.Hom.toAss (x.hom ≫ lcutGammaFunctor.map f.right)).fibre k := by
    rw [StructuredArrow.w, hk]
    exact List.mem_singleton_self l
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  obtain ⟨l', hl'⟩ := (isInertArrow_iff x).1 hx i
  rw [hl', List.mem_singleton] at hi
  exact ⟨i, hi ▸ hl'⟩

/-- The inert maps from `s` to a single algebra or module. -/
def IsLetter : ObjectProperty (InertArrows s) :=
  fun x => (lcutGammaFunctor.obj x.obj.right).n = 1

theorem IsLetter.pos {y : InertArrows s} (hy : IsLetter y) :
    0 < (lcutGammaFunctor.obj y.obj.right).n :=
  (show _ = _ from hy) ▸ one_pos

/-- Every element of `s` is a letter. -/
theorem exists_letter (l : Fin s.n) : ∃ y : InertArrows s, IsLetter y ∧
    ∀ k, (LM.Hom.toAss y.obj.hom).fibre k = [l] := by
  obtain ⟨Y, hY₁, hY⟩ : ∃ Y : SimplexCategoryᵒᵖ × Fin 2, (lcutGammaFunctor.obj Y).n = 1 ∧
      [s.col l] = (List.finRange (lcutGammaFunctor.obj Y).n).map (lcutGammaFunctor.obj Y).col := by
    cases h : s.col l
    · exact ⟨(op ⦋1⦌, 1), rfl, (map_col (op ⦋1⦌, 1)).symm⟩
    · exact ⟨(op ⦋0⦌, 0), rfl, (map_col (op ⦋0⦌, 0)).symm⟩
  obtain ⟨g, hg, hg'⟩ := exists_inert (List.nodup_singleton l) hY
  refine ⟨⟨StructuredArrow.mk g, (isInertArrow_iff _).2 hg'⟩, hY₁, fun k => ?_⟩
  have h := fibre_eq_extract hg' k
  have hk : (k : ℕ) = 0 := by
    have : (k : ℕ) < (lcutGammaFunctor.obj Y).n := k.isLt
    omega
  rw [hg, hk] at h
  exact h

/-- The inert map from `s` to a single one of its elements. -/
def letter (l : Fin s.n) : InertArrows s := (exists_letter l).choose

theorem isLetter_letter (l : Fin s.n) : IsLetter (letter l) := (exists_letter l).choose_spec.1

theorem fibre_letter (l : Fin s.n) (k : Fin (lcutGammaFunctor.obj (letter l).obj.right).n) :
    (LM.Hom.toAss (letter l).obj.hom).fibre k = [l] :=
  (exists_letter l).choose_spec.2 k

theorem IsLetter.hom_eq {x y : InertArrows s} (hy : IsLetter y) (f g : x ⟶ y) : f = g :=
  ObjectProperty.hom_ext _ (hom_eq_of_isInertArrow x.property y.property hy.pos _ _)

/-- A letter maps only to itself. -/
theorem IsLetter.fibre_eq {y : InertArrows s} {l : Fin s.n} (f : letter l ⟶ y)
    (k : Fin (lcutGammaFunctor.obj y.obj.right).n) : (LM.Hom.toAss y.obj.hom).fibre k = [l] := by
  obtain ⟨l', hl'⟩ := (isInertArrow_iff y.obj).1 y.property k
  obtain ⟨i, hi⟩ := exists_fibre_eq_of_hom (letter l).property f.hom hl'
  rw [hl', ← hi, fibre_letter]

open KanExtension in
/-- The legs of an inert arrow are the maps to the letters of its word. -/
theorem exists_areLegs (x : InertArrows s) :
    ∃ (l : Fin (lcutGammaFunctor.obj x.obj.right).n → Fin s.n) (a : ∀ i, x ⟶ letter (l i)),
      AreLegs IsLetter a ∧ ∀ i, (LM.Hom.toAss x.obj.hom).fibre i = [l i] ∧
        ∀ j, (LM.Hom.toAss (lcutGammaFunctor.map (a i).hom.right)).fibre j = [i] := by
  choose l hl using (isInertArrow_iff x.obj).1 x.property
  have ha := fun i => exists_hom_letter x.property (isLetter_letter (l i)) (hl i)
    (fibre_letter (l i) ⟨0, (isLetter_letter (l i)).pos⟩)
  choose a ha using ha
  refine ⟨l, fun i => ⟨a i⟩, ⟨fun i => isLetter_letter _, fun {y} hy f => ?_⟩,
    fun i => ⟨hl i, ha i⟩⟩
  let k : Fin (lcutGammaFunctor.obj y.obj.right).n := ⟨0, hy.pos⟩
  obtain ⟨l', hl'⟩ := (isInertArrow_iff y.obj).1 y.property k
  obtain ⟨i, hi⟩ := exists_fibre_eq_of_hom x.property f.hom hl'
  obtain rfl : l i = l' := List.singleton_injective ((hl i).symm.trans hi)
  obtain ⟨b, -⟩ := exists_hom_letter (letter (l i)).property hy (fibre_letter (l i)
    ⟨0, (isLetter_letter (l i)).pos⟩) hl'
  refine ⟨⟨i, ⟨b⟩⟩, hy.hom_eq _ _, ?_⟩
  rintro ⟨j, b'⟩ -
  have hij : l i = l j := List.singleton_injective (hl'.symm.trans (IsLetter.fibre_eq b' k))
  obtain rfl : j = i := eq_of_fibre_eq _ ((hl j).trans (congrArg (fun l => [l]) hij.symm)) (hl i)
  exact congrArg (Sigma.mk j) (hy.hom_eq _ _)

variable (s) in
/-- The letters of `s`, numbered. -/
def letters : Discrete (Fin s.n) ⥤ (IsLetter (s := s)).FullSubcategory :=
  Discrete.functor fun l => ⟨letter l, isLetter_letter l⟩

variable (s) in
/-- The letters of `s` are a discrete category. -/
theorem isEquivalence_letters : (letters s).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {l l'} f => by
    have h := (fibre_letter l'.as ⟨0, (isLetter_letter l'.as).pos⟩).symm.trans
      (IsLetter.fibre_eq f.hom _)
    obtain rfl : l' = l := Discrete.ext (List.singleton_injective h)
    exact ⟨𝟙 _, ObjectProperty.hom_ext _ ((isLetter_letter l'.as).hom_eq _ _)⟩⟩
  essSurj := ⟨fun y => by
    let k : Fin (lcutGammaFunctor.obj y.obj.obj.right).n := ⟨0, y.property.pos⟩
    obtain ⟨l, hl⟩ := (isInertArrow_iff y.obj.obj).1 y.obj.property k
    obtain ⟨f, -⟩ := exists_hom_letter (letter l).property y.property
      (fibre_letter l ⟨0, (isLetter_letter l).pos⟩) hl
    obtain ⟨g, -⟩ := exists_hom_letter y.obj.property (isLetter_letter l) hl
      (fibre_letter l ⟨0, (isLetter_letter l).pos⟩)
    exact ⟨⟨l⟩, ⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, ObjectProperty.hom_ext _ ((isLetter_letter l).hom_eq _ _),
      ObjectProperty.hom_ext _ (y.property.hom_eq _ _)⟩⟩⟩

end InfinityCat.CutArrows

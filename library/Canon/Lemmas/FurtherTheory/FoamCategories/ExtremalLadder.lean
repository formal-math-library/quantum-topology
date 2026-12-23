/-
Ladders at a strand with the top label.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.LayerWebs
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Comparison.LayerLadders

/-!
# Ladders at a strand labelled `n`

Words of divided powers that are isomorphic without unbounded weights have isomorphic webs of
foams.  So a rung that takes a strand labelled `n` past its neighbour is undone by the opposite
rung.

## Main results

* `FurtherTheory.ThickWebs.nonempty_web_iso_of_labelsIso`: the webs of isomorphic words.
* `FurtherTheory.ThickWebs.nonempty_topLadder_iso`: the ladder of the two rungs at a strand
  labelled `n` is isomorphic to the identity web.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
  FoamCat.FoamTwoCategory

namespace FurtherTheory.ThickWebs

variable {k : Type u} {n : ℕ}

section Ring

variable [CommRing k]

/-- Webs that are isomorphic as formal sums are isomorphic. -/
theorem nonempty_iso_of_oneSum {a b : NFoam k n} {f g : underObj a ⟶ underObj b} {s t : ℤ}
    (e : (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b) ≅ Shifted.oneSum (Shifted.Hom.mk g t)) :
    Nonempty (f ≅ g) :=
  ⟨{ hom := (e.hom PUnit.unit PUnit.unit).1
     inv := (e.inv PUnit.unit PUnit.unit).1
     hom_inv_id := (comp_apply_oneSum _ _ _ _).symm.trans
       ((congrArg Subtype.val (congrFun₂ e.hom_inv_id PUnit.unit PUnit.unit)).trans
         (oneSum_id_apply _ _ _))
     inv_hom_id := (comp_apply_oneSum _ _ _ _).symm.trans
       ((congrArg Subtype.val (congrFun₂ e.inv_hom_id PUnit.unit PUnit.unit)).trans
         (oneSum_id_apply _ _ _)) }⟩

/-- An isomorphism of webs does not see the labels `0`. -/
theorem nonempty_web_iso_congr {v : Bool} {x x' y y' : FoamTwoCategory k n v} {w w' : List WebStep}
    (hx : eraseObject (label x') = eraseObject (label x))
    (hy : eraseObject (label y) = eraseObject (label y'))
    (h : wordAct (webAct n) w (eraseObject (label x)) = eraseObject (label y))
    (h' : wordAct (webAct n) w' (eraseObject (label x)) = eraseObject (label y))
    (e : (web w h : x ⟶ y) ≅ web w' h') :
    Nonempty ((web w (by rw [hx, h, hy]) : x' ⟶ y') ≅ web w' (by rw [hx, h', hy])) := by
  have key (w₁ : List WebStep) (h₁ : wordAct (webAct n) w₁ (eraseObject (label x)) = _) :
      (web [] hx : x' ⟶ x) ≫ (web w₁ h₁ : x ⟶ y) ≫ (web [] hy : y ⟶ y') =
        web w₁ (by rw [hx, h₁, hy]) :=
    word_injective (List.append_nil w₁)
  exact ⟨eqToIso (key w h).symm ≪≫ whiskerLeftIso _ (whiskerRightIso e _) ≪≫ eqToIso (key w' h')⟩

end Ring

variable [Field k]

/-- **Isomorphic words have isomorphic webs.** -/
theorem nonempty_web_iso_of_labelsIso {w w' : List (ℤˣ × ℕ × ℕ)} {l l' : List ℕ}
    (hle : ∀ c ∈ l, c ≤ n) (h : wordLabels n w l = some l') (h' : wordLabels n w' l = some l')
    (e : LabelsIso k n l.length l w w') {x y : NFoamDiagrams k n}
    (hx : eraseObject (label x) = some (eraseZeros l))
    (hy : eraseObject (label y) = some (eraseZeros l')) :
    ∃ H H', Nonempty ((web (thickWord (nodeWord l.length w) (labelsWeight _ l)) H : x ⟶ y) ≅
      web (thickWord (nodeWord l.length w') (labelsWeight _ l)) H') := by
  have hΦ := (FoamBaseChange.respectsRelations (n := n) (m := l.length) k).isFoamation
  have hw := (weight_of_wordLabels rfl h).1.symm
  have hw' := (weight_of_wordLabels rfl h').1.symm
  obtain ⟨a₁, ⟨i⟩⟩ := leadsTo_and_nonempty_iso hΦ rfl hle h rfl hw
  obtain ⟨a₂, ⟨j⟩⟩ := leadsTo_and_nonempty_iso hΦ rfl hle h' rfl hw'
  obtain ⟨f⟩ := hΦ.nonempty_iso_of_killed (e.nonempty_iso hw hw')
  have g := (Idempotents.toKaroubi _).preimageIso (i.symm ≪≫ f ≪≫ j)
  rw [webSum_of_leadsTo 0 a₁, webSum_of_leadsTo 0 a₂] at g
  obtain ⟨g'⟩ := nonempty_iso_of_oneSum g
  have key {l₁ : List ℕ} (hl : l₁.length = l.length) (hb : IsBounded n (labelsWeight l.length l₁)) :
      eraseObject (label (underObj ((FoamBaseChange.respectsRelations (n := n) (m := l.length)
        k).toPseudofunctor.obj (glWeight k (labelsWeight l.length l₁))))) =
          some (eraseZeros l₁) := by
    rw [hΦ.obj_weight]
    refine (eraseObject_foamObj n k _).trans ?_
    rw [if_pos hb, labels_labelsWeight hl]
  obtain ⟨hb, -⟩ := wordBounded_nodeWord (M := n) le_rfl rfl hle h
  have hb' : IsBounded n (labelsWeight l.length l') := by
    have := hb.target
    rwa [wordAct_plainWord, hw] at this
  exact ⟨_, _, nonempty_web_iso_congr (hx.trans (key rfl hb.source).symm)
    ((key (weight_of_wordLabels rfl h).2 hb').trans hy.symm) _ _ g'⟩

/-- **The ladder at a strand labelled `n`.** The square of the rung that takes it past its
neighbour `c` and of the opposite rung is isomorphic to the identity web. -/
theorem nonempty_topLadder_iso {A B : List ℕ} {c : ℕ} (hc : c < n) {x : NFoamDiagrams k n}
    (hx : eraseObject (label x) = some (A ++ n :: c :: B)) :
    ∃ h, Nonempty ((web [.merge A.length, .split (A.length + 1) (n - c), .merge (A.length + 1),
      .split A.length c] h : x ⟶ x) ≅ 𝟙 x) := by
  obtain ⟨s, hs, e⟩ := Option.map_eq_some_iff.1 hx
  have hpos : eraseZeros (A ++ n :: c :: B) = A ++ n :: c :: B := by
    simp [← e, eraseZeros, List.filter_filter]
  have hle : ∀ y ∈ A ++ n :: c :: B, y ≠ 0 ∧ y ≤ n := fun y hy => by
    rw [← e, eraseZeros, List.mem_filter] at hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy.1
    exact ⟨by simpa using hy.2, by omega⟩
  have hc0 : c ≠ 0 := (hle c (by simp)).1
  have hA : eraseZeros A = A :=
    List.filter_eq_self.2 fun y hy => by simpa using (hle y (by simp [hy])).1
  have hAc : eraseZeros (A ++ [c]) = A ++ [c] := by
    rw [eraseZeros_append, hA, eraseZeros_cons hc0]
    rfl
  have h₁ : wordLabels n [transposeLetter A.length n c] (A ++ n :: c :: B) =
      some (A ++ c :: n :: B) := by
    simpa [wordLabels_cons] using rungLabels_transposeLetter A B n c le_rfl hc.le
  have h : wordLabels n [transposeLetter A.length c n, transposeLetter A.length n c]
      (A ++ n :: c :: B) = some (A ++ n :: c :: B) := by
    rw [wordLabels_cons, h₁]
    exact rungLabels_transposeLetter A B c n hc.le le_rfl
  obtain ⟨H, H', f⟩ := nonempty_web_iso_of_labelsIso (k := k) (fun y hy => (hle y hy).2) h rfl
    (labelsIso_transpose A B n c rfl hc.le (.inr (.inl rfl))) (x := x) (y := x)
    (by rw [hx, hpos]) (by rw [hx, hpos])
  have e₁ : transposeLetter A.length c n = (1, A.length, n - c) := by
    simp [transposeLetter, hc.not_ge]
  have e₂ : transposeLetter A.length n c = (-1, A.length, n - c) := by
    simp [transposeLetter, hc.le]
  have hW : thickWord (nodeWord (A ++ n :: c :: B).length
      [transposeLetter A.length c n, transposeLetter A.length n c])
      (labelsWeight _ (A ++ n :: c :: B)) =
        [.merge A.length, .split (A.length + 1) (n - c), .merge (A.length + 1),
          .split A.length c] := by
    refine (thickWord_nodeWord_append (u := [transposeLetter A.length c n]) rfl h₁).trans ?_
    rw [e₁, e₂, thickWord_letter_up A B c n _ (by simp), thickWord_letter_down A B n c _ rfl,
      Nat.sub_sub_self hc.le]
    simp [eRung, fRung, mergeWord, splitWord, hA, hAc, hc0, Nat.sub_ne_zero_of_lt hc]
  refine ⟨hW ▸ H, ?_⟩
  simp only [hW] at f
  exact f

end FurtherTheory.ThickWebs

end

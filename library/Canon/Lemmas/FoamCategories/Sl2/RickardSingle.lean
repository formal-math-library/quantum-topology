/-
Rickard complexes at a node without two uprights labelled `1` are single ladders.
-/
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Canon.Lemmas.FoamCategories.Sl2.RickardObjects
import Canon.Lemmas.FoamCategories.Sl2.RickardTerms
import Canon.Lemmas.FurtherNotions.Foamation.FoamationValues

/-!
# Complexes with a single ladder

The complex of a divided power is its ladder in degree `0`. Where the two uprights of a node are not
both labelled `1`, so is the complex of a Rickard complex: the rung that exchanges the labels, or no
rung if they are equal.

* `FoamCat.Sl2.nonempty_foamation_dividedPower`: a divided power goes to its rung.
* `FurtherTheory.SkewHowe.nonempty_rung_iso`: the complex of a divided power.
* `FoamCat.Sl2.nonempty_rickard_zero`: the term of degree `0` of a Rickard complex.
* `FoamCat.Sl2.nonempty_crossing_iso_single`: the complex of a crossing.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m N : ℕ} {lam mu : Fin (m - 1) → ℤ} {ℓ : Labels m}

/-- The shift by `0` changes no sum of ladders. -/
theorem nonempty_shift_zero {a b : Foam m} (F : a ⟶ b) :
    Nonempty ((Foam.shift a b 0).obj F ≅ F) :=
  ⟨reindexIso (C := Shifted.Hom (B := FoamDiagrams m) _ _) (Equiv.refl _) fun _ =>
    Shifted.Hom.ext rfl (add_zero _)⟩

/-- **A divided power goes to the ladder with its rung.** -/
theorem nonempty_foamation_dividedPower {e : ℤˣ} {i : Fin (m - 1)} {r : ℕ}
    (hw : lam + QuantumGroup.Udot.wtDiv (slRoot m) [(e, i, r)] = mu) (l : Rung m)
    (hl : l.step = (e, i.rev)) (hr : l.label = r)
    (h : wordAct Rung.act [l] (ofWeight N (lam ∘ Fin.rev)) = ofWeight N (mu ∘ Fin.rev))
    (hmu : ofWeight N (mu ∘ Fin.rev) ≠ none) :
    Nonempty ((foamation N).1.map (UdotSl.dividedPower [(e, i, r)] lam mu hw) ≅
      Foam.web [l] 0 h) := by
  subst hr
  have hΦ := isSkewHowe_foamation (m := m) N
  obtain ⟨-, κ, -⟩ := hΦ.dividedPower e i l hl lam mu hw 0
  obtain ⟨α⟩ := hΦ.shift_comm lam mu 0
  obtain ⟨β⟩ := nonempty_shift_zero
    ((foamation N).1.map (UdotSl.dividedPower [(e, i, l.label)] lam mu hw))
  have e : Foam.ladderSum (Foam.obj m (ofWeight N (lam ∘ Fin.rev)))
      (Foam.obj m (ofWeight N (mu ∘ Fin.rev))) [l] 0 = Foam.web [l] 0 h := dif_pos ⟨h, hmu⟩
  exact ⟨β.symm ≪≫ (α.app _).symm ≪≫ κ ≪≫ eqToIso e⟩

/-- The empty word goes to the identity ladder. -/
theorem nonempty_foamation_nil (hp : lam = mu)
    (h : wordAct Rung.act [] (ofWeight N (lam ∘ Fin.rev)) = ofWeight N (mu ∘ Fin.rev)) :
    Nonempty ((foamation N).1.map (wordObj lam mu [] hp 0) ≅ Foam.web [] 0 h) := by
  subst hp
  exact ⟨(foamation N).1.mapId (UdotSl.obj m lam)⟩

/-- What goes to a ladder goes to this ladder at parameter zero. -/
theorem nonempty_imageZero_web {x y : Option (Labels m)} (hx : ofWeight N (lam ∘ Fin.rev) = x)
    (hy : ofWeight N (mu ∘ Fin.rev) = y) {w : List (Rung m)} {t : ℤ}
    (h : wordAct Rung.act w x = y) (X : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
    (hX : ∀ h', Nonempty ((foamation N).1.map X ≅
      (Foam.web w t h' : Foam.obj m (ofWeight N (lam ∘ Fin.rev)) ⟶
        Foam.obj m (ofWeight N (mu ∘ Fin.rev))))) :
    Nonempty ((imageZero N lam mu hx hy).obj X ≅ FoamZero.web w t h) := by
  subst hx hy
  obtain ⟨e⟩ := hX h
  exact ⟨((Foam.toZero m).mapFunctor _ _).mapIso e⟩

/-- The rung of label the difference of the labels, from the larger one. -/
theorem exists_rung_swap (ℓ : Labels m) (i : Fin (m - 1)) (e : ℤˣ)
    (he : (e : ℤ) * (upStep i).gap ℓ < 0) :
    ∃ l : Rung m, l.step = (e, i) ∧ l.label = ((upStep i).gap ℓ).natAbs ∧
      l.act (some ℓ) = some (ℓ ∘ Equiv.swap (upStep i).left (upStep i).right) := by
  set a : Step m := (e, i)
  have hg := gap_upStep i ℓ
  obtain ⟨q₁, q₂, q₃, q₄⟩ := labels_ends i ℓ
  have hd : (ℓ a.source : ℕ) = ℓ a.target + ((upStep i).gap ℓ).natAbs := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp [a, q₁, q₂, q₃, q₄] at he ⊢ <;> omega
  have hs := (ℓ a.source).isLt
  obtain ⟨l, hl, hr⟩ : ∃ l : Rung m, l.step = a ∧ l.label = ((upStep i).gap ℓ).natAbs := by
    have : ((upStep i).gap ℓ).natAbs = 1 ∨ ((upStep i).gap ℓ).natAbs = 2 := by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp at he <;> omega
    rcases this with h | h
    · exact ⟨.single a, rfl, h.symm⟩
    · exact ⟨.double a, rfl, h.symm⟩
  refine ⟨l, hl, hr, ?_⟩
  rw [Rung.act, dif_pos (by rw [hl, hr]; omega)]
  simp only [hl, hr]
  congr 1
  funext j
  have hlr : (upStep i).left = a.left ∧ (upStep i).right = a.right := ⟨rfl, rfl⟩
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp only [Function.update_apply, Function.comp_apply, Equiv.swap_apply_def, hlr.1, hlr.2,
      a, Step.source, Step.target, if_true, if_false,
      show ¬((-1 : ℤˣ) = 1) by decide] at hd ⊢ <;>
    split_ifs <;>
    first
    | rfl
    | (apply Fin.ext; simp_all [Fin.ext_iff, Step.left, Step.right])

/-- The term of degree `0` of a Rickard complex is one divided power. -/
theorem exists_rickardStep_zero (a : ℤˣ × Fin (m - 1)) :
    ∃ (e : ℤˣ) (he : lam + QuantumGroup.Udot.wtDiv (slRoot m)
        [(e, a.2, (slCoroot m a.2 lam).natAbs)] = lam - slCoroot m a.2 lam • slRoot m a.2),
      (slCoroot m a.2 lam ≠ 0 → (e : ℤ) * slCoroot m a.2 lam < 0) ∧
      (rickardStep a lam).X 0 =
        UdotSl.dividedPower [(e, a.2, (slCoroot m a.2 lam).natAbs)] lam _ he := by
  obtain ⟨d, i⟩ := a
  rcases Int.units_eq_one_or d with rfl | rfl
  · have hab := rickardSign_mul (slCoroot m i lam) 0
    refine ⟨rickardSign (slCoroot m i lam), ?_, fun hne => ?_, ?_⟩
    · have := add_wtDiv_twoBlock (slRoot m) (slCoroot m) hab
      simpa [twoBlock, QuantumGroup.Udot.wtDiv] using this
    · unfold rickardSign
      split_ifs with hs <;> simp at hne ⊢ <;> omega
    · rw [show rickardStep (1, i) lam = _ from if_pos rfl]
      exact blocksObj_eq_dividedPower _ _ (by simpa using hab) _
  · have hab := rickardInvSign_mul (slCoroot m i lam) 0
    refine ⟨-rickardInvSign (slCoroot m i lam), ?_, fun hne => ?_, ?_⟩
    · have := add_wtDiv_twoBlock (slRoot m) (slCoroot m) hab
      simpa [twoBlock, QuantumGroup.Udot.wtDiv] using this
    · unfold rickardInvSign
      split_ifs with hs <;> simp at hne ⊢ <;> omega
    · rw [show rickardStep (-1, i) lam = _ from if_neg (by simp)]
      exact blocksObj_eq_dividedPower' _ _ hab _

/-- **The term of degree `0` of a crossing is a ladder**: no rung if the two labels are equal and one
rung otherwise. -/
theorem nonempty_rickard_zero (a : Step m) {ℓ' : Labels m}
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') :
    ∃ (w : List (Rung m)) (hw : wordAct Rung.act w (some ℓ) = some ℓ'),
      w.length ≤ 1 ∧ (∀ l ∈ w, l.step.2 = a.2) ∧
      Nonempty ((imageZero (total ℓ) (weight ℓ) ((Letter.crossing a).weightAct (weight ℓ))
        (ofWeight_weight rfl) (Letter.ofWeight_weightAct (.crossing a) rfl h)).obj
          ((rickardStep (a.1, a.node) (weight ℓ)).X 0) ≅ FoamZero.web w 0 hw) := by
  have hℓ := ofWeight_weight (ℓ := ℓ) rfl
  have hy := Letter.ofWeight_weightAct (.crossing a) rfl h
  have hg := slCoroot_eq_gap hℓ a
  obtain ⟨e, hen, he, hX⟩ := exists_rickardStep_zero (lam := weight ℓ) (a.1, a.node)
  rw [hX]
  by_cases h0 : slCoroot m a.node (weight ℓ) = 0
  · have hp : weight ℓ = (Letter.crossing a).weightAct (weight ℓ) := by
      simp [Letter.weightAct, h0]
    have hw : wordAct Rung.act [] (some ℓ) = some ℓ' := by rw [wordAct_nil, ← hℓ, ← hy, ← hp]
    refine ⟨[], hw, by simp, by simp, nonempty_imageZero_web _ _ hw _ fun h' => ?_⟩
    rw [dividedPower_eq_nil e hen (by simp [h0]) hp]
    exact nonempty_foamation_nil hp h'
  · obtain ⟨l, hl, hr, hact⟩ := exists_rung_swap ℓ a.2 e (by rw [← hg]; exact he h0)
    have hw : wordAct Rung.act [l] (some ℓ) = some ℓ' := hact.trans h
    exact ⟨[l], hw, le_rfl, by simp [hl], nonempty_imageZero_web _ _ hw _ fun h' =>
      nonempty_foamation_dividedPower hen l (by simp [hl]) (by rw [hr, hg]) h'
        (hy.trans_ne (Option.some_ne_none _))⟩

/-- **Without two uprights labelled `1` the complex of a crossing is a single ladder.** -/
theorem nonempty_crossing_iso_single (a : Step m) {ℓ ℓ' : Labels m}
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') (hnot : ¬BothOne ℓ a.2)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ'))] :
    ∃ (w : List (Rung m)) (hw : wordAct Rung.act w (some ℓ) = some ℓ'),
      w.length ≤ 1 ∧ (∀ l ∈ w, l.step.2 = a.2) ∧
      Nonempty ((Letter.complex (.crossing a) h) ≅
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web w 0 hw)) := by
  obtain ⟨w, hw, hlen, hnode, ⟨e⟩⟩ := nonempty_rickard_zero a h
  refine ⟨w, hw, hlen, hnode, ?_⟩
  rw [Letter.complex]
  exact nonempty_iso_single_of_isZero _ 0 e fun p hp =>
    isZero_imageZero_rickard a (ofWeight_weight rfl) (ofWeight_weight rfl)
      (Letter.ofWeight_weightAct (.crossing a) rfl h) p hp fun _ => hnot

end FoamCat.Sl2

open FoamCat.Sl2 in
/-- **The complex of a divided power is its ladder in degree `0`.** -/
theorem FurtherTheory.SkewHowe.nonempty_rung_iso {m : ℕ} {ℓ ℓ' : Labels m} (l : Rung m)
    (h : (Letter.rung l).act (some ℓ) = some ℓ')
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ'))] :
    Nonempty (Letter.complex (.rung l) h ≅
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (FoamZero.web [l] 0 (show wordAct Rung.act [l] (some ℓ) = some ℓ' from h))) := by
  have hy := Letter.ofWeight_weightAct (.rung l) rfl h
  obtain ⟨e⟩ := nonempty_imageZero_web (ofWeight_weight rfl) hy (w := [l]) (t := 0) h
    (UdotSl.dividedPower [(l.step.1, l.step.node, l.label)] (weight ℓ) _ rfl) fun h' =>
      nonempty_foamation_dividedPower rfl l (by simp) rfl h' (hy.trans_ne (Option.some_ne_none _))
  exact ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e⟩

/-
Slides at two segments of which the later may follow the earlier.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigSquares

/-!
# Two slides

Two slides of configurations commute up to a unit, whether their layers are apart, one or next to
each other, when no window shows a circle and the first segment does not follow the second.  If
the second follows the first, the word that the first slide puts there is cut off.

## Main results

* `FoamCat.IsWindowChange.eqUpToUnit_slides`: the square.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {ν : Bool → Bool → ℕ × ℕ → ℕ}
  {W : Bool → Bool → ℕ × ℕ → List PlanarPiece} {q : Bool → Bool → ℕ → ℤ} {b : ℕ}
  {j j' t t' : ℕ} {σ σ' : Segment r}
  {hS : ∀ a c, towerAfter u.length
    (stateTower ls base (ν a c) (configPieces u ls base (ν a c) (W a c)) (q a c)) = b}
  {f₁ : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS true false)}
  {f₂ : towerArrow k u.length _ (hS true false) ⟶ towerArrow k u.length _ (hS true true)}
  {e₂ : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS false true)}
  {e₁ : towerArrow k u.length _ (hS false true) ⟶ towerArrow k u.length _ (hS true true)}

/-- **Two slides commute up to a unit**, also at segments of which the second follows the first if
the first puts the word `cu` between them. -/
theorem IsWindowChange.eqUpToUnit_slides
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1)
    (L : ∀ c, IsWindowChange u ls base (j, t) σ (ν false c) (ν true c) (W false c) (W true c)
      (q false c) (q true c))
    (R : ∀ a, IsWindowChange u ls base (j', t') σ' (ν a false) (ν a true) (W a false) (W a true)
      (q a false) (q a true))
    (hne : (j, t) ≠ (j', t')) (hdown : σ.tail ≠ σ'.head) {cu : List PlanarPiece}
    (hcut : σ.head = σ'.tail → Fits (ν true false (j, t)) cu ∧
      wordAfter (ν true false (j, t)) cu = ν false false (j, t) ∧ wordCrossings cu = 0 ∧
      (∀ c, WordMove (ν true false (j, t)) (W true c σ.head) (cu ++ W false c σ.head)) ∧
      WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W true false σ.tail ++ cu) (W false false σ.tail))
    (sL : ∀ c, q false c j + q false c (j + 1) = q true c j + q true c (j + 1))
    (sR : ∀ a, q a false j' + q a false (j' + 1) = q a true j' + q a true (j' + 1))
    (mL : ∀ c, WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false c) j)
        (aboveMultiplicities u ls base (ν false c) (j + 1)) σ)
      (W true c σ.tail ++ W true c σ.head) (W false c σ.tail ++ W false c σ.head))
    (mR : ∀ a, WordMove (startMultiplicity j' (belowMultiplicities u ls base (ν a false) j')
        (aboveMultiplicities u ls base (ν a false) (j' + 1)) σ')
      (W a true σ'.tail ++ W a true σ'.head) (W a false σ'.tail ++ W a false σ'.head))
    (free : ∀ a c J l, ls[J]? = some l → J = j ∨ J = j' →
      ∀ p ∈ layerThrough l (configPieces u ls base (ν a c) (W a c) J)
        (configPieces u ls base (ν a c) (W a c) (J + 1)), IsCapsCups p.1 p.2)
    (h₁ : IsStageMove (2 * j) _ _ (hS false false) (hS true false) f₁)
    (h₂ : IsStageMove (2 * j') _ _ (hS true false) (hS true true) f₂)
    (k₂ : IsStageMove (2 * j') _ _ (hS false false) (hS false true) e₂)
    (k₁ : IsStageMove (2 * j) _ _ (hS false true) (hS true true) e₁) :
    EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) := by
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (L false).segment
  obtain ⟨l', hl', -⟩ := segmentAt_eq_some.1 (R false).segment
  simp only at hl hl'
  have dL : ∀ c, q false c j + q false c (j + 1) = q true c j + q true c (j + 1) + ((0 : ℕ) : ℤ) :=
    fun c => by rw [sL c, Nat.cast_zero, add_zero]
  have dR : ∀ a, q a false j' + q a false (j' + 1) =
      q a true j' + q a true (j' + 1) + ((0 : ℕ) : ℤ) :=
    fun a => by rw [sR a, Nat.cast_zero, add_zero]
  have fL := fun c => free false c j l hl (Or.inl rfl)
  have fR := fun a => free a false j' l' hl' (Or.inr rfl)
  have movesL := fun c {F} (hF : IsSplitMove (k := k) (2 * j) (hS := hS false c)
      (hS' := hS true c) F) =>
    (L c).isStageMove hp hl hbase (mL c) .refl (dL c) (fL c) hF
  have movesR := fun a {F} (hF : IsSplitMove (k := k) (2 * j') (hS := hS a false)
      (hS' := hS a true) F) =>
    (R a).isStageMove hp hl' hbase (mR a) .refl (dR a) (fR a) hF
  have half : ∃ x, WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W true false σ.tail ++ if σ.head = σ'.tail then cu else W true false σ.head) x ∧
      CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head) x 0 := by
    by_cases hup : σ.head = σ'.tail
    · exact ⟨_, by simpa [hup] using (hcut hup).2.2.2.2, by simp [hup, CirclesIn.refl]⟩
    · exact ⟨_, by rw [if_neg hup]; exact mL false, by rw [if_neg hup]; exact .refl⟩
  by_cases hfar : j + 1 < j' ∨ j' + 1 < j
  · rcases hfar with hlt | hlt
    · exact IsWindowChange.eqUpToUnit_far hp hbase L R hlt hl hl' (mL false) .refl (dL false)
        (fL false) (mR false) .refl (dR false) (fR false) h₁ h₂ k₂ k₁
    · exact (IsWindowChange.eqUpToUnit_far (ν := fun c a => ν a c) (W := fun c a => W a c)
        (q := fun c a => q a c) (hS := fun c a => hS a c) hp hbase R L hlt hl' hl (mR false) .refl
        (dR false) (fR false) (mL false) .refl (dL false) (fL false) k₂ k₁ h₁ h₂).symm
  obtain ⟨F₁, hF₁⟩ := (L false).exists_isSplitMove (k := k) hp hl hbase (mL false) .refl (dL false)
    (Nat.zero_le _) (hS := hS false false) (hS' := hS true false)
  obtain ⟨F₂, hF₂⟩ := (R true).exists_isSplitMove (k := k) hp hl' hbase (mR true) .refl (dR true)
    (Nat.zero_le _) (hS := hS true false) (hS' := hS true true)
  obtain ⟨E₂, hE₂⟩ := (R false).exists_isSplitMove (k := k) hp hl' hbase (mR false) .refl (dR false)
    (Nat.zero_le _) (hS := hS false false) (hS' := hS false true)
  obtain ⟨E₁, hE₁⟩ := (L true).exists_isSplitMove (k := k) hp hl hbase (mL true) .refl (dL true)
    (Nat.zero_le _) (hS := hS false true) (hS' := hS true true)
  have finish : ∀ {F E}, IsSplitMove (k := k) (2 * j) (hS := hS false false)
      (hS' := hS true false) F → IsSplitMove (k := k) (2 * j') (hS := hS false false)
      (hS' := hS false true) E → EqUpToUnit k (F ≫ F₂) (E ≫ E₁) →
      EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) := fun {F E} hF hE h =>
    (((L false).eqUpToUnit_moves hp hl hbase (mL false) .refl (dL false) (fL false) h₁
      (movesL false hF)).comp ((R true).eqUpToUnit_moves hp hl' hbase (mR true) .refl (dR true)
        (fR true) h₂ (movesR true hF₂))).trans
      (h.trans (((R false).eqUpToUnit_moves hp hl' hbase (mR false) .refl (dR false) (fR false)
        (movesR false hE) k₂).comp ((L true).eqUpToUnit_moves hp hl hbase (mL true) .refl (dL true)
          (fL true) (movesL true hE₁) k₁)))
  by_cases hsame : j = j'
  · subst hsame
    obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
    obtain ⟨T, hc, hm⟩ := (L false).exists_circled_both hp (R true) (fun e => hne (by rw [e])) hl
      (mL false) .refl (mR true) .refl
    exact finish hF₁ hE₂ (IsWindowChange.eqUpToUnit_sameLayer (k := k) hbase L R hl hc hm
      (by rw [sL false, sR true]; simp) (fL false) hF₁ hF₂ hE₂ hE₁)
  obtain rfl | rfl : j' = j + 1 ∨ j = j' + 1 := by omega
  · have hsq : IsSplitSquare u ls base ν W j t t' σ σ' cu [] :=
      { config := fun a c => by
          cases a
          exacts [(L c).config, (L c).config']
        lower := (L false).segment
        upper := (R false).segment
        words_lower := fun c => (L c).words_eq
        words_upper := fun a => (R a).words_eq
        mult_lower := fun c => (L c).mult_eq
        mult_upper := fun a => (R a).mult_eq
        cut_up := fun e => ⟨(hcut e).1, (hcut e).2.1, (hcut e).2.2.1, (hcut e).2.2.2.1⟩
        cut_down := fun e => absurd e hdown }
    obtain ⟨F, E, hF, hE, he⟩ := hsq.exists_square (k := k) hp hbase L R hl hl' (Nat.zero_le _)
      (Nat.zero_le _) half
      ⟨_, by rw [if_neg (Ne.symm hdown)]; exact mR false, by
        rw [if_neg (Ne.symm hdown)]; exact .refl⟩
      ⟨_, mL true, .refl⟩ ⟨_, mR true, .refl⟩ (dL false) (dR false) (by
        have := sL false
        have := sL true
        have := (R false).shift_eq j (by simp) (by simp only; omega)
        have := (R true).shift_eq j (by simp) (by simp only; omega)
        omega) (fL true) (fR true) (movesR true hF₂) (movesL true hE₁)
    exact finish hF hE he
  · have hsq : IsSplitSquare u ls base (fun c a => ν a c) (fun c a => W a c) j' t' t σ' σ [] cu :=
      { config := fun c a => by
          cases a
          exacts [(L c).config, (L c).config']
        lower := (R false).segment
        upper := (L false).segment
        words_lower := fun a => (R a).words_eq
        words_upper := fun c => (L c).words_eq
        mult_lower := fun a => (R a).mult_eq
        mult_upper := fun c => (L c).mult_eq
        cut_up := fun e => absurd e.symm hdown
        cut_down := fun e =>
          ⟨(hcut e.symm).1, (hcut e.symm).2.1, (hcut e.symm).2.2.1, e ▸ (hcut e.symm).2.2.2.1⟩ }
    obtain ⟨E, F, hE, hF, he⟩ := hsq.exists_square (k := k) (q := fun c a => q a c)
      (hS := fun c a => hS a c) hp hbase R L hl' hl (Nat.zero_le _)
      (Nat.zero_le _) ⟨_, by rw [if_neg (Ne.symm hdown)]; exact mR false, by
        rw [if_neg (Ne.symm hdown)]; exact .refl⟩
      half
      ⟨_, mR true, .refl⟩ ⟨_, mL true, .refl⟩ (dR false) (dL false) (by
        have := sR false
        have := sR true
        have := (L false).shift_eq j' (by simp) (by simp only; omega)
        have := (L true).shift_eq j' (by simp) (by simp only; omega)
        omega) (fR true) (fL true) (movesL true hE₁) (movesR true hF₂)
    exact finish hF hE he.symm

end FoamCat

end

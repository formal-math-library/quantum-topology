/-
Dotted bubbles of foams are decorations.
-/
import Canon.Lemmas.FoamCategories.Sl2.Decorations

/-!
# Bubbles

A bubble bounded by a rung and its opposite, with any number of dots, is a combination of products
of dots and parameters: its dots move to the sheet outside it or square to the parameter, and
the bubble without dots, or with one dot between labels `0` and `2`, is given by a relation.

## Main results

* `FoamCat.Sl2.bottom_bubble`: bubbles with dots on the first rung.
* `FoamCat.Sl2.bottom_bubble_reverse`: bubbles with dots on the second rung.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x : Option (Labels m)}

/-- A decoration inside a creation is one outside it. -/
theorem create_mul_top {δ : Cell m} (hδ : Bottom x δ) (a : Step m) :
    foamCell x [] (.create a) [] *
        PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse] δ -
      δ * foamCell x [] (.create a) [] ∈ foamIdeal x [] [.single a, .single a.reverse] := by
  have hC : foamCell x [] (.create a) [] ∈ foamCells x [] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hx := whisk_exchange_mem (x := x) (p := []) (q := []) (n := δ) hC hδ.mem_cells
  rw [whisk_nil, whisk_nil] at hx
  rw [← neg_sub]
  exact neg_mem hx

omit [FoamRelations m] in
/-- The labels inside a bubble. -/
theorem exists_act_of_bubble {a : Step m} {ℓ : Labels m}
    (h : ((Rung.single a.reverse).act (some ℓ)).isSome) :
    1 ≤ (ℓ a.target : ℕ) ∧ (ℓ a.source : ℕ) ≤ 1 ∧
      ∃ ℓ', (Rung.single a.reverse).act (some ℓ) = some ℓ' ∧
        (ℓ' a.source : ℕ) = ℓ a.source + 1 ∧ (ℓ' a.target : ℕ) + 1 = ℓ a.target := by
  obtain ⟨ℓ', hℓ⟩ := Option.isSome_iff_exists.1 h
  have hst := a.source_ne_target
  by_cases hc : (Rung.single a.reverse).label ≤ (ℓ (Rung.single a.reverse).step.source : ℕ) ∧
      (ℓ (Rung.single a.reverse).step.target : ℕ) + (Rung.single a.reverse).label ≤ 2
  swap
  · rw [Rung.act, dif_neg hc] at hℓ
    simp at hℓ
  rw [Rung.act, dif_pos hc] at hℓ ⊢
  simp only [Rung.step, Rung.label, a.source_reverse, a.target_reverse] at hc
  refine ⟨hc.1, by omega, _, rfl, ?_, ?_⟩
  · simp [Rung.step, Rung.label, a.source_reverse, a.target_reverse]
  · simp only [Rung.step, Rung.label, a.source_reverse, a.target_reverse,
      Function.update_of_ne hst.symm, Function.update_self]
    omega

/-- Rungs below a vanishing combination give a vanishing combination. -/
theorem whisk_right_mem_of_act {q u v : List (Rung m)} {y : Option (Labels m)}
    (hq : wordAct Rung.act q x = y) {c : Cell m} (h : c ∈ foamIdeal y u v) :
    PresentedBicategory.whisk ℤ [] q c ∈ foamIdeal x (u ++ q) (v ++ q) := by
  subst hq
  exact whisk_mem_ideal [] q h

/-- The dot on the first rung of a bubble is, when one of the labels outside is `1`, a decoration
of the sheet outside, and otherwise squares to the parameter there. -/
theorem bubble_dot_cases {a : Step m} {ℓ ℓ' : Labels m}
    (hℓ : (Rung.single a.reverse).act (some ℓ) = some ℓ')
    (hs : (ℓ' a.source : ℕ) = ℓ a.source + 1) (ht : (ℓ' a.target : ℕ) + 1 = ℓ a.target) :
    (∃ δ, Bottom (some ℓ) δ ∧ foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] -
        PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse] δ ∈
          foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]) ∨
      ((ℓ a.source : ℕ) = 0 ∧ (ℓ a.target : ℕ) = 2 ∧
        foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] *
            foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] -
          PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse]
            (foamCell (some ℓ) [] .param []) ∈
          foamIdeal (some ℓ) [.single a, .single a.reverse] [.single a, .single a.reverse]) := by
  have hy : wordAct Rung.act [.single a.reverse] (some ℓ) = some ℓ' := hℓ
  have hW : wordAct Rung.act [.single a, .single a.reverse] (some ℓ) = some ℓ := by
    show (Rung.single a).act ((Rung.single a.reverse).act (some ℓ)) = some ℓ
    rw [hℓ]
    simpa [Step.reverse_reverse] using act_single_reverse hℓ
  have hwX : ∀ (u : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi) (v : List (Rung m)),
      PresentedBicategory.whisk ℤ [] [.single a.reverse] (foamCell (some ℓ') u p v) =
        foamCell (some ℓ) u p (v ++ [.single a.reverse]) := fun u _ _ p v => by
    rw [← hy]
    simpa using whisk_foamCell (x := some ℓ) [] [Rung.single a.reverse] u p v
  have hwT : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi),
      PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse]
          (foamCell (some ℓ) [] p []) =
        foamCell (some ℓ) [] p [.single a, .single a.reverse] := fun p => by
    have := whisk_foamCell (x := some ℓ) [] [Rung.single a, Rung.single a.reverse] [] p []
    rw [hW] at this
    simpa using this
  have hD : foamCell (some ℓ') [] (.rungDot a) [] ∈
      foamCells (some ℓ') [.single a] [.single a] := foamCell_mem_of_eq rfl rfl
  have hlow : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi), IsDecoration p →
      foamCell (some ℓ') [.single a] p [] ∈
        foamCells (some ℓ') [.single a] [.single a] := fun p hp =>
    foamCell_mem_of_eq (by cases hp <;> rfl) (by cases hp <;> rfl)
  have hhigh : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi), IsDecoration p →
      foamCell (some ℓ') [] p [.single a] ∈
        foamCells (some ℓ') [.single a] [.single a] := fun p hp =>
    foamCell_mem_of_eq (by cases hp <;> rfl) (by cases hp <;> rfl)
  by_cases h2 : (ℓ' a.source : ℕ) = 2
  · left
    refine ⟨-foamCell (some ℓ) [] (.dot a.source) [], ?_, ?_⟩
    · simpa using (Generated.atom (BottomAtom.place (x := some ℓ) _ (.dot a.source))).smul (-1)
    have h := whisk_right_mem_of_act hy (FoamRelations.dot_slide_source a rfl (Fin.ext h2))
    rw [map_add, hwX, hwX] at h
    rw [map_neg, hwT, sub_neg_eq_add]
    exact h
  by_cases h0 : (ℓ' a.target : ℕ) = 0
  · left
    refine ⟨foamCell (some ℓ) [] (.dot a.target) [], .atom (.place _ (.dot a.target)), ?_⟩
    have h := whisk_right_mem_of_act hy (mem_of_listed
      (Or.inl (.dot_target a ℓ' rfl (Fin.ext h0))) (sub_mem hD (hhigh _ (.dot a.target))))
    rw [map_sub, hwX, hwX] at h
    rw [hwT]
    exact h
  right
  have := (ℓ a.target).isLt
  refine ⟨by omega, by omega, ?_⟩
  have hone : (ℓ' a.source : ℕ) = 1 := by omega
  set D := foamCell (some ℓ') [] (.rungDot a) []
  set S := foamCell (some ℓ') [.single a] (.dot a.source) []
  set P := foamCell (some ℓ') [.single a] .param []
  set Q := foamCell (some ℓ') [] .param [.single a]
  have hS : D - S ∈ foamIdeal (some ℓ') [.single a] [.single a] :=
    mem_of_isotopy (.dot_source a ℓ' rfl (Fin.ext hone) ·)
      (sub_mem hD (hlow _ (.dot a.source)))
  have hSS : S * S - P ∈ foamIdeal (some ℓ') [.single a] [.single a] := by
    have hd : foamCell (some ℓ') [] (.dot a.source) [] ∈ foamCells (some ℓ') [] [] :=
      foamCell_mem_of_eq rfl rfl
    have hrel := mem_of_listed (x := some ℓ')
      (Or.inr (Or.inl (ListedRelation.two_dots a.source ℓ' rfl (Fin.ext hone))))
      (sub_mem (mul_mem_cells hd hd) (foamCell_mem_of_eq (p := .param) rfl rfl))
    have h : _ ∈ foamIdeal (some ℓ') ([Rung.single a] ++ [] ++ []) ([Rung.single a] ++ [] ++ []) :=
      whisk_mem_ideal (R := FoamRelations.rel) [Rung.single a] [] (a := some ℓ') hrel
    have e : ∀ {lo hi : List (Rung m)} (p : Piece m lo hi),
        PresentedBicategory.whisk ℤ [Rung.single a] [] (foamCell (some ℓ') [] p []) =
          foamCell (some ℓ') [.single a] p [] := fun p => by
      simpa using whisk_foamCell (x := some ℓ') [Rung.single a] [] [] p []
    rw [map_sub, map_mul, e, e] at h
    exact h
  have hPQ : P - Q ∈ foamIdeal (some ℓ') [.single a] [.single a] :=
    mem_of_isotopy (.param_past (.single a) ·) (sub_mem (hlow _ .param) (hhigh _ .param))
  have hDD : D * D - Q ∈ foamIdeal (some ℓ') [.single a] [.single a] := by
    have e : D * D - Q = (D - S) * D + S * (D - S) + (S * S - P) + (P - Q) := by noncomm_ring
    rw [e]
    exact add_mem (add_mem (add_mem (mul_mem_ideal_of_mem_cells hS hD)
      (mul_mem_ideal_of_mem_cells' (hlow _ (.dot a.source)) hS)) hSS) hPQ
  have h := whisk_right_mem_of_act hy hDD
  rw [map_sub, map_mul, hwX, hwX] at h
  rw [hwT]
  exact h

/-- **Bubbles with dots on the first rung are decorations.** -/
theorem bottom_bubble (a : Step m) (k : ℕ) :
    Bottom x (foamCell x [] (.create a) [] * foamCell x [] (.rungDot a) [.single a.reverse] ^ k *
      foamCell x [] (.annihilate a) []) := by
  rcases x with - | ℓ
  · rw [show foamCell (none : Option (Labels m)) [] (.create a) [] = 0 from rfl, zero_mul,
      zero_mul]
    exact Generated.zero
  by_cases hW : (wordAct Rung.act [.single a, .single a.reverse] (some ℓ)).isSome
  swap
  · have e : foamCell (some ℓ) [] (.create a) [] = 0 :=
      dif_neg fun h => hW (by rw [← show wordAct Rung.act [] (some ℓ) =
        wordAct Rung.act [.single a, .single a.reverse] (some ℓ) from h.2.1]; rfl)
    rw [e, zero_mul, zero_mul]
    exact Generated.zero
  have hsome : ((Rung.single a.reverse).act (some ℓ)).isSome := by
    rcases hb : (Rung.single a.reverse).act (some ℓ) with - | ℓ'
    · simp [hb] at hW
    · rfl
  obtain ⟨-, -, ℓ', hℓ, hs, ht⟩ := exists_act_of_bubble hsome
  set C := foamCell (some ℓ) [] (.create a) [] with hCdef
  set A := foamCell (some ℓ) [] (.annihilate a) []
  set X := foamCell (some ℓ) [] (.rungDot a) [.single a.reverse] with hXdef
  have hC : C ∈ foamCells (some ℓ) [] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hA : A ∈ foamCells (some ℓ) [.single a, .single a.reverse] [] :=
    foamCell_mem_of_eq rfl rfl
  have hX : X ∈ foamCells (some ℓ) [.single a, .single a.reverse]
      [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hCA : Bottom (some ℓ) (C * A) := by
    have hmem := mul_mem_cells hC hA
    by_cases h11 : (ℓ a.source : ℕ) = 1 ∧ (ℓ a.target : ℕ) = 1
    · have hdot : ∀ j : Fin m, Bottom (some ℓ) (foamCell (some ℓ) [] (.dot j) []) :=
        fun j => .atom (.place _ (.dot j))
      have hd := (hdot a.right).sub (hdot a.left)
      exact Generated.congr (mem_of_listed (Or.inr (Or.inl
        (.saddle a ℓ rfl (Fin.ext h11.1) (Fin.ext h11.2)))) (sub_mem hmem (Bottom.mem_cells hd))) hd
    by_cases hd : (ℓ a.target : ℕ) = ℓ a.source + 1
    · exact Generated.congr (FoamRelations.bubble a rfl hd) ((Generated.one []).smul _)
    have := (ℓ a.target).isLt
    exact .ideal (FoamRelations.bubble_two a rfl (Fin.ext (by simp; omega))
      (Fin.ext (by simp; omega)))
  rcases bubble_dot_cases hℓ hs ht with ⟨δ, hδ, hXδ⟩ | ⟨h0, h2, hXX⟩
  · induction k with
    | zero => simpa using hCA
    | succ k ih =>
      refine Generated.congr ?_ (hδ.mul ih)
      have key : ∀ δT : Cell m, C * X ^ (k + 1) * A - δ * (C * X ^ k * A) =
          C * (X - δT) * (X ^ k * A) + (C * δT - δ * C) * (X ^ k * A) := fun δT => by
        rw [pow_succ']
        noncomm_ring
      rw [key (PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse] δ)]
      exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC hXδ)
          (mul_mem_cells (pow_mem_cells hX k) hA))
        (mul_mem_ideal_of_mem_cells (create_mul_top hδ a) (mul_mem_cells (pow_mem_cells hX k) hA))
  · induction k using Nat.twoStepInduction with
    | zero => simpa using hCA
    | one =>
      rw [pow_one]
      exact Generated.congr (FoamRelations.bubble_dot a rfl (Fin.ext (by simpa using h0))
        (Fin.ext (by simpa using h2))) ((Generated.one []).smul _)
    | more k ih _ =>
      have hP : Bottom (some ℓ) (foamCell (some ℓ) [] .param []) := .atom (.place _ .param)
      refine Generated.congr ?_ (hP.mul ih)
      have key : ∀ δT P : Cell m, C * X ^ (k + 2) * A - P * (C * X ^ k * A) =
          C * (X * X - δT) * (X ^ k * A) + (C * δT - P * C) * (X ^ k * A) := fun δT P => by
        rw [show k + 2 = 2 + k by omega, pow_add, pow_two]
        noncomm_ring
      rw [key (PresentedBicategory.whisk ℤ [] [.single a, .single a.reverse]
        (foamCell (some ℓ) [] .param []))]
      exact add_mem (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hC hXX)
          (mul_mem_cells (pow_mem_cells hX k) hA))
        (mul_mem_ideal_of_mem_cells (create_mul_top hP a) (mul_mem_cells (pow_mem_cells hX k) hA))

/-- **Bubbles with dots on the second rung are decorations.** -/
theorem bottom_bubble_reverse (a : Step m) (k : ℕ) :
    Bottom x (foamCell x [] (.create a) [] * foamCell x [.single a] (.rungDot a.reverse) [] ^ k *
      foamCell x [] (.annihilate a) []) := by
  set C := foamCell x [] (.create a) []
  set A := foamCell x [] (.annihilate a) []
  set X := foamCell x [] (.rungDot a) [.single a.reverse] with hXdef
  set Y := foamCell x [.single a] (.rungDot a.reverse) [] with hYdef
  have hC : C ∈ foamCells x [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hA : A ∈ foamCells x [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have hX : X ∈ foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hY : Y ∈ foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have hslide : C * X - C * Y ∈ foamIdeal x [] [.single a, .single a.reverse] :=
    mem_of_listed (Or.inl (.rungDot_create a)) (sub_mem (mul_mem_cells hC hX) (mul_mem_cells hC hY))
  have hcomm : X * Y - Y * X ∈
      foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
    have h0 : foamCell x [] (.rungDot a.reverse) [] ∈
        foamCells x [.single a.reverse] [.single a.reverse] := foamCell_mem_of_eq rfl rfl
    have h1 : foamCell (wordAct Rung.act [.single a.reverse] x) [] (.rungDot a) [] ∈
        foamCells (wordAct Rung.act [.single a.reverse] x) [.single a] [.single a] :=
      foamCell_mem_of_eq rfl rfl
    have hx := whisk_exchange_mem (x := x) h0 h1
    have e : PresentedBicategory.whisk ℤ [.single a] [] (foamCell x [] (.rungDot a.reverse) []) =
        Y := by
      simpa [hYdef] using
        whisk_foamCell (x := x) [Rung.single a] [] [] (.rungDot a.reverse) []
    rw [whisk_foamCell, e] at hx
    exact hx
  have main : ∀ k : ℕ,
      C * Y ^ k - C * X ^ k ∈ foamIdeal x [] [.single a, .single a.reverse] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : ∀ n : ℕ, X * Y ^ n - Y ^ n * X ∈
          foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          have key : X * Y ^ (n + 1) - Y ^ (n + 1) * X =
              (X * Y ^ n - Y ^ n * X) * Y + Y ^ n * (X * Y - Y * X) := by
            rw [pow_succ]
            noncomm_ring
          rw [key]
          exact add_mem (mul_mem_ideal_of_mem_cells ihn hY)
            (mul_mem_ideal_of_mem_cells' (pow_mem_cells hY n) hcomm)
      have key : C * Y ^ (k + 1) - C * X ^ (k + 1) =
          -(C * X - C * Y) * Y ^ k + C * (X * Y ^ k - Y ^ k * X) +
            (C * Y ^ k - C * X ^ k) * X := by
        conv_lhs => rw [pow_succ X, pow_succ' Y]
        noncomm_ring
      rw [key]
      exact add_mem (add_mem (mul_mem_ideal_of_mem_cells (neg_mem hslide) (pow_mem_cells hY k))
        (mul_mem_ideal_of_mem_cells' hC (hpow k))) (mul_mem_ideal_of_mem_cells ih hX)
  refine Generated.congr ?_ (bottom_bubble (x := x) a k)
  rw [← sub_mul]
  exact mul_mem_ideal_of_mem_cells (main k) hA

end FoamCat.Sl2

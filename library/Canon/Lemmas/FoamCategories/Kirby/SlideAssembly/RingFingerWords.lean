/-
The words of a ring beside a band, its finger and the band of one more.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.FingerPairs

/-!
# Words of a ring at a band

A ring is born as a cup above the band, or a cap below it, at the free place next to the band on
one of its two sides.  At the start of the way it is a circle and its finger straightens to the
band; at the end the ring is a turnback beside the band, and the finger is one saddle away from
the band of one more.  The two points at which that band and the finger differ are the end of the
band's outer parallel on the side of the turnback and the end of the free parallel.

## Main results

* `FoamCat.exists_fingerWords`: all four cases, from
  `FoamCat.exists_fingerWords_cup_left`, `FoamCat.exists_fingerWords_cup_right`,
  `FoamCat.exists_fingerWords_cap_left`, `FoamCat.exists_fingerWords_cap_right`.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

variable {k : Type} [Field k] {n b n' N c j o o' : ℕ} {w : List PlanarPiece}

/-- A word in nested turnbacks, moved. -/
theorem map_move_capsWordCups (t d e μ : ℕ) (w : List PlanarPiece) :
    (capsWordCups d e μ w).map (move t) =
      capsWordCups (t + d) (t + e) μ (w.map (move t)) := by
  simp [capsWordCups, List.map_map]

variable (k) in
/-- **A band and a turnback beside it, and a finger**: the smoothings at the end of the way. -/
theorem exists_endSmoothings {p c' m' : ℕ} {F : List PlanarPiece}
    (h : c + 2 * j ≤ n) (hp : p ≤ n) (h' : c' + 2 * m' ≤ n + 2)
    (hoff : p < c' ∨ c' + 2 * m' ≤ p + 1)
    (hF : IsApartPair k (n + 2) (n + 2) F (bandWord c' m') (-1))
    {D'' Dt : Diagram (n + 2) (n + 2)} (hD'' : HasSmoothing k (n + 2) F D'' 0)
    (hDt : HasSmoothing k (n + 2) (bandWord c' m') Dt 0) :
    ∃ D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2) (cap p :: bandWord c j ++ [cup p]) D' 0 ∧ D' ≠ Dt ∧
        IsApart (-1) Dt 0 D'' 0 := by
  obtain ⟨D', B, hD', hB, -, hne⟩ := exists_hasSmoothing_turn (k := k) h hp h' hoff
  obtain ⟨rfl, -⟩ := hB.unique hDt
  obtain ⟨A, A', hA, hA', ha⟩ := hF.exists_hasSmoothing
  obtain ⟨rfl, -⟩ := hA.unique hD''
  obtain ⟨rfl, -⟩ := hA'.unique hDt
  exact ⟨D', hD', hne, ha.symm⟩

variable (k) in
/-- **A cup to the left of a band**: `n` strands at the start, moved by `o`, and `n' + 2` at the
end, moved by `o'`. -/
theorem exists_fingerWords_cup_left (h : c + 2 * j + 1 ≤ N) (hn : o + N ≤ n)
    (hn' : o' + N ≤ n') :
    ∃ (β'' : List PlanarPiece) (E : Diagram n n) (D' D'' Dt : Diagram (n' + 2) (n' + 2))
      (z : Fin (n' + 2) ⊕ Fin (n' + 2)) (y : Fin (n' + 2)),
      IsApartPair k N (N + 2) (bandWord c j ++ [cup c]) β'' (-1) ∧
      HasSmoothing k n (bandWord (o + c) j) E 0 ∧
      HasSmoothing k n ((bandWord c j ++ [cup c] ++ [cap c]).map (move o)) E 1 ∧
      HasSmoothing k n ((β'' ++ [cap c]).map (move o)) E 0 ∧
      HasSmoothing k (n' + 2)
        ((cap c :: (bandWord c j ++ [cup c])).map (move o')) D' 0 ∧
      HasSmoothing k (n' + 2) ((cap c :: β'').map (move o')) D'' 0 ∧
      HasSmoothing k (n' + 2) (bandWord (o' + (c + 1)) (j + 1)) Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = Sum.inl (o' + (c + 2 * j + 2)) ∧
      D''.1 z = Dt.1 (Sum.inl y) ∧ (y : ℕ) = o' + c := by
  obtain ⟨E, hE, hS, -⟩ := exists_hasSmoothing_band_circle k (n := n) (c := o + c) (j := j)
    (p := o + c) (by omega) (by omega)
  have eS : (capsWordCups c (c + 2) j [cup (c + 1)] ++ [cap c]).map (move o) =
      capsWordCups (o + c) (o + c + 2) j [cup (o + c + 1)] ++ [cap (o + c)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  have eF : (cap c :: capsWordCups c (c + 2) j [cup (c + 1)]).map (move o') =
      cap (o' + c) :: capsWordCups (o' + c) (o' + c + 2) j [cup (o' + c + 1)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  obtain ⟨D'', Dt, hD'', hDt, -, a₁, a₂, a₃⟩ :=
    exists_hasSmoothing_fingerCup_left k (c := o' + c) (n := n') (m := j) (by omega)
  obtain ⟨D', hD', hne, hap⟩ := exists_endSmoothings k (c := o' + c) (p := o' + c) (j := j)
    (by omega) (by omega) (by omega) (Or.inl (by omega))
    (isApartPair_fingerCup_left_band k (c := o' + c) (n := n') (m := j) (by omega)) hD'' hDt
  refine ⟨_, E, D', D'', Dt, Sum.inl ⟨o' + (c + 2 * j + 2), by omega⟩, ⟨o' + c, by omega⟩,
    isApartPair_fingerCup_left k (c := c) (n := N) (m := j) h, hE, ?_, ?_, ?_, eF.symm ▸ hD'',
    by simpa [Nat.add_assoc] using hDt, hne, hap, ?_, rfl, ?_, rfl⟩
  · simpa [map_move_bandWord] using hS
  · rw [eS]
    exact hE.of_wordMove (wordMove_fingerCup_left (by omega))
      (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings])
  · simpa [map_move_bandWord] using hD'
  · simp only [← Nat.add_assoc]
    rw [a₁, a₂]
    exact Sum.inr_ne_inl
  · simp only [← Nat.add_assoc]
    rw [a₁, a₃]

variable (k) in
/-- **A cup to the right of a band.** -/
theorem exists_fingerWords_cup_right (h : c + 1 + 2 * j ≤ N) (hn : o + N ≤ n)
    (hn' : o' + N ≤ n') :
    ∃ (β'' : List PlanarPiece) (E : Diagram n n) (D' D'' Dt : Diagram (n' + 2) (n' + 2))
      (z : Fin (n' + 2) ⊕ Fin (n' + 2)) (y : Fin (n' + 2)),
      IsApartPair k N (N + 2) (bandWord (c + 1) j ++ [cup (c + 1 + 2 * j)]) β'' (-1) ∧
      HasSmoothing k n (bandWord (o + (c + 1)) j) E 0 ∧
      HasSmoothing k n
        ((bandWord (c + 1) j ++ [cup (c + 1 + 2 * j)] ++ [cap (c + 1 + 2 * j)]).map
          (move o)) E 1 ∧
      HasSmoothing k n ((β'' ++ [cap (c + 1 + 2 * j)]).map (move o)) E 0 ∧
      HasSmoothing k (n' + 2)
        ((cap (c + 1 + 2 * j) :: (bandWord (c + 1) j ++ [cup (c + 1 + 2 * j)])).map
          (move o')) D' 0 ∧
      HasSmoothing k (n' + 2) ((cap (c + 1 + 2 * j) :: β'').map (move o')) D'' 0 ∧
      HasSmoothing k (n' + 2) (bandWord (o' + c) (j + 1)) Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = Sum.inl (o' + c) ∧
      D''.1 z = Dt.1 (Sum.inl y) ∧ (y : ℕ) = o' + (c + 2 * j + 2) := by
  obtain ⟨E, hE, hS, -⟩ := exists_hasSmoothing_band_circle k (n := n) (c := o + c + 1) (j := j)
    (p := o + c + 1 + 2 * j) (by omega) (by omega)
  have eS : (capsWordCups (c + 1) (c + 1) j [cup c] ++ [cap (c + 1 + 2 * j)]).map
      (move o) =
      capsWordCups (o + c + 1) (o + c + 1) j [cup (o + c)] ++ [cap (o + c + 1 + 2 * j)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  have eF : (cap (c + 1 + 2 * j) :: capsWordCups (c + 1) (c + 1) j [cup c]).map
      (move o') =
      cap (o' + c + 1 + 2 * j) :: capsWordCups (o' + c + 1) (o' + c + 1) j [cup (o' + c)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  obtain ⟨D'', Dt, hD'', hDt, -, a₁, a₂, a₃⟩ :=
    exists_hasSmoothing_fingerCup_right k (c := o' + c) (n := n') (m := j) (by omega)
  obtain ⟨D', hD', hne, hap⟩ := exists_endSmoothings k (c := o' + c + 1)
    (p := o' + c + 1 + 2 * j) (j := j) (by omega) (by omega) (by omega) (Or.inr (by omega))
    (isApartPair_fingerCup_right_band k (c := o' + c) (n := n') (m := j) (by omega)) hD'' hDt
  refine ⟨_, E, D', D'', Dt, Sum.inl ⟨o' + c, by omega⟩, ⟨o' + (c + 2 * j + 2), by omega⟩,
    isApartPair_fingerCup_right k (c := c) (n := N) (m := j) h, by rwa [← Nat.add_assoc], ?_, ?_,
    ?_, eF.symm ▸ hD'', hDt, hne, hap, ?_, rfl, ?_, rfl⟩
  · simpa [map_move_bandWord, Nat.add_assoc] using hS
  · rw [eS]
    exact hE.of_wordMove (wordMove_fingerCup_right (by omega))
      (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings])
  · simpa [map_move_bandWord, Nat.add_assoc] using hD'
  · rw [a₁, a₂]
    exact Sum.inr_ne_inl
  · simp only [← Nat.add_assoc]
    rw [a₁, a₃]

variable (k) in
/-- **A cap to the left of a band**: the finger takes the outer arc above. -/
theorem exists_fingerWords_cap_left (h : c + 2 * j + 1 ≤ N) (hn : o + N ≤ n)
    (hn' : o' + N ≤ n') :
    ∃ (β'' : List PlanarPiece) (E : Diagram n n) (D' D'' Dt : Diagram (n' + 2) (n' + 2))
      (z : Fin (n' + 2) ⊕ Fin (n' + 2)) (y : Fin (n' + 2)),
      IsApartPair k (N + 2) N (cap c :: bandWord c j) β'' (-1) ∧
      HasSmoothing k n (bandWord (o + c) j) E 0 ∧
      HasSmoothing k n ((cup c :: cap c :: bandWord c j).map (move o)) E 1 ∧
      HasSmoothing k n ((cup c :: β'').map (move o)) E 0 ∧
      HasSmoothing k (n' + 2)
        ((cap c :: bandWord c j ++ [cup c]).map (move o')) D' 0 ∧
      HasSmoothing k (n' + 2) ((β'' ++ [cup c]).map (move o')) D'' 0 ∧
      HasSmoothing k (n' + 2) (bandWord (o' + (c + 1)) (j + 1)) Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = Sum.inr (o' + (c + 2 * j + 2)) ∧
      D''.1 z = Sum.inl y ∧ (y : ℕ) = o' + c := by
  obtain ⟨E, hE, -, hS⟩ := exists_hasSmoothing_band_circle k (n := n) (c := o + c) (j := j)
    (p := o + c) (by omega) (by omega)
  have eS : (cup c :: capsWordCups (c + 2) c j [cap (c + 1)]).map (move o) =
      cup (o + c) :: capsWordCups (o + c + 2) (o + c) j [cap (o + c + 1)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  have eF : (capsWordCups (c + 2) c j [cap (c + 1)] ++ [cup c]).map (move o') =
      capsWordCups (o' + c + 2) (o' + c) j [cap (o' + c + 1)] ++ [cup (o' + c)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  obtain ⟨D'', Dt, hD'', hDt, -, a₁, a₂, -⟩ :=
    exists_hasSmoothing_fingerCap_left k (c := o' + c) (n := n') (m := j) (by omega)
  obtain ⟨D', hD', hne, hap⟩ := exists_endSmoothings k (c := o' + c) (p := o' + c) (j := j)
    (by omega) (by omega) (by omega) (Or.inl (by omega))
    (isApartPair_fingerCap_left_band k (c := o' + c) (n := n') (m := j) (by omega)) hD'' hDt
  refine ⟨_, E, D', D'', Dt, Sum.inr ⟨o' + (c + 2 * j + 2), by omega⟩, ⟨o' + c, by omega⟩,
    isApartPair_fingerCap_left k (c := c) (n := N) (m := j) h, hE, ?_, ?_, ?_, eF.symm ▸ hD'',
    by simpa [Nat.add_assoc] using hDt, hne, hap, ?_, rfl, ?_, rfl⟩
  · simpa [map_move_bandWord] using hS
  · rw [eS]
    exact hE.of_wordMove (wordMove_fingerCap_left (by omega))
      (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings])
  · simpa [map_move_bandWord] using hD'
  · simp only [← Nat.add_assoc]
    rw [a₁, a₂]
    exact Sum.inl_ne_inr
  · simp only [← Nat.add_assoc]
    exact a₁

variable (k) in
/-- **A cap to the right of a band.** -/
theorem exists_fingerWords_cap_right (h : c + 1 + 2 * j ≤ N) (hn : o + N ≤ n)
    (hn' : o' + N ≤ n') :
    ∃ (β'' : List PlanarPiece) (E : Diagram n n) (D' D'' Dt : Diagram (n' + 2) (n' + 2))
      (z : Fin (n' + 2) ⊕ Fin (n' + 2)) (y : Fin (n' + 2)),
      IsApartPair k (N + 2) N (cap (c + 1 + 2 * j) :: bandWord (c + 1) j) β'' (-1) ∧
      HasSmoothing k n (bandWord (o + (c + 1)) j) E 0 ∧
      HasSmoothing k n
        ((cup (c + 1 + 2 * j) :: cap (c + 1 + 2 * j) :: bandWord (c + 1) j).map
          (move o)) E 1 ∧
      HasSmoothing k n ((cup (c + 1 + 2 * j) :: β'').map (move o)) E 0 ∧
      HasSmoothing k (n' + 2)
        ((cap (c + 1 + 2 * j) :: bandWord (c + 1) j ++ [cup (c + 1 + 2 * j)]).map
          (move o')) D' 0 ∧
      HasSmoothing k (n' + 2) ((β'' ++ [cup (c + 1 + 2 * j)]).map (move o')) D'' 0 ∧
      HasSmoothing k (n' + 2) (bandWord (o' + c) (j + 1)) Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = Sum.inr (o' + c) ∧
      D''.1 z = Sum.inl y ∧ (y : ℕ) = o' + (c + 2 * j + 2) := by
  obtain ⟨E, hE, -, hS⟩ := exists_hasSmoothing_band_circle k (n := n) (c := o + c + 1) (j := j)
    (p := o + c + 1 + 2 * j) (by omega) (by omega)
  have eS : (cup (c + 1 + 2 * j) :: capsWordCups (c + 1) (c + 1) j [cap c]).map
      (move o) =
      cup (o + c + 1 + 2 * j) :: capsWordCups (o + c + 1) (o + c + 1) j [cap (o + c)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  have eF : (capsWordCups (c + 1) (c + 1) j [cap c] ++ [cup (c + 1 + 2 * j)]).map
      (move o') =
      capsWordCups (o' + c + 1) (o' + c + 1) j [cap (o' + c)] ++
        [cup (o' + c + 1 + 2 * j)] := by
    simp [map_move_capsWordCups, Nat.add_assoc]
  obtain ⟨D'', Dt, hD'', hDt, -, a₁, a₂, -⟩ :=
    exists_hasSmoothing_fingerCap_right k (c := o' + c) (n := n') (m := j) (by omega)
  obtain ⟨D', hD', hne, hap⟩ := exists_endSmoothings k (c := o' + c + 1)
    (p := o' + c + 1 + 2 * j) (j := j) (by omega) (by omega) (by omega) (Or.inr (by omega))
    (isApartPair_fingerCap_right_band k (c := o' + c) (n := n') (m := j) (by omega)) hD'' hDt
  refine ⟨_, E, D', D'', Dt, Sum.inr ⟨o' + c, by omega⟩, ⟨o' + (c + 2 * j + 2), by omega⟩,
    isApartPair_fingerCap_right k (c := c) (n := N) (m := j) h, by rwa [← Nat.add_assoc], ?_, ?_,
    ?_, eF.symm ▸ hD'', hDt, hne, hap, ?_, rfl, ?_, rfl⟩
  · simpa [map_move_bandWord, Nat.add_assoc] using hS
  · rw [eS]
    exact hE.of_wordMove (wordMove_fingerCap_right (by omega))
      (by simp [wordCrossings_capsWordCups, PlanarPiece.crossings])
  · simpa [map_move_bandWord, Nat.add_assoc] using hD'
  · rw [a₁, a₂]
    exact Sum.inl_ne_inr
  · simp only [← Nat.add_assoc]
    exact a₁

variable (k) in
/-- **A ring next to a band with `j` of the `w` strands beside `N`**: born above if `up`, below
otherwise, the `N` strands on the left if `left`; at the end there are `S` strands. -/
theorem exists_fingerWords (up left : Bool) {M w S : ℕ} (hjM : j ≤ M) (hjw : j < w)
    (hn : o + (M + w) ≤ n) (hS : o' + (M + 2 + w) ≤ S) :
    let p := if left then M - j else w + j
    let β := bandWord (if left then M - j else w - j) j
    let β' := if up then β ++ [cup p] else cap p :: β
    let start := fun x => if up then x ++ [cap p] else cup p :: x
    let finish := fun x => if up then cap p :: x else x ++ [cup p]
    ∃ (β'' : List PlanarPiece) (E : Diagram n n) (D' D'' Dt : Diagram S S)
      (z : Fin S ⊕ Fin S) (y : Fin S),
      IsApartPair k (M + w + if up then 0 else 2) (M + w + if up then 2 else 0) β' β'' (-1) ∧
      HasSmoothing k n (β.map (move o)) E 0 ∧
      HasSmoothing k n ((start β').map (move o)) E 1 ∧
      HasSmoothing k n ((start β'').map (move o)) E 0 ∧
      HasSmoothing k S ((finish β').map (move o')) D' 0 ∧
      HasSmoothing k S ((finish β'').map (move o')) D'' 0 ∧
      HasSmoothing k S ((bandWord (if left then M + 1 - j else w - j - 1) (j + 1)).map (move o'))
        Dt 0 ∧
      D' ≠ Dt ∧ IsApart (-1) Dt 0 D'' 0 ∧ D''.1 z ≠ Dt.1 z ∧
      Sum.map Fin.val Fin.val z = (if up then Sum.inl else Sum.inr)
        (o' + if left then M + 2 + j else w - j - 1) ∧
      (D''.1 z = Sum.inl y ∨ D''.1 z = Dt.1 (Sum.inl y)) ∧
      (y : ℕ) = o' + if left then M - j else w + j + 1 := by
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 2 := ⟨S - 2, by omega⟩
  simp only [map_move_bandWord]
  cases up <;> cases left <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · obtain ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
      exists_fingerWords_cap_right k (c := w - j - 1) (j := j) (N := M + w) (n := n) (o := o)
        (o' := o') (n' := S) (by omega) (by omega) (by omega)
    simp only [show w - j - 1 + 1 = w - j by omega, show w - j + 2 * j = w + j by omega,
      show w - j - 1 + 2 * j + 2 = w + j + 1 by omega] at h₁ h₂ h₃ h₄ h₅ h₆ h₁₃
    exact ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, Or.inl h₁₂,
      h₁₃⟩
  · obtain ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
      exists_fingerWords_cap_left k (c := M - j) (j := j) (N := M + w) (n := n) (o := o)
        (o' := o') (n' := S) (by omega) (by omega) (by omega)
    simp only [show M - j + 1 = M + 1 - j by omega, show M - j + 2 * j + 2 = M + 2 + j by omega]
      at h₇ h₁₁
    exact ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, Or.inl h₁₂,
      h₁₃⟩
  · obtain ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
      exists_fingerWords_cup_right k (c := w - j - 1) (j := j) (N := M + w) (n := n) (o := o)
        (o' := o') (n' := S) (by omega) (by omega) (by omega)
    simp only [show w - j - 1 + 1 = w - j by omega, show w - j + 2 * j = w + j by omega,
      show w - j - 1 + 2 * j + 2 = w + j + 1 by omega] at h₁ h₂ h₃ h₄ h₅ h₆ h₁₃
    exact ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, Or.inr h₁₂,
      h₁₃⟩
  · obtain ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
      exists_fingerWords_cup_left k (c := M - j) (j := j) (N := M + w) (n := n) (o := o)
        (o' := o') (n' := S) (by omega) (by omega) (by omega)
    simp only [show M - j + 1 = M + 1 - j by omega, show M - j + 2 * j + 2 = M + 2 + j by omega]
      at h₇ h₁₁
    exact ⟨β'', E, D', D'', Dt, z, y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, Or.inr h₁₂,
      h₁₃⟩

end FoamCat

end

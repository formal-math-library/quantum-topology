/-
Markings of an oriented link diagram across a triangle flip.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingOrder

/-!
# Markings across a triangle flip

Moving a strand across a triangle of a link diagram (`Diagram.PD.flipTriangle`) exchanges, along
each of the three strands that bound the triangle, its passages through two corners
(`Diagram.PD.trianglePerm`).  The next passage of the flipped diagram is therefore the next
passage of the given diagram conjugated by this exchange, and a marking `t` of the given diagram
becomes the marking `t ∘ trianglePerm` of the flipped one.  If the time does not fall along the
three sides of the triangle, the same crossings are bad before and after the flip: the two
passages of a strand along a side form a block of time, and two blocks are in the same order
whichever of their ends are compared.

## Main results

* `LinkPoly.Descent.nextPass_flipTriangle`, `LinkPoly.Descent.sameCycle_nextPass_flipTriangle`:
  the passages of the flipped diagram.
* `LinkPoly.Descent.IsMarking.flipped`: a marking carried across a flip is a marking.
* `LinkPoly.Descent.isBad_flipped`: with no fall of the time along the sides of the triangle, the
  flip keeps the bad crossings.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD Goeritz

section Flip

variable {D : PD} {a b c : D.Dart}

/-- The exchange of passages at a triangle with corners at three different crossings commutes
with the passage across a crossing. -/
theorem trianglePerm_opp_apply (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (d : D.Dart) : D.trianglePerm a b c (D.opp d) = D.opp (D.trianglePerm a b c d) := by
  have h := congrArg (fun σ : Equiv.Perm D.Dart => σ d) (D.oppPerm_mul_trianglePerm hab hbc hac)
  simp only [Equiv.Perm.mul_apply, oppPerm_apply] at h
  exact h.symm

/-- The next passage in the diagram with a triangle flipped: exchange the passages at the
triangle, go to the next passage in the given diagram, and exchange again. -/
theorem nextPass_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : D.Dart) :
    nextPass (D.flipTriangle a b c) d =
      D.trianglePerm a b c (nextPass D (D.trianglePerm a b c d)) := by
  have hτ := triDart_injective hab hbc hac
  rw [nextPass_apply, nextPass_apply]
  refine (PD.flipTriangle_edge (D := D) hab hbc hac h₁ h₂ h₃ (D.opp d)).trans ?_
  rw [trianglePerm_symm_apply hτ, trianglePerm_opp_apply hab hbc hac]

/-- Two passages lie on one component of the diagram with a triangle flipped exactly when the
exchanged passages lie on one component of the given diagram. -/
theorem sameCycle_nextPass_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (i j : D.Dart) :
    (nextPass (D.flipTriangle a b c)).SameCycle i j ↔
      (nextPass D).SameCycle (D.trianglePerm a b c i) (D.trianglePerm a b c j) := by
  have hτ := triDart_injective hab hbc hac
  have hinv : ∀ d, (D.trianglePerm a b c)⁻¹ d = D.trianglePerm a b c d :=
    fun d => trianglePerm_symm_apply hτ d
  have h : nextPass (D.flipTriangle a b c) =
      D.trianglePerm a b c * nextPass D * (D.trianglePerm a b c)⁻¹ := by
    refine Equiv.ext fun d => ?_
    rw [nextPass_flipTriangle hab hbc hac h₁ h₂ h₃, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hinv]
  rw [h, Equiv.Perm.sameCycle_conj, hinv, hinv]

end Flip

/-- A marking of an oriented diagram, carried across a triangle flip by the exchange of passages
at the triangle, is a marking of the flipped diagram. -/
theorem IsMarking.flipped {X : Σ D : PD, D.Orientation} {a b c : X.1.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a) {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) : IsMarking (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm a b c) := by
  have hτ := triDart_injective hab hbc hac
  have hout : ∀ d, X.2.out (X.1.trianglePerm a b c d) = X.2.out d :=
    X.2.out_trianglePerm h₁ h₂ h₃
  have hinv : ∀ d, X.1.trianglePerm a b c (X.1.trianglePerm a b c d) = d :=
    trianglePerm_trianglePerm hτ
  have hnp : ∀ d, X.1.trianglePerm a b c (nextPass (X.1.flipTriangle a b c) d) =
      nextPass X.1 (X.1.trianglePerm a b c d) := by
    intro d
    rw [nextPass_flipTriangle hab hbc hac h₁ h₂ h₃, hinv]
  have hsc := sameCycle_nextPass_flipTriangle (D := X.1) hab hbc hac h₁ h₂ h₃
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hij
    exact (X.1.trianglePerm a b c).injective
      (ht.injective _ _ ((hout i).trans hi) ((hout j).trans hj) hij)
  · intro i hi
    rcases ht.step (X.1.trianglePerm a b c i) ((hout i).trans hi) with h | h
    · left
      change t (X.1.trianglePerm a b c i) <
        t (X.1.trianglePerm a b c (nextPass (X.1.flipTriangle a b c) i))
      rw [hnp]
      exact h
    · right
      intro j hj
      change t (X.1.trianglePerm a b c (nextPass (X.1.flipTriangle a b c) i)) ≤
          t (X.1.trianglePerm a b c j) ∧
        t (X.1.trianglePerm a b c j) ≤ t (X.1.trianglePerm a b c i)
      rw [hnp]
      exact h _ ((hsc i j).mp hj)
  · intro i j hi hj hij hlt i' j' hi' hj'
    exact ht.separated _ _ ((hout i).trans hi) ((hout j).trans hj)
      (fun h => hij ((hsc i j).mpr h)) hlt _ _ ((hsc i i').mp hi') ((hsc j j').mp hj')

/-- A passage other than `x` and the next passage after `x` is earlier than `x` or later than
the next passage after `x`, when the time rises from `x` to the next passage. -/
theorem IsMarking.lt_or_lt_of_ne {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) {x y : X.1.Dart} (hx : X.2.out x = false) (hy : X.2.out y = false)
    (hlt : t x < t (nextPass X.1 x)) (h1 : y ≠ x) (h2 : nextPass X.1 x ≠ y) :
    t y < t x ∨ t (nextPass X.1 x) < t y := by
  rcases lt_or_gt_of_ne (fun h => h1 (ht.injective y x hy hx h)) with h | h
  · exact Or.inl h
  · exact Or.inr (ht.next_lt_of_lt hx hy hlt h h2)

section Triangle

variable {D : PD} {a b c : D.Dart}

/-- The outer darts of a triangle, those across the crossings from its sides, are the six darts
`opp (rot a)`, `opp b`, `opp (rot b)`, `opp c`, `opp (rot c)`, `opp a`. -/
theorem triDart_mem_of_outer (D : PD) (a b c : D.Dart) (p : Fin 3 × ZMod 4)
    (hp : p.2 = 2 ∨ p.2 = 3) :
    triDart D a b c p ∈
      [D.opp (D.rot a), D.opp b, D.opp (D.rot b), D.opp c, D.opp (D.rot c), D.opp a] := by
  have t0 : triDart D a b c (0, 3) = D.opp (D.rot a) := (opp_triDart D a b c (0, 1)).symm
  have t1 : triDart D a b c (1, 3) = D.opp (D.rot b) := (opp_triDart D a b c (1, 1)).symm
  have t2 : triDart D a b c (2, 3) = D.opp (D.rot c) := (opp_triDart D a b c (2, 1)).symm
  have o0 : triDart D a b c (0, 2) = D.opp a := rfl
  have o1 : triDart D a b c (1, 2) = D.opp b := rfl
  have o2 : triDart D a b c (2, 2) = D.opp c := rfl
  obtain ⟨j, m⟩ := p
  rcases hp with hp | hp
  · change m = 2 at hp
    subst hp
    fin_cases j
    · change triDart D a b c (0, 2) ∈ _
      rw [o0]
      simp
    · change triDart D a b c (1, 2) ∈ _
      rw [o1]
      simp
    · change triDart D a b c (2, 2) ∈ _
      rw [o2]
      simp
  · change m = 3 at hp
    subst hp
    fin_cases j
    · change triDart D a b c (0, 3) ∈ _
      rw [t0]
      simp
    · change triDart D a b c (1, 3) ∈ _
      rw [t1]
      simp
    · change triDart D a b c (2, 3) ∈ _
      rw [t2]
      simp

/-- From an outer dart of a triangle the next passage is the exchanged passage: the strand runs
along a side of the triangle to the next corner. -/
theorem nextPass_triDart_of_outer (hτ : Function.Injective (triDart D a b c))
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (p : Fin 3 × ZMod 4) (hp : p.2 = 2 ∨ p.2 = 3) :
    nextPass D (triDart D a b c p) = D.trianglePerm a b c (triDart D a b c p) := by
  have hinner : ∀ p : Fin 3 × ZMod 4, p.2 = 2 ∨ p.2 = 3 →
      ((p.1, p.2 + 2) : Fin 3 × ZMod 4).2 = 0 ∨ ((p.1, p.2 + 2) : Fin 3 × ZMod 4).2 = 1 := by
    decide
  have hmodel : ∀ p : Fin 3 × ZMod 4, p.2 = 2 ∨ p.2 = 3 →
      triEdge (p.1, p.2 + 2) = triSwap p := by decide
  rw [nextPass_apply, opp_triDart, pair_triDart D.edge_edge h₁ h₂ h₃ _ (hinner p hp),
    trianglePerm_triDart hτ, hmodel p hp]

/-- The three crossings of a triangle are named without repetition. -/
theorem triCrossing_injective (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    {j j' : Fin 3} (h : ![a.1, b.1, c.1] j = ![a.1, b.1, c.1] j') : j = j' := by
  fin_cases j <;> fin_cases j' <;>
    first
      | rfl
      | exact absurd h hab
      | exact absurd h hbc
      | exact absurd h hac
      | exact absurd h.symm hab
      | exact absurd h.symm hbc
      | exact absurd h.symm hac

/-- The crossing of a dart of a triangle. -/
theorem fst_triDart (D : PD) (a b c : D.Dart) (p : Fin 3 × ZMod 4) :
    (triDart D a b c p).1 = ![a.1, b.1, c.1] p.1 := rfl

/-- The exchange of passages at a triangle with corners at three different crossings moves every
dart of the triangle to another crossing. -/
theorem fst_trianglePerm_triDart_ne (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (p : Fin 3 × ZMod 4) :
    (D.trianglePerm a b c (triDart D a b c p)).1 ≠ (triDart D a b c p).1 := by
  have hτ := triDart_injective hab hbc hac
  have hne : ∀ p : Fin 3 × ZMod 4, (triSwap p).1 ≠ p.1 := by decide
  rw [trianglePerm_triDart hτ, fst_triDart, fst_triDart]
  intro h
  exact hne p (triCrossing_injective hab hbc hac h)

/-- The darts of a triangle are all the darts at its three crossings. -/
theorem mem_range_triDart_of_fst_eq {d e : D.Dart} (hd : d ∈ Set.range (triDart D a b c))
    (h : e.1 = d.1) : e ∈ Set.range (triDart D a b c) := by
  obtain ⟨p, rfl⟩ := hd
  refine ⟨(p.1, e.2 - ![a.2, b.2, c.2] p.1), Prod.ext h.symm ?_⟩
  exact add_sub_cancel _ _

end Triangle

/-- The two passages of a strand along a side of a triangle form a block of time when the time
does not fall along the side: every other passage is earlier than both or later than both. -/
theorem IsMarking.triangle_block {X : Σ D : PD, D.Orientation} {a b c : X.1.Dart}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a) {t : X.1.Dart → ℕ}
    (ht : IsMarking X t)
    (hw : ∀ i ∈ [X.1.opp (X.1.rot a), X.1.opp b, X.1.opp (X.1.rot b), X.1.opp c,
      X.1.opp (X.1.rot c), X.1.opp a], X.2.out i = false → t i < t (nextPass X.1 i))
    {d y : X.1.Dart} (hd : d ∈ Set.range (triDart X.1 a b c)) (hdo : X.2.out d = false)
    (hy : X.2.out y = false) (hy1 : y ≠ d) (hy2 : y ≠ X.1.trianglePerm a b c d) :
    (t y < t d ∧ t y < t (X.1.trianglePerm a b c d)) ∨
      (t d < t y ∧ t (X.1.trianglePerm a b c d) < t y) := by
  have hτ := triDart_injective hab hbc hac
  obtain ⟨p, rfl⟩ := hd
  have h4 : ∀ m : ZMod 4, (m = 2 ∨ m = 3) ∨ (m = 0 ∨ m = 1) := by decide
  have houter : ∀ p : Fin 3 × ZMod 4, p.2 = 0 ∨ p.2 = 1 →
      (triSwap p).2 = 2 ∨ (triSwap p).2 = 3 := by decide
  rcases h4 p.2 with hp | hp
  · -- an outer dart: the next passage is the exchanged one
    have hnp := nextPass_triDart_of_outer hτ h₁ h₂ h₃ p hp
    have hlt := hw _ (triDart_mem_of_outer X.1 a b c p hp) hdo
    rcases ht.lt_or_lt_of_ne hdo hy hlt hy1 (by rw [hnp]; exact hy2.symm) with h | h
    · rw [hnp] at hlt
      exact Or.inl ⟨h, h.trans hlt⟩
    · rw [hnp] at hlt h
      exact Or.inr ⟨hlt.trans h, h⟩
  · -- an inner dart: it is the next passage after the exchanged one
    have hp' := houter p hp
    have hnp := nextPass_triDart_of_outer hτ h₁ h₂ h₃ (triSwap p) hp'
    have hmem := triDart_mem_of_outer X.1 a b c (triSwap p) hp'
    rw [← trianglePerm_triDart hτ p] at hnp hmem
    rw [trianglePerm_trianglePerm hτ] at hnp
    have hout : X.2.out (X.1.trianglePerm a b c (triDart X.1 a b c p)) = false :=
      (X.2.out_trianglePerm h₁ h₂ h₃ _).trans hdo
    have hlt := hw _ hmem hout
    rcases ht.lt_or_lt_of_ne hout hy hlt hy2 (by rw [hnp]; exact hy1.symm) with h | h
    · rw [hnp] at hlt
      exact Or.inl ⟨h.trans hlt, h⟩
    · rw [hnp] at hlt h
      exact Or.inr ⟨h, hlt.trans h⟩

/-- With no fall of the time along the three sides of the triangle, the same crossings are bad
before and after the flip, for a marking carried across the flip. -/
theorem isBad_flipped {X : Σ D : PD, D.Orientation} {a b c : X.1.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a) {t : X.1.Dart → ℕ}
    (ht : IsMarking X t)
    (hw : ∀ i ∈ [X.1.opp (X.1.rot a), X.1.opp b, X.1.opp (X.1.rot b), X.1.opp c,
      X.1.opp (X.1.rot c), X.1.opp a], X.2.out i = false → t i < t (nextPass X.1 i))
    (y : X.1.Crossing) :
    IsBad (flipped X h₁ h₂ h₃) (t ∘ X.1.trianglePerm a b c) y ↔ IsBad X t y := by
  have hout : ∀ d, X.2.out (X.1.trianglePerm a b c d) = X.2.out d :=
    X.2.out_trianglePerm h₁ h₂ h₃
  have cmp : ∀ i j : ZMod 4, X.2.out (y, i) = false → X.2.out (y, j) = false →
      X.1.isOver (y, i) = true → X.1.isOver (y, j) = false →
      (t (X.1.trianglePerm a b c (y, j)) < t (X.1.trianglePerm a b c (y, i)) ↔
        t (y, j) < t (y, i)) := by
    intro i j hi hj hio hju
    have hne : ((y, j) : X.1.Dart) ≠ (y, i) := by
      intro h
      rw [h, hio] at hju
      exact Bool.noConfusion hju
    by_cases hd : ((y, i) : X.1.Dart) ∈ Set.range (triDart X.1 a b c)
    · have he : ((y, j) : X.1.Dart) ∈ Set.range (triDart X.1 a b c) :=
        mem_range_triDart_of_fst_eq hd rfl
      have hτi : (X.1.trianglePerm a b c (y, i)).1 ≠ y := by
        obtain ⟨p, hp⟩ := hd
        have h := fst_trianglePerm_triDart_ne hab hbc hac p
        rw [hp] at h
        exact h
      have hτj : (X.1.trianglePerm a b c (y, j)).1 ≠ y := by
        obtain ⟨p, hp⟩ := he
        have h := fst_trianglePerm_triDart_ne hab hbc hac p
        rw [hp] at h
        exact h
      have A := ht.triangle_block hab hbc hac h₁ h₂ h₃ hw hd hi hj hne
        (fun h => hτi (congrArg Prod.fst h).symm)
      have B := ht.triangle_block hab hbc hac h₁ h₂ h₃ hw hd hi ((hout _).trans hj)
        (fun h => hτj (congrArg Prod.fst h))
        (fun h => hne ((X.1.trianglePerm a b c).injective h))
      have C := ht.triangle_block hab hbc hac h₁ h₂ h₃ hw he hj hi hne.symm
        (fun h => hτj (congrArg Prod.fst h).symm)
      have E := ht.triangle_block hab hbc hac h₁ h₂ h₃ hw he hj ((hout _).trans hi)
        (fun h => hτi (congrArg Prod.fst h))
        (fun h => hne ((X.1.trianglePerm a b c).injective h).symm)
      omega
    · have he : ((y, j) : X.1.Dart) ∉ Set.range (triDart X.1 a b c) :=
        fun he => hd (mem_range_triDart_of_fst_eq he rfl)
      rw [trianglePerm_of_notMem hd, trianglePerm_of_notMem he]
  constructor
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    exact ⟨i, j, hi, hj, hio, hju, (cmp i j hi hj hio hju).mp hlt⟩
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    exact ⟨i, j, hi, hj, hio, hju, (cmp i j hi hj hio hju).mpr hlt⟩

end Descent

end FurtherProofs.RationalSurgery.LinkPoly

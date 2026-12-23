/-
Rasmussen's invariant and the rational homology of a thin knot.
-/
import Canon.Lemmas.Lee.RationalThin

/-!
# Knots with rational Khovanov homology on two diagonals

Let the rational Khovanov homology of an oriented diagram of a knot live on the diagonals
`j - 2 * i = a - 1` and `a + 1`.  Then Rasmussen's invariant is `a`
(`KhovanovB.rasmussenS_eq_of_twoDiagonals`): a cycle of Lee's complex may be changed by a
boundary in every degree in which Khovanov's homology vanishes.  Lee's two generators sit in
height `0`, so the lower diagonal in height `i` and the upper one in height `i + 1` differ only
for `i = 0, -1` (`KhovanovB.exists_poincare_of_twoDiagonals`).
-/

open scoped Manifold

namespace KhovanovB

open Diagram Module

variable {D : PD}

/-- A cycle of Lee's complex of height `k` changes by a boundary into one of degrees at least
`M`, when Khovanov's homology of height `k` vanishes in the degrees below `M` that it meets. -/
theorem exists_sub_leeDifferential_of_subsingleton (hD : D.IsPlanar) {k m : ℤ} (d : ℕ)
    (hH : ∀ j, m ≤ j → j < m + d → Subsingleton (bracketHomology ℚ D k j))
    {z : EnhancedState D → ℚ} (hz : leeDifferential D z = 0)
    (hk : ∀ x, z x ≠ 0 → x.height = k ∧ m ≤ x.qDegree) :
    ∃ w, ∀ x, (z - leeDifferential D w) x ≠ 0 → x.height = k ∧ m + d ≤ x.qDegree := by
  induction d with
  | zero => exact ⟨0, fun x hx => by simpa using hk x (by simpa using hx)⟩
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih fun j h1 h2 => hH j h1 (by push_cast; omega)
    set z' := z - leeDifferential D w with hz'
    have hdz' : leeDifferential D z' = 0 := by
      rw [hz', map_sub, hz, leeDifferential_leeDifferential_of_isPlanar hD, sub_zero]
    -- the part of the lowest degree is a cycle of Khovanov's differential
    let u : EnhancedState D → ℚ := fun x => if x.qDegree = m + d then z' x else 0
    have hu : ∀ x, u x ≠ 0 → x.height = k ∧ x.qDegree = m + d := fun x hx => by
      by_cases h : x.qDegree = m + d
      · exact ⟨(hw x fun h0 => hx (by simp only [u, if_pos h, h0])).1, h⟩
      · exact absurd (if_neg h) hx
    have hmem : u ∈ LinearMap.ker (differential ℚ D) ⊓ bracketPiece ℚ D k (m + d) := by
      refine ⟨LinearMap.mem_ker.2 (funext fun y => ?_), hu⟩
      rw [differential_apply, Pi.zero_apply]
      by_cases hy : y.qDegree = m + d
      · refine Eq.trans ?_ (congrFun hdz' y)
        rw [leeDifferential_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.qDegree = m + d
        · simp only [u, if_pos hx]
          rw [leeIncidence_eq_incidence hD x y (by omega)]
        · simp only [u, if_neg hx, zero_mul]
          by_contra hne
          have hd : m + d ≤ x.qDegree := (hw x (left_ne_zero_of_mul (Ne.symm hne))).2
          have hinc : leeIncidence D x y ≠ 0 := fun h0 =>
            right_ne_zero_of_mul (Ne.symm hne) (by rw [h0, Int.cast_zero])
          rcases (degree_of_leeIncidence_ne_zero hD hinc).2 with h | h <;> omega
      · refine Finset.sum_eq_zero fun x _ => ?_
        by_contra hne
        have := (incidence_ne_zero hD fun h0 => right_ne_zero_of_mul hne
          (by rw [h0, Int.cast_zero])).2
        have := (hu x (left_ne_zero_of_mul hne)).2
        omega
    have := hH (m + d) (by omega) (by push_cast; omega)
    obtain ⟨v, hv, hdv⟩ := (Submodule.Quotient.mk_eq_zero _).1
      ((hH (m + d) (by omega) (by push_cast; omega)).elim
        (Submodule.Quotient.mk ⟨u, hmem⟩ : bracketHomology ℚ D k (m + d)) 0)
    refine ⟨w + v, fun x hx => ?_⟩
    rw [map_add, ← sub_sub, ← hz', Pi.sub_apply] at hx
    have hlow : x.qDegree ≠ m + d := fun hxq => hx <| by
      have hx' : u x = z' x := if_pos hxq
      rw [sub_eq_zero, ← hx', ← show differential ℚ D v = u from hdv, differential_apply,
        leeDifferential_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : v b = 0
      · rw [hb, zero_mul, zero_mul]
      · have := (hv b hb).2
        rw [leeIncidence_eq_incidence hD b x (by omega)]
    suffices x.height = k ∧ m + d ≤ x.qDegree from ⟨this.1, by push_cast; omega⟩
    by_cases h1 : z' x = 0
    · rw [h1, zero_sub, neg_ne_zero, leeDifferential_apply] at hx
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have hv' := hv y (left_ne_zero_of_mul hy)
      obtain ⟨h2, h3⟩ := degree_of_leeIncidence_ne_zero hD (x := y) (y := x)
        fun h0 => hy (by rw [h0, Int.cast_zero, mul_zero])
      exact ⟨by omega, by rcases h3 with h3 | h3 <;> omega⟩
    · exact hw x h1

/-- The bracket of a diagram with homology on two diagonals has no homology off them. -/
theorem subsingleton_bracketHomology_of_twoDiagonals (o : D.Orientation) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 → Subsingleton (homology ℚ D o i j))
    {j : ℤ}
    (h1 : j + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ≠ a - 1)
    (h2 : j + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) ≠ a + 1) :
    Subsingleton (bracketHomology ℚ D
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) j) := by
  have := h 0 (j + (Finset.univ.filter fun c => D.sign o c = 1).card -
    2 * (Finset.univ.filter fun c => D.sign o c = -1).card) (by omega) (by omega)
  unfold homology at this
  convert this using 2 <;> ring

/-- For a diagram of a knot every alternating enhanced state has homological degree zero. -/
theorem height_eq_of_isDiagramOf_knot (hD : D.IsPlanar) {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : D.IsDiagramOf o K)
    (x : {x : EnhancedState D // x.IsAlternating}) :
    x.1.height = ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  obtain ⟨Φ, hΦ⟩ := exists_alternatingEquiv_height hD hK
  refine sub_eq_zero.1 ((hΦ x).trans (Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => if_neg ?_))
  rw [Subsingleton.elim i j]
  exact not_not.2 rfl

/-- **Rasmussen's invariant of a thin knot.**  If the rational Khovanov homology of a diagram of
a knot lives on the diagonals `j - 2 * i = a - 1` and `a + 1`, then `s = a`. -/
theorem rasmussenS_eq_of_twoDiagonals (hD : D.IsPlanar) {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : D.IsDiagramOf o K)
    (h1 : D.numComponentsB = 1) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 → Subsingleton (homology ℚ D o i j)) :
    rasmussenS D o = a := by
  have hmax : sMax D o = sMin D o + 2 := (rasmussen_of_isPlanar o hD h1).2.1
  have hup : sMax D o ≤ a + 1 := by
    by_contra hlt
    obtain ⟨z, hz, hzF, hzx⟩ := exists_cycle_sMax o hD h1
    obtain ⟨x, hx⟩ := exists_isAlternating hD h1
    rw [mem_qFiltration_iff] at hzF
    set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hn
    set p : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) with hp
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : EnhancedState D => y.qDegree).bddAbove
    set m : ℤ := sMax D o - p + 2 * n with hm
    obtain ⟨w, hw⟩ := exists_sub_leeDifferential_of_subsingleton hD (k := n) (m := m)
      (M + 1 - m).toNat
      (fun j h3 _ => subsingleton_bracketHomology_of_twoDiagonals o h (by omega) (by omega))
      (LinearMap.mem_ker.1 (heightPart_mem_ker n (LinearMap.mem_ker.2 hz))) (fun y hy => by
        rw [heightPart_apply] at hy
        split_ifs at hy with hh
        · exact ⟨hh, by have := hzF y hy; omega⟩
        · exact absurd rfl hy)
    have hr : heightPart D n z = leeDifferential D w := funext fun y => by
      by_contra hne
      have h3 := (hw y (sub_ne_zero.2 hne)).2
      have h4 : y.qDegree ≤ M := hM ⟨y, rfl⟩
      have := Int.self_le_toNat (M + 1 - m)
      omega
    refine hzx x hx ?_
    have h5 : leeCoord x (heightPart D n z) = leeCoord x z := by
      rw [leeCoord_apply, leeCoord_apply]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [heightPart_apply, if_pos (show (⟨x.state, ε⟩ : EnhancedState D).height = n from
        height_eq_of_isDiagramOf_knot hD hK ⟨x, hx⟩)]
    rw [← h5, hr]
    have h6 : (Submodule.Quotient.mk ⟨leeDifferential D w, LinearMap.mem_ker.2
        (leeDifferential_leeDifferential_of_isPlanar hD w)⟩ : LeeHomology D) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
    have h7 := congrFun (congrArg (leeCoordEquiv hD) h6) ⟨x, hx⟩
    rwa [map_zero, leeCoordEquiv_mk] at h7
  have hlow : a - 1 ≤ sMin D o := by
    by_contra hlt
    obtain ⟨x, hx⟩ := exists_isAlternating hD h1
    obtain ⟨φ, hφd, hφF, hφx⟩ := exists_functional_sMin o hD h1 hx
    set n : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hn
    set p : ℤ := ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) with hp
    obtain ⟨m₀, hm₀⟩ := (Set.finite_range fun y : EnhancedState D => y.qDegree).bddBelow
    set M : ℤ := a - 1 - p + 2 * n with hM
    set m : ℤ := min m₀ M with hm
    obtain ⟨w, hw⟩ := exists_sub_leeDifferential_of_subsingleton hD (k := n) (m := m) (M - m).toNat
      (fun j _ h4 => subsingleton_bracketHomology_of_twoDiagonals o h
        (by omega) (by omega))
      (leeDifferential_leeCanonicalCycle hD hx) (fun y hy =>
        ⟨(leeCanonicalCycle_height x y hy).trans (height_eq_of_isDiagramOf_knot hD hK ⟨x, hx⟩),
          (min_le_left _ _).trans (hm₀ ⟨y, rfl⟩)⟩)
    refine hφx ?_
    have h5 : leeCanonicalCycle x - leeDifferential D w ∈ qFiltration D o (sMin D o + 1) := by
      rw [mem_qFiltration_iff]
      intro y hy
      have := (hw y hy).2
      omega
    have h6 := hφF _ h5
    rwa [map_sub, hφd, sub_zero] at h6
  unfold rasmussenS
  omega

/-- **The rational homology of a thin knot.**  On the diagonals `a - 1` and `a + 1` the Poincaré
polynomial is `q ^ a * (q + q⁻¹) + (1 + t * q ^ 4) * Q` with `Q` nonnegative. -/
theorem exists_poincare_of_twoDiagonals (p : D.Edge) (hD : D.IsPlanar) {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : D.IsDiagramOf o K)
    (h1 : D.numComponentsB = 1) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 → Subsingleton (homology ℚ D o i j)) :
    ∃ Q : ℤ → ℤ → ℕ, ∀ i j, finrank ℚ (homology ℚ D o i j) =
      (if i = 0 ∧ (j = a - 1 ∨ j = a + 1) then 1 else 0) + Q i j + Q (i - 1) (j - 4) := by
  classical
  let N : ℤ → ℤ := fun i => Nat.card {x : {x : EnhancedState D // x.IsAlternating} //
    x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i}
  have hN : ∀ i, N i = if i = 0 then 2 else 0 := fun i => by
    by_cases hi : i = 0
    · rw [if_pos hi]
      simp only [N]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun x => by
        rw [hi, height_eq_of_isDiagramOf_knot hD hK x, sub_self]), Nat.card_eq_fintype_card,
        card_isAlternating_of_numComponents_eq_one hD h1]
      rfl
    · rw [if_neg hi]
      simp only [N]
      have : IsEmpty {x : {x : EnhancedState D // x.IsAlternating} //
          x.1.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i} :=
        ⟨fun x => hi (x.2.symm.trans
          (by rw [height_eq_of_isDiagramOf_knot hD hK x.1, sub_self]))⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have key : ∀ i : ℤ, 2 * ((finrank ℚ (homology ℚ D o i (2 * i + a - 1)) : ℤ) -
      finrank ℚ (homology ℚ D o (i + 1) (2 * (i + 1) + a + 1))) =
      (if i = 0 then 2 else 0) - if i + 1 = 0 then 2 else 0 := fun i => by
    rw [two_mul_finrank_homology_sub p hD o h i, ← hN, ← hN]
  have hz : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      finrank ℚ (homology ℚ D o i j) = 0 := fun i j h2 h3 => by
    have := h i j h2 h3
    exact finrank_zero_of_subsingleton
  let L : ℤ → ℕ := fun i => finrank ℚ (homology ℚ D o i (2 * i + a - 1))
  refine ⟨fun i j => if j - 2 * i = a - 1 then L i - (if i = 0 then 1 else 0) else 0,
    fun i j => ?_⟩
  dsimp only
  by_cases h2 : j - 2 * i = a - 1
  · obtain rfl : j = 2 * i + a - 1 := by omega
    have := key i
    simp only [L]
    split_ifs at this ⊢ <;> omega
  · by_cases h3 : j - 2 * i = a + 1
    · obtain rfl : j = 2 * i + a + 1 := by omega
      have := key (i - 1)
      rw [sub_add_cancel] at this
      simp only [L]
      split_ifs at this ⊢ <;> omega
    · rw [hz i j h2 h3]
      split_ifs <;> omega

end KhovanovB

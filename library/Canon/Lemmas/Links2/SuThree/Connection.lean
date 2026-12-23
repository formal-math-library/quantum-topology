import Canon.Lemmas.Links2.SuThree.Cells
import Canon.Published2.SuThree.Connection

/-!
# The connection of `su(3)` is biunitary

* `connection_apply`: the values as a function of the corners.
* `isBiunitary_connection`: the connection is biunitary, for every level.
* `im_connection`: the imaginary parts of the values on the mirrored cells.
-/

open Real ComplexConjugate

namespace Published2.SuThree
open Published2.PointedGraph Published2.Paragroup
variable {k : ℕ} {a b c d : Vertex k}

theorem connection_apply (a b c d : Vertex k) (m₁ m₂ m₃ m₄) :
    connection k (a := a) (b := b) (c := c) (d := d) m₁ m₂ m₃ m₄ = cornerValue a b c d := by
  have h0 : 0 < sineProduct k 0 0 := sineProduct_pos le_rfl le_rfl (by simp)
  have h1 (a b c : Vertex k) : √(dimSine b / sineProduct k 0 0 * (dimSine c / sineProduct k 0 0)) /
      (dimSine a / sineProduct k 0 0) = √(dimSine b * dimSine c) / dimSine a := by
    rw [div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self h0.le,
      div_div_div_cancel_right₀ h0.ne']
  have h2 (a b c d : Vertex k) : dimSine b / sineProduct k 0 0 * (dimSine c / sineProduct k 0 0) /
      (dimSine a / sineProduct k 0 0 * (dimSine d / sineProduct k 0 0)) =
      dimSine b * dimSine c / (dimSine a * dimSine d) := by
    field_simp
  rw [connection, FourGraphs.Connection.renormalized, cornerValue]
  simp only [side_eq, (weight_eq _).1, (weight_eq _).2, h1, h2]
  rfl

/-- The values on mirrored cells. -/
theorem connection_cast (m₁ : Fin ((graphPair k).perronFourGraphs.upper.adj a b))
    (m₂ : (graphPair k).perronFourGraphs.Edge a c) (m₃ : (graphPair k).perronFourGraphs.Edge b d)
    (m₄ : Fin ((graphPair k).perronFourGraphs.lower.adj c d)) :
    connection k (m₁.cast ((graphPair k).perronFourGraphs.upper.adj_comm a b)) m₃ m₂
        (m₄.cast ((graphPair k).perronFourGraphs.lower.adj_comm c d)) =
      (√((graphPair k).perronFourGraphs.upperWeight a *
          (graphPair k).perronFourGraphs.lowerWeight d /
        ((graphPair k).perronFourGraphs.upperWeight b *
          (graphPair k).perronFourGraphs.lowerWeight c)) : ℝ) *
        conj (connection k m₁ m₂ m₃ m₄) := by
  unfold connection
  exact FourGraphs.Connection.renormalized_cast (Γ := (graphPair k).perronFourGraphs) _ m₁ m₂ m₃ m₄

/-- **The connection of `su(3)` at level `k` is biunitary.** -/
theorem isBiunitary_connection (k : ℕ) : (connection k).IsBiunitary := by
  have hle (l m : Vertex k) : (principalGraph k).adj l m ≤ 1 := by
    obtain h | h := principalGraph_adj_eq l m <;> simp [h]
  have hcard (a c : Vertex k) : Fintype.card ((graphPair k).perronFourGraphs.Edge a c) ≤ 1 := by
    rw [card_edge]
    split_ifs
    exacts [zero_le_one, hle _ _, hle _ _, zero_le_one]
  have hzero (l m : Vertex k) (hlm : (l.1.1.val + 2 * l.1.2.val) % 3 = 0 ↔
      (m.1.1.val + 2 * m.1.2.val) % 3 = 0) : (principalGraph k).adj l m = 0 := by
    by_contra h
    have := parity_of_adj h
    tauto
  -- the number of vertical edges at even and odd vertices
  have he (a c : Vertex k) (ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0) :
      Fintype.card ((graphPair k).perronFourGraphs.Edge a c) = (principalGraph k).adj
        (conjugate a) c := by
    rw [card_edge, if_pos ha, ite_eq_right_iff]
    exact fun hc => (hzero _ _ (iff_of_true ((conjugate_parity a).2 ha) hc)).symm
  have ho (a c : Vertex k) (ha : ¬(a.1.1.val + 2 * a.1.2.val) % 3 = 0) :
      Fintype.card ((graphPair k).perronFourGraphs.Edge a c) = (principalGraph k).adj a
        (conjugate c) := by
    rw [card_edge, if_neg ha, ite_eq_left_iff]
    exact fun hc => (hzero _ _ (iff_of_false ha (mt (conjugate_parity c).1 hc))).symm
  refine FourGraphs.isBiunitary_of_corners ⟨hle, hle, hcard⟩ _ cornerValue
    (fun a b c d m₁ m₂ m₃ m₄ => connection_apply a b c d m₁ m₂ m₃ m₄) ?_ ?_ ?_
  · intro a d c c' hc hc'
    change _ * (principalGraph k).adj c d ≠ 0 at hc
    change _ * (principalGraph k).adj c' d ≠ 0 at hc'
    change ∑ b, ((principalGraph k).adj a b * _ : ℂ) * _ = _
    rw [mul_ne_zero_iff] at hc hc'
    by_cases ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0
    · rw [he a _ ha] at hc hc'
      have hd : (d.1.1.val + 2 * d.1.2.val) % 3 = 0 := by
        have := parity_of_adj hc.1
        have := parity_of_adj hc.2
        rw [conjugate_parity] at *
        tauto
      rw [← sum_even ha hd hc.1 ((principalGraph k).adj_comm c d ▸ hc.2) hc'.1
        ((principalGraph k).adj_comm c' d ▸ hc'.2)]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (b.1.1.val + 2 * b.1.2.val) % 3 = 0
      · rw [hzero a b (iff_of_true ha hb), Nat.cast_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      · simp only [cornerValue, if_pos ha, val_eq_swap_iff ha, ho b d hb,
          (principalGraph k).adj_comm b]
    · rw [ho a _ ha] at hc hc'
      have hce := (not_iff_comm.1 (parity_of_adj hc.1).symm).1 ha
      have hce' := (not_iff_comm.1 (parity_of_adj hc'.1).symm).1 ha
      have hd := (parity_of_adj hc.2).1 ((conjugate_parity c).1 hce)
      have hw (c : Vertex k) (hce : ((conjugate c).1.1.val + 2 * (conjugate c).1.2.val) % 3 = 0)
          (hc : (principalGraph k).adj a (conjugate c) ≠ 0 ∧ (principalGraph k).adj c d ≠ 0) :
          wayCount a d (conjugate c) ≠ 0 := by
        rw [wayCount, if_pos hce, conjugate_conjugate]
        exact mul_ne_zero hc.1 hc.2
      rw [← if_congr (Function.Involutive.injective conjugate_conjugate).eq_iff rfl rfl,
        ← sum_oddValue (hw c hce hc) (hw c' hce' hc')]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : (b.1.1.val + 2 * b.1.2.val) % 3 = 0
      · rw [he b d hb, wayCount, if_pos hb, cornerValue_of_odd ha hb, cornerValue_of_odd ha hb,
          Nat.cast_mul]
      · rw [hzero a b (iff_of_false ha hb), wayCount, if_neg hb, Nat.cast_zero, zero_mul, zero_mul,
          zero_mul]
  · intro a d b b' hb hb'
    change (principalGraph k).adj a b * _ ≠ 0 at hb
    change (principalGraph k).adj a b' * _ ≠ 0 at hb'
    change ∑ c, (_ * (principalGraph k).adj c d : ℂ) * _ = _
    rw [mul_ne_zero_iff] at hb hb'
    by_cases ha : (a.1.1.val + 2 * a.1.2.val) % 3 = 0
    · rw [ho _ d ((parity_of_adj hb.1).1 ha), (principalGraph k).adj_comm b] at hb
      rw [ho _ d ((parity_of_adj hb'.1).1 ha), (principalGraph k).adj_comm b'] at hb'
      have hd := (parity_of_adj hb.2).2 ((parity_of_adj hb.1).1 ha)
      have h := sum_even ((conjugate_parity a).2 ha) hd (c := b') (c' := b)
        (by rw [conjugate_conjugate]; exact hb'.1) hb'.2 (by rw [conjugate_conjugate]; exact hb.1)
          hb.2
      rw [← if_congr (eq_comm (a := b')) rfl rfl, ← h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [he a c ha, (principalGraph k).adj_comm c, conjugate_conjugate]
      simp only [cornerValue, if_pos ha, val_eq_swap_iff ha, returnValue_conjugate ha,
        (Function.Involutive.injective conjugate_conjugate).eq_iff, mul_comm (conj _)]
    · have hbe := (not_iff_comm.1 (parity_of_adj hb.1).symm).1 ha
      have hbe' := (not_iff_comm.1 (parity_of_adj hb'.1).symm).1 ha
      rw [he _ d hbe] at hb
      rw [he _ d hbe'] at hb'
      have hinv : Function.Involutive (conjugate (k := k)) := conjugate_conjugate
      have hw (b : Vertex k) (hbe : (b.1.1.val + 2 * b.1.2.val) % 3 = 0)
          (hb : (principalGraph k).adj a b ≠ 0 ∧ (principalGraph k).adj (conjugate b) d ≠ 0) :
          wayCount a d b ≠ 0 := by
        rw [wayCount, if_pos hbe]
        exact mul_ne_zero hb.1 hb.2
      rw [← if_congr (eq_comm (a := b')) rfl rfl, ← sum_oddValue (hw b' hbe' hb') (hw b hbe hb),
        ← Equiv.sum_comp (Function.Involutive.toPerm conjugate hinv)]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Function.Involutive.coe_toPerm, ho a _ ha, conjugate_conjugate, cornerValue_of_odd ha hbe,
        cornerValue_of_odd ha hbe', conjugate_conjugate, oddValue_comm, oddValue_comm a d b',
        mul_comm (conj _), wayCount]
      split_ifs with h
      · rw [Nat.cast_mul]
      · rw [hzero a e (iff_of_false ha h), Nat.cast_zero, zero_mul]
  · intro a b c d h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := by simpa only [mul_ne_zero_iff] using h
    obtain ⟨m₂⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h2)
    obtain ⟨m₃⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h3)
    have h5 := connection_cast ⟨0, Nat.pos_of_ne_zero h1⟩ m₂ m₃ ⟨0, Nat.pos_of_ne_zero h4⟩
    rwa [connection_apply, connection_apply] at h5

/-- The imaginary parts of the values on the mirrored cells. -/
theorem im_connection (ha : ¬(a.1.1.val + 2 * a.1.2.val) % 3 = 0)
    (m₁ : Fin ((graphPair k).perronFourGraphs.upper.adj a b))
    (m₂ : (graphPair k).perronFourGraphs.Edge a c) (m₃ : (graphPair k).perronFourGraphs.Edge b d)
    (m₄ : Fin ((graphPair k).perronFourGraphs.lower.adj c d)) :
    (connection k m₁ m₂ m₃ m₄).im = if c = conjugate b then -sin (π / (k + 3)) else 0 := by
  have hab : (principalGraph k).adj a b ≠ 0 := m₁.pos.ne'
  have hb := (not_iff_comm.1 (parity_of_adj hab).symm).1 ha
  rw [connection_apply, cornerValue_of_odd ha hb]
  split_ifs with h
  · have hd : (principalGraph k).adj (conjugate b) d ≠ 0 := by
      have h1 := (Fintype.card_pos_iff.2 ⟨m₃⟩).ne'
      rw [card_edge, if_pos hb, ne_eq, ite_eq_left_iff, Classical.not_imp] at h1
      exact h1.2
    obtain ⟨i, h3, h4⟩ := (adj_conjugate_ne_zero_iff hb).1 hd
    rw [(principalGraph k).adj_comm] at hab
    obtain ⟨j, h1, h2⟩ := (adj_ne_zero_iff_of_even hb).1 hab
    have h5 : sin (angle b a d) ≠ 0 := by
      rw [← angleAt_val, h1, h2, angleAt_eq j h3 h4]
      exact sin_axialAngle_ne_zero (sin_angle_pos k).ne' j
        (by rw [← dimSine_eq' h3 h4]; exact (dimSine_pos d).ne')
    rw [h, conjugate_conjugate, oddValue_self, ← neg_mul, ← Complex.ofReal_neg,
      Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, sin_neg, mul_neg, div_mul_cancel₀ _ h5]
  · rw [oddValue_of_ne fun h' => h (by rw [h', conjugate_conjugate]), Complex.ofReal_im]

end Published2.SuThree

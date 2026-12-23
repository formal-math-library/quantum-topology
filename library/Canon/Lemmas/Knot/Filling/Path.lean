/-
Transverse polygons with fillings.
-/
import Canon.Lemmas.Knot.Filling.Batch
import Canon.Lemmas.Knot.Transverse.ContactBounds

/-!
# Filled transverse polygons

* `Knot.Filling.pathEdges B q`: the oriented edges of a family of closed polygonal paths.
* `Knot.Filling.IsFilledPath`: a transverse polygon with a filling that is clear at the clockwise
  edges, whose neighbours rise.
* `Knot.Filling.IsFilledPath.subdivide`: more break points keep all this.
-/

open PolyLink

noncomputable section

namespace Knot.Filling

variable {n : ℕ}

/-- The oriented edges of a family of polygonal paths. -/
def pathEdges (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) : Set (R3 × R3) :=
  {e | ∃ i a b, IsGap (B i) a b ∧ e = (q i a, q i b)}

/-- An injective transverse polygon without radial edges that has a filling which is clear at
the clockwise edges, all edges at whose ends rise. -/
structure IsFilledPath (B : Fin n → Set ℝ) (γ μ C : ℝ) (q : Fin n → ℝ → R3) : Prop where
  /-- The paths are transverse polygons. -/
  trans : IsTransPath B γ μ C q
  /-- They are injective. -/
  inj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- No edge is radial. -/
  ne : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0
  /-- There is a filling, clear at the clockwise edges. -/
  filled : ∃ S δ, 0 < δ ∧ IsFilling (pathEdges B q) S ∧
    ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → RightClear δ S (q i a) (q i b)
  /-- The edges at the ends of a clockwise edge rise. -/
  rises : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
    Rises (pathEdges B q) (q i a) ∧ Rises (pathEdges B q) (q i b)

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- A family of closed polygonal paths has finitely many edges. -/
theorem finite_pathEdges (h : IsTransPath B γ μ C q) : (pathEdges B q).Finite := by
  refine ((Set.finite_univ (α := Fin n)).biUnion fun i _ => ((h.breaks i).finite_gaps).image
    fun p => (q i p.1, q i p.2)).subset ?_
  rintro e ⟨i, a, b, hg, rfl⟩
  obtain ⟨k, hk, hk'⟩ := (h.breaks i).exists_shift_mem hg
  exact Set.mem_biUnion (Set.mem_univ i) ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), ⟨hk, hk'⟩,
    by simp only [(h.periodic i).int_mul k _]⟩

/-- The edges cover the values of the paths. -/
theorem carrier_pathEdges (h : IsTransPath B γ μ C q) :
    carrier (pathEdges B q) = ⋃ i, Set.range (q i) := by
  ext X
  simp only [mem_carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨e, ⟨i, a, b, hg, rfl⟩, hX⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hX
    have hd := sub_pos.2 hg.2.2.1
    refine ⟨i, a + s * (b - a), ?_⟩
    rw [h.apply_of_gap hg ⟨by nlinarith, by nlinarith⟩, add_sub_cancel_left, mul_div_assoc,
      div_self hd.ne', mul_one]
  · rintro ⟨i, t, rfl⟩
    obtain ⟨a, b, hg, hat, htb⟩ := (h.breaks i).exists_gap t
    have hd := sub_pos.2 hg.2.2.1
    refine ⟨_, ⟨i, a, b, hg, rfl⟩, mem_segment_iff.2 ⟨(t - a) / (b - a),
      div_nonneg (sub_nonneg.2 hat) hd.le, (div_le_one hd).2 (by linarith),
      h.apply_of_gap hg ⟨hat, htb.le⟩⟩⟩

/-- **More break points** keep a filled transverse polygon. -/
theorem IsFilledPath.subdivide (h : IsFilledPath B γ μ C q) {B' : Fin n → Set ℝ} {γ' : ℝ}
    (hB' : ∀ i, IsBreakSet (B' i) γ') (hsub : ∀ i, B i ⊆ B' i) :
    IsFilledPath B' γ' μ C q := by
  obtain ⟨S, δ, hδ, hS, hclear⟩ := h.filled
  obtain ⟨h', hcr⟩ := h.trans.subdivide hB' hsub
  -- a new edge as a part of an old one
  have hpart : ∀ i x y, IsGap (B' i) x y → ∃ a b, IsGap (B i) a b ∧ ∃ s r : ℝ, 0 ≤ s ∧ s < r ∧
      r ≤ 1 ∧ q i x = q i a + s • (q i b - q i a) ∧ q i y = q i a + r • (q i b - q i a) ∧
      cross2 (q i x) (q i y) = (r - s) * cross2 (q i a) (q i b) ∧
      (0 < s → x ∉ B i) ∧ (r < 1 → y ∉ B i) := by
    intro i x y hxy
    obtain ⟨a, b, hg, hax, hyb, hc⟩ := hcr i x y hxy
    have hd := sub_pos.2 hg.2.2.1
    have hlt := hxy.2.2.1
    refine ⟨a, b, hg, (x - a) / (b - a), (y - a) / (b - a), div_nonneg (sub_nonneg.2 hax) hd.le,
      div_lt_div_of_pos_right (by linarith) hd, (div_le_one hd).2 (by linarith),
      h.trans.apply_of_gap hg ⟨hax, by linarith⟩, h.trans.apply_of_gap hg ⟨by linarith, hyb⟩,
      by rw [hc]; ring, fun hs hx => ?_, fun hr hy => ?_⟩
    · rw [lt_div_iff₀ hd, zero_mul, sub_pos] at hs
      exact hg.notMem hx hs (by linarith)
    · rw [div_lt_one hd] at hr
      exact hg.notMem hy (by linarith) (by linarith)
  have hbad : ∀ i x y, IsGap (B' i) x y → cross2 (q i x) (q i y) < 0 → ∃ a b, IsGap (B i) a b ∧
      cross2 (q i a) (q i b) < 0 ∧ ∃ s r : ℝ, 0 ≤ s ∧ s < r ∧ r ≤ 1 ∧
      q i x = q i a + s • (q i b - q i a) ∧ q i y = q i a + r • (q i b - q i a) := by
    intro i x y hxy hneg
    obtain ⟨a, b, hg, s, r, hs, hsr, hr, e1, e2, e3, -, -⟩ := hpart i x y hxy
    exact ⟨a, b, hg, neg_of_mul_neg_right (e3 ▸ hneg) (sub_nonneg.2 hsr.le),
      s, r, hs, hsr, hr, e1, e2⟩
  refine ⟨h', h.inj, fun i x y hxy => ?_, ⟨S, δ, hδ, hS.subdivide (finite_pathEdges h')
    ((carrier_pathEdges h').trans (carrier_pathEdges h.trans).symm) ?_, ?_⟩, ?_⟩
  · obtain ⟨a, b, hg, s, r, -, hsr, -, -, -, e3, -, -⟩ := hpart i x y hxy
    rw [e3]
    exact mul_ne_zero (sub_pos.2 hsr).ne' (h.ne i a b hg)
  · rintro e ⟨i, x, y, hxy, rfl⟩
    obtain ⟨a, b, hg, s, r, hs, hsr, hr, e1, e2, -, -, -⟩ := hpart i x y hxy
    exact ⟨(q i a, q i b), ⟨i, a, b, hg, rfl⟩, s, r, hs, hsr, hr, e1, e2⟩
  · intro i x y hxy hneg
    obtain ⟨a, b, hg, hc, s, r, hs, hsr, hr, e1, e2⟩ := hbad i x y hxy hneg
    rw [e1, e2]
    exact (hclear i a b hg hc).part hs hsr hr
  · intro i x y hxy hneg
    obtain ⟨a, b, hg, hc, s, r, hs, hsr, hr, e1, e2⟩ := hbad i x y hxy hneg
    obtain ⟨hra, hrb⟩ := h.rises i a b hg hc
    have habz : q i a 2 < q i b 2 := hra _ ⟨i, a, b, hg, rfl⟩ (Or.inl rfl)
    -- the edges at a break point of an edge with rising neighbours rise
    have key : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        Rises (pathEdges B' q) (q i a + σ • (q i b - q i a)) := by
      intro σ hσ e he hev
      obtain ⟨j, u, v, huv, rfl⟩ := he
      obtain ⟨c, d, hg', s', r', hs', hsr', hr', f1, f2, -, g1, g2⟩ := hpart j u v huv
      suffices hcd : q j c 2 < q j d 2 by
        simp only [f1, f2, lineMap_apply']
        nlinarith
      set t := a + σ * (b - a) with ht
      have hd := sub_pos.2 hg.2.2.1
      have htI : t ∈ Set.Icc a b := ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
      have hqt : q i t = q i a + σ • (q i b - q i a) := by
        rw [h.trans.apply_of_gap hg htI, ht, add_sub_cancel_left, mul_div_assoc, div_self hd.ne',
          mul_one]
      -- the parameter of the end in the gap of the old edge
      obtain ⟨w, hwv, hw⟩ : ∃ w, (w = u ∨ w = v) ∧ q j w = q i t := by
        rcases hev with hev | hev
        · exact ⟨u, Or.inl rfl, hev.trans hqt.symm⟩
        · exact ⟨v, Or.inr rfl, hev.trans hqt.symm⟩
      obtain ⟨rfl, k, hk⟩ := h.inj j i w t hw
      by_cases hwB : w ∈ B j
      · -- an end of the old edge
        have htB : t ∈ B j := by
          have := (h.trans.breaks j).add_int_mul_mem hwB (-k)
          rwa [show w + ((-k : ℤ) : ℝ) * (2 * Real.pi) = t by push_cast; linarith] at this
        rcases htI.1.eq_or_lt with hta | hta
        · refine hra _ ⟨j, c, d, hg', rfl⟩ ?_
          rw [hta, ← hw]
          rcases hwv with rfl | rfl
          · exact Or.inl (by rw [f1, (le_antisymm (le_of_not_gt fun hs0 => g1 hs0 hwB) hs')]; simp)
          · exact Or.inr (by rw [f2, (le_antisymm hr' (le_of_not_gt fun hr1 => g2 hr1 hwB))]; simp)
        rcases htI.2.eq_or_lt with htb | htb
        · refine hrb _ ⟨j, c, d, hg', rfl⟩ ?_
          rw [← htb, ← hw]
          rcases hwv with rfl | rfl
          · exact Or.inl (by rw [f1, (le_antisymm (le_of_not_gt fun hs0 => g1 hs0 hwB) hs')]; simp)
          · exact Or.inr (by rw [f2, (le_antisymm hr' (le_of_not_gt fun hr1 => g2 hr1 hwB))]; simp)
        · exact (hg.notMem htB hta htb).elim
      · -- inside the old edge
        have hgk := hg.shift (h.trans.breaks j) k
        obtain ⟨c', d', hcd', hcu, hvd, -⟩ := hcr j u v huv
        have huv' := huv.2.2.1
        have hwI : w ∈ Set.Icc c' d' := by
          rcases hwv with rfl | rfl <;> constructor <;> linarith
        have hwk : a + k * (2 * Real.pi) ≤ w ∧ w ≤ b + k * (2 * Real.pi) :=
          ⟨by linarith [htI.1], by linarith [htI.2]⟩
        have hne' : ∀ z ∈ B j, w ≠ z := fun z hz e => hwB (e ▸ hz)
        have hw1 : a + k * (2 * Real.pi) < w := hwk.1.lt_of_ne (hne' _ hgk.1).symm
        have hw2 : w < b + k * (2 * Real.pi) := hwk.2.lt_of_ne (hne' _ hgk.2.1)
        obtain rfl : c' = a + k * (2 * Real.pi) := by
          rcases lt_trichotomy c' (a + k * (2 * Real.pi)) with hlt | he | hgt
          · exact (hcd'.notMem hgk.1 hlt (by linarith [hwI.2])).elim
          · exact he
          · exact (hgk.notMem hcd'.1 hgt (by linarith [hwI.1])).elim
        obtain rfl : d' = b + k * (2 * Real.pi) := hcd'.eq_of_left hgk
        have hperj : ∀ z, q j (z + k * (2 * Real.pi)) = q j z := fun z =>
          (h.trans.periodic j).int_mul k z
        have hqu : q j v 2 - q j u 2 =
            (v - u) / (b - a) * (q j b 2 - q j a 2) := by
          have := congrArg (fun z : R3 => z 2) ((h.trans.pl j).chord hcd'.2.2.1 hcd'.2.2.2 hcu
            huv'.le hvd)
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hperj] at this
          rw [this]
          congr 2
          ring
        have hpos : 0 < (v - u) / (b - a) * (q j b 2 - q j a 2) :=
          mul_pos (div_pos (sub_pos.2 huv') hd) (sub_pos.2 habz)
        simp only [f1, f2, lineMap_apply'] at hqu
        by_contra hle
        push Not at hle
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hsr'.le) (sub_nonpos.2 hle)
        linarith
    rw [e1, e2]
    exact ⟨key s ⟨hs, by linarith⟩, key r ⟨by linarith, hr⟩⟩

end Knot.Filling

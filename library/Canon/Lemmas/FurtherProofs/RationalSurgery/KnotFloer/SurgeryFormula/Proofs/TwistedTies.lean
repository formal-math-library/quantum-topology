/-
Crossings of the twisted surgery triangle whose windows and lifts close up.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedClosure
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallCrossing

/-!
# Crossings that close up

The edges of a triangle or of a disc on the two twisted curves pass equally many windows when its
domain does not change along the horizontal segment, and their lifts close up.  When also the
crossings at their ends are at one place, these two equations fix the strands: at a first corner
the crossing of the second curve is the one matched with that of the first, at a second corner
the residue is that of the corner and the label is the number of passages of the radius of the
longitude on the meridian, and for a positive slope no disc leads from a matched crossing of the
descent to one of the turns.

## Main definitions

* `KnotFloer.SurgeryFormula.crossingPlace`: the place of a crossing.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.turn_strand_mem`: the strands of the turns.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.eq_of_closure_first`, `eq_of_closure_second`,
  `false_of_closure_middle`: the three closures.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The place of a crossing: its point of the meridian, or its place between the windows. -/
def crossingPlace {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    {F : WindingFrame S (t + 1)} {L : ℤ → ℝ → ℝ} {q : ℕ} {P : Type*}
    (z : Crossing F L q P) : Circle ⊕ P :=
  z.map (fun w => w.1.1) Prod.fst

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- A level less than a turn below the base, above the last slot before, is above exactly the
slots of the negative strands. -/
theorem slot_lt_iff {x : ℝ} (h1 : ε * q - 2 * π ≤ x) (h2 : x < 0) (j : ℤ) :
    (slotLevel q ε j < x ↔ j < 0) ∧ (x < slotLevel q ε j ↔ 0 ≤ j) := by
  obtain ⟨s1, s2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hπ := Real.pi_pos
  rcases lt_or_ge j 0 with h | h
  · have hd : j / (q : ℤ) ≤ -1 := by
      have := Int.ediv_neg_of_neg_of_pos h hq
      omega
    have hd' : ((j / q : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hd
    have hlt : slotLevel q ε j < x := by nlinarith
    exact ⟨iff_of_true hlt h, iff_of_false hlt.not_gt h.not_ge⟩
  · have hd' : (0 : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast Int.ediv_nonneg h hq.le
    have hlt : x < slotLevel q ε j := by nlinarith
    exact ⟨iff_of_false hlt.not_gt h.not_gt, iff_of_true hlt h⟩

omit [RiemannSurface S] in
/-- **The strands of the turns over one period** are those between zero and `n`. -/
theorem turn_strand_mem {i : Fin (t + 1)} {w : Circle} (hx : coreLevel F.s₀ w ∈ F.level F.μ i)
    {j : ℤ}
    (hj : coreLevel F.s₀ w - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n))) :
    (0 ≤ j ∧ j < n) ∨ (n ≤ j ∧ j < 0) := by
  obtain ⟨h1, h2⟩ := D.coreLevel_bounds hx
  have hlo : ε * q - 2 * π ≤ coreLevel F.s₀ w - b := by linarith [D.lt_gap]
  have hhi : coreLevel F.s₀ w - b < 0 := by linarith [D.radius_lt, D.neg, D.first.gap.pos]
  simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff, (D.slot_lt_iff hlo hhi _).1,
    (D.slot_lt_iff hlo hhi _).2] at hj
  omega

omit [RiemannSurface S] in
/-- A crossing of the first curve in the band is in the zone of the turns, on such a strand. -/
theorem first_crossing_mem {z : Circle × ℤ × ℝ}
    (hz : ∃ i, coreLevel F.s₀ z.1 ∈ F.level F.μ i)
    (hl : b + turnLevel q n ε z.2.1 z.2.2 = coreLevel F.s₀ z.1) :
    z.2.2 ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧
      coreLevel F.s₀ z.1 - b ∈ uIoo (slotLevel q ε z.2.1) (slotLevel q ε (z.2.1 - n)) := by
  obtain ⟨i, hi⟩ := hz
  simpa using D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (j := z.2.1) (θ := z.2.2)
    (by simpa using hl)

variable {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2) [NeZero m]
  {M : Fin (t + 1) → ℝ × ℝ → ℝ} (hM : IsBandLifts F M) {R : ℝ × ℝ → ℝ}
  (hR : IsGapLift T ι F a₀ δ₀ σ η (M F.μ) R) {Hγ Hδ : ℝ → ℝ}
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)

include hM hδ

section First

include hX hη hR hγ

omit [RiemannSurface S] in
/-- **A first corner closes up only with the matched crossing**, and only for the residue of its
strand, along at most two windows of the first curve. -/
theorem eq_of_closure_first {i : ℤ} {θc : ℝ} (hθc : θc ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hlev : twistLevel q n m a ε (b + c) (i + m * q) θc = b + turnLevel q n ε i θc)
    {z z' : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P}
    (hplace : crossingPlace z' = crossingPlace z) {sγ eγ sδ eδ : ℝ}
    (hsγ : Circle.exp sγ = strandParam a₀ δ₀ q n i θc)
    (heγ : Circle.exp eγ = crossingParam F a₀ δ₀ q n ε b
      (fun j θ => b + turnLevel q n ε j θ) X z)
    (hsδ : Circle.exp sδ = crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inl z')))
    (heδ : Circle.exp eδ = strandParam a₀ δ₀ q (n + q * m) (i + m * q) θc)
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sγ) (q * eγ) +
      crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0)
    (hlift : Hγ eγ - Hγ sγ + (Hδ eδ - Hδ sδ) = 0) :
    z' = z ∧ (q : ℤ) ∣ i - smallStrand n z ∧ |(q : ℝ) * (eγ - sγ)| ≤ 4 * π := by
  have hθc' : |θc| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθc.1], by linarith [hθc.2]⟩
  obtain ⟨Wt, lt, et, eyt, ft⟩ := D.first.exists_strand_window (by linarith [hθc.1])
    (by linarith [hθc.2]) hsγ
  obtain ⟨Wu, lu, eu, eyu, fu⟩ := D.second.exists_strand_window (by linarith [hθc.1])
    (by linarith [hθc.2]) heδ
  have Ht := hγ.apply_strand D.first hθc' et eyt hM
  have Hu := hδ.apply_strand D.second hθc' eu eyu hM
  rw [hlev] at Hu
  simp only [crossCount] at hpass
  have key : ∀ {W l W' l' j j' : ℤ}, j = n * W + l * q → j' = (n + q * m) * W' + l' * q →
      W - Wt + Wu - W' = 0 → (l : ℝ) - lt + lu - l' = 0 → j' = j + m * q * (W' - Wu + 1) := by
    intro W l W' l' j j' ej ej' hW hl
    have hl' : l - lt + lu - l' = 0 := by exact_mod_cast hl
    linear_combination ej' - ej + et - eu - n * hW - (q : ℤ) * hl'
  have hπ := Real.two_pi_pos
  rcases z with ⟨⟨w, J, θ⟩, hθ, hi, hl⟩ | ⟨p, r⟩ <;>
    rcases z' with ⟨⟨w', J', θ'⟩, hθ', hi', hl'⟩ | ⟨p', r'⟩ <;>
    simp only [crossingPlace, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
      Sum.inr.injEq] at hplace
  · subst hplace
    simp only at hθ hθ' hi hi' hl hl'
    obtain ⟨hz1, hz2⟩ := D.first_crossing_mem (z := (w', J, θ)) hi hl
    obtain ⟨hz1', hz2'⟩ := D.first_crossing_mem (z := (w', J', θ')) hi' hl'
    simp only at hz1 hz2 hz1' hz2'
    obtain ⟨k, hk⟩ := hi
    simp only [crossingParam, twistCrossing] at heγ hsδ
    obtain ⟨h5, h6⟩ := D.turnHeight_spec hk hz2'
    obtain ⟨W, l, ej, ey, fe⟩ :=
      D.first.exists_strand_window (by linarith [hz1.1]) hz1.2.le heγ
    obtain ⟨W', l', ej', ey', fe'⟩ :=
      D.second.exists_strand_window (by linarith [h5.1]) h5.2.le hsδ
    have He := hγ.apply_strand D.first hθ.le ej ey hM
    have He' := hδ.apply_strand D.second (abs_le.2 ⟨by linarith [h5.1], h5.2.le⟩) ej' ey' hM
    rw [hl, hM.level_eq hk (hθ.trans (by norm_num))] at He
    rw [h6, hM.level_eq hk (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)] at He'
    rw [fe, ft, fu, fe'] at hpass
    rw [He, Ht, Hu, He'] at hlift
    have e := key ej ej' (by omega) (mul_right_cancel₀ hπ.ne'
      (show ((l : ℝ) - lt + lu - l') * (2 * π) = 0 * (2 * π) by linarith))
    have hd : J' - J = 0 := Int.eq_zero_of_abs_lt_dvd (m := m * (q : ℤ))
      ⟨W' - Wu, by linear_combination e⟩ (by
        have := D.turn_strand_mem hk hz2
        have := D.turn_strand_mem hk hz2'
        have hn := abs_lt.1 (show |n| < m * (q : ℤ) by rw [mul_comm]; exact D.slope_lt)
        rw [abs_lt]
        omega)
    obtain rfl : J' = J := by omega
    obtain rfl := (existsUnique_turnLevel (x := coreLevel F.s₀ w') hz2).unique
      ⟨hz1', hl'⟩ ⟨hz1, hl⟩
    have h0 : (m : ℤ) * q * (W' - Wu) = 0 := by linear_combination -e
    have hW : W' - Wu = 0 :=
      (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (by exact_mod_cast NeZero.ne m)
        (by exact_mod_cast D.first.strands.pos.ne'))
    obtain rfl : W = Wt := by omega
    refine ⟨rfl, ⟨lt - l, ?_⟩, ?_⟩
    · simp only [smallStrand]
      linear_combination et - ej
    · have hπ' := Real.pi_gt_three
      have hb : ∀ u : ℝ, |u| ≤ 1 → |δ₀ * u| ≤ 1 := fun u hu => by
        rw [abs_mul, abs_of_pos D.first.frame.pos]
        exact mul_le_one₀ D.first.frame.le_one (abs_nonneg u) hu
      have b₁ := abs_le.1 (hb θc (hθc'.trans (by norm_num)))
      have hθ₁ : |θ'| ≤ 1 := abs_le.2 ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
      have b₂ := abs_le.1 (hb θ' hθ₁)
      rw [mul_sub, ey, eyt, abs_le]
      constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2]
  · subst hplace
    simp only [crossingParam, twistCrossing] at heγ hsδ
    have hu := D.residue_near hη (d := 0) ⟨D.neg.le, le_rfl⟩ r
    have hu' := D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r'
    rw [add_zero] at hu
    obtain ⟨W, l, ej, ey, fe⟩ := D.first.exists_gap_window (hX.mem _ _ hu) heγ
    obtain ⟨W', l', ej', ey', fe'⟩ := D.second.exists_gap_window (hX.mem _ _ hu') hsδ
    have He := hγ.apply_gap D.first (hX.mem _ _ hu) ej ey
    have He' := hδ.apply_gap D.second (hX.mem _ _ hu') ej' ey'
    rw [hR.place_eq D.first.frame D.first.gap hX _ hu] at He
    rw [hR.place_eq D.first.frame D.first.gap hX _ hu'] at He'
    rw [fe, ft, fu, fe'] at hpass
    rw [He, Ht, Hu, He'] at hlift
    have e := key ej ej' (by omega) (mul_right_cancel₀ hπ.ne'
      (show ((l : ℝ) - lt + lu - l') * (2 * π) = 0 * (2 * π) by linarith))
    have hd : ((r' : ℕ) : ℤ) - (r : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd (m := (q : ℤ))
      ⟨m * (W' - Wu + 1), by linear_combination e⟩ (by
        have := r.2
        have := r'.2
        rw [abs_lt]
        omega)
    obtain rfl : r' = r := Fin.ext (by omega)
    have h0 : (m : ℤ) * q * (W' - Wu + 1) = 0 := by linear_combination -e
    have hW : W' - Wu + 1 = 0 :=
      (mul_eq_zero.1 h0).resolve_left (mul_ne_zero (by exact_mod_cast NeZero.ne m)
        (by exact_mod_cast D.first.strands.pos.ne'))
    obtain rfl : Wt = W + 1 := by omega
    refine ⟨rfl, ⟨lt - l, ?_⟩, ?_⟩
    · simp only [smallStrand]
      linear_combination et - ej
    · have hπ' := Real.pi_gt_three
      obtain ⟨hx1, hx2⟩ := hX.mem p' _ hu
      have h0' : 0 ≤ θc := by linarith [hθc.1]
      have h1' : θc ≤ 1 := by linarith [hθc.2]
      have b₁ : δ₀ * θc ≤ 1 := mul_le_one₀ D.first.frame.le_one h0' h1'
      have b₂ : 0 ≤ δ₀ * θc := mul_nonneg D.first.frame.pos.le h0'
      rw [mul_sub, ey, eyt, abs_le]
      push_cast
      constructor <;> linarith [hx1, hx2, b₁, b₂, D.first.frame.pos]

end First

omit [RiemannSurface S] in
/-- **A second corner closes up only with a crossing of its residue**, and then the label is the
number of passages of the radius of the longitude on the meridian. -/
theorem eq_of_closure_second (w : CoreCrossing F) (k k' : Fin q) (l : ZMod m) {sδ eδ A B : ℝ}
    (hsδ : Circle.exp sδ = strandParam a₀ δ₀ q (n + q * m) (k' : ℕ) 0)
    (heδ : Circle.exp eδ = crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inr ((w, k), l))))
    (hA : Circle.exp A = w.1)
    (hB : Circle.exp B = Circle.exp (twistLevel q n m a ε (b + c) (k' : ℕ) 0))
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0)
    (hlift : Hδ eδ - Hδ sδ + (M F.μ (B, 0) - M F.μ (A, 0)) = 0) :
    k' = k ∧ ((crossCount F.s₀ A B : ℤ) : ZMod m) = l := by
  have hπ := Real.two_pi_pos
  obtain ⟨i, hi⟩ := w.2
  obtain ⟨h5, h6⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k l)
  simp only [crossingParam, twistCrossing] at heδ
  obtain ⟨Wv, lv, ev, eyv, fv⟩ :=
    D.second.exists_strand_window (by linarith [h5.1]) (by linarith [h5.2]) heδ
  obtain ⟨Wt, lt, et, eyt, ft⟩ :=
    D.second.exists_strand_window (by norm_num) (by norm_num) hsδ
  have Hv := hδ.apply_strand D.second (abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)
    ev eyv hM
  have Ht := hδ.apply_strand D.second (by norm_num) et eyt hM
  rw [h6, hM.level_eq hi (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)] at Hv
  obtain ⟨kA, hkA⟩ := Circle.exp_eq_exp.1 (hA.trans (exp_coreLevel F.s₀ w.1).symm)
  obtain ⟨kB, hkB⟩ := Circle.exp_eq_exp.1 hB
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hlev : twistLevel q n m a ε (b + c) (k' : ℕ) 0 =
      b + c + ε * (k' : ℕ) - π * (2 * a + 1) := by
    rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_middle ⟨by norm_num, by norm_num⟩,
      slotLevel, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast k'.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast k'.2)]
    simp
  simp only [crossCount] at hpass
  rw [fv, ft] at hpass
  obtain rfl : Wv = Wt := by omega
  set ii : ℤ := ((l + (a : ZMod m)).val : ℤ) with hii
  rw [descentStrand, ← hii] at ev
  have hd : ((k : ℕ) : ℤ) - (k' : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd (m := (q : ℤ))
    ⟨lv - lt - ii, by linear_combination ev - et⟩ (by
      have := k.2
      have := k'.2
      rw [abs_lt]
      omega)
  obtain rfl : k' = k := Fin.ext (by omega)
  have hlv : lv - lt = ii := mul_left_cancel₀ hq.ne' (by linear_combination et - ev)
  rw [Hv, Ht, hkA, hkB, hM.add_int_mul, hM.add_int_mul] at hlift
  have hk : kB - kA = ii := by
    have h : ((kB : ℝ) - kA - (lv - lt : ℤ)) * (2 * π) = 0 * (2 * π) := by
      push_cast
      linarith
    have h' : (kB : ℝ) - kA - (lv - lt : ℤ) = 0 := mul_right_cancel₀ hπ.ne' h
    have h'' : kB - kA - (lv - lt) = 0 := by exact_mod_cast h'
    omega
  refine ⟨rfl, ?_⟩
  obtain ⟨hc1, hc2⟩ := D.coreLevel_bounds hi
  have hηp := D.first.gap.pos
  have fA : ⌊(A - F.s₀) / (2 * π)⌋ = kA - 1 := by
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ, hkA]
    push_cast
    constructor <;> nlinarith
  have fB : ⌊(B - F.s₀) / (2 * π)⌋ = kB - a - 1 := by
    have hk1 : ε * (k' : ℕ) ≤ ε * q :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast k'.2.le) D.width_pos.le
    have hk0 : (0 : ℝ) ≤ ε * (k' : ℕ) := mul_nonneg D.width_pos.le (Nat.cast_nonneg _)
    rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ, hkB, hlev]
    push_cast
    constructor <;> nlinarith [D.radius_lt, D.lt_half, D.neg]
  rw [crossCount, fA, fB, show kB - a - 1 - (kA - 1) = ii - (a : ℤ) by omega, hii]
  push_cast
  rw [ZMod.natCast_zmod_val, add_sub_cancel_right]

omit [RiemannSurface S] in
/-- **For a positive slope no crossing of the descent closes up with one of the turns** at one
place. -/
theorem false_of_closure_middle (hn : 0 < n) (w : CoreCrossing F) (k : Fin q) (l : ZMod m)
    (z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P)
    (hplace : crossingPlace z = .inl w.1) {s e : ℝ}
    (hs : Circle.exp s = crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inr ((w, k), l))))
    (he : Circle.exp e = crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inl z)))
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * s) (q * e) = 0)
    (hlift : Hδ e - Hδ s = 0) : False := by
  rcases z with ⟨⟨w', J, θ⟩, hθ, hi', hl⟩ | z <;>
    simp only [crossingPlace, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq] at hplace
  subst hplace
  simp only at hθ hi' hl
  obtain ⟨-, hz⟩ := D.first_crossing_mem (z := (w.1, J, θ)) hi' hl
  obtain ⟨i, hi⟩ := w.2
  obtain ⟨h5, h6⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k l)
  obtain ⟨h7, h8⟩ := D.turnHeight_spec (m := m) (a := a) hi hz
  simp only [crossingParam, twistCrossing] at hs he
  obtain ⟨W, l₁, ej, ey, fe⟩ :=
    D.second.exists_strand_window (by linarith [h5.1]) (by linarith [h5.2]) hs
  obtain ⟨W', l₂, ej', ey', fe'⟩ :=
    D.second.exists_strand_window (by linarith [h7.1]) h7.2.le he
  have He := hδ.apply_strand D.second (abs_le.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩) ej ey hM
  have He' := hδ.apply_strand D.second (abs_le.2 ⟨by linarith [h7.1], h7.2.le⟩) ej' ey' hM
  rw [h6, hM.level_eq hi (abs_lt.2 ⟨by linarith [h5.1], by linarith [h5.2]⟩)] at He
  rw [h8, hM.level_eq hi (abs_lt.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩)] at He'
  rw [He, He'] at hlift
  simp only [crossCount] at hpass
  rw [fe, fe'] at hpass
  obtain rfl : W' = W := by omega
  have h' : (l₁ : ℝ) - l₂ = 0 := mul_right_cancel₀ Real.two_pi_pos.ne'
    (show ((l₁ : ℝ) - l₂) * (2 * π) = 0 * (2 * π) by linarith)
  obtain rfl : l₁ = l₂ := by exact_mod_cast sub_eq_zero.1 h'
  have := descentStrand_mem (a := a) k l
  have h9 := D.turn_strand_mem hi hz
  simp only at h9
  omega

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

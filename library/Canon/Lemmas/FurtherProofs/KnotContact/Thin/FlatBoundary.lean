/-
The words of the discs between two slices of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ArcTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepDirections

/-!
# Boundaries between two slices

The boundary of a disc between two slices of a thin knot along a braid word in blocks jumps from
strand to strand by chords of nearly the same direction.  The strands leave few ways to do so, and
these are the flat words.

## Main definitions

* `KnotContact.Thin.Blocks.HasPlaces`: the places of the strands near the wide slices.
* `KnotContact.Thin.Blocks.HasEnds`: the ends of a chord.

## Main result

* `KnotContact.Thin.Blocks.flatWord_of_hasEnds`
-/

open Set Braid

noncomputable section

namespace KnotContact.Thin.Blocks

open Compactness (Chord)

variable {n m k : ℕ} {β : Blocks n} {q : ℕ} {D g η τ φ ε : ℝ} {r z : Fin n → ℝ → ℝ}

section Words

variable {len : SlicedChord n m → ℝ} {s : ZMod (2 * m)} {c : Fin (k + 1) → Fin n}
  {y : Fin k → SlicedChord n m} {P P' : Fin n → ℂ} (hs : IsSmall n D g τ η)
  (hP : IsPlaced (β.letter q s) D g η P)
include hs hP

/-- The words over the short chords at wide slices. -/
private theorem flatWord_short (hε : 0 < ε)
    (hlen : ∀ p, len (.b s p) = ε * ‖P p.1.1 - P p.1.2‖)
    (hy : ∀ i : Fin k, ∃ h : c i.castSucc ≠ c i.succ, y i ∈ β.beside q s ⟨(_, _), h⟩ ∧
      IsAlong τ φ (P (c i.castSucc) - P (c i.succ))) {p : NgDGA.OffDiag (Fin n)}
    (h0 : c 0 = p.1.1) (h1 : c (Fin.last k) = p.1.2) :
    β.FlatWord q len (.b s p) (List.ofFn y) := by
  obtain rfl | rfl | hk : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · exact absurd (h0.symm.trans h1) p.2
  · obtain ⟨h2, h3, -⟩ := hy 0
    rw [List.ofFn_succ, List.ofFn_zero]
    refine .short ?_
    convert h3
    exacts [h0.symm, h1.symm]
  · obtain ⟨⟨f, hf, h2, h3⟩, h4⟩ := hP.step_lt hs (fun i => ⟨(hy i).1, (hy i).2.2⟩) hk
    rw [h0, h1] at h2 h3
    refine .split hf (fun e => h2 (congrArg Subtype.val e)) (fun e => h3 (congrArg Subtype.val e))
      (by simpa) fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    obtain ⟨h5, h6, -⟩ := hy i
    refine ⟨_, ?_, h6⟩
    rw [hlen, hlen, ← h0, ← h1]
    exact mul_lt_mul_of_pos_left (h4 i) hε

/-- The words over the long chords at wide slices. -/
private theorem flatWord_long (hP' : IsPlaced (β.letter q (opposite s)) D g η P')
    (hno : β.letter q s = none ∨ β.letter q (opposite s) = none) {l : Fin k}
    (hl : y l ∈ β.besideLong q s (c l.castSucc) (c l.succ))
    (hy : ∀ i < l, ∃ h : c i.castSucc ≠ c i.succ, y i ∈ β.beside q (opposite s) ⟨(_, _), h⟩ ∧
      IsAlong τ 0 (P' (c i.castSucc) - P' (c i.succ)))
    (hy' : ∀ i > l, ∃ h : c i.castSucc ≠ c i.succ, y i ∈ β.beside q s ⟨(_, _), h⟩ ∧
      IsAlong τ 0 (P (c i.succ) - P (c i.castSucc))) :
    β.FlatWord q len (.e s (c 0) (c (Fin.last k))) (List.ofFn y) := by
  have hf : ∀ i < l, ∃ f, β.letter q (opposite s) = some f ∧ c i.castSucc = outer f ∧
      c i.succ = inner f := fun i hi =>
    let ⟨h1, _, h2⟩ := hy i hi
    hP'.exists_letter hs h1 h2
  have hf' : ∀ i > l, ∃ f, β.letter q s = some f ∧ c i.succ = outer f ∧
      c i.castSucc = inner f := fun i hi =>
    let ⟨h1, _, h2⟩ := hy' i hi
    hP.exists_letter hs h1.symm h2
  obtain ⟨l, hlk⟩ := l
  have h1 : l ≤ 1 := by
    by_contra! h1
    obtain ⟨f, h2, -, h3⟩ := hf ⟨0, by omega⟩ (by simp [Fin.lt_def]; omega)
    obtain ⟨f', h4, h5, -⟩ := hf ⟨1, by omega⟩ (by simp [Fin.lt_def]; omega)
    obtain rfl := Option.some.inj (h2.symm.trans h4)
    exact outer_ne_inner f (h5.symm.trans h3)
  have h2 : k ≤ l + 2 := by
    by_contra! h2
    obtain ⟨f, h3, -, h4⟩ := hf' ⟨l + 2, by omega⟩ (by simp [Fin.lt_def])
    obtain ⟨f', h5, h6, -⟩ := hf' ⟨l + 1, by omega⟩ (by simp [Fin.lt_def])
    obtain rfl := Option.some.inj (h3.symm.trans h5)
    exact outer_ne_inner f (h6.symm.trans h4)
  have h3 : ¬ (l = 1 ∧ k = 3) := by
    rintro ⟨rfl, rfl⟩
    obtain ⟨f, h3, -⟩ := hf 0 (by simp)
    obtain ⟨f', h4, -⟩ := hf' 2 (by simp)
    rcases hno with h5 | h5
    · exact Option.some_ne_none _ (h4.symm.trans h5)
    · exact Option.some_ne_none _ (h3.symm.trans h5)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : l = 0 ∧ k = 1 ∨ l = 0 ∧ k = 2 ∨ l = 1 ∧ k = 2 := by
    omega
  · exact .long hl
  · obtain ⟨f, h4, h5, h6⟩ := hf' 1 (by simp)
    obtain ⟨h7, h8, -⟩ := hy' 1 (by simp)
    have h9 : inward f = ⟨(_, _), h7⟩ := Subtype.ext (Prod.ext h6.symm h5.symm)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, show c (Fin.last 2) = _ from h5]
    exact .start h4 (h6 ▸ hl) (h9 ▸ h8)
  · obtain ⟨f, h4, h5, h6⟩ := hf 0 (by simp)
    obtain ⟨h7, h8, -⟩ := hy 0 (by simp)
    have h9 : outward f = ⟨(_, _), h7⟩ := Subtype.ext (Prod.ext h5.symm h6.symm)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, show c 0 = _ from h5]
    exact .finish h4 (h9 ▸ h8) (h6 ▸ hl)

end Words

/-- The places of the strands at a wide slice, in the plane across the circle.  Heights are counted
from `z₀`. -/
def widePlace (β : Blocks n) (q : ℕ) (r z : Fin n → ℝ → ℝ) (z₀ : ℝ) (s : ZMod (2 * m))
    (a : Fin n) : ℂ :=
  r (β.strandAt q s a) (wideAngle s) + (z (β.strandAt q s a) (wideAngle s) - z₀ : ℝ) * Complex.I

variable {z₀ : ℝ}

theorem widePlace_re (s : ZMod (2 * m)) (a : Fin n) :
    (β.widePlace q r z z₀ s a).re = r (β.strandAt q s a) (wideAngle s) := by
  simp [widePlace]

theorem widePlace_im (s : ZMod (2 * m)) (a : Fin n) :
    (β.widePlace q r z z₀ s a).im = z (β.strandAt q s a) (wideAngle s) - z₀ := by
  simp [widePlace]

/-- The strands of a thin knot are near the places of the steps of `β`, up to `η`. -/
structure HasPlaces (β : Blocks n) (q m : ℕ) (r z : Fin n → ℝ → ℝ) (z₀ D g η : ℝ) : Prop where
  isPlaced : ∀ s : ZMod (2 * m), IsPlaced (β.letter q s) D g η (β.widePlace q r z z₀ s)
  slow : ∀ (s : ZMod (2 * m)) (a : ℝ), |a| ≤ Real.pi / (2 * m) → ∀ i,
    |r i (wideAngle s + a) - r i (wideAngle s)| ≤ η ∧
      |z i (wideAngle s + a) - z i (wideAngle s)| ≤ η

variable {i₀ a b : Fin n} {s : ZMod (2 * m)}

theorem HasNumber.point_eq (h : IsConfLoop (β.slot β.length) r z) (ε : ℝ) {T g : ℝ}
    (hT : β.HasNumber q i₀ T s g a) :
    point r z ε i₀ T = point r z ε (β.strandAt q s a) (wideAngle s + g) := by
  obtain ⟨k, rfl, hk⟩ := hT
  rw [point_add h, hk]

/-- The chord with the name `x` begins at the parameter `S` of the strand `i₀`, where its covector
has the angle `θ`, and ends at `E`, where it has the angle `θ'`.  These angles are the same for
short chords; long chords are nearly level, up to `δ`, and lead through the axis. -/
structure HasEnds (β : Blocks n) (q : ℕ) (i₀ : Fin n) (r z : Fin n → ℝ → ℝ) (ε δ : ℝ)
    {K : SpaceKnot} (N : SlicedChord n m → ReebChord K) (x : SlicedChord n m) (S E θ θ' : ℝ) :
    Prop where
  joins : β.Joins q i₀ S E x
  start : point r z ε i₀ S = (N x).start.1
  finish : point r z ε i₀ E = (N x).start.1 + (N x).length • (N x).start.2
  angle : HasAngle E θ' (N x).start.2
  short : ¬ x.IsLong → (N x).length < 1 ∧ (θ : Real.Angle) = θ'
  long : x.IsLong → 2 ≤ (N x).length ∧ (N x).length < 3 ∧ ∃ ψ : ℝ, |ψ| ≤ δ ∧
    (θ' : Real.Angle) = ψ ∧ (θ : Real.Angle) = (Real.pi - ψ : ℝ)

variable {K : SpaceKnot} {N : SlicedChord n m → ReebChord K} (hm : β.length * q = m) (hm0 : 0 < m)
  (h : IsConfLoop (β.slot β.length) r z) (hε : 0 < ε) (hP : β.HasPlaces q m r z z₀ D g η)
  (hs : IsSmall n D g τ η)
include h hε hP hs

/-- A chord near a wide slice has the direction of its covector. -/
theorem HasEnds.isAlong {δ : ℝ} {x : SlicedChord n m} {S E G θ θ' κ : ℝ}
    (hx : β.HasEnds q i₀ r z ε δ N x S E θ θ') (hE : β.HasNumber q i₀ E s G a)
    (hS : β.HasNumber q i₀ S s G b) (hθ : (θ' : Real.Angle) = φ + κ) (hκ : |κ| ≤ τ / 2)
    (hG : |G| ≤ Real.pi / (2 * m)) (hab : a ≠ b) :
    IsAlong τ φ (β.widePlace q r z z₀ s a - β.widePlace q r z z₀ s b) := by
  have hslow := hP.slow s G hG
  set d := Chord.ofReebChord (N x)
  have h1 : d.length • d.start.2 = point r z ε i₀ E - point r z ε i₀ S := by
    rw [hx.finish, hx.start, add_sub_cancel_left]
    rfl
  rw [hE.point_eq h, hS.point_eq h, point_sub_point] at h1
  have h2 : HasAngle (wideAngle s + G) θ' d.start.2 := hx.angle.congr (by
    obtain ⟨k, rfl, -⟩ := hE
    exact ⟨k, by ring⟩)
  have h3 := h2.eq_mul_exp d.norm_start d.length_pos h1
  have h4 := congrArg Complex.re h3
  have h5 := congrArg Complex.im h3
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero, mul_one, add_zero,
    zero_add] at h4 h5
  have hgap := (hP.isPlaced s).le_norm_sub hab
  set v := β.widePlace q r z z₀ s a - β.widePlace q r z z₀ s b with hv
  set X := r (β.strandAt q s a) (wideAngle s + G) - r (β.strandAt q s b) (wideAngle s + G)
  set Y := z (β.strandAt q s a) (wideAngle s + G) - z (β.strandAt q s b) (wideAngle s + G)
  obtain ⟨l, hl, hl'⟩ : ∃ l > 0, d.length = ε * l :=
    ⟨d.length / ε, div_pos d.length_pos hε, by field_simp⟩
  rw [hl', mul_assoc, mul_right_inj' hε.ne'] at h4 h5
  have h6 : |v.re - X| ≤ 2 * η ∧ |v.im - Y| ≤ 2 * η := by
    have h7 := hslow (β.strandAt q s a)
    have h8 := hslow (β.strandAt q s b)
    simp only [abs_le] at h7 h8 ⊢
    simp only [hv, X, Y, Complex.sub_re, Complex.sub_im, widePlace_re, widePlace_im]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have h7 : X * Real.cos φ + Y * Real.sin φ = l * Real.cos κ := by
    have h8 : ((θ' - φ : ℝ) : Real.Angle) = κ := by
      rw [Real.Angle.coe_sub, hθ, add_sub_cancel_left]
    rw [← Real.Angle.cos_coe κ, ← h8, Real.Angle.cos_coe, Real.cos_sub, h4, h5]
    ring
  have h8 : ‖v‖ ≤ l + 4 * η := by
    have h9 : ‖(X + Y * Complex.I : ℂ)‖ = l := by
      have h10 : X ^ 2 + Y ^ 2 = l ^ 2 := by
        rw [h4, h5]
        linear_combination l ^ 2 * Real.sin_sq_add_cos_sq θ'
      rw [Complex.norm_add_mul_I, h10, Real.sqrt_sq hl.le]
    have h10 := Complex.norm_le_abs_re_add_abs_im (v - (X + Y * Complex.I))
    have h11 := norm_le_norm_add_norm_sub' v (X + Y * Complex.I)
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add] at h10
    linarith [h6.1, h6.2]
  have h9 : (1 - τ ^ 2 / 8) * l ≤ l * Real.cos κ := by
    have h10 := Real.one_sub_sq_div_two_le_cos (x := κ)
    have h11 : κ ^ 2 ≤ (τ / 2) ^ 2 :=
      sq_le_sq' (by linarith [neg_le_of_abs_le hκ]) (le_of_abs_le hκ)
    rw [mul_comm l]
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  have h10 : X * Real.cos φ + Y * Real.sin φ - 4 * η ≤
      v.re * Real.cos φ + v.im * Real.sin φ := by
    have h11 := (abs_mul (v.re - X) (Real.cos φ)).trans_le
      (mul_le_mul h6.1 (Real.abs_cos_le_one φ) (abs_nonneg _) ((abs_nonneg _).trans h6.1))
    have h12 := (abs_mul (v.im - Y) (Real.sin φ)).trans_le
      (mul_le_mul h6.2 (Real.abs_sin_le_one φ) (abs_nonneg _) ((abs_nonneg _).trans h6.2))
    linarith [neg_le_of_abs_le h11, neg_le_of_abs_le h12]
  rw [IsAlong]
  have h11 : 0 ≤ η := (abs_nonneg _).trans (hslow i₀).1
  nlinarith [hs.place_le, hs.sq_lt]

omit h hP hs in
/-- The length of a short chord at a wide slice. -/
private theorem length_b (hN : IsNaming r z ε (β.strandAt q) N) (s : ZMod (2 * m))
    (p : NgDGA.OffDiag (Fin n)) : (N (.b s p)).length =
      ε * ‖β.widePlace q r z z₀ s p.1.1 - β.widePlace q r z z₀ s p.1.2‖ := by
  have h1 : (N (.b s p)).length • (N (.b s p)).start.2 =
      (N (.b s p)).finish.1 - (N (.b s p)).start.1 := (add_sub_cancel_left _ _).symm
  rw [hN.start, hN.finish] at h1
  have h2 := congrArg norm (h1.trans (point_sub_point r z ε _ _ _))
  have h3 : ‖(N (.b s p)).start.2‖ = 1 := (Chord.ofReebChord (N (.b s p))).norm_start
  rw [norm_smul, h3, mul_one, Real.norm_of_nonneg (N (.b s p)).length_pos.le] at h2
  rw [h2, ← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, norm_cyl_sq,
    mul_pow _ ‖_‖, Complex.sq_norm, Complex.normSq_apply]
  simp only [SlicedChord.finishAt, SlicedChord.startAt, Complex.sub_re, Complex.sub_im,
    widePlace_re, widePlace_im]
  ring

variable {S E θ θ' : Fin (k + 1) → ℝ} {x : SlicedChord n m} {y : Fin k → SlicedChord n m}
  (hy : ∀ i, β.HasEnds q i₀ r z ε (τ / 8) N (y i) (S i.succ) (E i.castSucc) (θ i.succ)
    (θ' i.castSucc))
  (hE : ∀ j, |∑ i ∈ Finset.Iic j, (E i - S i)| ≤ Real.pi / (2 * m))
  (hE0 : ∑ i, (E i - S i) = 0) (hθ : ∀ j, |∑ i ∈ Finset.Iic j, (θ' i - θ i)| ≤ τ / 8)
include hm hm0 hy hE hE0 hθ

private theorem flatWord_b (hN : IsNaming r z ε (β.strandAt q) N) {p : NgDGA.OffDiag (Fin n)}
    (hx : β.Joins q i₀ (E (Fin.last k)) (S 0) (.b s p)) (hshort : ∀ i, ¬ (y i).IsLong) :
    β.FlatWord q (fun x => (N x).length) (.b s p) (List.ofFn y) := by
  obtain ⟨c, hc0, hc, hc'⟩ := exists_numbers (side := fun _ => s) hm hm0 (fun i => (hy i).joins)
    (fun i => ⟨fun h => absurd h (hshort i), fun _ => rfl⟩) hx.2 hE
  have h1 := hc (Fin.last k)
  rw [show Finset.Iic (Fin.last k) = Finset.univ from Finset.Iic_top, hE0] at h1
  refine flatWord_short (φ := θ 0) hs (hP.isPlaced s) hε (length_b hε hN s) (fun i => ?_) hc0
    (h1.unique hx.1)
  obtain ⟨b, hb, h1, h2⟩ :=
    (hy i).joins.exists_mem_beside hm hm0 (hshort i) (hc i.castSucc) (hE _)
  obtain rfl := h1.unique (hc' i)
  have h3 := coe_eq_add_sum (S := θ) (E := θ') (w := fun _ => θ 0) rfl
    (fun i => by rw [((hy i).short (hshort i)).2, sub_self, sub_self]) i.castSucc
  exact ⟨hb, h2, (hy i).isAlong h hε hP hs (hc _) (hc' i) h3
    ((hθ _).trans (by linarith [hs.pos])) (hE _) hb⟩

private theorem flatWord_e {i j : Fin n} (hx : β.Joins q i₀ (E (Fin.last k)) (S 0) (.e s i j))
    {l : Fin k} (hl : (y l).IsLong) (hshort : ∀ i ≠ l, ¬ (y i).IsLong) {ψ : ℝ} (hψ : |ψ| ≤ τ / 8)
    (h0 : (θ 0 : Real.Angle) = ψ) :
    β.FlatWord q (fun x => (N x).length) (.e s i j) (List.ofFn y) := by
  obtain ⟨-, -, ψ', hψ', h1, h2⟩ := (hy l).long hl
  have hlt (i : Fin k) : (l.castSucc < i.castSucc ↔ l < i) ∧ (l.castSucc < i.succ ↔ l ≤ i) :=
    ⟨Iff.rfl, Fin.castSucc_lt_succ_iff⟩
  obtain ⟨c, hc0, hc, hc'⟩ := exists_numbers
    (side := fun j => if l.castSucc < j then s else opposite s) hm hm0 (fun i => (hy i).joins)
    (fun i => by
      simp only [hlt]
      obtain rfl | hi := eq_or_ne i l
      · simp [hl]
      · refine ⟨fun h => absurd h (hshort i hi), fun _ => ?_⟩
        simp only [hi.symm.le_iff_lt]) (by simpa using hx.2) hE
  have hw := coe_eq_add_sum (S := θ) (E := θ')
    (w := fun j => if l.castSucc < j then ((ψ + Real.pi - 2 * ψ' : ℝ) : Real.Angle) else ψ)
    (by simpa using h0) fun i => by
      simp only [hlt]
      obtain rfl | hi := eq_or_ne i l
      · rw [h1, h2, if_pos le_rfl, if_neg (lt_irrefl _), ← Real.Angle.coe_sub, ← Real.Angle.coe_sub]
        congr 1
        ring
      · rw [((hy i).short (hshort i hi)).2, sub_self]
        simp only [hi.symm.le_iff_lt, sub_self]
  have hκ (j : Fin (k + 1)) {x : ℝ} (hx : |x| ≤ 3 * (τ / 8)) :
      |x + ∑ i ∈ Finset.Iic j, (θ' i - θ i)| ≤ τ / 2 :=
    (abs_add_le _ _).trans (by linarith [hθ j])
  have hlast := hc (Fin.last k)
  rw [show Finset.Iic (Fin.last k) = Finset.univ from Finset.Iic_top, hE0,
    if_pos (Fin.castSucc_lt_last l)] at hlast
  rw [← hc0, ← hlast.unique hx.1]
  refine flatWord_long hs (hP.isPlaced s) (hP.isPlaced _) (letter_eq_none_or hm hm0 s) (l := l) ?_
    (fun i hi => ?_) fun i hi => ?_
  · have h3 := hc l.castSucc
    rw [if_neg (lt_irrefl _)] at h3
    obtain ⟨b, h4, h5⟩ := (hy l).joins.exists_mem_besideLong hm hm0 hl h3 (hE _)
    have h6 := hc' l
    rw [if_pos ((hlt l).2.2 le_rfl)] at h6
    rwa [h4.unique h6] at h5
  · have h3 := hc i.castSucc
    have h4 := hc' i
    rw [if_neg (by rw [(hlt i).1]; exact hi.not_gt)] at h3
    rw [if_neg (by rw [(hlt i).2]; exact hi.not_ge)] at h4
    obtain ⟨b, h5, h6, h7⟩ := (hy i).joins.exists_mem_beside hm hm0 (hshort i hi.ne) h3 (hE _)
    obtain rfl := h6.unique h4
    refine ⟨h5, h7, (hy i).isAlong h hε hP hs h3 h4 ?_ (hκ i.castSucc (x := ψ) ?_) (hE _) h5⟩
    · rw [hw, if_neg (by rw [(hlt i).1]; exact hi.not_gt), ← Real.Angle.coe_add,
        ← Real.Angle.coe_add, zero_add]
    · linarith [hs.pos]
  · have h3 := hc i.castSucc
    have h4 := hc' i
    rw [if_pos ((hlt i).1.2 hi)] at h3
    rw [if_pos ((hlt i).2.2 hi.le)] at h4
    obtain ⟨b, h5, h6, h7⟩ := (hy i).joins.exists_mem_beside hm hm0 (hshort i hi.ne') h3 (hE _)
    obtain rfl := h6.unique h4
    rw [← neg_sub]
    refine ⟨h5, h7, ((hy i).isAlong (φ := Real.pi) h hε hP hs h3 h4 ?_
      (hκ i.castSucc (x := ψ - 2 * ψ') ?_) (hE _) h5).neg⟩
    · rw [hw, if_pos ((hlt i).1.2 hi), ← Real.Angle.coe_add, ← Real.Angle.coe_add]
      congr 1
      ring
    · rw [abs_le] at hψ hψ' ⊢
      constructor <;> linarith

/-- **The words of the discs between two slices.**  They are flat if the chords are together not
longer than the one at the positive end, and a long chord is joined to a long one.  Discs at narrow
slices are constant. -/
theorem flatWord_of_hasEnds (hN : IsNaming r z ε (β.strandAt q) N)
    (hx : β.HasEnds q i₀ r z ε (τ / 8) N x (E (Fin.last k)) (S 0) (θ' (Fin.last k)) (θ 0))
    (hlen : ∑ i, (N (y i)).length ≤ (N x).length) (hlong : x.IsLong → ∃ i, (y i).IsLong)
    (hnarrow : (∃ s p, x = .a s p) ∨ (∃ s i j, x = .c s i j) → k = 1 ∧ ∀ i, y i = x) :
    β.FlatWord q (fun x => (N x).length) x (List.ofFn y) := by
  have hrefl (h : k = 1 ∧ ∀ i, y i = x) :
      β.FlatWord q (fun x => (N x).length) x (List.ofFn y) := by
    obtain ⟨rfl, h⟩ := h
    rw [List.ofFn_succ, List.ofFn_zero, h]
    exact .refl x
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · exact hrefl (hnarrow (.inl ⟨s, p, rfl⟩))
  · refine flatWord_b hm hm0 h hε hP hs hy hE hE0 hθ hN hx.joins fun i h1 => ?_
    have h2 := Finset.single_le_sum (f := fun i => (N (y i)).length)
      (fun i _ => (N (y i)).length_pos.le) (Finset.mem_univ i)
    linarith [(hx.short id).1, ((hy i).long h1).1]
  · exact hrefl (hnarrow (.inr ⟨s, i, j, rfl⟩))
  · obtain ⟨l, hl⟩ := hlong trivial
    obtain ⟨-, h1, ψ, hψ, h2, -⟩ := hx.long trivial
    refine flatWord_e hm hm0 h hε hP hs hy hE hE0 hθ hx.joins hl (fun i hi h3 => ?_) hψ h2
    have h4 := Finset.add_le_sum (f := fun i => (N (y i)).length)
      (fun i _ => (N (y i)).length_pos.le) (Finset.mem_univ i) (Finset.mem_univ l) hi
    linarith [((hy i).long h3).1, ((hy l).long hl).1]

end KnotContact.Thin.Blocks

end

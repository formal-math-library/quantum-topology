/-
Discs of the quadric over a thin knot do not turn on any arc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ArcHeights
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle

/-!
# Turns along the arcs of a disc

A disc of the quadric over a thin knot that joins short chords, or long ones, makes no turn.  Then
its covector does not turn on any arc of its boundary either, if the strands move little between
neighbouring slices: the arcs are short, and the chords together are not longer than the one at the
positive end, so that they have nearly the same direction.

## Main results

* `KnotContact.Thin.abs_re_sub_le_of_places`: a disc between places that change little.
* `KnotContact.Thin.exists_margin_of_slow`
-/

open Filter Set Braid Braid.ClosedBraid Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder mem_unitConormal)

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

/-- A chord in the plane across the circle has the angle of its covectors. -/
theorem HasAngle.eq_mul_exp {a b l φ t : ℝ} {q : Space} (hA : HasAngle t φ q) (hq : ‖q‖ = 1)
    (hl : 0 < l) (h : l • q = cyl (a, b) t) : (a + b * I : ℂ) = l * exp (φ * I) := by
  obtain ⟨s, hs, h1, h2⟩ := hA
  have h3 : a = l * (s * Real.cos φ) := by
    rw [← h1, ← real_inner_smul_right, h]
    simp [cyl, PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination -a * Real.sin_sq_add_cos_sq t
  have h4 : b = l * (s * Real.sin φ) := by
    rw [← h2, ← smul_eq_mul, ← PiLp.smul_apply, h]
    simp [cyl]
  have h5 : l ^ 2 = a ^ 2 + b ^ 2 := by
    have h6 := norm_cyl_sq (a, b) t
    rwa [← h, norm_smul, hq, mul_one, Real.norm_eq_abs, sq_abs] at h6
  have h6 : s = 1 := by
    have h7 : l ^ 2 = l ^ 2 * s ^ 2 := by
      conv_lhs => rw [h5, h3, h4]
      linear_combination l ^ 2 * s ^ 2 * Real.sin_sq_add_cos_sq φ
    have h8 : s ^ 2 = 1 := (mul_right_eq_self₀.1 h7.symm).resolve_right (by positivity)
    nlinarith
  rw [h3, h4, h6, exp_mul_I]
  push_cast
  ring

private theorem cyl_neg_add_pi (a b t : ℝ) : cyl (-a, b) (t + Real.pi) = cyl (a, b) t := by
  ext i
  fin_cases i <;> simp [cyl]

/-- The angle of a covector stays when the point turns once round the circle. -/
theorem HasAngle.congr {s t φ : ℝ} {q : Space} (h : HasAngle s φ q)
    (hst : ∃ k : ℤ, s - t = k * (2 * Real.pi)) : HasAngle t φ q := by
  obtain ⟨k, hk⟩ := hst
  obtain rfl : s = t + k * (2 * Real.pi) := by linarith
  unfold HasAngle at h ⊢
  simpa [cyl, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi] using h

/-- The place of the strand `i` at the angle `θ` in the half plane across the circle, with the axis
at `0` and the circle at `1`. -/
private def place (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (θ : ℝ) : ℂ :=
  1 + ε * (r i θ + z i θ * I)

/-- The places of the strand `i` at the angles `s` and `t` are joined by a chord of length `l` whose
covectors have the angles `φ` and `ψ` there: two strands at one angle, or at opposite angles. -/
private def IsJoined (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (s t φ ψ l : ℝ) : Prop :=
  (∃ j j' θ, j ≠ j' ∧ (r i s = r j θ ∧ z i s = z j θ) ∧ r i t = r j' θ ∧ z i t = z j' θ) ∧
      exp (φ * I) = exp (ψ * I) ∧ place r z ε i t - place r z ε i s = l * exp (ψ * I) ∨
    exp (φ * I) = -conj (exp (ψ * I)) ∧
      place r z ε i t + conj (place r z ε i s) = l * exp (ψ * I)

/-- **A chord of a thin knot** joins two strands at one angle, or strands at opposite angles. -/
private theorem place_of_chord {m : ℕ} (h : IsConfLoop ρ r z) (hε : 0 < ε) {K : SpaceKnot}
    {i₀ : Fin n} {c : Chord (conormalCone K)} {x : ChordName n m} (hx : c.start.1 = x.start r z ε)
    (hx' : (reebFlow c.length c.start).1 = x.finish r z ε) {s t φ ψ : ℝ}
    (hs : point r z ε i₀ s = c.start.1) (ht : point r z ε i₀ t = (reebFlow c.length c.start).1)
    (hφ : HasAngle s φ c.start.2) (hψ : HasAngle t ψ c.start.2) :
    IsJoined r z ε i₀ s t φ ψ c.length := by
  have hl : (c.length : ℂ) ≠ 0 := ofReal_ne_zero.2 c.length_pos.ne'
  have hc : c.length • c.start.2 = (reebFlow c.length c.start).1 - c.start.1 :=
    (add_sub_cancel_left _ _).symm
  rw [hx, hx'] at hc
  rcases x with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩
  · obtain ⟨h1, h2⟩ := eq_of_point_eq h hε (hs.trans hx)
    obtain ⟨h3, h4⟩ := eq_of_point_eq h hε (ht.trans hx')
    have h5 := hc.trans (point_sub_point r z ε i j _)
    have h6 := (hφ.congr h2).eq_mul_exp c.norm_start c.length_pos h5
    have h7 := (hψ.congr h4).eq_mul_exp c.norm_start c.length_pos h5
    refine .inl ⟨⟨i, j, _, hp, h1, h3⟩, mul_left_cancel₀ hl (h6.symm.trans h7), h7 ▸ ?_⟩
    rw [place, place, h1.1, h1.2, h3.1, h3.2]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := eq_of_point_eq h hε (hs.trans hx)
    obtain ⟨h3, h4⟩ := eq_of_point_eq h hε (ht.trans hx')
    have h5 := hc.trans (point_add_pi_sub_point r z ε i j _)
    have h6 := (hφ.congr h2).eq_mul_exp c.norm_start c.length_pos h5
    have h7 := (hψ.congr h4).eq_mul_exp c.norm_start c.length_pos (h5.trans (by
      rw [← cyl_neg_add_pi, neg_neg]))
    refine .inr ⟨mul_left_cancel₀ hl ?_, h7 ▸ ?_⟩
    · have h8 := congrArg conj h7
      simp only [map_add, map_mul, conj_ofReal, conj_I] at h8
      push_cast at h6 h8
      linear_combination -h6 - h8
    · rw [place, place, h1.1, h1.2, h3.1, h3.2]
      simp
      ring

private theorem place_sub_place (r z : Fin n → ℝ → ℝ) (ε : ℝ) (i : Fin n) (s t : ℝ) :
    place r z ε i s - place r z ε i t = ε * ((r i s - r i t : ℝ) + (z i s - z i t : ℝ) * I) := by
  simp only [place]
  push_cast
  ring

/-- The length of a short chord is between two multiples of `ε`, that of a long one is near `2`. -/
private theorem length_bounds (h : IsConfLoop ρ r z) (hε : 0 < ε) {i₀ : Fin n} {D δ s t l φ ψ : ℝ}
    (hD : ∀ θ, |r i₀ θ| ≤ D ∧ |z i₀ θ| ≤ D)
    (hδ : ∀ i j θ, i ≠ j → δ ≤ |r i θ - r j θ| + |z i θ - z j θ|) (hl : 0 < l)
    (hc : IsJoined r z ε i₀ s t φ ψ l) :
    ε * δ / 2 ≤ l ∧ l ≤ 4 * ε * D ∨ 2 ≤ l ∧ l ≤ 2 + 4 * ε * D := by
  have hn : ‖(l * exp (ψ * I) : ℂ)‖ = l := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hl.le]
  have hle : ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ ≤ |x| + |y| := fun x y => by
    simpa using norm_le_abs_re_add_abs_im (x + y * I : ℂ)
  have hs := hD s
  have ht := hD t
  rw [abs_le, abs_le] at hs ht
  obtain ⟨⟨i, j, θ, hij, h1, h2⟩, -, h3⟩ | ⟨-, h3⟩ := hc
  · left
    rw [place_sub_place] at h3
    rw [← hn, ← h3, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    have h4 := hδ j i θ hij.symm
    rw [← h1.1, ← h1.2, ← h2.1, ← h2.2] at h4
    have h5 := hle (r i₀ t - r i₀ s) (z i₀ t - z i₀ s)
    have h6 := abs_re_le_norm ((r i₀ t - r i₀ s : ℝ) + (z i₀ t - z i₀ s : ℝ) * I)
    have h7 := abs_im_le_norm ((r i₀ t - r i₀ s : ℝ) + (z i₀ t - z i₀ s : ℝ) * I)
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
      im_ofReal_mul, I_im, mul_one, zero_add] at h6 h7
    have h8 : |r i₀ t - r i₀ s| ≤ 2 * D := abs_le.2 ⟨by linarith, by linarith⟩
    have h9 : |z i₀ t - z i₀ s| ≤ 2 * D := abs_le.2 ⟨by linarith, by linarith⟩
    constructor <;> nlinarith
  · right
    have h4 : place r z ε i₀ t + conj (place r z ε i₀ s) =
        2 + ε * ((r i₀ t + r i₀ s : ℝ) + (z i₀ t - z i₀ s : ℝ) * I) := by
      simp [place]
      ring
    rw [h4] at h3
    rw [← hn, ← h3]
    have h5 := hle (r i₀ t + r i₀ s) (z i₀ t - z i₀ s)
    have h8 : |r i₀ t + r i₀ s| ≤ 2 * D := abs_le.2 ⟨by linarith, by linarith⟩
    have h9 : |z i₀ t - z i₀ s| ≤ 2 * D := abs_le.2 ⟨by linarith, by linarith⟩
    constructor
    · refine le_trans ?_ (re_le_norm _)
      have h10 := mul_pos hε (add_pos (h.pos i₀ t) (h.pos i₀ s))
      simp
      linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg hε.le, RCLike.norm_ofNat]
      nlinarith

/-- The reflection in the axis, unless `σ` holds. -/
private def side (σ : Bool) (w : ℂ) : ℂ := bif σ then w else -conj w

private theorem side_sub (σ : Bool) (v w : ℂ) : side σ v - side σ w = side σ (v - w) := by
  cases σ <;> simp [side]
  ring

private theorem norm_side (σ : Bool) (w : ℂ) : ‖side σ w‖ = ‖w‖ := by
  cases σ <;> simp [side]

/-- The complex angle `y` is `u` up to whole turns, after the reflection in the axis unless `σ`
holds. -/
private def IsSide (σ : Bool) (u y : ℂ) : Prop :=
  exp (y.re * I) = side σ (exp (u.re * I)) ∧ y.im = bif σ then u.im else -u.im

/-- A chord between two arcs joins the places that the angle `y` at their common end gives. -/
private theorem IsSide.sub_eq {σ σ' : Bool} {u u' y v v' : ℂ} {l : ℝ} (h : IsSide σ u y)
    (h' : IsSide σ' u' y) (hu : |u.im - Real.arsinh (-Real.sin u.re)| ≤ 1 / 10)
    (hu' : |u'.im - Real.arsinh (-Real.sin u'.re)| ≤ 1 / 10) (hv : 0 < v.re) (hv' : 0 < v'.re)
    (hc : exp (u'.re * I) = exp (u.re * I) ∧ v - v' = l * exp (u.re * I) ∨
      exp (u'.re * I) = -conj (exp (u.re * I)) ∧ v + conj v' = l * exp (u.re * I)) :
    side σ v - side σ' v' = l * exp (y.re * I) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  rw [h1]
  rw [h1] at h1'
  have hE : exp (u.re * I) = -conj (exp (u.re * I)) → Real.cos u.re = 0 := fun h => by
    have h3 := congrArg re h
    rw [neg_re, conj_re, exp_ofReal_mul_I_re] at h3
    linarith
  obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := hc
  · have key : exp (u.re * I) = -conj (exp (u.re * I)) → u.im + u'.im ≠ 0 := fun h h5 => by
      have h6 := hE h
      have h7 := congrArg im h3
      rw [exp_ofReal_mul_I_im, exp_ofReal_mul_I_im] at h7
      rw [h7] at hu'
      have h8 : Real.sin u.re = 1 ∨ Real.sin u.re = -1 := by
        rw [← sq_eq_one_iff, Real.sin_sq, h6]
        norm_num
      have h9 := mul_sub_le_arsinh_sub (a := 0) (b := 1) (by simp) (by norm_num) zero_le_one
      rw [Real.arsinh_zero] at h9
      rw [abs_le] at hu hu'
      obtain h8 | h8 := h8 <;> rw [h8] at hu hu'
      · rw [Real.arsinh_neg] at hu hu'
        linarith
      · rw [neg_neg] at hu hu'
        linarith
    cases σ <;> cases σ' <;> simp only [side, cond_true, cond_false] at *
    · have h5 := congrArg conj h4
      rw [map_sub, map_mul, conj_ofReal] at h5
      linear_combination -h5
    · exact absurd (by linarith) (key (h1'.trans h3).symm)
    · exact absurd (by linarith) (key (h1'.trans (by rw [h3])))
    · exact h4
  · have key : exp (u.re * I) ≠ -conj (exp (u.re * I)) := fun h => by
      have h5 := congrArg re h4
      rw [add_re, conj_re, re_ofReal_mul, exp_ofReal_mul_I_re, hE h, mul_zero] at h5
      linarith
    cases σ <;> cases σ' <;> simp only [side, cond_true, cond_false] at *
    · exact absurd (((starRingEnd ℂ).injective (neg_injective h1')).trans h3) key
    · have h5 := congrArg conj h4
      rw [map_add, map_mul, conj_ofReal, conj_conj] at h5
      linear_combination -h5
    · linear_combination h4
    · exact absurd (h1'.trans h3) key

/-- The imaginary part of the angle tells the place, on either side. -/
private theorem IsSide.abs_im_sub_le {σ : Bool} {u y W : ℂ} {φ C : ℝ} (h : IsSide σ u y)
    (hW : ‖W‖ ≤ 3) (hu : ‖u - (φ + Real.arsinh (W * exp (-φ * I)).im * I)‖ ≤ C) :
    |y.im - Real.arsinh (side σ W * exp (-y.re * I)).im| ≤ 4 * C := by
  obtain ⟨h1, h2⟩ := h
  have hconj : ∀ t : ℝ, exp (-t * I) = conj (exp (t * I)) := fun t => by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg]
  have h3 : |u.re - φ| ≤ C := by
    simpa using (abs_re_le_norm _).trans hu
  have h4 : |u.im - Real.arsinh (W * exp (-φ * I)).im| ≤ C := by
    simpa using (abs_im_le_norm _).trans hu
  have h5 : |(W * exp (-φ * I)).im - (W * exp (-u.re * I)).im| ≤ 3 * C := by
    rw [← sub_im, ← mul_sub]
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul]
    refine mul_le_mul hW (le_trans ?_ h3) (norm_nonneg _) (by norm_num)
    have h6 : exp (-φ * I) - exp (-u.re * I) =
        exp ((-u.re : ℝ) * I) * (exp (I * (u.re - φ : ℝ)) - 1) := by
      rw [mul_sub, ← exp_add, mul_one]
      push_cast
      ring_nf
    rw [h6, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h6 : |u.im - Real.arsinh (W * exp (-u.re * I)).im| ≤ 4 * C := by
    have h7 := (abs_arsinh_sub_le _ _).trans h5
    rw [abs_le] at h4 h7 ⊢
    constructor <;> linarith
  rw [hconj, h1, h2]
  rw [hconj] at h6
  cases σ
  · simp only [side, cond_false]
    have h7 : -conj W * conj (-conj (exp (u.re * I))) = conj (W * conj (exp (u.re * I))) := by
      simp
    rw [h7, conj_im, Real.arsinh_neg, ← abs_neg]
    convert h6 using 2
    ring
  · exact h6

/-- The angle `u` or its supplement, after whole turns. -/
private def turned (σ : Bool) (N : ℤ) (u : ℂ) : ℂ :=
  bif σ then u + 2 * Real.pi * N else Real.pi - u + 2 * Real.pi * N

private theorem abs_re_turned_sub (σ : Bool) (N : ℤ) (u v : ℂ) :
    |(turned σ N v).re - (turned σ N u).re| = |v.re - u.re| := by
  cases σ
  · simp [turned, abs_sub_comm]
  · simp [turned]

private theorem isSide_turned (σ : Bool) (N : ℤ) (u : ℂ) : IsSide σ u (turned σ N u) := by
  have h1 : (2 * Real.pi * N : ℂ).re = 2 * Real.pi * N ∧ (2 * Real.pi * N : ℂ).im = 0 := by
    rw [← ofReal_intCast, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul]
    exact ⟨ofReal_re _, ofReal_im _⟩
  cases σ
  · refine ⟨?_, by simp [turned, h1.2]⟩
    simp only [turned, side, cond_false, add_re, sub_re, ofReal_re, h1.1]
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add,
      ← mul_one (exp (_ + _)), ← exp_int_mul_two_pi_mul_I N, ← exp_add]
    congr 1
    push_cast
    ring
  · refine ⟨?_, by simp [turned, h1.2]⟩
    simp only [turned, side, cond_true, add_re, h1.1]
    rw [← mul_one (exp (u.re * I)), ← exp_int_mul_two_pi_mul_I N, ← exp_add]
    congr 1
    push_cast
    ring

/-- On each arc a holomorphic inverse sine is the given one, up to reflection and whole turns. -/
private theorem exists_side {Z : ℂ → ℂ} {k : ℕ} {x : Fin k → ℝ} {Λ : ℝ → ℂ} {a b : Fin (k + 1) → ℂ}
    (h : IsSineLift Z x Λ a b) {f : ℂ → ℂ} (hf : ContinuousOn f upperHalf)
    (hl : Tendsto f (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (a 0)))
    (hs : ∀ w ∈ upperHalf, sin (f w) = Z w) (h1 : ∀ w ∈ upperHalf, Z w ^ 2 ≠ 1)
    (j : Fin (k + 1)) : ∃ (σ : Bool) (N : ℤ),
      (∀ s ∈ cutArc x j, f s = turned σ N (Λ s)) ∧
      Fin.cons (α := fun _ => ℂ) (a 0) (fun i => f (x i)) j = turned σ N (a j) ∧
      Fin.snoc (α := fun _ => ℂ) (fun i => f (x i)) (a 0) j = turned σ N (b j) := by
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => by simp [upperHalf]
  have hfc : Continuous fun s : ℝ => f s := hf.comp_continuous continuous_ofReal hreal
  obtain ⟨N, hN⟩ := exists_eq_or_of_sin_eq (isPreconnected_cutArc j) hfc.continuousOn
    (fun s hs => (h.continuousAt s (ne_of_mem_cutArc hs)).continuousWithinAt)
    (fun s hs' => (hs _ (hreal s)).trans (h.sin_eq s (ne_of_mem_cutArc hs')).symm)
    fun s hs' => by
      rw [h.sin_eq s (ne_of_mem_cutArc hs')]
      exact h1 _ (hreal s)
  have hN' : ∃ σ : Bool, ∀ s ∈ cutArc x j, f s = turned σ N (Λ s) :=
    hN.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨σ, hσ⟩ := hN'
  have hc : Continuous (turned σ N) := by
    unfold turned
    cases σ <;> simp only [cond_true, cond_false] <;> fun_prop
  have := arcStart_neBot (t := x) j
  have := arcEnd_neBot (t := x) j
  refine ⟨σ, N, hσ, ?_, ?_⟩
  · refine tendsto_nhds_unique (?_ : Tendsto (fun s : ℝ => f s) (arcStart x j) _)
      (((hc.tendsto _).comp (h.tendsto_arcStart j)).congr'
        (mem_of_superset (cutArc_mem_arcStart h.strictMono j) fun s hs => (hσ s hs).symm))
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hl.comp (tendsto_ofReal_cocompact tendsto_abs_atBot_atTop)
    · exact hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · refine tendsto_nhds_unique (?_ : Tendsto (fun s : ℝ => f s) (arcEnd x j) _)
      (((hc.tendsto _).comp (h.tendsto_arcEnd j)).congr'
        (mem_of_superset (cutArc_mem_arcEnd h.strictMono j) fun s hs => (hσ s hs).symm))
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [arcEnd, Function.comp_def] using
        hl.comp (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop)
    · simpa [arcEnd] using hfc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- An arc of a boundary that makes no turn in all stays next to one angle. -/
private theorem exists_center {u v : ℂ → ℂ} {m k : ℕ} {x : Fin k → ℝ} {Ψ : ℝ → ℝ}
    {a b : Fin (k + 1) → ℝ} (hm : 0 < m) (h : IsTurnLift u v m x Ψ a b)
    (hv : ∀ w ∈ upperHalf, v w ≠ 0) (h0 : ∑ j, (b j - a j) = 0) (j : Fin (k + 1)) :
    ∃ T, |a j - T| ≤ Real.pi / (2 * m) ∧ |b j - T| ≤ Real.pi / (2 * m) ∧
      ∀ y ∈ cutArc x j, |Ψ y - T| ≤ Real.pi / (2 * m) := by
  obtain ⟨N, hN, -, h1⟩ := h.exists_sum_eq hm hv
  obtain ⟨N', hN', -, h2⟩ := h.exists_turn hm hv
  rw [hN.symm.trans h0, zero_add] at h1
  rw [hN'.symm.trans h0, zero_add] at h2
  refine ⟨a j - ∑ i ∈ Finset.Iio j, (b i - a i), ?_, ?_, fun y hy => ?_⟩
  · rw [sub_sub_cancel]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [show Finset.Iio (0 : Fin (k + 1)) = ∅ from Finset.Iio_bot, Finset.sum_empty, abs_zero]
      positivity
    · rw [show Finset.Iio i.succ = Finset.Iic i.castSucc by
        ext l
        simp [Fin.lt_def, Fin.le_def]]
      exact abs_le.2 (h1 _)
  · have h3 : b j - (a j - ∑ i ∈ Finset.Iio j, (b i - a i)) = ∑ i ∈ Finset.Iic j, (b i - a i) := by
      rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
      ring
    rw [h3]
    exact abs_le.2 (h1 j)
  · rw [show Ψ y - (a j - ∑ i ∈ Finset.Iio j, (b i - a i)) =
      ∑ i ∈ Finset.Iio j, (b i - a i) + (Ψ y - a j) by ring]
    exact abs_le.2 (h2 j y hy)

/-- A bound for the number of chords. -/
private theorem card_sub_one_mul_le {k : ℕ} {a : Fin k → ℝ} {b α β : ℝ} (hα : 0 ≤ α)
    (ha : ∀ i, α ≤ a i) (hab : ∑ i, a i ≤ b) (h : b ≤ β ∨ ∃ i, b ≤ a i + β) : (k - 1) * α ≤ β := by
  obtain h | ⟨i, h⟩ := h
  · have h1 := Finset.card_nsmul_le_sum Finset.univ a α fun i _ => ha i
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith
  · have h1 := Finset.card_nsmul_le_sum (Finset.univ.erase i) a α fun i _ => ha i
    have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pred (Fin.pos i)] at h1
    linarith

/-- The chord of length `l` from the place `X`, with the angle `φ` of its covector, to the place
`Y`, with the angle `ψ`, lies on one side of the axis or goes through it. -/
def IsAcross (φ ψ : ℝ) (X Y : ℂ) (l : ℝ) : Prop :=
  exp (φ * I) = exp (ψ * I) ∧ Y - X = l * exp (ψ * I) ∨
    exp (φ * I) = -conj (exp (ψ * I)) ∧ Y + conj X = l * exp (ψ * I)

/-- **No turn on any arc**, for a disc whose boundary runs past the places `X j` on the arc `j`.
They change little between neighbouring slices, and the chords between them are together not longer
than the one at infinity. -/
theorem abs_re_sub_le_of_places {Z u v : ℂ → ℂ} {m k : ℕ} {x : Fin k → ℝ} {Λ : ℝ → ℂ}
    {Ψ θ φ : ℝ → ℝ} {a b : Fin (k + 1) → ℂ} {A B : Fin (k + 1) → ℝ} {X : Fin (k + 1) → ℝ → ℂ}
    {ℓ : Fin k → ℝ} {ℓ₀ κ α μ C : ℝ} (hm : 0 < m) (hΛ : IsSineLift Z x Λ a b)
    (hΨ : IsTurnLift u v m x Ψ A B) (huv : ∀ y ∈ upperHalf, u y * v y = 1 - Z y ^ 2)
    (hne : ∀ y ∈ upperHalf, Z y ^ 2 ≠ 1) (h0 : ∑ j, (B j - A j) = 0)
    (hX : ∀ j t, ‖X j t‖ ≤ 3 ∧ 0 < (X j t).re)
    (hXs : ∀ j s t, |s - t| ≤ Real.pi / m → ‖X j s - X j t‖ ≤ μ)
    (harc : ∀ j, ∀ y ∈ cutArc x j, |Ψ y - θ y| ≤ |Real.sin (2 * m * θ y)| / (4 * m) ∧
      ‖Λ y - (φ y + Real.arsinh (X j (θ y) * exp (-φ y * I)).im * I)‖ ≤ C)
    (him : ∀ j, |(a j).im - Real.arsinh (-Real.sin (a j).re)| ≤ 1 / 10 ∧
      |(b j).im - Real.arsinh (-Real.sin (b j).re)| ≤ 1 / 10)
    (hc : ∀ i : Fin k, IsAcross (a i.succ).re (b i.castSucc).re (X i.succ (A i.succ))
      (X i.castSucc (B i.castSucc)) (ℓ i))
    (hc₀ : IsAcross (b (Fin.last k)).re (a 0).re (X (Fin.last k) (B (Fin.last k))) (X 0 (A 0)) ℓ₀)
    (hκ : 0 < κ) (hκ' : κ ≤ Real.pi / 3) (hα : 0 < α) (hαℓ : ∀ i, α ≤ ℓ i) (hℓ : ∑ i, ℓ i ≤ ℓ₀)
    (hμ : (k + 1) * (2 * μ) ≤ α * (1 - Real.cos κ)) (hμ' : 16 * (2 * μ) ≤ α)
    (hC : 80 * (4 * C) ≤ α) (j : Fin (k + 1)) : |(b j).re - (a j).re| ≤ 2 * κ := by
  have hv : ∀ y ∈ upperHalf, v y ≠ 0 := fun y hy h2 => by
    have h3 := huv y hy
    rw [h2, mul_zero] at h3
    exact hne y hy (sub_eq_zero.1 h3.symm).symm
  have ha0 : sin (a 0) ^ 2 ≠ 1 := by
    have := (tendsto_ofReal_cocompact tendsto_abs_atTop_atTop).neBot
    obtain ⟨p, q, hp, hpq, hup, hvq⟩ := hΨ.exists_tendsto
    have h2 := tendsto_nhds_unique ((hup.mul hvq).congr' (eventually_inf_principal.2
      (.of_forall huv))) ((hΛ.tendsto.pow 2).const_sub 1)
    intro h3
    rw [h3, sub_self] at h2
    exact mul_ne_zero hp (norm_ne_zero_iff.1 (hpq ▸ norm_ne_zero_iff.2 hp)) h2
  obtain ⟨f, hf, hfd, hfl, hfs⟩ := KnotContact.exists_sin_eq hΛ.continuousOn hΛ.differentiableOn
    hΛ.tendsto hne ha0
  choose σ N hσ hσa hσb using exists_side hΛ hf hfl hfs hne
  choose T hTa hTb hTy using exists_center hm hΨ hv h0
  have hside : ∀ i : Fin k, IsSide (σ i.castSucc) (b i.castSucc) (f (x i)) ∧
      IsSide (σ i.succ) (a i.succ) (f (x i)) := fun i => by
    have h2 := hσb i.castSucc
    have h3 := hσa i.succ
    rw [Fin.snoc_castSucc] at h2
    rw [Fin.cons_succ] at h3
    exact ⟨h2 ▸ isSide_turned _ _ _, h3 ▸ isSide_turned _ _ _⟩
  have hside0 : IsSide (σ 0) (a 0) (a 0) ∧ IsSide (σ (Fin.last k)) (b (Fin.last k)) (a 0) := by
    have h2 := hσa 0
    have h3 := hσb (Fin.last k)
    rw [Fin.cons_zero] at h2
    rw [Fin.snoc_last] at h3
    constructor
    · nth_rewrite 2 [h2]
      exact isSide_turned _ _ _
    · rw [h3]
      exact isSide_turned _ _ _
  have hπm : Real.pi / (2 * m) ≤ Real.pi / m := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    exact div_le_div_of_nonneg_left Real.pi_pos.le hm' (by linarith)
  have hmove : ∀ j s t T, |s - T| ≤ Real.pi / m → |t - T| ≤ Real.pi / m →
      ‖X j s - X j t‖ ≤ 2 * μ := fun j s t T hs ht => by
    have h2 := norm_sub_le_norm_sub_add_norm_sub (X j s) (X j T) (X j t)
    rw [norm_sub_rev (X j T)] at h2
    linarith [hXs j s T hs, hXs j t T ht]
  have key : ∀ i, |(f (x i)).re - (a 0).re| ≤ κ := by
    refine abs_re_sub_le_of_chords hΛ.strictMono hf hfd hfl
      (Q := fun j y => side (σ j) (X j (θ y))) (P := fun j => side (σ j) (X j (A j)))
      (P' := fun j => side (σ j) (X j (B j))) hκ hκ' hα hαℓ hℓ hμ hμ' hC (fun i => ?_) ?_
      (fun j => ?_) fun j y hy => ?_
    · exact IsSide.sub_eq (hside i).1 (hside i).2 (him _).2 (him _).1 (hX _ _).2 (hX _ _).2 (hc i)
    · exact IsSide.sub_eq hside0.1 hside0.2 (him _).1 (him _).2 (hX _ _).2 (hX _ _).2 hc₀
    · simp only [side_sub, norm_side]
      exact ⟨hmove _ _ _ _ ((hTa j).trans hπm) ((hTb j).trans hπm), (hX _ _).1, (hX _ _).1⟩
    · simp only [side_sub, norm_side]
      obtain ⟨h2, h3⟩ := harc j y hy
      have h4 : |θ y - T j| ≤ Real.pi / m := by
        have h5 := hTy j y hy
        have h6 : |Real.sin (2 * m * θ y)| / (4 * m) ≤ Real.pi / (2 * m) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.abs_sin_le_one (2 * m * θ y), Real.pi_gt_three]
        have h7 : Real.pi / m = Real.pi / (2 * m) + Real.pi / (2 * m) := by
          field_simp
          ring
        rw [abs_le] at h2 h5 ⊢
        constructor <;> linarith
      refine ⟨(hX _ _).1, hmove _ _ _ _ h4 ((hTa j).trans hπm), hmove _ _ _ _ h4
        ((hTb j).trans hπm), ?_⟩
      refine IsSide.abs_im_sub_le (u := Λ y) (φ := φ y) ?_ (hX _ _).1 h3
      rw [hσ j y hy]
      exact isSide_turned _ _ _
  have hends : |(Fin.cons (α := fun _ => ℂ) (a 0) (fun i => f (x i)) j).re - (a 0).re| ≤ κ ∧
      |(Fin.snoc (α := fun _ => ℂ) (fun i => f (x i)) (a 0) j).re - (a 0).re| ≤ κ := by
    constructor
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hκ.le
      · simpa using key i
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hκ.le
      · simpa using key i
  rw [hσa, hσb] at hends
  rw [← abs_re_turned_sub (σ j) (N j)]
  refine (abs_sub_le _ (a 0).re _).trans ?_
  rw [abs_sub_comm (a 0).re]
  linarith [hends.1, hends.2]

/-- The ends of the chords of a thin knot are joined. -/
private theorem IsSteep.eventually_isJoined {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : Chord (conormalCone K)) (v v' : Fin 3 → ℝ),
      torusPoint K S.normal (v 0) (v 1) = c.start →
      torusPoint K S.normal (v' 0) (v' 1) = reebFlow c.length c.start →
      IsJoined r z ε i₀ (n * v 0) (n * v' 0) (Θ v) (Θ v') c.length := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_exists_name hm C]
    with ε (hε : 0 < ε) hname ρ r z h K p i₀ hK S Θ hA c v v' hv hv'
  obtain ⟨y, h2, h3⟩ := hname h K ⟨i₀, hK⟩ ⟨c.start, c.length, c.length_pos,
    mem_unitConormal c.start_mem c.norm_start, mem_unitConormal c.finish_mem c.norm_start⟩
  have h4 := hA v
  have h5 := hA v'
  rw [hv] at h4
  rw [hv'] at h5
  exact place_of_chord h.toIsConfLoop hε (i₀ := i₀) h2 h3
    ((hK _).symm.trans (congrArg Prod.fst hv)) ((hK _).symm.trans (congrArg Prod.fst hv')) h4 h5

/-- **The chords of a thin knot**, from place to place. -/
theorem IsSteep.eventually_isAcross {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ),
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ (c : Chord (conormalCone K)) (v v' : Fin 3 → ℝ),
      torusPoint K S.normal (v 0) (v 1) = c.start →
      torusPoint K S.normal (v' 0) (v' 1) = reebFlow c.length c.start →
      IsAcross (Θ v) (Θ v') (1 + ε * (r i₀ (n * v 0) + z i₀ (n * v 0) * I))
        (1 + ε * (r i₀ (n * v' 0) + z i₀ (n * v' 0) * I)) c.length := by
  filter_upwards [IsSteep.eventually_isJoined hm C] with ε hε ρ r z h K p i₀ hK S Θ hA c v v' hv hv'
  exact (hε h K p i₀ hK S Θ hA c v v' hv hv').imp (·.2) id

/-- **No turn on any arc.**  If the strands move little between neighbouring slices, a disc of the
quadric that joins short chords, or long ones, turns the covector as little as one likes on each arc
of its boundary. -/
theorem exists_margin_of_slow (n : ℕ) {δ D κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsSteep m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → δ ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) → ∀ j, |Θ (t j) - Θ (s j)| < κ := by
  set κ' := min (κ / 3) (Real.pi / 3) with hκ'
  have hκ0 : 0 < κ' := lt_min (by positivity) (by positivity)
  have hκ3 : κ' ≤ κ / 3 := min_le_left _ _
  have hκπ : κ' ≤ Real.pi / 3 := min_le_right _ _
  have hcos : 0 < 1 - Real.cos κ' := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hκ0
    rw [Real.cos_zero] at h1
    linarith
  set M := 8 * |D| / δ + 3 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (δ / 256) (δ * (1 - Real.cos κ') / (16 * M)), lt_min (by positivity) (by positivity),
    fun {m} hm C₀ {k₀} hk hk₀ h1 => ?_⟩
  set η := min (δ / 256) (δ * (1 - Real.cos κ') / (16 * M)) with hη'
  have hη1 : η ≤ δ / 256 := min_le_left _ _
  have hη2 : η * (16 * M) ≤ δ * (1 - Real.cos κ') :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨C, hC⟩ := IsSteep.exists_boundary_angles (n := n) hm C₀ hk hk₀ h1
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2 * ε * |D| ≤ 1 / 4 ∧ |C| * ε ≤ 1 / 10 ∧
      640 * (|C| * ε) ≤ δ ∧ ε * δ ≤ 1 := by
    have h2 : ∀ a b : ℝ, 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0, a * ε ≤ b := fun a b hb =>
      nhdsWithin_le_nhds
        (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const hb)
    filter_upwards [h2 |D| (1 / 8) (by norm_num), h2 |C| (1 / 10) (by norm_num), h2 |C| (δ / 640)
      (by positivity), h2 δ 1 one_pos] with ε h3 h4 h5 h6
    exact ⟨by linarith, h4, by linarith, by linarith⟩
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_turns (n := n) hm C₀ hk hk₀ h1, hC,
    IsSteep.eventually_exists_chords hm C₀, IsSteep.eventually_isJoined hm C₀, hsmall]
    with ε (hε : 0 < ε) hT hB hch hJ ⟨hεD, hεC, hεδ, hεδ'⟩ ρ r z h hD hδr hη K p i₀ hK S Θ hΘ hA
      F hF c k e x u A hu hcl s t hs ht hcase j
  obtain ⟨-, h0, -, hZ⟩ := (hT h K p i₀ hK S Θ hΘ hA F hF c k e x u A hu hcl s t hs ht).1 hcase
  obtain ⟨w, θ, φ, Ψ, Λ, a, b, hw, hwu, hΛ, hΨ, hab, hab', hy'⟩ :=
    hB h K p i₀ hK S Θ hΘ hA F hF c k e x u A hu hcl s t hs ht
  -- the places of the strand
  have hD' : ∀ θ, |r i₀ θ| ≤ |D| ∧ |z i₀ θ| ≤ |D| := fun θ =>
    ⟨(hD i₀ θ).1.trans (le_abs_self D), (hD i₀ θ).2.trans (le_abs_self D)⟩
  have hle : ∀ x y : ℝ, ‖(x + y * I : ℂ)‖ ≤ |x| + |y| := fun x y => by
    simpa using norm_le_abs_re_add_abs_im (x + y * I : ℂ)
  set X := place r z ε i₀ with hX
  have hX1 : ∀ θ, ‖X θ - 1‖ ≤ 1 / 4 := fun θ => by
    have h2 := hle (r i₀ θ) (z i₀ θ)
    have h3 := hD' θ
    rw [hX, place, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  have hX3 : ∀ θ, ‖X θ‖ ≤ 3 := fun θ => by
    have h2 := norm_sub_norm_le (X θ) 1
    rw [norm_one] at h2
    linarith [hX1 θ]
  have hXre : ∀ θ, 0 < (X θ).re := fun θ => by
    have h2 := (abs_re_le_norm (X θ - 1)).trans (hX1 θ)
    rw [sub_re, one_re, abs_le] at h2
    linarith
  have hXsub : ∀ s t, |s - t| ≤ Real.pi / m → ‖X s - X t‖ ≤ 2 * (ε * η) := fun s t hst => by
    have h2 := hle (r i₀ s - r i₀ t) (z i₀ s - z i₀ t)
    have h3 := hη i₀ s t hst
    rw [hX, place_sub_place, norm_mul, norm_real, Real.norm_of_nonneg hε.le]
    nlinarith
  -- the holomorphic angle
  have huv : ∀ y ∈ upperHalf,
      (w y 0 + w y 1 * I) * (w y 0 - w y 1 * I) = 1 - w y 2 ^ 2 := fun y hy => by
    have h2 := hw y hy
    rw [Fin.sum_univ_three] at h2
    linear_combination h2 - w y 1 ^ 2 * I_sq
  have hne : ∀ y ∈ upperHalf, w y 2 ^ 2 ≠ 1 := fun y hy => by
    rcases (show (0 : ℝ) ≤ y.im from hy).eq_or_lt with h2 | h2
    · obtain ⟨h3, h4⟩ := hΨ.ne_zero y.re
      rw [show ((y.re : ℝ) : ℂ) = y from Complex.ext rfl (by simpa using h2)] at h3 h4
      intro h5
      exact mul_ne_zero h3 h4 (by rw [huv y hy, h5, sub_self])
    · rw [hwu y h2]
      exact hZ y h2
  -- the chords
  have hrel := hJ h K p i₀ hK S Θ hA
  have hadd : ∀ (v : Fin 3 → ℝ) (B : Fin 3 → ℤ), torusPoint K S.normal ((v + turns B) 0)
      ((v + turns B) 1) = torusPoint K S.normal (v 0) (v 1) := fun v B =>
    (S.isSeifertNormal.torusPoint_eq_iff.2 ⟨B 0, B 1, by simp [turns]; ring,
      by simp [turns]; ring⟩).symm
  have hs0 : s 0 = (F c).left := by rw [hs, Fin.cons_zero]
  have hsi : ∀ i : Fin k, s i.succ = (F (e i)).right := fun i => by rw [hs, Fin.cons_succ]
  have htl : t (Fin.last k) = (F c).right + turns (A (Fin.last k)) := by simp [ht]
  have hti : ∀ i : Fin k, t i.castSucc = (F (e i)).left + turns (A i.castSucc) := fun i => by
    simp [ht]
  have hc := hrel c (t (Fin.last k)) (s 0) (by rw [htl, hadd, (torusPoint_ends (hF c)).1])
    (by rw [hs0, (torusPoint_ends (hF c)).2])
  have he := fun i => hrel (e i) (s i.succ) (t i.castSucc)
    (by rw [hsi, (torusPoint_ends (hF _)).1])
    (by rw [hti, hadd, (torusPoint_ends (hF _)).2])
  have hlc := length_bounds h.toIsConfLoop hε hD' hδr c.length_pos hc
  have hle' := fun i => length_bounds h.toIsConfLoop hε hD' hδr (e i).length_pos (he i)
  have hsum := hu.sum_length_le
    (hch h (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) K ⟨i₀, hK⟩).1 hk hk₀
  have hα : ∀ i, ε * δ / 2 ≤ (e i).length := fun i =>
    (hle' i).elim (·.1) fun h => by linarith [h.1]
  have hkM : (k + 1 : ℝ) ≤ M := by
    have h2 : (k - 1 : ℝ) * (ε * δ / 2) ≤ 4 * ε * |D| := by
      refine card_sub_one_mul_le (by positivity) hα hsum (hcase.imp (fun h2 => ?_) ?_)
      · exact hlc.elim (·.2) fun h3 => by linarith [h3.1]
      · rintro ⟨i, hi⟩
        obtain h3 | h3 := hle' i
        · linarith [h3.2]
        · exact ⟨i, by linarith [hlc.elim (·.2.trans (by linarith)) (·.2), h3.1]⟩
    have h3 : (k - 1 : ℝ) * δ ≤ 8 * |D| := le_of_mul_le_mul_left (by linarith) hε
    rw [← le_div_iff₀ hδ] at h3
    linarith
  have hCε : C * ε ≤ 1 / 10 := (mul_le_mul_of_nonneg_right (le_abs_self C) hε.le).trans hεC
  have h2 := abs_re_sub_le_of_places (X := fun _ => X) (μ := 2 * (ε * η)) (C := |C| * ε ^ 2)
    (α := ε * δ / 2) hm hΛ hΨ huv hne
    (by rw [← h0]; exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm)
    (fun _ t => ⟨hX3 t, hXre t⟩) (fun _ => hXsub)
    (fun j y hy => (hy' y (ne_of_mem_cutArc hy)).imp_right fun h2 =>
      h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)))
    (fun j => by
      rw [(hab j).1, (hab j).2]
      exact ⟨(hab' j).1.trans hCε, (hab' j).2.trans hCε⟩)
    (fun i => by
      rw [(hab _).1, (hab _).2]
      exact (he i).imp (·.2) id)
    (by
      rw [(hab _).1, (hab _).2]
      exact hc.imp (·.2) id) hκ0 hκπ (by positivity) hα hsum ?_ ?_ ?_ j
  · rw [(hab _).1, (hab _).2] at h2
    linarith
  · have h2 := mul_le_mul_of_nonneg_right hkM (by positivity : 0 ≤ 4 * (ε * η))
    have h3 := mul_le_mul_of_nonneg_left hη2 hε.le
    nlinarith [mul_pos (mul_pos hε hδ) hcos]
  · nlinarith
  · nlinarith

end KnotContact.Thin

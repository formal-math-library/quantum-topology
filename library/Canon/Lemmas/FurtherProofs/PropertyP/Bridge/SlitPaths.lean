/-
Paths to the end of a slit sum.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitPush
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitTorusEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftPath

/-!
# Paths to the edge of a slit

Over a box around the strands of a half turn, with the points near the strands left out, every point
of the slit sum can be joined to the ends of the slits. On the base one first moves out of the disc
the strands cross, where `‖z ^ 2 + a‖` need not decrease, then in the outer part of the box to the
height of the slit, and back in. These paths are lifted to the coverings.

## Main definitions

* `FurtherProofs.PropertyP.RingHole.boxPart`: a box without the points near the strands.

## Main results

* `FurtherProofs.PropertyP.RingHole.exists_joinedIn_edge`: the paths on the base.
* `FurtherProofs.PropertyP.RingHole.exists_joinedIn_slitSum`: the paths on the slit sum.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- From every point of a disc one gets to the circle so that `‖z ^ 2 + a‖` is nowhere smaller than
at the beginning. -/
theorem exists_joinedIn_sq_add {a z : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R) (hz : ‖z‖ ≤ R) :
    ∃ w, ‖w‖ = R ∧ JoinedIn {w | ‖w‖ ≤ R ∧ ‖z ^ 2 + a‖ ≤ ‖w ^ 2 + a‖} z w := by
  have key (t : ℝ) (h : 0 ≤ (t ^ 2 - 1) * (inner ℝ (z ^ 2 + a) (z ^ 2))) :
      ‖z ^ 2 + a‖ ≤ ‖(t • z) ^ 2 + a‖ := by
    have h1 : (t • z) ^ 2 + a = (z ^ 2 + a) + (t ^ 2 - 1) • z ^ 2 := by
      simp only [Complex.real_smul]
      push_cast
      ring
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    have h2 := norm_add_sq_real (z ^ 2 + a) ((t ^ 2 - 1) • z ^ 2)
    rw [inner_smul_right] at h2
    linarith [sq_nonneg ‖(t ^ 2 - 1) • z ^ 2‖]
  have hseg {x y b : ℂ} {s t : ℝ} (hx : s • b = x) (hy : t • b = y) {S : Set ℂ}
      (h : ∀ u ∈ uIcc s t, u • b ∈ S) : JoinedIn S x y := by
    subst hx hy
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨x, y, hx, hy, hxy, rfl⟩
    rw [smul_smul, smul_smul, ← add_smul]
    exact h _ (convex_uIcc s t left_mem_uIcc right_mem_uIcc hx hy hxy)
  have hR' {b : ℂ} (hb : b ≠ 0) : ‖(R / ‖b‖) • b‖ = R := by
    rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hb),
      Real.norm_of_nonneg hR.le]
  by_cases h : z ≠ 0 ∧ 0 ≤ inner ℝ (z ^ 2 + a) (z ^ 2)
  · have h0 := norm_pos_iff.2 h.1
    refine ⟨_, hR' h.1, hseg (one_smul ℝ z) rfl fun u hu => ?_⟩
    rw [uIcc_of_le ((one_le_div h0).2 hz)] at hu
    refine ⟨?_, by simpa using key u (mul_nonneg (by nlinarith [hu.1]) h.2)⟩
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
    exact (le_div_iff₀ h0).1 hu.2
  · have h1 {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ‖z ^ 2 + a‖ ≤ ‖(u • z) ^ 2 + a‖ := by
      refine key u ?_
      rcases eq_or_ne z 0 with h2 | h2
      · simp [h2]
      · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [hu.1, hu.2]) (not_le.1 fun h3 =>
          h ⟨h2, h3⟩).le
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_eq_mul_self a
    have hb0 : b ≠ 0 := fun h2 => ha (by simp [hb, h2])
    refine ⟨_, hR' hb0, (hseg (one_smul ℝ z) (zero_smul ℝ z) fun u hu => ?_).trans
      (hseg (zero_smul ℝ b) rfl fun u hu => ?_)⟩
    · rw [uIcc_of_ge zero_le_one] at hu
      refine ⟨?_, h1 hu⟩
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans hz
    · have h2 := norm_pos_iff.2 hb0
      rw [uIcc_of_le (div_nonneg hR.le h2.le)] at hu
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hu.1]
        exact (le_div_iff₀ h2).1 hu.2
      · have h3 : (u • b) ^ 2 + a = (u ^ 2 + 1 : ℝ) • a := by
          simp only [Complex.real_smul, hb]
          push_cast
          ring
        have h4 := h1 (left_mem_Icc.2 zero_le_one)
        rw [zero_smul, zero_pow two_ne_zero, zero_add] at h4
        rw [h3, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact h4.trans (le_mul_of_one_le_left (norm_nonneg a) (by nlinarith [hu.1]))

namespace RingHole

variable {F F₀ : RingHole} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

/-- The part of a box around the strands which keeps a distance from them. -/
def boxPart (F : RingHole) (c R ρ : ℝ) : Set (ℂ × ℂ) :=
  {q | q ∈ F.part ∧ |ringLog q| < c ∧ ‖q.2‖ < R ∧ ρ < ‖F q‖}

section Box

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- The half turn is an involution and keeps the distances from the core and from the strands. -/
theorem IsHalfBraid.turn_turn {m : ℕ} {T : F.piece m → F.piece m}
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) :
    T (T x) = x ∧ ringLog (F.base m (T x)) = ringLog (F.base m x) ∧
      ‖(F.base m (T x)).2‖ = ‖(F.base m x).2‖ ∧ F (F.base m (T x)) = F (F.base m x) := by
  have hb (x : F.piece m) : F.base m x ∈ F.part := IsLabelling.base_mem x
  obtain ⟨h1, h2, h3⟩ := hT x hx
  obtain ⟨h4, h5, h6⟩ := hT _ (h.slit_turn hr hT hx).1
  have h7 : ringLog (F.base m (T x)) = ringLog (F.base m x) := by
    rw [h1]
    rfl
  have h8 : ‖(F.base m (T x)).2‖ = ‖(F.base m x).2‖ := by rw [h1, norm_neg]
  have h9 : |ringLog (F.base m x)| < c := (hx.1.trans hr.lt).trans h.length_lt
  have h10 : ‖(F.base m x).2‖ < R := hx.2.1.trans h.radius_lt
  refine ⟨IsLabelling.ext (h4.trans ?_) (Fin.forall_fin_two.2 ⟨h5.trans ?_, h6.trans h3⟩), h7, h8,
    ?_⟩
  · rw [h1]
    exact Prod.ext rfl (neg_neg _)
  · rw [h2]
    exact neg_neg _
  · rw [h.new_eq (hb _).1.1 (h7 ▸ h9) (h8 ▸ h10), h.new_eq (hb _).1.1 h9 h10, h7, h1, neg_sq]

/-- There is a larger box. -/
theorem exists_boxSize : ∃ c₁ R₁, c₀ < c₁ ∧ c₁ < c ∧ R₀ < R₁ ∧ R₁ < R ∧
    ∀ y, |y| < c₁ → ‖a y‖ + 3 * r < R₀ ^ 2 := by
  have h1 : IsOpen {y | ‖a y‖ + 3 * r < R₀ ^ 2} :=
    isOpen_lt (h.contDiff_coeff.continuous.norm.add continuous_const) continuous_const
  obtain ⟨δ, hδ, h2⟩ := (isCompact_Icc (a := -c₀) (b := c₀)).exists_thickening_subset_open h1
    fun y hy => hr.norm_lt (abs_le.2 hy)
  refine ⟨min (c₀ + δ) ((c₀ + c) / 2), (R₀ + R) / 2, lt_min (by linarith)
    (by linarith [h.length_lt]), (min_le_right _ _).trans_lt (by linarith [h.length_lt]),
    by linarith [h.radius_lt], by linarith [h.radius_lt], fun y hy => h2 ?_⟩
  have h3 := h.length_pos
  refine Metric.mem_thickening_iff.2 ⟨max (-c₀) (min y c₀), ⟨le_max_left _ _, max_le (by linarith)
    (min_le_right _ _)⟩, ?_⟩
  rw [Real.dist_eq]
  have h4 := abs_lt.1 (lt_min_iff.1 hy).1
  rw [abs_lt]
  rcases le_total y c₀ with h5 | h5
  · rw [min_eq_left h5]
    rcases le_total (-c₀) y with h6 | h6
    · rw [max_eq_right h6]
      constructor <;> linarith
    · rw [max_eq_left h6]
      constructor <;> linarith [h4.1, h4.2]
  · rw [min_eq_right h5, max_eq_right (by linarith)]
    constructor <;> linarith [h4.1, h4.2]

variable {c₁ R₁ ρ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ < c) (hR₁ : R₀ < R₁) (hR₁' : R₁ < R)
  (ha : ∀ y, |y| < c₁ → ‖a y‖ + 3 * r < R₀ ^ 2) (hρ : 0 < ρ) (hρr : ρ < r)
include hc₁ hc₁' hR₁ hR₁' ha hρ hρr

/-- From every point of the box one gets to the edges of the slits, without crossing them. -/
theorem exists_joinedIn_edge {q : ℂ × ℂ} (hq : q ∈ F.boxPart c₁ R₁ ρ)
    (hq' : ringLog q = 0 → r < ‖F q‖) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p, ringLog p = 0 ∧ ‖p.2‖ < R₀ ∧ ‖F p‖ < r + δ ∧
      JoinedIn {q | q ∈ F.boxPart c₁ R₁ ρ ∧ (ringLog q = 0 → r < ‖F q‖)} q p := by
  have hR₀ := h.radius_pos
  have hmem {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : |ringLog p| < c₁) (h3 : ‖p.2‖ < R₁) (h4 : ρ < ‖F p‖) :
      p ∈ F.boxPart c₁ R₁ ρ := by
    refine ⟨⟨⟨h1, ?_⟩, norm_pos_iff.1 (hρ.trans h4)⟩, h2, h3, h4⟩
    have h5 := h.sq_add_sq_le
    show ringLog p ^ 2 + ‖p.2‖ ^ 2 < 3 ^ 2
    rw [← sq_abs]
    nlinarith [abs_nonneg (ringLog p), norm_nonneg p.2]
  have hF {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : |ringLog p| < c₁) (h3 : ‖p.2‖ < R₁) :
      F p = p.2 ^ 2 + a (ringLog p) := h.new_eq h1 (h2.trans hc₁') (h3.trans hR₁')
  -- the way out
  have hout {p : ℂ × ℂ} (hp : p ∈ F.boxPart c₁ R₁ ρ) (hp' : ringLog p = 0 → r < ‖F p‖) {s : ℝ}
      (hs : R₀ ≤ s) (hs' : s < R₁) (hps : ‖p.2‖ ≤ s) : ∃ w : ℂ, ‖w‖ = s ∧
        JoinedIn {q | q ∈ F.boxPart c₁ R₁ ρ ∧ (ringLog q = 0 → r < ‖F q‖)} p (p.1, w) := by
    obtain ⟨w, hw, hw'⟩ := exists_joinedIn_sq_add (h.coeff_ne_zero (ringLog p)) (hR₀.trans_le hs)
      hps
    refine ⟨w, hw, (hw'.map (Continuous.prodMk_right p.1)).mono ?_⟩
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    have h1 : F (p.1, z) = z ^ 2 + a (ringLog p) := hF hp.1.1.1 hp.2.1 (hz.trans_lt hs')
    have h2 : ‖F p‖ ≤ ‖F (p.1, z)‖ := by
      rw [h1, hF hp.1.1.1 hp.2.1 hp.2.2.1]
      exact hz'
    exact ⟨hmem hp.1.1.1 hp.2.1 (hz.trans_lt hs') (hp.2.2.2.trans_le h2), fun h3 =>
      (hp' h3).trans_le h2⟩
  -- the outer part of the box
  have hfar {p : ℂ × ℂ} (h1 : p.1 ≠ 0) (h2 : |ringLog p| < c₁) (h3 : R₀ ≤ ‖p.2‖) (h4 : ‖p.2‖ < R₁) :
      p ∈ F.boxPart c₁ R₁ ρ ∧ (ringLog p = 0 → r < ‖F p‖) := by
    have h5 : r < ‖F p‖ := by
      have h5 : ‖p.2 ^ 2‖ ≤ ‖F p‖ + ‖a (ringLog p)‖ := by
        rw [hF h1 h2 h4]
        exact norm_le_add_norm_add _ _
      rw [norm_pow] at h5
      nlinarith [ha _ h2, hr.pos]
    exact ⟨hmem h1 h2 h4 (hρr.trans h5), fun _ => h5⟩
  set s := max ‖q.2‖ R₀
  have hs : R₀ ≤ s := le_max_right _ _
  have hs' : s < R₁ := max_lt hq.2.2.1 hR₁
  set y := ringLog q
  let f (u : ℝ) : ℂ := Real.exp (-(u * y)) * q.1
  have hf0 (u : ℝ) : f u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) hq.1.1.1
  have hf (u : ℝ) (w : ℂ) : ringLog (f u, w) = (1 - u) * y := by
    show Real.log ‖(Real.exp (-(u * y)) : ℂ) * q.1‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 hq.1.1.1), Real.log_exp]
    show -(u * y) + y = _
    ring
  obtain ⟨w, hw, hqw⟩ := hout hq hq' hs hs' (le_max_left _ _)
  set e := min (δ / 2) r
  have he : 0 < e := lt_min (half_pos hδ) hr.pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((r + e : ℝ) - a 0)
  have h0 : |(0 : ℝ)| < c₁ := by rwa [abs_zero]
  have hz' : ‖z‖ < R₀ := by
    refine lt_of_pow_lt_pow_left₀ 2 hR₀.le ?_
    rw [← norm_pow, sq, ← hz]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (add_pos hr.pos he).le]
    linarith [ha 0 h0, min_le_right (δ / 2) r, hr.pos]
  have hp1 : ringLog (f 1, z) = 0 := by rw [hf, sub_self, zero_mul]
  have hp2 : ‖F (f 1, z)‖ = r + e := by
    rw [hF (hf0 1) (hp1 ▸ h0) (hz'.trans hR₁), hp1]
    show ‖z ^ 2 + a 0‖ = _
    rw [sq, ← hz, sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg (add_pos hr.pos he).le]
  have hp : (f 1, z) ∈ F.boxPart c₁ R₁ ρ := hmem (hf0 1) (hp1 ▸ h0) (hz'.trans hR₁) (by linarith)
  obtain ⟨w', hw', hpw⟩ := hout hp (fun _ => by linarith) hs hs' (hz'.le.trans hs)
  refine ⟨(f 1, z), hp1, hz', by linarith [min_le_left (δ / 2) r], hqw.trans
    (JoinedIn.trans (y := (f 1, w)) ?_ (JoinedIn.trans (y := (f 1, w')) ?_ hpw.symm))⟩
  · refine JoinedIn.ofLine (f := fun u => (f u, w)) (by fun_prop) (by simp [f]) rfl ?_
    rintro _ ⟨u, hu, rfl⟩
    refine hfar (hf0 u) ?_ (hs.trans_eq hw.symm) (hw.trans_lt hs')
    rw [hf, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg y) (by linarith [hu.1])).trans_lt hq.2.1
  · have h1 : IsPathConnected (Metric.sphere (0 : ℂ) s) := isPathConnected_sphere
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 (hR₀.le.trans hs)
    refine ((h1.joinedIn w (by simpa using hw) w' (by simpa using hw')).map
      (Continuous.prodMk_right (f 1))).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ‖v‖ = s := by simpa using hv
    refine hfar (hf0 1) ?_ (hs.trans_eq hv'.symm) (hv'.trans_lt hs')
    rwa [hf, sub_self, zero_mul]

variable {m : ℕ} {T : F.piece m → F.piece m} {χ : F.piece m → ℝ}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {l k : F.piece m → W}
  (hT : F.IsTurnOn m T (F.slitPart m r R₀))
  (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k)
include hT hW

/-- From every point of the slit sum over the box one gets to its end. -/
theorem exists_joinedIn_slitSum {z : W}
    (hz : z ∈ l '' {x | -F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧ F.base m x ∈ F.boxPart c₁ R₁ ρ} ∪
      k '' {x | x ∈ F.slitPart m r R₀ ∧ F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧
        F.base m x ∈ F.boxPart c₁ R₁ ρ}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x, -F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧ ‖F.slit m r ε R₀ R x‖ < δ ∧
      JoinedIn (l '' {x | -F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧
          F.base m x ∈ F.boxPart c₁ R₁ ρ} ∪ k '' {x | x ∈ F.slitPart m r R₀ ∧
        F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧ F.base m x ∈ F.boxPart c₁ R₁ ρ}) z (l x) := by
  set A := {x | -F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧ F.base m x ∈ F.boxPart c₁ R₁ ρ}
  set B := {x | x ∈ F.slitPart m r R₀ ∧ F.slit m r ε R₀ R x ∈ Complex.slitPlane ∧
    F.base m x ∈ F.boxPart c₁ R₁ ρ}
  have hc : 0 ≤ c₀ := h.length_pos.le
  have hbx (x : F.piece m) : F.base m x ∈ F.part := IsLabelling.base_mem x
  have hl {x : F.piece m} (hx : x ∈ A) : ∃ x', -F.slit m r ε R₀ R x' ∈ Complex.slitPlane ∧
      ‖F.slit m r ε R₀ R x'‖ < δ ∧ JoinedIn (l '' A ∪ k '' B) (l x) (l x') := by
    obtain ⟨p, hp, hp2, hpδ, hxp⟩ := exists_joinedIn_edge h hr hc₁ hc₁' hR₁ hR₁' ha hρ hρr hx.2
      (fun h0 => by
        by_contra! h1
        exact (h.neg_slit_mem_iff hr).1 hx.1 ⟨h0, h.norm_snd_lt hr (hbx x).1.1 (by
          rwa [h0, abs_zero]) (hx.2.2.2.1.trans hR₁') (by linarith [hr.pos]), h1⟩) hδ
    obtain ⟨y, rfl, hxy⟩ : ∃ y : F.piece m, F.base m y = p ∧ JoinedIn (F.base m ⁻¹' _) x y :=
      IsLabelling.exists_joinedIn (fun q hq => hq.1.1) hxp
    have hA : F.base m ⁻¹' {q | q ∈ F.boxPart c₁ R₁ ρ ∧ (ringLog q = 0 → r < ‖F q‖)} ⊆ A :=
      fun z hz => ⟨(h.neg_slit_mem_iff hr).2 fun h1 => (hz.2 h1.1).not_ge h1.2.2, hz.1⟩
    have hy := hA hxy.target_mem
    refine ⟨y, hy.1, ?_, ((hxy.mono hA).map_continuousOn
      (hW.isPartOn_left.contMDiffOn.continuousOn.mono fun z hz => hz.1)).mono subset_union_left⟩
    have h2 : r < ‖F (F.base m y)‖ := hxy.target_mem.2 hp
    rw [h.slit_eq hp2.le, hp, mul_zero, neg_zero]
    refine (Complex.norm_real _).trans_lt ?_
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have hk {x : F.piece m} (hx : x ∈ B) (hx' : (F.slit m r ε R₀ R x).im ≠ 0) :
      ∃ x' ∈ A, l x' = k x := by
    rcases hx'.lt_or_gt with h0 | h0
    · obtain ⟨h1, h2⟩ := h.slit_turn hr hT hx.1
      obtain ⟨h3, h4, h5, h6⟩ := h.turn_turn hr hT hx.1
      refine ⟨T x, ⟨.inr ?_, hbx _, ?_⟩, ?_⟩
      · rw [h2, Complex.neg_im, neg_ne_zero]
        exact hx'
      · rw [h4, h5, h6]
        exact hx.2.2.2
      · rw [hW.eq_of_im_neg h1 (h2 ▸ h0), h3]
    · exact ⟨x, ⟨.inr (by simpa using hx'), hx.2.2⟩, hW.eq_of_im_pos hx.1 h0⟩
  rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact hl hx
  · by_cases h1 : (F.slit m r ε R₀ R x).im = 0
    · have hε : ε ≠ 0 := by
        rcases h.sign_eq with h2 | h2 <;> norm_num [h2]
      have h2 : F.slit m r ε R₀ R x = ⟨r - ‖F (F.base m x)‖, -(ε * ringLog (F.base m x))⟩ :=
        h.slit_eq hx.1.2.1.le
      have h3 : ringLog (F.base m x) = 0 := by simpa [h2, hε] using h1
      have h4 : ‖F (F.base m x)‖ < r := by
        rcases hx.2.1 with h4 | h4
        · simpa [h2] using h4
        · exact absurd h1 h4
      let N : Set (ℂ × ℂ) := {q | q ∈ F.boxPart c₁ R₁ ρ ∧ |ringLog q| < 2 * r ∧ ‖q.2‖ < R₀ ∧
        ‖F q‖ < r}
      have hNB : F.base m ⁻¹' N ⊆ B := fun z hz => by
        refine ⟨⟨hz.2.1, hz.2.2.1, hz.2.2.2.trans (by linarith [hr.pos])⟩, .inl ?_, hz.1⟩
        rw [h.slit_eq hz.2.2.1.le]
        exact sub_pos.2 hz.2.2.2
      let f (u : ℝ) : ℂ × ℂ := (Real.exp u * (F.base m x).1, (F.base m x).2)
      have hf0 : f 0 = F.base m x := Prod.ext (by simp [f]) rfl
      have hf (u : ℝ) : ringLog (f u) = u := by
        show Real.log ‖(Real.exp u : ℂ) * (F.base m x).1‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_mul
          (Real.exp_ne_zero _) (norm_ne_zero_iff.2 (hbx x).1.1), Real.log_exp]
        exact (congrArg (u + ·) h3).trans (add_zero u)
      have hfc : Continuous f := by fun_prop
      have hfN : ∀ᶠ u in 𝓝 0, f u ∈ N := by
        have h5 : F.part.1 ∈ 𝓝 (f 0) := F.part.2.mem_nhds (hf0 ▸ hbx x)
        have h6 : ContinuousAt (fun u => ‖F (f u)‖) 0 :=
          ((continuousAt_hole (hf0 ▸ hbx x)).comp hfc.continuousAt).norm
        have h7 : 0 < min c₁ (2 * r) := lt_min hc₁ (by linarith [hr.pos])
        rw [← hf0] at h4
        filter_upwards [hfc.continuousAt h5, h6.eventually_lt continuousAt_const h4,
          continuousAt_const.eventually_lt h6 (hf0 ▸ hx.2.2.2.2.2),
          continuous_abs.continuousAt.eventually_lt continuousAt_const (abs_zero.trans_lt h7)]
          with u h8 h9 h10 h11
        rw [lt_min_iff] at h11
        exact ⟨⟨h8, by rw [hf]; exact h11.1, hx.2.2.2.2.1, h10⟩, by rw [hf]; exact h11.2,
          hx.1.2.1, h9⟩
      obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hfN
      have h5 : JoinedIn N (F.base m x) (f (η / 2)) := by
        refine JoinedIn.ofLine (f := fun u => f (u * (η / 2))) (by fun_prop) (by simp [hf0])
          (by simp) ?_
        rintro _ ⟨u, hu, rfl⟩
        refine hη' ?_
        rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hu.1, Real.norm_of_nonneg (by linarith)]
        nlinarith [hu.1, hu.2]
      obtain ⟨y, hy, hxy⟩ : ∃ y : F.piece m, F.base m y = f (η / 2) ∧
          JoinedIn (F.base m ⁻¹' N) x y := IsLabelling.exists_joinedIn (fun q hq => hq.1.1) h5
      have hyB := hNB hxy.target_mem
      obtain ⟨x', hx', h6⟩ := hk hyB (by
        rw [h.slit_eq hyB.1.2.1.le, hy, hf]
        exact neg_ne_zero.2 (mul_ne_zero hε (half_pos hη).ne'))
      obtain ⟨x'', h7, h8, h9⟩ := hl hx'
      exact ⟨x'', h7, h8, (((hxy.mono hNB).map_continuousOn
        (hW.isPartOn_right.contMDiffOn.continuousOn.mono fun z hz => ⟨hz.1, hz.2.1⟩)).mono
          subset_union_right).trans (h6 ▸ h9)⟩
    · obtain ⟨x', hx', h2⟩ := hk hx h1
      exact h2 ▸ hl hx'

end Box

end RingHole

end FurtherProofs.PropertyP

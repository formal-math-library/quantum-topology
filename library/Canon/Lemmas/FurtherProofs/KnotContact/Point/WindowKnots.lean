/-
Knots along one strand whose chords from the axis avoid given lengths.
-/
import Canon.Lemmas.Analysis.PlaneFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Closure

/-!
# A window of lengths

A knot along one strand near the unit circle has only long chords, and its chords from a point of
the axis have, up to smaller terms, the critical values of the radius as lengths.  So along a family
of strands no such length enters or leaves a window if no critical value of the radius does.

## Main results

* `KnotContact.LinkChord.exists_foot`: the chords between a knot and a point.
* `KnotContact.Thin.eventually_exists_window`: the family of knots.
-/

open Braid Braid.ClosedBraid Filter Function Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- A chord of the link from the knot to itself is a segment that is normal to the knot. -/
private theorem LinkChord.IsPure.exists_length {K : SpaceKnot} {p : Space} {c : LinkChord K p}
    (hc : c.IsPure) : ∃ s s', K 0 s ≠ K 0 s' ∧ ⟪K 0 s - K 0 s', deriv (K 0) s⟫ = 0 ∧
      c.length = ‖K 0 s - K 0 s'‖ := by
  obtain ⟨⟨s, hs, hn, ho⟩, s', hs', -⟩ := hc
  have h1 : K 0 s - K 0 s' = -(c.length • c.start.2) := by
    rw [hs, hs', LinkChord.finish, reebFlow, sub_add_cancel_left]
  have h2 : ‖K 0 s - K 0 s'‖ = c.length := by
    rw [h1, norm_neg, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
  exact ⟨s, s', sub_ne_zero.1 (norm_pos_iff.1 (h2 ▸ c.length_pos)), by
    rw [h1, inner_neg_left, real_inner_smul_left, ho, mul_zero, neg_zero], h2.symm⟩

/-- The other chords join the point to a critical point of the distance. -/
theorem LinkChord.exists_foot {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p)
    {c : LinkChord K p} (hc : ¬ c.IsPure) : ∃ s, ⟪K 0 s - p, deriv (K 0) s⟫ = 0 ∧
      c.length = ‖K 0 s - p‖ ∧
        (c.start.1 = p ∧ c.finish.1 = K 0 s ∨ c.start.1 = K 0 s ∧ c.finish.1 = p) := by
  have h1 : c.finish.1 = c.start.1 + c.length • c.start.2 := rfl
  obtain h | h := c.isPure_or.resolve_left hc
  · obtain ⟨s, hs, h2, -⟩ := h.exists_parameter hp
    refine ⟨s, h2, ?_, .inl ⟨h.1.1, hs.symm⟩⟩
    rw [hs, h1, h.1.1, add_sub_cancel_left, norm_smul, h.1.2, mul_one,
      Real.norm_of_nonneg c.length_pos.le]
  · obtain ⟨s, hs, h2, -⟩ := h.exists_parameter hp
    have h3 : K 0 s - p = -(c.length • c.start.2) := by
      rw [sub_eq_iff_eq_add', ← sub_eq_add_neg, eq_sub_iff_add_eq, hs]
      exact h.2.1
    refine ⟨s, h2, ?_, .inr ⟨hs.symm, h.2.1⟩⟩
    rw [h3, norm_neg, norm_smul, show ‖c.start.2‖ = 1 from h.2.2, mul_one,
      Real.norm_of_nonneg c.length_pos.le]

namespace Thin

/-- A segment between two points of a strand near the circle that is normal to it at one end is
long. -/
private theorem lt_norm_point_sub {r z : Fin 1 → ℝ → ℝ} (h : IsConfLoop 1 r z) {C ε : ℝ}
    (hε : 0 < ε) (hεC : ε * C ≤ 1 / 8) (hr : ∀ θ, |r 0 θ| ≤ C) (hr' : ∀ θ, |deriv (r 0) θ| ≤ C)
    (hz' : ∀ θ, |deriv (z 0) θ| ≤ C) {θ θ' : ℝ}
    (h0 : ⟪point r z ε 0 θ - point r z ε 0 θ', deriv (point r z ε 0) θ⟫ = 0)
    (h1 : point r z ε 0 θ ≠ point r z ε 0 θ') :
    3 / 2 < ‖point r z ε 0 θ - point r z ε 0 θ'‖ := by
  have hper : Periodic (point r z ε 0) (2 * Real.pi) := fun t => by
    simpa using point_add h ε 0 t 1
  obtain ⟨y, hy, h2⟩ := hper.exists_mem_Ico Real.two_pi_pos θ' (θ - Real.pi)
  rw [h2] at h0 h1 ⊢
  have hsub {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ θ, |deriv f θ| ≤ C) :
      |f θ - f y| ≤ C * |y - θ| := by
    rw [abs_sub_comm y]
    simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hf' x) (mem_univ y) (mem_univ θ)
  have h3 := hsub (h.contDiff_r 0) hr'
  have h4 := hsub (h.contDiff_z 0) hz'
  rw [inner_point_sub h, slope] at h0
  by_contra! h5
  have h6 : ‖point r z ε 0 θ - point r z ε 0 y‖ ^ 2 = (ε * r 0 θ - ε * r 0 y) ^ 2 +
      2 * ((1 + ε * r 0 θ) * (1 + ε * r 0 y)) * (1 - Real.cos (y - θ)) +
        (ε * z 0 θ - ε * z 0 y) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [point, cyl, PiLp.sub_apply, Matrix.cons_val, Real.cos_sub]
    linear_combination (1 + ε * r 0 θ) ^ 2 * Real.sin_sq_add_cos_sq θ +
      (1 + ε * r 0 y) ^ 2 * Real.sin_sq_add_cos_sq y
  have h7 := Real.cos_le_one_sub_mul_cos_sq (x := y - θ)
    (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h8 : 1 / 8 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have h9 : 1 ≤ (1 + ε * r 0 θ) * (1 + ε * r 0 y) := by
    nlinarith [mul_pos hε (h.pos 0 θ), mul_pos hε (h.pos 0 y)]
  have h10 : 2 * (1 - Real.cos (y - θ)) ≤ 9 / 4 := by
    nlinarith [Real.cos_le_one (y - θ), norm_nonneg (point r z ε 0 θ - point r z ε 0 y),
      sq_nonneg (ε * r 0 θ - ε * r 0 y), sq_nonneg (ε * z 0 θ - ε * z 0 y)]
  have hmul {x c : ℝ} (hx : |x| ≤ C * c) (hc : 0 ≤ c) : |ε * x| ≤ 1 / 8 * c := by
    rw [abs_mul, abs_of_pos hε]
    nlinarith
  have h11 : |Real.sin (y - θ)| ≤ 11 / 64 * |y - θ| := by
    have h12 : (1 + ε * r 0 θ) * (1 + ε * r 0 y) * Real.sin (y - θ) =
        ε * deriv (r 0) θ * (ε * (r 0 θ - r 0 y) + (1 + ε * r 0 y) * (1 - Real.cos (y - θ))) +
          ε * deriv (z 0) θ * (ε * (z 0 θ - z 0 y)) := by linear_combination -h0
    have h13 : |1 + ε * r 0 y| ≤ 9 / 8 := by
      rw [abs_of_pos (add_pos one_pos (mul_pos hε (h.pos 0 y)))]
      linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hr y)) hε.le]
    have h14 : |1 - Real.cos (y - θ)| ≤ |y - θ| := by
      rw [abs_sub_comm y]
      simpa using Real.abs_cos_sub_cos_le 0 (y - θ)
    calc |Real.sin (y - θ)| ≤ |(1 + ε * r 0 θ) * (1 + ε * r 0 y) * Real.sin (y - θ)| := by
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg _) (h9.trans (le_abs_self _))
      _ ≤ |ε * deriv (r 0) θ| * (|ε * (r 0 θ - r 0 y)| +
          |1 + ε * r 0 y| * |1 - Real.cos (y - θ)|) +
            |ε * deriv (z 0) θ| * |ε * (z 0 θ - z 0 y)| := by
          rw [h12, ← abs_mul, ← abs_mul]
          refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ 1 / 8 * 1 * (1 / 8 * |y - θ| + 9 / 8 * |y - θ|) + 1 / 8 * 1 * (1 / 8 * |y - θ|) := by
          gcongr
          exacts [hmul (by simpa using hr' θ) zero_le_one, hmul h3 (abs_nonneg _),
            hmul (by simpa using hz' θ) zero_le_one, hmul h4 (abs_nonneg _)]
      _ = 11 / 64 * |y - θ| := by ring
  refine h1 (congrArg _ (sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_not_gt fun h12 => ?_))).symm)
  have h13 := mul_pos h12 h12
  rw [abs_mul_abs_self] at h13
  have h14 := mul_self_le_mul_self (abs_nonneg _) h11
  rw [abs_mul_abs_self] at h14
  have h15 := Real.sin_sq_add_cos_sq (y - θ)
  nlinarith [abs_mul_abs_self (y - θ), mul_le_mul_of_nonneg_right h8 (sq_nonneg (y - θ))]

/-- The values of one strand and of its derivatives are taken in the first turn. -/
private theorem exists_mem_Icc {r z : ℝ → ℝ} (h : IsConfLoop 1 (fun _ : Fin 1 => r) fun _ => z)
    (θ : ℝ) : ∃ y ∈ Icc 0 (2 * Real.pi), r θ = r y ∧ z θ = z y ∧ deriv r θ = deriv r y ∧
      deriv z θ = deriv z y := by
  have h1 : (fun θ => r (θ + 2 * Real.pi)) = r := funext (h.shift_r 0)
  have h2 : (fun θ => z (θ + 2 * Real.pi)) = z := funext (h.shift_z 0)
  have h3 : Periodic (fun θ => (r θ, z θ, deriv r θ, deriv z θ)) (2 * Real.pi) := fun θ => by
    simp only [← deriv_comp_add_const, h1, h2, congrFun h1 θ, congrFun h2 θ]
  obtain ⟨y, hy, h4⟩ := h3.exists_mem_Ico₀ Real.two_pi_pos θ
  exact ⟨y, Ico_subset_Icc_self hy, by simpa using h4⟩

variable {R : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}

/-- For small `ε` the critical values of the distance from the origin are near those of the
radius. -/
private theorem eventually_norm_point_ne (hR : ContDiff ℝ ∞ fun x : ℝ × ℝ => R x.1 x.2) {T : Set ℝ}
    (hT : IsCompact T) (h : ∀ t ∈ T, IsConfLoop 1 (fun _ : Fin 1 => R t) fun _ => Z) {A : Set ℝ}
    (hA : IsClosed A) (h0 : ∀ t ∈ T, ∀ θ, deriv (R t) θ = 0 → R t θ ∉ A) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t ∈ T, ∀ θ, ⟪point (fun _ : Fin 1 => R t) (fun _ => Z) ε 0 θ,
      deriv (point (fun _ : Fin 1 => R t) (fun _ => Z) ε 0) θ⟫ = 0 → ∀ B ∈ A,
        ‖point (fun _ : Fin 1 => R t) (fun _ => Z) ε 0 θ‖ ≠ √(1 + 2 * ε * B) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have hZ : ContDiff ℝ ∞ Z := (h t₀ ht₀).contDiff_z 0
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ T ×ˢ Icc 0 (2 * Real.pi),
      (deriv (R x.1) x.2 + ε * (R x.1 x.2 * deriv (R x.1) x.2 + Z x.2 * deriv Z x.2),
        R x.1 x.2 + ε * (R x.1 x.2 ^ 2 + Z x.2 ^ 2) / 2) ∉ ({0} : Set ℝ) ×ˢ A := by
    have hG : Continuous fun p : ℝ × ℝ × ℝ => (deriv (R p.2.1) p.2.2 + p.1 *
        (R p.2.1 p.2.2 * deriv (R p.2.1) p.2.2 + Z p.2.2 * deriv Z p.2.2),
          R p.2.1 p.2.2 + p.1 * (R p.2.1 p.2.2 ^ 2 + Z p.2.2 ^ 2) / 2) := by
      have e1 := hR.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
      have e2 := (Knot.contDiff_deriv_slice hR).continuous.comp
        (continuous_snd (X := ℝ) (Y := ℝ × ℝ))
      have e3 := hZ.continuous
      have e4 := hZ.continuous_deriv (by simp)
      simp only [comp_def] at e1 e2
      fun_prop
    exact (hT.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx =>
      ((isClosed_singleton.prod hA).isOpen_compl.preimage hG).mem_nhds fun h1 =>
        h0 x.1 hx.1 x.2 (by simpa using h1.1) (by simpa using h1.2)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1]
    with ε (hε : 0 < ε) h2 t ht θ h3 B hB h4
  obtain ⟨y, hy, h5, h6, h7, h8⟩ := exists_mem_Icc (h t ht) θ
  refine h2 (t, y) ⟨ht, hy⟩ ?_
  rw [inner_point_deriv (h t ht), mul_eq_zero, or_iff_right hε.ne'] at h3
  have h9 : ‖point (fun _ : Fin 1 => R t) (fun _ => Z) ε 0 θ‖ ^ 2 =
      (1 + ε * R t θ) ^ 2 + (ε * Z θ) ^ 2 := norm_cyl_sq (1 + ε * R t θ, ε * Z θ) θ
  have h10 : 0 < ε * R t θ := mul_pos hε ((h t ht).pos 0 θ)
  have h11 : 1 + 2 * ε * B = (1 + ε * R t θ) ^ 2 + (ε * Z θ) ^ 2 := by
    rw [← h9, h4, Real.sq_sqrt]
    by_contra! h11
    rw [h4, Real.sqrt_eq_zero_of_nonpos h11.le] at h9
    nlinarith [sq_nonneg (ε * Z θ)]
  rw [← h5, ← h6, ← h7, ← h8]
  refine ⟨h3, ?_⟩
  convert hB
  refine mul_left_cancel₀ hε.ne' ?_
  linear_combination (-1 / 2) * h11

/-- **A family of knots and a window of lengths.**  Along a family of strands let no critical value
of the radius enter or leave the window between `B₁` and `B₂`, and let none be in it at the end.
For small `ε` this holds for the lengths of the chords between the thin knots and the origin, too,
and the other chords are long. -/
theorem eventually_exists_window {B₁ B₂ : ℝ}
    (hR : ContDiff ℝ ∞ fun x : ℝ × ℝ => R x.1 x.2)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsConfLoop 1 (fun _ : Fin 1 => R t) fun _ => Z)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, deriv (R t) θ = 0 → R t θ ≠ B₁ ∧ R t θ ≠ B₂)
    (h1 : ∀ θ, deriv (R 1) θ = 0 → R 1 θ ∉ Icc B₁ B₂)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ s, 0 < deriv φ s)
    (hφ2 : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ F : ℝ → SpaceKnot, ContDiff ℝ ∞ (fun x : ℝ × ℝ => F x.1 0 x.2) ∧
      (∀ s, F 0 0 s = point (fun _ : Fin 1 => R 0) (fun _ => Z) ε 0 (φ s)) ∧
      (∀ t s, F t 0 s ≠ 0) ∧
      (∀ t (c : LinkChord (F t) 0), c.IsPure → 3 / 2 < c.length) ∧
      (∀ t (c : LinkChord (F t) 0), ¬ c.IsPure →
        c.length ≠ √(1 + 2 * ε * B₁) ∧ c.length ≠ √(1 + 2 * ε * B₂)) ∧
      ∀ c : LinkChord (F 1) 0, ¬ c.IsPure →
        c.length ∉ Icc (√(1 + 2 * ε * B₁)) (√(1 + 2 * ε * B₂)) := by
  have hZ : ContDiff ℝ ∞ Z := (h 0 (by simp)).contDiff_z 0
  have hτ (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  -- a common bound
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, |R t θ| ≤ C ∧ |deriv (R t) θ| ≤ C ∧
      |deriv Z θ| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 (2 * Real.pi)) (hR.continuous.prodMk
        ((Knot.contDiff_deriv_slice hR).continuous.prodMk
          ((hZ.continuous_deriv (by simp)).comp continuous_snd))).continuousOn
    refine ⟨C, fun t ht θ => ?_⟩
    obtain ⟨y, hy, h5, -, h7, h8⟩ := exists_mem_Icc (h t ht) θ
    simpa [h5, h7, h8, norm_prod_le_iff] using hC (t, y) ⟨ht, hy⟩
  have h2 := eventually_norm_point_ne hR isCompact_Icc h (A := {B₁, B₂}) (by simp)
    (by simpa using h')
  have h3 := eventually_norm_point_ne hR (isCompact_singleton (x := 1)) (by simpa using h 1)
    (isClosed_Icc (a := B₁) (b := B₂)) (by simpa using h1)
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C ≤ 1 / 8 :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul C)).eventually_le_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h2, h3, h4] with ε (hε : 0 < ε) h2 h3 h4
  have hF (t : ℝ) : ∃ K : SpaceKnot, ∀ s, K 0 s =
      point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0 (φ s) := by
    obtain ⟨K, i, hK⟩ := exists_isKnot (h _ (hτ t)) (fun i j => by rw [Subsingleton.elim i j])
      one_pos hε
    exact ⟨K.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hφ0) fun _ => hφ2, fun s => by
      simp [hK, Subsingleton.elim i 0]⟩
  choose F hF using hF
  have hP (t s : ℝ) : deriv (F t 0) s = deriv φ s •
      deriv (point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0) (φ s) := by
    rw [show F t 0 = point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0 ∘ φ from
      funext (hF t)]
    exact ((hasDerivAt_point (h _ (hτ t)) ε 0 (φ s)).differentiableAt.hasDerivAt.scomp s
      (hφ.differentiable (by simp) s).hasDerivAt).deriv
  have h5 (t s : ℝ) : F t 0 s ≠ 0 := fun h5 => by
    have h6 := norm_cyl_sq (1 + ε * R (Real.smoothTransition t) (φ s), ε * Z (φ s)) (φ s)
    rw [← point.eq_1 (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0, ← hF, h5,
      norm_zero] at h6
    nlinarith [mul_pos hε ((h _ (hτ t)).pos 0 (φ s)), sq_nonneg (ε * Z (φ s))]
  have h6 (t : ℝ) (c : LinkChord (F t) 0) (hc : ¬ c.IsPure) : ∃ θ,
      ⟪point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0 θ,
        deriv (point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0) θ⟫ = 0 ∧
          c.length = ‖point (fun _ : Fin 1 => R (Real.smoothTransition t)) (fun _ => Z) ε 0 θ‖ := by
    obtain ⟨s, h6, h7, -⟩ := LinkChord.exists_foot (h5 t) hc
    rw [sub_zero, hP, hF, real_inner_smul_right, mul_eq_zero, or_iff_right (hφ0 s).ne'] at h6
    exact ⟨φ s, h6, by rw [h7, sub_zero, hF]⟩
  refine ⟨F, ?_, fun s => ?_, h5, fun t c hc => ?_, fun t c hc => ?_, fun c hc h7 => ?_⟩
  · have e1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => R (Real.smoothTransition x.1) (φ x.2) :=
      hR.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (hφ.comp contDiff_snd))
    have e2 : ContDiff ℝ ∞ fun x : ℝ × ℝ => φ x.2 := hφ.comp contDiff_snd
    simp only [hF]
    exact contDiff_cyl ((contDiff_const.add (contDiff_const.mul e1)).prodMk
      (contDiff_const.mul (hZ.comp e2))) e2
  · rw [hF, Real.smoothTransition.zero]
  · obtain ⟨s, s', h6, h7, h8⟩ := hc.exists_length
    rw [hF, hF, hP, real_inner_smul_right, mul_eq_zero, or_iff_right (hφ0 s).ne'] at h7
    rw [hF, hF] at h6 h8
    rw [h8]
    exact lt_norm_point_sub (h _ (hτ t)) hε h4 (fun θ => (hC _ (hτ t) θ).1)
      (fun θ => (hC _ (hτ t) θ).2.1) (fun θ => (hC _ (hτ t) θ).2.2) h7 h6
  · obtain ⟨θ, h7, h8⟩ := h6 t c hc
    rw [h8]
    exact ⟨h2 _ (hτ t) θ h7 B₁ (by simp), h2 _ (hτ t) θ h7 B₂ (by simp)⟩
  · obtain ⟨θ, h8, h9⟩ := h6 1 c hc
    rw [Real.smoothTransition.one] at h8 h9
    have h10 : 1 + 2 * ε * ((c.length ^ 2 - 1) / (2 * ε)) = c.length ^ 2 := by
      field_simp
      ring
    refine h3 1 rfl θ h8 ((c.length ^ 2 - 1) / (2 * ε)) ⟨?_, ?_⟩ ?_
    · have := Real.sqrt_le_iff.1 h7.1
      rw [le_div_iff₀ (by positivity)]
      linarith
    · have := (Real.le_sqrt' c.length_pos).1 h7.2
      rw [div_le_iff₀ (by positivity)]
      linarith
    · rw [h10, Real.sqrt_sq c.length_pos.le, h9]

end Thin

end KnotContact

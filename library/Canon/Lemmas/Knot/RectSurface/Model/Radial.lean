/-
Radial changes of the model along its collar.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Param

/-!
# Radial maps of the model

A change `φ` of the distance from the spine, the identity near zero, moves the points of the
collar radially.  In this way the open part of the curve over an ellipse with foci `-1, 1` is
homeomorphic to the whole curve (`nonempty_homeomorph_below`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex Filter
open scoped Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ}

/-- The sum of the distances of the first coordinate to the foci. -/
def spread (q : ℂ × ℂ) : ℝ := ‖q.1 - 1‖ + ‖q.1 + 1‖

theorem continuous_spread : Continuous spread :=
  (Continuous.norm (continuous_fst.sub continuous_const)).add
    (Continuous.norm (continuous_fst.add continuous_const))

theorem spread_collar (z : ℂ) : spread (collar g a z) = 2 * Real.cosh z.re :=
  norm_cosh_add_norm_cosh z

theorem spread_of_mem_spine {q : ℂ × ℂ} (hq : q ∈ spine g a) : spread q = 2 := by
  obtain ⟨-, him, h1, h2⟩ := hq
  have hx : q.1 = (q.1.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [spread, hx, ← ofReal_one, ← ofReal_sub, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

theorem collar_notMem_spine {z : ℂ} (hz : 0 < z.re) : collar g a z ∉ spine g a := fun h => by
  have h1 := spread_of_mem_spine h
  rw [spread_collar] at h1
  linarith [Real.one_lt_cosh.2 hz.ne']

/-- The part of the curve inside an ellipse. -/
def below (g : ℕ) (a : ℕ → ℝ) (B : ℝ) : Set (ℂ × ℂ) :=
  {q ∈ curve g a | spread q < 2 * Real.cosh B}

theorem collar_mem_below (hr : IsRoots g a) {B : ℝ} (hB : 0 < B) {z : ℂ} (hz : 0 < z.re) :
    collar g a z ∈ below g a B ↔ z.re < B := by
  simp only [below, mem_ofPred_eq, spread_collar, collar_mem_curve hr hz, true_and,
    mul_lt_mul_iff_of_pos_left (two_pos (α := ℝ)), Real.cosh_lt_cosh, abs_of_pos hz, abs_of_pos hB]

/-- A point moved radially by a change of the distance from the spine. -/
def radial (g : ℕ) (a : ℕ → ℝ) (φ : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  open scoped Classical in
  if h : ∃ z : ℂ, 0 < z.re ∧ collar g a z = q then
    collar g a (h.choose + ((φ h.choose.re - h.choose.re : ℝ) : ℂ))
  else q

variable {φ : ℝ → ℝ}

theorem radial_collar {z : ℂ} (hz : 0 < z.re) :
    radial g a φ (collar g a z) = collar g a (z + ((φ z.re - z.re : ℝ) : ℂ)) := by
  have h : ∃ w : ℂ, 0 < w.re ∧ collar g a w = collar g a z := ⟨z, hz, rfl⟩
  rw [radial, dif_pos h]
  obtain ⟨hw1, hw2⟩ := h.choose_spec
  revert hw1 hw2
  generalize h.choose = w
  intro hw1 hw2
  obtain ⟨m, rfl⟩ := collar_eq_collar hz hw1 hw2.symm
  have hre : (w + m * (4 * π * I)).re = w.re := by simp
  rw [hre, add_right_comm]
  exact ((show Function.Periodic (collar g a) (4 * π * I) from
    collar_add_four_pi_I g a).int_mul m _).symm

theorem radial_of_mem_spine {q : ℂ × ℂ} (hq : q ∈ spine g a) : radial g a φ q = q := by
  rw [radial, dif_neg]
  rintro ⟨z, hz, rfl⟩
  exact collar_notMem_spine hz hq

theorem radial_mem_curve (hr : IsRoots g a) (hφ : ∀ t > 0, t ≠ φ t → 0 < φ t) {q : ℂ × ℂ}
    (hq : q ∈ curve g a) : radial g a φ q ∈ curve g a := by
  by_cases hs : q ∈ spine g a
  · rwa [radial_of_mem_spine hs]
  · obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq hs
    rw [radial_collar hz]
    refine collar_mem_curve hr ?_
    rw [add_re, ofReal_re, add_sub_cancel]
    by_cases h : z.re = φ z.re
    exacts [h ▸ hz, hφ _ hz h]

/-- The curve inside an ellipse is covered by a smaller ellipse and a compact piece of collar. -/
theorem mem_ellipse_union (hr : IsRoots g a) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {p : ℂ × ℂ}
  (hp : p ∈ curve g a) (hpR : spread p < 2 * Real.cosh R) :
    p ∈ {p ∈ curve g a | spread p ≤ 2 * Real.cosh ε} ∪
      (fun s : ℝ × ℝ => collar g a ((s.1 : ℂ) + s.2 * I)) '' (Icc ε R ×ˢ Icc 0 (4 * π)) := by
  by_cases h : spread p ≤ 2 * Real.cosh ε
  · exact Or.inl ⟨hp, h⟩
  · have hs : p ∉ spine g a := fun h' => h (by
      rw [spread_of_mem_spine h']; linarith [Real.one_le_cosh ε])
    obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hp hs
    rw [spread_collar, mul_le_mul_iff_right₀ two_pos, Real.cosh_le_cosh, abs_of_pos hz,
      abs_of_pos hε] at h
    rw [spread_collar, mul_lt_mul_iff_of_pos_left two_pos, Real.cosh_lt_cosh,
      abs_of_pos hz, abs_of_pos hR] at hpR
    obtain ⟨y, hy, hy2⟩ := ((show Function.Periodic (fun y : ℝ => collar g a (z.re + y * I))
      (4 * π) from fun y => by
        push_cast
        rw [← collar_add_four_pi_I g a ((z.re : ℂ) + y * I)]
        ring_nf)).exists_mem_Ico₀ (by positivity) z.im
    refine Or.inr ⟨(z.re, y), ⟨⟨(not_le.1 h).le, hpR.le⟩, Ico_subset_Icc_self hy⟩, ?_⟩
    show collar g a _ = _
    rw [← hy2, re_add_im]


theorem continuousOn_radial (hr : IsRoots g a) {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hφ : ContinuousOn φ (Ico 0 B)) (hid : ∀ t ≤ ε, φ t = t) (hpos : ∀ t ∈ Ioo 0 B, 0 < φ t) :
    ContinuousOn (radial g a φ) (below g a B) := by
  intro q hq
  obtain ⟨R, hR0, hRB, hRq⟩ : ∃ R, 0 < R ∧ R < B ∧ spread q < 2 * Real.cosh R := by
    have h : ∀ᶠ R in 𝓝[<] B, spread q < 2 * Real.cosh R :=
      nhdsWithin_le_nhds ((continuousAt_const).eventually_lt (by fun_prop) hq.2)
    obtain ⟨R, ⟨h1, h2⟩, h3⟩ := ((show ∀ᶠ R in 𝓝[<] B, R ∈ Ioo 0 B from Ioo_mem_nhdsLT hB).and h).exists
    exact ⟨R, h1, h2, h3⟩
  set A := {p ∈ curve g a | spread p ≤ 2 * Real.cosh ε}
  set S := (fun s : ℝ × ℝ => collar g a ((s.1 : ℂ) + s.2 * I)) '' (Icc ε R ×ˢ Icc 0 (4 * π))
  have hs : ContinuousOn (fun s : ℝ × ℝ => collar g a ((s.1 : ℂ) + s.2 * I))
      (Icc ε R ×ˢ Icc 0 (4 * π)) := fun s hs => by
    refine ((contDiffAt_collar (g := g) (a := a) (z := (s.1 : ℂ) + s.2 * I) ?_).continuousAt.comp
      (f := fun s : ℝ × ℝ => (s.1 : ℂ) + s.2 * I) (by fun_prop)).continuousWithinAt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, zero_mul, sub_zero, add_zero]
    linarith [hs.1.1]
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hs
  have hA : ContinuousOn (radial g a φ) A := by
    refine continuousOn_id.congr fun p hp => ?_
    by_cases hps : p ∈ spine g a
    · exact radial_of_mem_spine hps
    · obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hp.1 hps
      have h : z.re ≤ ε := by
        have h' := hp.2
        rw [spread_collar, mul_le_mul_iff_right₀ two_pos, Real.cosh_le_cosh, abs_of_pos hz,
          abs_of_pos hε] at h'
        exact h'
      rw [radial_collar hz, hid _ h, sub_self, ofReal_zero, add_zero]
      rfl
  have hS : ContinuousOn (radial g a φ) S := by
    -- the parametrisation of the compact shell is a quotient map
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    set F := fun s : ℝ × ℝ =>
      collar g a (((φ s.1 : ℝ) : ℂ) + s.2 * I)
    set D := Icc ε R ×ˢ Icc (0 : ℝ) (4 * π)
    have hF : ContinuousOn F D := fun s hs => by
      have hφs : ContinuousWithinAt (fun s : ℝ × ℝ => φ s.1) D s :=
        (hφ.comp continuousOn_fst fun t ht => ⟨hε.le.trans ht.1.1, ht.1.2.trans_lt hRB⟩) s hs
      refine (contDiffAt_collar (g := g) (a := a) ?_).continuousAt.comp_continuousWithinAt
        ((continuous_ofReal.continuousAt.comp_continuousWithinAt hφs).add
          (Continuous.continuousWithinAt (by fun_prop)))
      simpa using hpos s.1 ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
    have hDF : IsCompact (D ∩ F ⁻¹' C) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hF.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hC) inter_subset_left
    refine ⟨(fun s : ℝ × ℝ => collar g a ((s.1 : ℂ) + s.2 * I)) '' (D ∩ F ⁻¹' C),
      (hDF.image_of_continuousOn (hs.mono inter_subset_left)).isClosed, ?_⟩
    have key : ∀ s ∈ D, radial g a φ (collar g a ((s.1 : ℂ) + s.2 * I)) = F s := fun s hs => by
      have hre : ((s.1 : ℂ) + s.2 * I).re = s.1 := by simp
      rw [radial_collar (by rw [hre]; linarith [hs.1.1]), hre]
      refine congrArg _ ?_
      push_cast
      ring
    ext p
    constructor
    · rintro ⟨hp, s, hs, rfl⟩
      exact ⟨⟨s, ⟨hs, by rw [mem_preimage, ← key s hs]; exact hp⟩, rfl⟩, ⟨s, hs, rfl⟩⟩
    · rintro ⟨⟨s, ⟨hs, hsC⟩, rfl⟩, hp⟩
      exact ⟨by rw [mem_preimage, key s hs]; exact hsC, hp⟩
  have hAS := hA.union_of_isClosed hS
    ((isClosed_eq (contDiff_equation g a).continuous continuous_const).inter
      (isClosed_le continuous_spread continuous_const)) hSc.isClosed
  refine (hAS q ?_).mono_of_mem_nhdsWithin ?_
  · exact mem_ellipse_union hr hε hR0 hq.1 hRq
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_spread.continuousAt.eventually_lt continuousAt_const hRq)]
      with p hp hpR
    exact mem_ellipse_union hr hε hR0 hp.1 hpR

/-- The part of the curve inside an ellipse is homeomorphic to the curve. -/
theorem nonempty_homeomorph_below (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) :
    Nonempty (below g a U ≃ₜ curve g a) := by
  set c := U / 2 with hcdef
  have hc : 0 < c := half_pos hU
  set f : ℝ → ℝ := fun t => if t ≤ c then t else c + (t - c) / (1 - (t - c) / c)
  set h : ℝ → ℝ := fun t => if t ≤ c then t else c + (t - c) / (1 + (t - c) / c)
  have hfpos : ∀ t ∈ Ioo 0 U, 0 < f t := fun t ht => by
    simp only [f]
    split_ifs with h1
    · exact ht.1
    · have : 0 < 1 - (t - c) / c := by
        rw [sub_pos, div_lt_one hc]; linarith [ht.2]
      exact add_pos hc (div_pos (by linarith) this)
  have hhpos : ∀ t > 0, 0 < h t ∧ h t < U := fun t ht => by
    simp only [h]
    split_ifs with h1
    · exact ⟨ht, by linarith⟩
    · have hden : 0 < 1 + (t - c) / c := by
        have := div_nonneg (show (0 : ℝ) ≤ t - c by linarith) hc.le
        linarith
      have : (t - c) / (1 + (t - c) / c) < c := by
        rw [div_lt_iff₀ hden, mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
        linarith
      exact ⟨add_pos hc (div_pos (by linarith) hden), by linarith⟩
  have hfc : ContinuousOn f (Ico 0 U) := by
    refine ContinuousOn.if ?_ continuousOn_id ?_
    · intro t ht
      have : t = c := by
        have := ht.2
        rw [show {a : ℝ | a ≤ c} = Iic c from rfl, frontier_Iic] at this
        exact this
      simp [this]
    · refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
      have h1 := ht.1.2
      rw [sub_ne_zero, Ne, eq_comm, div_eq_one_iff_eq hc.ne']
      intro h2
      linarith
  have hhc : ∀ B, ContinuousOn h (Ico 0 B) := fun B => by
    refine ContinuousOn.if ?_ continuousOn_id ?_
    · intro t ht
      have : t = c := by
        have := ht.2
        rw [show {a : ℝ | a ≤ c} = Iic c from rfl, frontier_Iic] at this
        exact this
      simp [this]
    · refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_)
      have h1 : c ≤ t := by
        have := ht.2
        rw [show {a : ℝ | ¬a ≤ c} = Ioi c from by ext; simp, closure_Ioi] at this
        exact this
      have := div_nonneg (sub_nonneg.2 h1) hc.le
      linarith
  have hhf : ∀ t ∈ Ioo 0 U, h (f t) = t := fun t ht => by
    simp only [f, h]
    by_cases h1 : t ≤ c
    · simp [h1]
    · have h2 : 0 < 1 - (t - c) / c := by
        rw [sub_pos, div_lt_one hc]; linarith [ht.2]
      have h3 : ¬ c + (t - c) / (1 - (t - c) / c) ≤ c := by
        have := div_pos (show (0 : ℝ) < t - c by linarith) h2
        linarith
      rw [if_neg h1, if_neg h3]
      have h4 : c - (t - c) ≠ 0 := by linarith [ht.2]
      field_simp
      ring_nf
      field_simp
      ring
  have hfh : ∀ t > 0, f (h t) = t := fun t ht => by
    simp only [f, h]
    by_cases h1 : t ≤ c
    · simp [h1]
    · have h2 : 0 < 1 + (t - c) / c := by
        have := div_nonneg (show (0 : ℝ) ≤ t - c by linarith) hc.le
        linarith
      have h3 : ¬ c + (t - c) / (1 + (t - c) / c) ≤ c := by
        have := div_pos (show (0 : ℝ) < t - c by linarith) h2
        linarith
      rw [if_neg h1, if_neg h3]
      have h4 : t ≠ 0 := ht.ne'
      have h5 : (t - c) / (1 + (t - c) / c) = (t - c) * c / t := by
        rw [show 1 + (t - c) / c = t / c by field_simp; ring, div_div_eq_mul_div]
      rw [h5, show c + (t - c) * c / t - c = (t - c) * c / t by ring,
        show 1 - (t - c) * c / t / c = c / t by field_simp; ring]
      field_simp
      ring
  have hmapf : ∀ q ∈ below g a U, radial g a f q ∈ curve g a ∧
      radial g a h (radial g a f q) = q := by
    intro q hq
    by_cases hs : q ∈ spine g a
    · rw [radial_of_mem_spine hs]
      exact ⟨hq.1, radial_of_mem_spine hs⟩
    · obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq.1 hs
      have hzU := (collar_mem_below hr hU hz).1 hq
      have hre : (z + ((f z.re - z.re : ℝ) : ℂ)).re = f z.re := by simp
      have hp : 0 < (z + ((f z.re - z.re : ℝ) : ℂ)).re := by rw [hre]; exact hfpos _ ⟨hz, hzU⟩
      rw [radial_collar hz]
      refine ⟨collar_mem_curve hr hp, ?_⟩
      rw [radial_collar hp, hre, hhf _ ⟨hz, hzU⟩]
      refine congrArg _ ?_
      push_cast
      ring
  have hmaph : ∀ q ∈ curve g a, radial g a h q ∈ below g a U ∧
      radial g a f (radial g a h q) = q := by
    intro q hq
    by_cases hs : q ∈ spine g a
    · rw [radial_of_mem_spine hs]
      refine ⟨⟨hq, ?_⟩, radial_of_mem_spine hs⟩
      rw [spread_of_mem_spine hs]
      linarith [Real.one_lt_cosh.2 hU.ne']
    · obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq hs
      have hre : (z + ((h z.re - z.re : ℝ) : ℂ)).re = h z.re := by simp
      have hp : 0 < (z + ((h z.re - z.re : ℝ) : ℂ)).re := by rw [hre]; exact (hhpos _ hz).1
      rw [radial_collar hz]
      refine ⟨(collar_mem_below hr hU hp).2 (by rw [hre]; exact (hhpos _ hz).2), ?_⟩
      rw [radial_collar hp, hre, hfh _ hz]
      refine congrArg _ ?_
      push_cast
      ring
  have hf := continuousOn_radial (a := a) hr hU hc hfc (fun t ht => if_pos ht) hfpos
  have hh : ContinuousOn (radial g a h) (curve g a) := fun q hq => by
    obtain ⟨B, hB, hqB⟩ : ∃ B > 0, spread q < 2 * Real.cosh B := by
      refine ⟨max 1 (spread q), lt_max_of_lt_left one_pos, ?_⟩
      have h1 : max 1 (spread q) < Real.cosh (max 1 (spread q)) + max 1 (spread q) := by
        linarith [Real.cosh_pos (max 1 (spread q))]
      have h2 := Real.add_one_le_exp (max 1 (spread q))
      have h3 : Real.exp (max 1 (spread q)) ≤ 2 * Real.cosh (max 1 (spread q)) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-max 1 (spread q))]
      linarith [le_max_right 1 (spread q)]
    exact ((continuousOn_radial (a := a) hr hB hc (hhc B) (fun t ht => if_pos ht)
      (fun t ht => (hhpos t ht.1).1)) q ⟨hq, hqB⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (continuous_spread.continuousAt.eventually_lt continuousAt_const hqB)))
  exact ⟨{
    toFun := fun q => ⟨radial g a f q, (hmapf q q.2).1⟩
    invFun := fun q => ⟨radial g a h q, (hmaph q q.2).1⟩
    left_inv := fun q => Subtype.ext (hmapf q q.2).2
    right_inv := fun q => Subtype.ext (hmaph q q.2).2
    continuous_toFun := hf.domRestrict.subtype_mk _
    continuous_invFun := hh.domRestrict.subtype_mk _ }⟩

end Knot.SpineModel

end

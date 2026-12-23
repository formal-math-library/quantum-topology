/-
Square roots on a solid torus with an involution.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homotopy.Lifting

/-!
# Square roots on a solid torus

The solid torus has the involution `(a, w) ↦ (a⁻¹, conj w)` with the fixed points `(± 1, x)`, `x`
real.  Let `p` identify the two points of each orbit, and let `f ∘ p` vanish at fixed points only.
On the upper half of the torus `f ∘ p` has a square root.  It continues to the lower half as minus
its mirror image: at a fixed point the square root is odd, because `p` is even there.

## Main results

* `FurtherProofs.SkeinTriangle.exists_forall_isRootAt`: local square roots give one on the whole
  solid torus.
-/

open FurtherProofs.Orbifold (IsRootAt)
open scoped Manifold ContDiff ComplexConjugate Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- The derivative of an even function along a line is zero. -/
private theorem mfderiv_eq_zero_of_even {g : ℝ × ℂ → M}
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J g (0, 0))
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), g (-t, 0) = g (t, 0)) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J g (0, 0) ((1 : ℝ), (0 : ℂ)) = 0 := by
  let D : ℝ × ℂ →L[ℝ] F := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J g (0, 0)
  have h1 (a : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t : ℝ => g (t * a, (0 : ℂ))) 0
      (D.comp ((ContinuousLinearMap.toSpanSingleton ℝ a).prod (0 : ℝ →L[ℝ] ℂ))) := by
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J g ((0 : ℝ) * a, (0 : ℂ)) D := by
      rw [zero_mul]
      exact hg.hasMFDerivAt
    exact h2.comp (0 : ℝ) ((((hasDerivAt_id (0 : ℝ)).mul_const a).hasFDerivAt.congr_fderiv
      (by ext; simp)).hasMFDerivAt.prodMk (hasMFDerivAt_const (0 : ℂ) (0 : ℝ)))
  have h3 := hasMFDerivAt_unique (h1 1) ((h1 (-1)).congr_of_eventuallyEq
    (he.mono fun t ht => by simpa using ht.symm))
  have h4 : D ((1 : ℝ) • (1 : ℝ), (0 : ℂ)) = D ((1 : ℝ) • (-1 : ℝ), (0 : ℂ)) :=
    congrArg (fun L : ℝ →L[ℝ] F => L 1) h3
  have h5 : (2 : ℝ) • D (1, 0) = 0 := by
    rw [one_smul, one_smul, show ((-1 : ℝ), (0 : ℂ)) = -(1, 0) by simp, map_neg] at h4
    rw [two_smul]
    nth_rewrite 1 [h4]
    exact neg_add_cancel _
  exact (smul_eq_zero_iff_right two_ne_zero).1 h5

/-- Two functions which agree on one side of the wall `t = 0` agree at the wall. -/
private theorem eq_of_side {A : Set ℝ} (hA : (0 : ℝ) ∈ closure A) {u v : ℝ × ℂ → ℂ} {w : ℂ}
    (hu : ContinuousAt u (0, w)) (hv : ContinuousAt v (0, w))
    (h : ∀ᶠ z in 𝓝 ((0 : ℝ), w), z.1 ∈ A → u z = v z) : u (0, w) = v (0, w) := by
  have h1 : NeBot (𝓝[A ×ˢ univ] ((0 : ℝ), w)) := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_prod_eq, closure_univ]
    exact ⟨hA, mem_univ _⟩)
  have h2 : u =ᶠ[𝓝[A ×ˢ univ] ((0 : ℝ), w)] v := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z hz hz' using hz hz'.1
  exact tendsto_nhds_unique_of_eventuallyEq (hu.mono_left nhdsWithin_le_nhds)
    (hv.mono_left nhdsWithin_le_nhds) h2

variable {q : ℝ × ℂ → M} {f : M → ℂ} {r : ℝ × ℂ → ℂ}

omit [TopologicalSpace M] in
/-- Near a point of the wall `t = 0` a root is the given one on each side, up to a sign. -/
private theorem exists_signs (hq : ∀ z : ℝ × ℂ, q (-z.1, conj z.2) = q z)
    (hr : ContinuousOn r (Ioo 0 Real.pi ×ˢ univ))
    (hr2 : ∀ z ∈ Ioo 0 Real.pi ×ˢ univ, r z ^ 2 = f (q z) ∧ r z ≠ 0) {w : ℂ} {s : ℝ × ℂ → ℂ}
    (hs : ∀ᶠ z in 𝓝 ((0 : ℝ), w), ContinuousAt s z ∧ s z ^ 2 = f (q z)) :
    ∃ a b : ℂ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ ∀ᶠ z in 𝓝 ((0 : ℝ), w),
      (0 < z.1 → s z = a * r z) ∧ (z.1 < 0 → s z = b * r (-z.1, conj z.2)) := by
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.and (Metric.ball_mem_nhds ((0 : ℝ), w) Real.pi_pos))
  have hB1 : ∀ z ∈ Metric.ball ((0 : ℝ), w) δ, |z.1| < Real.pi := fun z hz => by
    simpa using (le_max_left _ _).trans_lt (hB z hz).2
  have key (A : Set ℝ) (hA : Convex ℝ A) (g : ℝ × ℂ → ℂ)
      (hg : ContinuousOn g (Metric.ball ((0 : ℝ), w) δ ∩ A ×ˢ univ))
      (hg2 : ∀ z ∈ Metric.ball ((0 : ℝ), w) δ ∩ A ×ˢ univ, g z ^ 2 = f (q z) ∧ g z ≠ 0) :
      ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ z ∈ Metric.ball ((0 : ℝ), w) δ, z.1 ∈ A → s z = a * g z := by
    rcases ((convex_ball _ _).inter (hA.prod convex_univ)).isPreconnected.eq_or_eq_neg_of_sq_eq
      (fun z hz => (hB z hz.1).1.1.continuousWithinAt) hg
      (fun z hz => (hB z hz.1).1.2.trans (hg2 z hz).1.symm) (fun hz => (hg2 _ hz).2) with h | h
    · exact ⟨1, .inl rfl, fun z hz hz' => by simpa using h ⟨hz, hz', mem_univ _⟩⟩
    · exact ⟨-1, .inr rfl, fun z hz hz' => by simpa using h ⟨hz, hz', mem_univ _⟩⟩
  have h1 : ∀ z ∈ Metric.ball ((0 : ℝ), w) δ ∩ Ioi 0 ×ˢ univ, z ∈ Ioo 0 Real.pi ×ˢ univ :=
    fun z hz => ⟨⟨hz.2.1, (abs_lt.1 (hB1 z hz.1)).2⟩, hz.2.2⟩
  have h2 : ∀ z ∈ Metric.ball ((0 : ℝ), w) δ ∩ Iio 0 ×ˢ univ,
      (-z.1, conj z.2) ∈ Ioo 0 Real.pi ×ˢ univ := fun z hz =>
    ⟨⟨neg_pos.2 hz.2.1, by linarith [(abs_lt.1 (hB1 z hz.1)).1]⟩, hz.2.2⟩
  obtain ⟨a, ha, ha'⟩ := key (Ioi 0) (convex_Ioi 0) r (hr.mono h1) fun z hz => hr2 z (h1 z hz)
  obtain ⟨b, hb, hb'⟩ := key (Iio 0) (convex_Iio 0) (fun z => r (-z.1, conj z.2))
    (hr.comp (by fun_prop) h2) fun z hz => by
      rw [← hq z]
      exact hr2 _ (h2 z hz)
  exact ⟨a, b, ha, hb, eventually_of_mem (Metric.ball_mem_nhds _ hδ) fun z hz =>
    ⟨ha' z hz, hb' z hz⟩⟩

/-- **Across the wall `t = 0`** each root is the given one on one side and minus its mirror image
on the other, up to a common sign. -/
private theorem exists_sign (hq : ∀ z : ℝ × ℂ, q (-z.1, conj z.2) = q z)
    (hr : ContinuousOn r (Ioo 0 Real.pi ×ˢ univ))
    (hr2 : ∀ z ∈ Ioo 0 Real.pi ×ˢ univ, r z ^ 2 = f (q z) ∧ r z ≠ 0)
    (h0 : ∀ w : ℂ, f (q (0, w)) = 0 → w.im = 0)
    (h : ∀ w : ℂ, ∃ s, IsRootAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J q f s (0, w)) {w : ℂ} {s : ℝ × ℂ → ℂ}
    (hs : ∀ᶠ z in 𝓝 ((0 : ℝ), w), ContinuousAt s z ∧ s z ^ 2 = f (q z)) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ᶠ z in 𝓝 ((0 : ℝ), w),
      (0 < z.1 → s z = a * r z) ∧ (z.1 < 0 → s z = -a * r (-z.1, conj z.2)) := by
  let P (k : ℂ) (w : ℂ) : Prop := ∃ s : ℝ × ℂ → ℂ, ∀ᶠ z in 𝓝 ((0 : ℝ), w),
    (ContinuousAt s z ∧ s z ^ 2 = f (q z)) ∧ (0 < z.1 → s z = r z) ∧
      (z.1 < 0 → s z = k * r (-z.1, conj z.2))
  have hP {w : ℂ} {s : ℝ × ℂ → ℂ}
      (hs : ∀ᶠ z in 𝓝 ((0 : ℝ), w), ContinuousAt s z ∧ s z ^ 2 = f (q z)) {a b : ℂ}
      (ha : a = 1 ∨ a = -1) (hab : ∀ᶠ z in 𝓝 ((0 : ℝ), w),
        (0 < z.1 → s z = a * r z) ∧ (z.1 < 0 → s z = b * r (-z.1, conj z.2))) : P (a * b) w := by
    have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
    refine ⟨fun z => a * s z, (hs.and hab).mono fun z ⟨⟨h1, h2⟩, h3, h4⟩ =>
      ⟨⟨continuousAt_const.mul h1, ?_⟩, fun hz => ?_, fun hz => ?_⟩⟩
    · rw [mul_pow, sq a, ha2, one_mul, h2]
    · show a * s z = _
      rw [h3 hz, ← mul_assoc, ha2, one_mul]
    · show a * s z = _
      rw [h4 hz, mul_assoc]
  have hc (w : ℂ) : Tendsto (fun w : ℂ => ((0 : ℝ), w)) (𝓝 w) (𝓝 (0, w)) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto w
  have hopen (k : ℂ) : IsOpen {w | P k w} := by
    refine isOpen_iff_eventually.2 ?_
    rintro w ⟨s, hs⟩
    exact ((hc w).eventually (eventually_eventually_nhds.2 hs)).mono fun _ h1 => ⟨s, h1⟩
  have hdisj (w : ℂ) : P 1 w → P (-1) w → False := by
    rintro ⟨s, hs⟩ ⟨s', hs'⟩
    obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1
      ((hc w).eventually (eventually_eventually_nhds.2 (hs.and hs')))
    obtain ⟨w', hw', hwO'⟩ := ((dense_compl_singleton (0 : ℝ)).preimage
      Complex.isOpenMap_im).exists_mem_open hOo ⟨w, hwO⟩
    have h1 := hO w' hwO'
    obtain ⟨⟨⟨h2, h3⟩, -⟩, ⟨h4, -⟩, -⟩ := h1.self_of_nhds
    have hne : s (0, w') ≠ 0 := fun h5 => hw' (h0 w' (by rw [← h3, h5]; simp))
    -- the two roots agree at the wall from above, and are opposite from below
    have hab : s (0, w') = s' (0, w') := eq_of_side (A := Ioi 0) (by simp) h2 h4
      (h1.mono fun z hz hz' => (hz.1.2.1 hz').trans (hz.2.2.1 hz').symm)
    have hbe : s (0, w') = -s' (0, w') := eq_of_side (A := Iio 0) (by simp) h2 h4.neg
      (h1.mono fun z hz hz' => by
        rw [Pi.neg_apply, hz.1.2.2 hz', hz.2.2.2 hz']
        ring)
    exact hne (by linear_combination (hab + hbe) / 2)
  have hroot {w : ℂ} {s : ℝ × ℂ → ℂ} (hs : IsRootAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) J q f s (0, w)) :
      ∀ᶠ z in 𝓝 ((0 : ℝ), w), ContinuousAt s z ∧ s z ^ 2 = f (q z) :=
    (hs.eventually_contMDiffAt.mono fun _ h => h.continuousAt).and hs.eventually_sq
  have hsgn {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      a * b = 1 ∧ b = a ∨ a * b = -1 ∧ b = -a := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  -- at the fixed point the root is odd, as the map is even there
  have h00 : P (-1) 0 := by
    obtain ⟨s, hs⟩ := h 0
    obtain ⟨a, b, ha, hb, hab⟩ := exists_signs hq hr hr2 (hroot hs)
    rcases hsgn ha hb with ⟨-, rfl⟩ | ⟨h1, -⟩
    · have h1 : Tendsto (fun t : ℝ => (t, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
        (Continuous.prodMk_left (0 : ℂ)).tendsto 0
      have h2 : Tendsto (fun t : ℝ => (-t, (0 : ℂ))) (𝓝 0) (𝓝 (0, 0)) := by
        have h3 := h1.comp (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero)
        exact h3
      have h3 := mfderiv_eq_zero_of_even
        (hs.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) (by
          filter_upwards [h1.eventually hab, h2.eventually hab] with t ⟨h3, h4⟩ ⟨h5, h6⟩
          rcases lt_trichotomy t 0 with ht | rfl | ht
          · rw [h4 ht, h5 (neg_pos.2 ht), map_zero]
          · rw [neg_zero]
          · rw [h3 ht, h6 (neg_neg_iff_pos.2 ht), neg_neg, map_zero])
      have h4 := mfderiv_eq_zero_of_even
        (hs.eventually_contMDiffAt_proj.self_of_nhds.mdifferentiableAt (by simp))
        (.of_forall fun t => by simpa using hq (t, 0))
      exact absurd (congrArg Prod.fst (hs.eq_zero ((1 : ℝ), (0 : ℂ)) h4 h3)) one_ne_zero
    · exact h1 ▸ hP (hroot hs) ha hab
  have huniv : {w | P (-1) w} = univ := by
    refine IsClopen.eq_univ ⟨⟨?_⟩, hopen (-1)⟩ ⟨0, h00⟩
    convert hopen 1 using 1
    ext w
    refine ⟨fun h1 => ?_, fun h1 h2 => hdisj w h1 h2⟩
    obtain ⟨s, hs⟩ := h w
    obtain ⟨a, b, ha, hb, hab⟩ := exists_signs hq hr hr2 (hroot hs)
    have h2 := hP (hroot hs) ha hab
    rcases hsgn ha hb with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h2
    exacts [h2, absurd h2 h1]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_signs hq hr hr2 hs
  rcases hsgn ha hb with ⟨h1, -⟩ | ⟨-, rfl⟩
  · exact (hdisj w (h1 ▸ hP hs ha hab) (huniv ▸ mem_univ w : w ∈ {w | P (-1) w})).elim
  · exact ⟨a, ha, hab⟩

/-- Two functions with the same square agree near a point up to a sign. -/
private theorem eventually_eq_or {X : Type*} [TopologicalSpace X] {u v : X → ℂ} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (h : ∀ᶠ z in 𝓝 x, u z ^ 2 = v z ^ 2)
    (h0 : v x ≠ 0) : ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ᶠ z in 𝓝 x, u z = a * v z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h.self_of_nhds with h1 | h1
  · refine ⟨1, .inl rfl, ?_⟩
    filter_upwards [h, (hu.add hv).eventually_ne (y := 0) (by
      rw [Pi.add_apply, h1, ← two_mul]
      exact mul_ne_zero two_ne_zero h0)] with z h2 h3
    rw [one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_right fun h4 => h3 (by simp [h4])
  · refine ⟨-1, .inr rfl, ?_⟩
    filter_upwards [h, (hu.sub hv).eventually_ne (y := 0) (by
      rw [Pi.sub_apply, h1, ← neg_add', ← two_mul]
      exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h0))] with z h2 h3
    rw [neg_one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 h2).resolve_left fun h4 => h3 (by simp [h4])

/-- A root times a sign is a root. -/
private theorem isRootAt_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {p : N → M} {s r : N → ℂ} {x : N} (hs : IsRootAt I J p f s x) {a : ℂ}
    (ha : a * a = 1) (hr : r =ᶠ[𝓝 x] fun z => a * s z) : IsRootAt I J p f r x := by
  let L := ContinuousLinearMap.mul ℝ ℂ a
  have hL : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L := L.contMDiff
  refine ⟨hs.eventually_contMDiffAt_proj, ?_, ?_, fun v hv hv' => hs.eq_zero v hv ?_⟩
  · filter_upwards [hr.eventuallyEq_nhds, hs.eventually_contMDiffAt] with z h1 h2
    exact (hL.contMDiffAt.comp z h2).congr_of_eventuallyEq h1
  · filter_upwards [hr, hs.eventually_sq] with z h1 h2
    rw [h1, mul_pow, sq a, ha, one_mul, h2]
  · have h1 := hs.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)
    have h2 : mfderiv I 𝓘(ℝ, ℂ) (L ∘ s) x v = 0 :=
      (congrArg (fun D : E →L[ℝ] ℂ => D v) hr.mfderiv_eq).symm.trans hv'
    rw [mfderiv_comp x (hL.mdifferentiableAt (by simp)) h1, L.mfderiv_eq] at h2
    exact (mul_eq_zero.1 h2).resolve_left (left_ne_zero_of_mul_eq_one ha)

/-- On the upper half of the solid torus a function without zeros has a square root. -/
private theorem exists_root_upper {g : Circle × ℂ → ℂ} (hg : Continuous g)
    (h0 : ∀ z : Circle × ℂ, (z.1 : ℂ).im ≠ 0 → g z ≠ 0) :
    ∃ R : Circle × ℂ → ℂ, ContinuousOn R {z | 0 < (z.1 : ℂ).im} ∧
      ∀ z : Circle × ℂ, 0 < (z.1 : ℂ).im → R z ^ 2 = g z ∧ R z ≠ 0 := by
  let e (z : ℝ × ℂ) : Circle × ℂ := (Circle.exp (Real.arctan z.1 + Real.pi / 2), z.2)
  have he0 (z : ℝ × ℂ) : g (e z) ≠ 0 := h0 _ (by
    simp only [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two]
    exact (Real.cos_arctan_pos _).ne')
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨fun z => g (e z), hg.comp (by fun_prop)⟩ : C(ℝ × ℂ, ℂ)) (a₀ := 0)
    (e₀ := Complex.log (g (e 0))) (Complex.exp_log (he0 0)) he0
  have hL (z : ℝ × ℂ) : Complex.exp (L z) = g (e z) := congrFun hL z
  let u (z : Circle × ℂ) : ℝ × ℂ := (Real.tan (Complex.arg z.1 - Real.pi / 2), z.2)
  have harg {z : Circle × ℂ} (hz : 0 < (z.1 : ℂ).im) :
      Complex.arg z.1 - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h1 : 0 < Real.sin (Complex.arg z.1) := by
      rw [Complex.sin_arg, Circle.norm_coe, div_one]
      exact hz
    have h2 : 0 < Complex.arg z.1 := lt_of_not_ge fun h2 => h1.not_ge
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le h2 (Complex.neg_pi_lt_arg _).le)
    have h3 : Complex.arg z.1 < Real.pi := (Complex.arg_le_pi _).lt_of_ne fun h3 =>
      h1.ne' (by rw [h3, Real.sin_pi])
    constructor <;> linarith
  refine ⟨fun z => Complex.exp (L (u z) / 2), fun z hz => ?_, fun z hz =>
    ⟨?_, Complex.exp_ne_zero _⟩⟩
  · have h1 : ContinuousAt (fun z : Circle × ℂ => Complex.arg z.1 - Real.pi / 2) z :=
      (ContinuousAt.comp (f := fun z : Circle × ℂ => (z.1 : ℂ))
        (Complex.continuousAt_arg (.inr (ne_of_gt hz))) (by fun_prop)).sub continuousAt_const
    have h2 : ContinuousAt u z := ContinuousAt.prodMk
      ((Real.continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (harg hz))).tendsto.comp h1)
      continuousAt_snd
    exact (Complex.continuous_exp.continuousAt.comp
      ((L.continuous.continuousAt.comp h2).div_const 2)).continuousWithinAt
  · rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, hL]
    refine congrArg g (Prod.ext ?_ rfl)
    simp only [e, u]
    rw [Real.arctan_tan (harg hz).1 (harg hz).2, sub_add_cancel, Circle.exp_arg]

/-- The map `t ↦ exp (i (π - t))` onto the circle is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_circleExp_pi_sub :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (Real.pi - t) := fun t =>
  let Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toEquiv := Equiv.subLeft Real.pi
      contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_neg.add contDiff_const).contMDiff }
  IsLocalDiffeomorphAt.comp (𝓡 1) Circle (Φ.isLocalDiffeomorph t)
    (Manifold.isLocalDiffeomorph_circleExp (Φ t))

private theorem eq_one_or_of_im_eq_zero {c : Circle} (hc : (c : ℂ).im = 0) : c = 1 ∨ c = -1 := by
  have h1 : (c : ℂ).re * (c : ℂ).re = 1 := by
    have h2 := Circle.normSq_coe c
    rwa [Complex.normSq_apply, hc, mul_zero, add_zero] at h2
  refine (mul_self_eq_one_iff.1 h1).imp (fun h2 => ?_) fun h2 => ?_
  all_goals exact Circle.ext (Complex.ext (by simpa using h2) (by simpa using hc))

/-- The involution of the solid torus. -/
private def mirror (z : Circle × ℂ) : Circle × ℂ := (z.1⁻¹, conj z.2)

private theorem im_mirror (z : Circle × ℂ) : ((mirror z).1 : ℂ).im = -(z.1 : ℂ).im := by
  simp [mirror]

/-- The given root on the upper half, and minus its mirror image elsewhere. -/
private def oddRoot (R : Circle × ℂ → ℂ) (z : Circle × ℂ) : ℂ :=
  if 0 < (z.1 : ℂ).im then R z else -R (mirror z)

section Torus

variable {p : Circle × ℂ → M} {R : Circle × ℂ → ℂ} (hp : ∀ z, p (mirror z) = p z)
  (hR : ContinuousOn R {z | 0 < (z.1 : ℂ).im})
  (hR2 : ∀ z : Circle × ℂ, 0 < (z.1 : ℂ).im → R z ^ 2 = f (p z) ∧ R z ≠ 0)
  (h0 : ∀ a w, f (p (a, w)) = 0 → w.im = 0)
  (h : ∀ x, ∃ r, IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J p f r x)
include hp hR hR2 h0 h

/-- Near a fixed point of the first factor each root is the odd one up to a sign. -/
private theorem exists_sign_wall {c : ℝ → Circle} (hc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ c)
    (hc' : ∀ t, c (-t) = (c t)⁻¹) (hc0 : ∀ t ∈ Ioo 0 Real.pi, 0 < (c t : ℂ).im) {w : ℂ}
    {s : Circle × ℂ → ℂ} (hs : ∀ᶠ z in 𝓝 (c 0, w), ContinuousAt s z ∧ s z ^ 2 = f (p z)) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧
      ∀ᶠ z in 𝓝 (c 0, w), (z.1 : ℂ).im ≠ 0 → s z = a * oddRoot R z := by
  let e : ℝ × ℂ → Circle × ℂ := Prod.map c id
  have he : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ e :=
    hc.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
  have hec : Continuous e := he.contMDiff.continuous
  have heσ (z : ℝ × ℂ) : e (-z.1, conj z.2) = mirror (e z) := Prod.ext (hc' z.1) rfl
  obtain ⟨a, ha, h1⟩ := exists_sign (q := p ∘ e) (r := R ∘ e) (J := J) (f := f) (s := s ∘ e)
    (w := w) (fun z => (congrArg p (heσ z)).trans (hp _))
    (hR.comp hec.continuousOn fun z hz => hc0 z.1 hz.1) (fun z hz => hR2 (e z) (hc0 z.1 hz.1))
    (fun w h1 => h0 _ _ h1) (fun w => ⟨_, (h (e (0, w))).choose_spec.comp (he (0, w))⟩)
    ((hec.continuousAt.eventually hs).mono fun z h1 => ⟨h1.1.comp hec.continuousAt, h1.2⟩)
  refine ⟨a, ha, ?_⟩
  rw [← show map e (𝓝 (0, w)) = 𝓝 (c 0, w) from he.isLocalHomeomorph.map_nhds_eq (0, w),
    eventually_map]
  have h3 : ∀ᶠ z in 𝓝 ((0 : ℝ), w), z.1 ∈ Ioo (-Real.pi) Real.pi :=
    continuous_fst.continuousAt.eventually
      (Ioo_mem_nhds (neg_neg_iff_pos.2 Real.pi_pos) Real.pi_pos)
  filter_upwards [h1, h3] with z ⟨h4, h5⟩ h6 h7
  have h8 : (c (-z.1) : ℂ).im = -((e z).1 : ℂ).im := by
    rw [← im_mirror, ← heσ]
    rfl
  rcases lt_trichotomy z.1 0 with hz | hz | hz
  · have h9 := hc0 (-z.1) ⟨neg_pos.2 hz, by linarith [h6.1]⟩
    have h10 := h5 hz
    simp only [Function.comp_apply, heσ] at h10
    rw [h10, oddRoot, if_neg (by linarith), neg_mul_comm]
  · refine absurd ?_ h7
    have h9 : (c (-z.1) : ℂ).im = ((e z).1 : ℂ).im := by simp [e, hz]
    linarith
  · have h9 : 0 < ((e z).1 : ℂ).im := hc0 z.1 ⟨hz, h6.2⟩
    rw [oddRoot, if_pos h9]
    exact h4 hz

/-- Near each point each root is the odd one up to a sign. -/
private theorem exists_sign_oddRoot {x : Circle × ℂ} {s : Circle × ℂ → ℂ}
    (hs : ∀ᶠ z in 𝓝 x, ContinuousAt s z ∧ s z ^ 2 = f (p z)) :
    ∃ a : ℂ, (a = 1 ∨ a = -1) ∧ ∀ᶠ z in 𝓝 x, (z.1 : ℂ).im ≠ 0 → s z = a * oddRoot R z := by
  have hσ : Continuous mirror := by
    unfold mirror
    fun_prop
  have hR' {x : Circle × ℂ} (hx : 0 < (x.1 : ℂ).im) : ∀ᶠ z in 𝓝 x, 0 < (z.1 : ℂ).im :=
    (show Continuous fun z : Circle × ℂ => (z.1 : ℂ).im by fun_prop).continuousAt.eventually
      (lt_mem_nhds hx)
  rcases lt_trichotomy (x.1 : ℂ).im 0 with hx | hx | hx
  · have h1 : 0 < ((mirror x).1 : ℂ).im := im_mirror x ▸ neg_pos.2 hx
    have h4 := hσ.continuousAt.eventually (hR' h1)
    obtain ⟨a, ha, h2⟩ := eventually_eq_or (v := fun z => -R (mirror z)) hs.self_of_nhds.1
      ((hR.continuousAt (hR' h1)).comp hσ.continuousAt).neg (by
        filter_upwards [hs, h4] with z h3 h4
        rw [h3.2, neg_sq, (hR2 _ h4).1, hp]) (neg_ne_zero.2 (hR2 _ h1).2)
    refine ⟨a, ha, ?_⟩
    filter_upwards [h2, h4] with z h3 h4 _
    rw [h3, oddRoot, if_neg (by linarith [im_mirror z])]
  · obtain ⟨c, w⟩ := x
    rcases eq_one_or_of_im_eq_zero hx with rfl | rfl
    · rw [← Circle.exp_zero] at hs ⊢
      refine exists_sign_wall hp hR hR2 h0 h (Manifold.isLocalDiffeomorph_circleExp (n := ∞))
        Circle.exp_neg (fun t ht => ?_) hs
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_mem_Ioo ht
    · rw [show (-1 : Circle) = Circle.exp (Real.pi - 0) from
        Circle.ext (by simp [Complex.exp_pi_mul_I])] at hs ⊢
      refine exists_sign_wall hp hR hR2 h0 h isLocalDiffeomorph_circleExp_pi_sub (fun t => ?_)
        (fun t ht => ?_) hs
      · rw [← Circle.exp_neg, ← Circle.exp_sub_two_pi]
        congr 1
        ring
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
        exact Real.sin_pos_of_mem_Ioo ht
  · obtain ⟨a, ha, h2⟩ := eventually_eq_or hs.self_of_nhds.1 (hR.continuousAt (hR' hx)) (by
      filter_upwards [hs, hR' hx] with z h3 h4
      rw [h3.2, (hR2 _ h4).1]) (hR2 _ hx).2
    refine ⟨a, ha, ?_⟩
    filter_upwards [h2, hR' hx] with z h3 h4 _
    rw [h3, oddRoot, if_pos h4]

end Torus

/-- **Square roots on a solid torus.**  Let the map `p` of the solid torus identify conjugate
points, and let `f ∘ p` vanish at the fixed points only.  If it has a square root near each point,
then it has one on the solid torus. -/
theorem exists_forall_isRootAt {p : Circle × ℂ → M} {f : M → ℂ}
    (hp : ∀ a w, p (a⁻¹, conj w) = p (a, w))
    (h0 : ∀ a w, f (p (a, w)) = 0 → (a = 1 ∨ a = -1) ∧ w.im = 0)
    (h : ∀ x, ∃ r, IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J p f r x) :
    ∃ r, ∀ x, IsRootAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) J p f r x := by
  choose S hS using h
  have hSc (x : Circle × ℂ) : ∀ᶠ z in 𝓝 x, ContinuousAt (S x) z ∧ S x z ^ 2 = f (p z) :=
    ((hS x).eventually_contMDiffAt.mono fun _ h => h.continuousAt).and (hS x).eventually_sq
  obtain ⟨R, hR, hR2⟩ := exists_root_upper (g := fun z => f (p z))
    (continuous_iff_continuousAt.2 fun x =>
      ((hSc x).self_of_nhds.1.pow 2).congr ((hSc x).mono fun _ h => h.2))
    fun z hz h1 => hz (by rcases (h0 z.1 z.2 h1).1 with h2 | h2 <;> simp [h2])
  choose a ha hQ using fun x => exists_sign_oddRoot (fun z => hp z.1 z.2) hR hR2
    (fun a w h1 => (h0 a w h1).2) (fun x => ⟨S x, hS x⟩) (hSc x)
  have ha2 (x) : a x * a x = 1 := by rcases ha x with h | h <;> rw [h] <;> norm_num
  have hd : Dense {z : Circle × ℂ | (z.1 : ℂ).im ≠ 0} := by
    have : Nontrivial Circle := ⟨1, -1, fun h => by
      have h1 : (1 : ℝ) = -1 := by simpa using congrArg (fun c : Circle => (c : ℂ).re) h
      norm_num at h1⟩
    exact ((dense_univ.sdiff_finite (toFinite {(1 : Circle), -1})).prod
      (dense_univ (X := ℂ))).mono fun z hz hz' => hz.1.2 (eq_one_or_of_im_eq_zero hz')
  refine ⟨fun z => a z * S z z, fun x => isRootAt_of_eventuallyEq (hS x) (ha2 x) ?_⟩
  filter_upwards [eventually_eventually_nhds.2 (hQ x), hSc x] with y h1 h2
  have h3 : NeBot (𝓝[{z : Circle × ℂ | (z.1 : ℂ).im ≠ 0}] y) :=
    mem_closure_iff_nhdsWithin_neBot.1 (hd y)
  have h4 : ContinuousAt (fun z => a y * S y z) y := continuousAt_const.mul (hSc y).self_of_nhds.1
  have h5 : ContinuousAt (fun z => a x * S x z) y := continuousAt_const.mul h2.1
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[{z : Circle × ℂ | (z.1 : ℂ).im ≠ 0}] y)
    (h4.mono_left nhdsWithin_le_nhds) (h5.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (hQ y), self_mem_nhdsWithin]
    with z h4 h5 h6
  rw [h4 h6, h5 h6, ← mul_assoc, ← mul_assoc, ha2, ha2]

end FurtherProofs.SkeinTriangle

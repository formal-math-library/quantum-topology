/-
The tube of a handle slide crosses the spheres of the cut finitely often.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideCrossings
import Canon.Lemmas.FurtherNotions.KirbySlide.Crossings

/-!
# The crossings of the tube of a handle slide are finitely many

The component over which another one slides crosses the spheres of the cut finitely often.  Each
crossing lies in an interval of parameters in which the whole tube runs radially.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.exists_isCrossing`: such an interval is
  a crossing of the tube.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.nonempty_crossings`: the list of the
  crossings.
-/

open Set Function Filter Topology RibbonGraphB FurtherNotions.KirbySlide
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {φ : AttachingMap}

/-- The corresponding point in the other foot. -/
theorem apply_invert_mem_trace (hφ : φ ∈ V.region.feet) {v : Space} (hv : v ∈ shell)
    {y : V.region.Front} (h : φ false v ∈ V.region.trace {y}) :
    φ true (invert v) ∈ V.region.trace {y} :=
  Region.mem_trace_of_rel h (Region.apply_mem_outside hφ (invert_mem_shell hv)
    (apply_invert_mem_carrier hφ false hv h.1.1)) (Or.inr ⟨φ, hφ, false, v, hv, rfl, rfl⟩)

namespace StraightSlide

variable {S : V.StraightSlide} {l u : ℝ}

/-- The tube crosses the sphere in a zone. -/
theorem exists_isCrossing (hφ : φ ∈ V.region.feet) (hlu : l < u)
    (hl : l ∈ Ioo (63 / 500 : ℝ) (437 / 500)) (hu : u ∈ Ioo (63 / 500 : ℝ) (437 / 500))
    (h : V.region.IsRadialZone φ S.radius (outward (V.legSide φ)) (4 / 5)
      (fun z => S.piece (slideTube (z.1, z.2.1), z.2.2)) l u) :
    ∃ f p w R, S.IsCrossing φ f p w l u R := by
  obtain ⟨a, κ, ρ, -, ha, hev, hsides⟩ := h
  let Z : Set (ℝ × ℝ × ℝ) := {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc l u
  let P : ℝ → ℝ := fun y => (a + κ * (3 / 4 - y) + 2) / 4
  let B : ℝ × ℝ × ℝ → Space := fun q =>
    RelativeHandlebody.boxVector (V.legSide φ) (1 / 2 + q.1 / 4, P q.2.1)
  let n : ℝ × ℝ × ℝ → ℝ := fun q => ρ (q.2.2, q.1) * ‖B q‖
  have hB : ∀ q : ℝ × ℝ × ℝ, B q = !₂[a + κ * (3 / 4 - q.2.1), -q.1, outward (V.legSide φ)] :=
    fun q => by
      ext i
      fin_cases i
      · show 4 * ((a + κ * (3 / 4 - q.2.1) + 2) / 4) - 2 = a + κ * (3 / 4 - q.2.1)
        ring
      · show 2 - 4 * (1 / 2 + q.1 / 4) = -q.1
        ring
      · rfl
  have hB0 : ∀ q, 0 < ‖B q‖ := fun q => by
    rw [norm_boxVector]
    exact sqrt_box_pos _
  have hy : ∀ y ∈ Icc (0 : ℝ) 1, |3 / 4 - y| < 4 / 5 := fun y hy =>
    abs_lt.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
  -- the distance from the centre of the first foot
  have hn : ∀ᶠ q in 𝓝ˢ Z, ContDiffAt ℝ ∞ ρ (q.2.2, q.1) ∧ ContDiffAt ℝ ∞ n q ∧
      n q ∈ Ioo (1 / 2 : ℝ) 2 ∧ φ false (n q • boxDirection (V.legSide φ)
        (1 / 2 + q.1 / 4, P q.2.1)) ∈ V.region.trace {S.tube q} := by
    have hc : Continuous fun q : ℝ × ℝ × ℝ => (q.2.2, q.1) := by fun_prop
    have ht : Tendsto (fun q : ℝ × ℝ × ℝ => (q.2.2, q.1)) (𝓝ˢ Z) (𝓝ˢ (Icc l u ×ˢ {0})) :=
      hc.tendsto_nhdsSet fun q hq => ⟨hq.2.2, hq.1⟩
    have ho : IsOpen {q : ℝ × ℝ × ℝ | |3 / 4 - q.2.1| < 4 / 5} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ht.eventually hev, ho.mem_nhdsSet.2 fun q hq => hy _ hq.2.1] with q hq hq'
    obtain ⟨h1, h2⟩ := hq.2.2 _ (le_of_lt hq')
    rw [← hB q] at h1 h2
    have h3 := (Region.radius_eq_norm (x₀ := S.tube q) hφ h1 h2).1.1
    have h4 : ‖ρ (q.2.2, q.1) • B q‖ = n q := by rw [norm_smul, Real.norm_of_nonneg hq.2.1.le]
    refine ⟨hq.1, (ContDiffAt.comp q hq.1 (contDiff_snd.snd.prodMk contDiff_fst).contDiffAt).mul
      (ContDiffAt.norm ℝ (ContDiff.contDiffAt ?_) (norm_pos_iff.1 (hB0 q))), h4 ▸ h3, ?_⟩
    · exact (contDiff_boxVector _).comp (by fun_prop)
    · rw [boxDirection, ← norm_boxVector (V.legSide φ), smul_smul]
      show φ false ((ρ (q.2.2, q.1) * ‖B q‖ * ‖B q‖⁻¹) • B q) ∈ _
      rw [mul_inv_cancel_right₀ (hB0 q).ne']
      exact h2
  -- its derivative along the parallels
  have hρ : ∀ x ∈ Icc l u, HasDerivAt (fun x : ℝ => ρ (x, 0)) (fderiv ℝ ρ (x, 0) (1, 0)) x :=
    fun x hx => HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, (0 : ℝ))) x
      ((hn.self_of_nhdsSet (0, 0, x) ⟨rfl, by simp, hx⟩).1.differentiableAt (by simp)).hasFDerivAt
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ)))
  have hn' : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc l u,
      fderiv ℝ n (0, y, x) (0, 0, 1) = fderiv ℝ ρ (x, 0) (1, 0) * ‖B (0, y, 0)‖ := by
    intro y hy x hx
    have h1 : HasDerivAt (fun x : ℝ => n (0, y, x)) (fderiv ℝ n (0, y, x) (0, 0, 1)) x :=
      HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0 : ℝ), y, x)) x
        ((hn.self_of_nhdsSet (0, y, x) ⟨rfl, hy, hx⟩).2.1.differentiableAt (by simp)).hasFDerivAt
        ((hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_id x)))
    exact h1.unique ((hρ x hx).mul_const ‖B (0, y, 0)‖)
  have hn0 : ∀ y ∈ Icc (0 : ℝ) 1, (n (0, y, l) - S.radius) * (n (0, y, u) - S.radius) < 0 :=
    fun y hy' => by
      have e : ∀ x ∈ Icc l u, ‖ρ (x, 0) • (!₂[a + κ * (3 / 4 - y), 0, outward (V.legSide φ)] :
          Space)‖ = n (0, y, x) := fun x hx => by
        have h1 : 0 < ρ (x, 0) := (hev.self_of_nhdsSet (x, 0) ⟨hx, rfl⟩).2.1
        rw [norm_smul, Real.norm_of_nonneg h1.le]
        show _ = ρ (x, 0) * ‖B (0, y, x)‖
        rw [hB, neg_zero]
      rw [← e l ⟨le_rfl, hlu.le⟩, ← e u ⟨hlu.le, le_rfl⟩]
      exact hsides _ (hy y hy').le
  have key : ∀ (f : Bool) (p w : ℝ) (R : ℝ × ℝ × ℝ → ℝ),
      (∀ y ∈ Icc (0 : ℝ) 1, p + w * (y - 3 / 4) ∈ Ioo (1 / 4 : ℝ) (3 / 4)) →
      (∀ᶠ q in 𝓝ˢ Z, ContDiffAt ℝ ∞ R q ∧ R q ∈ Ioo (1 / 2 : ℝ) 2 ∧
        φ f (mirror f (R q • boxDirection (V.legSide φ)
          (1 / 2 + q.1 / 4, p + w * (q.2.1 - 3 / 4)))) ∈ V.region.trace {S.tube q}) →
      (∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc l u, 0 < fderiv ℝ R (0, y, x) (0, 0, 1)) →
      (∀ y ∈ Icc (0 : ℝ) 1, R (0, y, l) < R (0, y, u) →
        R (0, y, l) < cutRadius (fun _ => S.radius) φ f ∧
          cutRadius (fun _ => S.radius) φ f < R (0, y, u)) → S.IsCrossing φ f p w l u R := by
    intro f p w R h1 h2 h3 h4
    have h5 : ∀ y ∈ Icc (0 : ℝ) 1, R (0, y, l) < R (0, y, u) := fun y hy => by
      have hd : ∀ x ∈ Icc l u,
          HasDerivAt (fun x : ℝ => R (0, y, x)) (fderiv ℝ R (0, y, x) (0, 0, 1)) x := fun x hx =>
        HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((0 : ℝ), y, x)) x
          ((h2.self_of_nhdsSet (0, y, x) ⟨rfl, hy, hx⟩).1.differentiableAt (by simp)).hasFDerivAt
          ((hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_const x y).prodMk (hasDerivAt_id x)))
      obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope _ _ hlu
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        fun x hx => hd x (Ioo_subset_Icc_self hx)
      have h6 := h3 y hy x (Ioo_subset_Icc_self hx)
      rw [e, div_pos_iff_of_pos_right (sub_pos.2 hlu)] at h6
      exact sub_pos.1 h6
    exact ⟨hφ, hlu, hl, hu, h1, h2, h3, fun y hy => (h4 y hy (h5 y hy)).1,
      fun y hy => (h4 y hy (h5 y hy)).2⟩
  have hlZ : ∀ y ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc l u, (0, y, x) ∈ Z := fun y hy x hx => ⟨rfl, hy, hx⟩
  have hP : ∀ y ∈ Icc (0 : ℝ) 1, P y ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun y hy' => by
    have h1 := abs_lt.1 (ha _ (hy y hy').le)
    exact ⟨by simp only [P]; linarith [h1.1], by simp only [P]; linarith [h1.2]⟩
  have hside : ∀ x y c : ℝ, (x - c) * (y - c) < 0 → x < y → x < c ∧ c < y := fun x y c h h' =>
    ⟨by by_contra! h1; nlinarith, by by_contra! h1; nlinarith⟩
  have hc : 0 < S.radius := one_half_pos.trans S.radius_mem.1
  obtain h1 | h1 := hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc l u)
    (fun x hx => (hρ x hx).hasDerivWithinAt) (m := 0) fun x hx =>
      (Region.hasDerivAt_radius hφ (S.isPiece.isTube KirbySlide.boxVector.finrank_eq) (by norm_num)
        (x := 0) (by norm_num) (nhds_le_nhdsSet (mk_mem_prod hx (mem_singleton (0 : ℝ))) hev)).1
  · refine ⟨true, (2 - a) / 4, κ / 4, fun q => (n q)⁻¹, key _ _ _ _ (fun y hy => ?_) ?_
      (fun y hy x hx => ?_) fun y hy hlt => ?_⟩
    · have h2 := hP y hy
      simp only [P] at h2
      exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
    · filter_upwards [hn] with q ⟨_, h2, h3, h4⟩
      have h5 : 0 < n q := one_half_pos.trans h3.1
      refine ⟨h2.inv h5.ne', ⟨?_, ?_⟩, ?_⟩
      · rw [one_div, inv_lt_inv₀ two_pos h5]
        exact h3.2
      · rw [inv_lt_comm₀ h5 two_pos, ← one_div]
        exact h3.1
      · have h6 := apply_invert_mem_trace hφ (v := n q • boxDirection (V.legSide φ) _) (by
          rw [shell, mem_ofPred_eq, norm_smul, norm_boxDirection, mul_one,
            Real.norm_of_nonneg h5.le]
          exact h3) h4
        rw [mirror_smul, mirror_boxDirection]
        rw [invert_smul_boxDirection h5] at h6
        convert h6 using 6
        simp only [P]
        ring
    · have h2 := hn.self_of_nhdsSet _ (hlZ y hy x hx)
      have h3 : n (0, y, x) ≠ 0 := (one_half_pos.trans h2.2.2.1.1).ne'
      have h4 := (hasDerivAt_inv h3).comp_hasFDerivAt _
        (h2.2.1.differentiableAt (by simp)).hasFDerivAt
      rw [show (fun q => (n q)⁻¹) = Inv.inv ∘ n from rfl, h4.fderiv]
      show 0 < -(n (0, y, x) ^ 2)⁻¹ * fderiv ℝ n (0, y, x) (0, 0, 1)
      rw [hn' y hy x hx]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
        (mul_neg_of_neg_of_pos (h1 x hx) (hB0 _))
    · have h2 : ∀ x ∈ Icc l u, 0 < n (0, y, x) := fun x hx =>
        one_half_pos.trans (hn.self_of_nhdsSet _ (hlZ y hy x hx)).2.2.1.1
      have h3 := h2 l ⟨le_rfl, hlu.le⟩
      have h4 := h2 u ⟨hlu.le, le_rfl⟩
      have h5 := hside _ _ _ (mul_comm _ (n (0, y, u) - _) ▸ hn0 y hy) ((inv_lt_inv₀ h3 h4).1 hlt)
      rw [cutRadius, if_pos rfl, inv_lt_inv₀ h3 hc, inv_lt_inv₀ hc h4]
      exact h5.symm
  · refine ⟨false, (a + 2) / 4, -κ / 4, n, key _ _ _ _ (fun y hy => ?_) ?_
      (fun y hy x hx => ?_) fun y hy hlt => ?_⟩
    · have h2 := hP y hy
      simp only [P] at h2
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · filter_upwards [hn] with q ⟨_, h2, h3, h4⟩
      have e : ∀ v, mirror false v = v := fun v => by
        ext i
        fin_cases i <;> rfl
      refine ⟨h2, h3, ?_⟩
      rw [e]
      convert h4 using 5
      simp only [P]
      ring
    · rw [hn' y hy x hx]
      exact mul_pos (h1 x hx) (hB0 _)
    · exact hside _ _ _ (hn0 y hy) hlt

/-- An interval in which the tube is squeezed lies off the box of the slide. -/
theorem one_sixth_lt_of_cos_lt {a l u : ℝ} (ha : 0 ≤ a) (hl : l ≤ a) (hu : a ≤ u)
    (h : Icc l u ⊆ {s | Real.cos (2 * Real.pi * s) < 1 / 2}) : 1 / 6 < l := by
  by_contra! hl'
  have h0 : 0 ≤ min a (1 / 6) := le_min ha (by norm_num)
  have h1 : Real.cos (2 * Real.pi * min a (1 / 6)) < 1 / 2 :=
    h ⟨le_min hl hl', (min_le_left _ _).trans hu⟩
  have h2 := min_le_right a (1 / 6)
  refine h1.not_ge ?_
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])

variable (S) in
/-- **There are finitely many crossings.** -/
theorem nonempty_crossings : Nonempty S.Crossings := by
  let T : ℝ × ℝ × ℝ → V.region.Front := fun z => S.piece (slideTube (z.1, z.2.1), z.2.2)
  have hT : IsTube (𝓡 3) T := S.isPiece.isTube KirbySlide.boxVector.finrank_eq
  have hr : (4 / 5 : ℝ) < 1 := by norm_num
  have h0 : |(0 : ℝ)| ≤ 4 / 5 := by norm_num
  have hrange : ∀ {a l u : ℝ}, a ∈ Icc (0 : ℝ) 1 → a ∈ Ioo l u →
      Icc l u ⊆ {s | Real.cos (2 * Real.pi * s) < 1 / 2} → 1 / 6 < l ∧ u < 5 / 6 := by
    intro a l u ha hal h
    refine ⟨one_sixth_lt_of_cos_lt ha.1 hal.1.le hal.2.le h, ?_⟩
    have h1 := one_sixth_lt_of_cos_lt (a := 1 - a) (l := 1 - u) (u := 1 - l) (by linarith [ha.2])
      (by linarith [hal.2]) (by linarith [hal.1]) fun z hz => by
        have h2 : Real.cos (2 * Real.pi * (1 - z)) < 1 / 2 :=
          h ⟨by linarith [hz.2], by linarith [hz.1]⟩
        rwa [mul_sub, mul_one, Real.cos_two_pi_sub] at h2
    linarith
  choose! φ hφ l u hlu hcos hzone using fun x => S.isRadialZone x 0 h0
  have hloc : ∀ x : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ T (x, 0, 0) := fun x =>
    hT.isLocalDiffeomorphAt (x, 0, 0) (by simp) (by simp)
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, (0 : ℝ), (0 : ℝ)) :=
    contDiff_fst.prodMk contDiff_const
  have hA : {x | x ∈ Icc (0 : ℝ) 1 ∧ T (x, 0, 0) ∈ V.region.pages {S.radius}}.Finite :=
    finite_setOf_mem_pages (g := fun _ : Fin 1 => fun q => T (q.1, 0, 0))
      (fun _ q => ContMDiffAt.comp (g := T) q (hloc q.1).contMDiffAt hin.contMDiff.contMDiffAt)
      S.radius_mem
      (fun _ x hx => by
        obtain ⟨b, hb, hd⟩ := (hzone x hx).exists_hasDerivAt (hφ x hx) hT hr
          (Ioo_subset_Icc_self (hlu x hx)) h0
        rwa [hd.deriv]) 0
  let e := hA.toFinset.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ Icc (0 : ℝ) 1 ∧ T (e i, 0, 0) ∈ V.region.pages {S.radius} := fun i =>
    hA.mem_toFinset.1 (hA.toFinset.orderEmbOfFin_mem rfl i)
  have hlu' : ∀ i, 1 / 6 < l (e i) ∧ u (e i) < 5 / 6 := fun i =>
    hrange (he i).1 (hlu _ (he i).2) (hcos _ (he i).2)
  choose f p w R hR using fun i => exists_isCrossing (hφ _ (he i).2)
    ((hlu _ (he i).2).1.trans (hlu _ (he i).2).2)
    ⟨by linarith [(hlu' i).1], by linarith [(hlu' i).2, (hlu _ (he i).2).1, (hlu _ (he i).2).2]⟩
    ⟨by linarith [(hlu' i).1, (hlu _ (he i).2).1, (hlu _ (he i).2).2], by linarith [(hlu' i).2]⟩
    (hzone _ (he i).2)
  refine ⟨⟨_, fun i => φ (e i), f, p, w, fun i => l (e i), fun i => u (e i), R, hR,
    fun i j hij => ?_, fun y hy x hx h => ?_⟩⟩
  · by_contra! h
    have h1 := hlu _ (he i).2
    have h2 := hlu _ (he j).2
    have h3 : e i < e j := e.strictMono hij
    exact h3.ne ((hzone _ (he i).2).eq_of_mem_pages (hφ _ (he i).2) (hzone _ (he j).2)
      (hφ _ (he j).2) hT hr S.radius_mem (s := max (e i) (l (e j)))
      ⟨h1.1.le.trans (le_max_left _ _), max_le h1.2.le h⟩
      ⟨le_max_right _ _, max_le (h3.trans h2.2).le (h2.1.trans h2.2).le⟩ h0
      (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) (he i).2 (he j).2)
  · have hy' : |3 / 4 - y| ≤ 4 / 5 := abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨φ', hφ', l', u', hx', hcos', hz'⟩ := S.isRadialZone x (3 / 4 - y) hy' h
    obtain ⟨a, ha, hac⟩ := hz'.exists_mem_pages hφ' (hx'.1.trans hx'.2).le h0
    have h1 := hrange (Ioo_subset_Icc_self hx) hx' hcos'
    obtain ⟨i, rfl⟩ : a ∈ range e := by
      rw [Finset.range_orderEmbOfFin, hA.coe_toFinset]
      exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, hac⟩
    obtain ⟨b, hb, hbc⟩ := (hzone _ hac).exists_mem_pages (hφ _ hac)
      ((hlu _ hac).1.trans (hlu _ hac).2).le hy'
    refine ⟨i, ?_⟩
    rwa [hz'.eq_of_mem_pages hφ' (hzone _ hac) (hφ _ hac) hT hr S.radius_mem
      (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self (hlu _ hac)) hy' (Ioo_subset_Icc_self hx')
      (Ioo_subset_Icc_self hb) h hbc]

end StraightSlide

end FurtherNotions.RelativeHandlebody.OneHandlebody

end

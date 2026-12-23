/-
A generic front and its small vertical translates.
-/
import Canon.Lemmas.Analysis.GaussLinking.VerticalTranslate
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The crossings of two closed curves, and of a cusp with its translate

The Gauss linking integral of two closed curves whose plane projections meet transversally is
`4π` times the signed count, over one period square, of the crossings at which the first is the
higher one.  Two branches which cross transversally keep exactly one crossing when one of them is
moved.  A semicubical cusp, with slope `y` increasing or decreasing through it, meets its vertical
translates by `δ` once with the smaller slope on the fixed copy when `δ` has one sign, and never
for the other sign.

## Main results

* `GaussLinking.gaussLinking_eq_finsum_over`: the crossing formula over a period square.
* `GaussLinking.exists_nhds_existsUnique_crossing`: a transversal crossing persists.
* `GaussLinking.exists_pos_cusp_translate`: a cusp and its vertical translates.
-/

open Set Filter Topology

noncomputable section

namespace GaussLinking

/-- A subset of a compact set in which every point has a neighbourhood meeting it at most once is
finite. -/
theorem finite_of_subset_compact_of_subsingleton {X : Type*} [TopologicalSpace X] {K s : Set X}
    (hK : IsCompact K) (hs : s ⊆ K) (h : ∀ p ∈ K, ∃ U ∈ 𝓝 p, (s ∩ U).Subsingleton) :
    s.Finite := by
  choose! U hU hsub using h
  obtain ⟨c, hc, hcov⟩ := hK.elim_nhds_subcover U hU
  refine (c.finite_toSet.biUnion fun p hp => (hsub p (hc p hp)).finite).subset fun x hx => ?_
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcov (hs hx))
  exact mem_iUnion₂.2 ⟨p, hp, hx, hxp⟩

/-- The map `(s, t) ↦ (f₁ s - f₂ t, g₁ s - g₂ t)` at a transversal point is strictly
differentiable with bijective derivative. -/
theorem exists_hasStrictFDerivAt_crossing {f₁ g₁ f₂ g₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ s₀ t₀ : ℝ}
    (hf₁ : HasStrictDerivAt f₁ a₁ s₀) (hg₁ : HasStrictDerivAt g₁ b₁ s₀)
    (hf₂ : HasStrictDerivAt f₂ a₂ t₀) (hg₂ : HasStrictDerivAt g₂ b₂ t₀)
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, Function.Bijective A ∧
      HasStrictFDerivAt (fun q : ℝ × ℝ => (f₁ q.1 - f₂ q.2, g₁ q.1 - g₂ q.2)) A (s₀, t₀) := by
  refine ⟨_, ?_, ((hf₁.hasStrictFDerivAt.comp (s₀, t₀) hasStrictFDerivAt_fst).sub
    (hf₂.hasStrictFDerivAt.comp (s₀, t₀) hasStrictFDerivAt_snd)).prodMk
    ((hg₁.hasStrictFDerivAt.comp (s₀, t₀) hasStrictFDerivAt_fst).sub
      (hg₂.hasStrictFDerivAt.comp (s₀, t₀) hasStrictFDerivAt_snd))⟩
  generalize hA : ContinuousLinearMap.prod (_ : ℝ × ℝ →L[ℝ] ℝ) (_ : ℝ × ℝ →L[ℝ] ℝ) = A
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨u, v⟩ h
    rw [← hA] at h
    simp [Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hu : u * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination b₂ * h1 - a₂ * h2
    have hv : v * (a₁ * b₂ - b₁ * a₂) = 0 := by linear_combination b₁ * h1 - a₁ * h2
    exact Prod.ext ((mul_eq_zero.1 hu).resolve_right hdet) ((mul_eq_zero.1 hv).resolve_right hdet)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hinj⟩

/-- A transversal crossing of two plane curves persists as exactly one crossing under a small
translation, inside any neighbourhood. -/
theorem exists_nhds_existsUnique_crossing {f₁ g₁ f₂ g₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ s₀ t₀ : ℝ}
    (hf₁ : HasStrictDerivAt f₁ a₁ s₀) (hg₁ : HasStrictDerivAt g₁ b₁ s₀)
    (hf₂ : HasStrictDerivAt f₂ a₂ t₀) (hg₂ : HasStrictDerivAt g₂ b₂ t₀)
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) (hf : f₁ s₀ = f₂ t₀) (hg : g₁ s₀ = g₂ t₀)
    {P : Set (ℝ × ℝ)} (hP : P ∈ 𝓝 (s₀, t₀)) :
    ∃ W ⊆ P, W ∈ 𝓝 (s₀, t₀) ∧
      ∀ᶠ δ in 𝓝 (0 : ℝ), ∃! q, q ∈ W ∧ f₁ q.1 = f₂ q.2 ∧ g₁ q.1 = g₂ q.2 + δ := by
  obtain ⟨A, hA, hd⟩ := exists_hasStrictFDerivAt_crossing hf₁ hg₁ hf₂ hg₂ hdet
  obtain ⟨U, hU, hinj⟩ := hd.exists_nhds_injOn hA.1
  refine ⟨U ∩ P, inter_subset_right, inter_mem hU hP, ?_⟩
  have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hA.2)
  have himg := hm ▸ image_mem_map (m := fun q : ℝ × ℝ => (f₁ q.1 - f₂ q.2, g₁ q.1 - g₂ q.2))
    (inter_mem hU hP)
  have hc : Tendsto (fun δ : ℝ => ((0 : ℝ), δ)) (𝓝 0)
      (𝓝 (f₁ s₀ - f₂ t₀, g₁ s₀ - g₂ t₀)) := by
    rw [hf, hg, sub_self, sub_self]
    exact (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hc himg] with δ ⟨q, hq, hqe⟩
  simp only [Prod.mk.injEq, sub_eq_zero] at hqe
  refine ⟨q, ⟨hq, hqe.1, by linarith [hqe.2]⟩, fun q' hq' => hinj hq'.1.1 hq.1 ?_⟩
  simp only [Prod.mk.injEq]
  exact ⟨by linarith [hq'.2.1, hqe.1], by linarith [hq'.2.2, hqe.2]⟩

/-- **The crossing formula over a period square.**  If the plane projections of two disjoint
closed curves meet only transversally, their Gauss linking integral is `4π` times the sum of the
signs of the crossings at which the first curve is the higher one. -/
theorem gaussLinking_eq_finsum_over {c₁ c₂ : ℝ → ℝ × ℝ × ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ T)
    (hp₂ : Function.Periodic c₂ T) (hne : ∀ s t, c₁ s ≠ c₂ t)
    (hdet : ∀ p, planeDistSq c₁ c₂ p = 0 → crossDet c₁ c₂ p ≠ 0) :
    {p | p ∈ Ico 0 T ×ˢ Ico 0 T ∧ planeDistSq c₁ c₂ p = 0}.Finite ∧
      gaussLinking T c₁ c₂ = 4 * Real.pi *
        ((∑ᶠ p ∈ {p | p ∈ Ico 0 T ×ˢ Ico 0 T ∧ planeDistSq c₁ c₂ p = 0 ∧
          0 < heightDiff c₁ c₂ p}, (SignType.sign (crossDet c₁ c₂ p) : ℤ) : ℤ) : ℝ) := by
  classical
  have hfin : {p | p ∈ Ico 0 T ×ˢ Ico 0 T ∧ planeDistSq c₁ c₂ p = 0}.Finite := by
    refine finite_of_subset_compact_of_subsingleton (isCompact_Icc.prod isCompact_Icc)
      (fun p hp => Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self hp.1) fun p _ => ?_
    by_cases hp : planeDistSq c₁ c₂ p = 0
    · have hs : ∀ {c : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ 2 c → ∀ u,
          HasStrictDerivAt (fun v => (c v).1) (deriv c u).1 u ∧
            HasStrictDerivAt (fun v => (c v).2.1) (deriv c u).2.1 u := fun {c} hc u => by
        have hd := (hc.contDiffAt.hasStrictDerivAt (x := u) (by norm_num)).hasStrictFDerivAt
        exact ⟨by simpa using hd.fst.hasStrictDerivAt, by simpa using hd.snd.fst.hasStrictDerivAt⟩
      obtain ⟨A, hA, hd⟩ := exists_hasStrictFDerivAt_crossing (hs h₁ p.1).1 (hs h₁ p.1).2
        (hs h₂ p.2).1 (hs h₂ p.2).2 (hdet p hp)
      obtain ⟨U, hU, hinj⟩ := hd.exists_nhds_injOn hA.1
      refine ⟨U, hU, fun q hq r hr => hinj hq.2 hr.2 ?_⟩
      obtain ⟨q1, q2⟩ := planeDistSq_eq_zero_iff.1 hq.1.2
      obtain ⟨r1, r2⟩ := planeDistSq_eq_zero_iff.1 hr.1.2
      simp [q1, q2, r1, r2]
    · refine ⟨{q | planeDistSq c₁ c₂ q ≠ 0}, ?_, fun q hq => absurd hq.1.2 hq.2⟩
      have hcont : Continuous (planeDistSq c₁ c₂) := by
        have h₁c := h₁.continuous
        have h₂c := h₂.continuous
        unfold planeDistSq
        fun_prop
      exact hcont.continuousAt.eventually_ne hp
  refine ⟨hfin, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset (ℝ × ℝ), ∀ p, p ∈ C ↔
      p ∈ Ico 0 T ×ˢ Ico 0 T ∧ planeDistSq c₁ c₂ p = 0 :=
    ⟨hfin.toFinset, fun p => by simp⟩
  -- a margin at the far sides of the square
  obtain ⟨e, he, heC⟩ : ∃ e : ℝ, 0 < e ∧ ∀ p ∈ C, p.1 < T - e ∧ p.2 < T - e := by
    have h : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ p ∈ C, p.1 < T - e ∧ p.2 < T - e := by
      refine (eventually_all_finset C).2 fun p hp => ?_
      have hlim : Tendsto (fun e : ℝ => T - e) (𝓝 0) (𝓝 T) := by
        exact ((continuous_const (y := T)).sub continuous_id).tendsto' (0 : ℝ) T (by simp)
      exact (hlim.eventually_const_lt ((hC p).1 hp).1.1.2).and
        (hlim.eventually_const_lt ((hC p).1 hp).1.2.2)
    exact ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h.filter_mono nhdsWithin_le_nhds)).exists
  have hbox : ∀ p ∈ C, p ∈ Ioo (-e) (-e + T) ×ˢ Ioo (-e) (-e + T) := fun p hp => by
    have := heC p hp
    obtain ⟨⟨⟨a, -⟩, b, -⟩, -⟩ := (hC p).1 hp
    exact ⟨⟨by linarith, by linarith [this.1]⟩, by linarith, by linarith [this.2]⟩
  have hzero : ∀ p ∈ Icc (-e) (-e + T) ×ˢ Icc (-e) (-e + T),
      planeDistSq c₁ c₂ p = 0 → p ∈ C := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ hz
    have hq : (toIcoMod hT 0 s, toIcoMod hT 0 t) ∈ C := by
      refine (hC _).2 ⟨⟨by simpa using toIcoMod_mem_Ico hT 0 s,
        by simpa using toIcoMod_mem_Ico hT 0 t⟩, ?_⟩
      rw [planeDistSq_eq_zero_iff] at hz ⊢
      simp only [toIcoMod, hp₁.sub_zsmul_eq, hp₂.sub_zsmul_eq]
      exact hz
    obtain ⟨hs', ht'⟩ := heC _ hq
    have key : ∀ u ∈ Icc (-e) (-e + T), toIcoMod hT 0 u < T - e → toIcoMod hT 0 u = u := by
      intro u hu hlt
      rcases lt_or_ge u 0 with h | h
      · exfalso
        have h1 : toIcoMod hT 0 u = u + T := by
          rw [toIcoMod_eq_iff]
          refine ⟨⟨?_, by linarith⟩, -1, by simp⟩
          have := hu.1
          have he' : e ≤ T := by
            have := (toIcoMod_mem_Ico hT 0 u).1
            linarith
          linarith
        linarith [hu.1]
      · exact (toIcoMod_eq_self hT).2 ⟨h, by simpa using (by linarith [hu.2] : u < T)⟩
    rwa [key s hs hs', key t ht ht'] at hq
  have key := gaussLinking_eq_sum_over hT h₁ h₂ hp₁ hp₂ hne (a := -e) (b := -e) hbox
    (fun p hp => ((hC p).1 hp).2) hzero fun p hp => hdet p ((hC p).1 hp).2
  have hset : {p | p ∈ Ico 0 T ×ˢ Ico 0 T ∧ planeDistSq c₁ c₂ p = 0 ∧
      0 < heightDiff c₁ c₂ p} = ↑(C.filter fun p => 0 < heightDiff c₁ c₂ p) := by
    ext p
    simp [hC, and_assoc]
  rw [key, hset, finsum_mem_coe_finset, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases SignType.sign (crossDet c₁ c₂ p) <;> simp

/-- `GaussLinking.exists_pos_cusp_translate` when `y` increases through the cusp. -/
theorem exists_pos_cusp_translate_of_strictMono {x x' y z : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (x' t) t)
    (hz : ∀ t, HasDerivAt z (y t * x' t) t) {τ r : ℝ} (hr : 0 < r) (hτ : x' τ = 0)
    (hanti : StrictAntiOn x' (Icc (τ - r) (τ + r)))
    (hy : StrictMonoOn y (Icc (τ - r) (τ + r))) :
    (∀ s ∈ Icc (τ - r) (τ + r), ∀ t ∈ Icc (τ - r) (τ + r), x s = x t → s ≠ t →
      y s ≠ y t ∧ z s ≠ z t ∧ x' s * x' t < 0 ∧ (y s < y t → z t < z s)) ∧
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃! q, q ∈ Icc (τ - r) (τ + r) ×ˢ Icc (τ - r) (τ + r) ∧
      (x q.1 = x q.2 ∧ z q.1 = z q.2 + δ) ∧ y q.1 < y q.2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hτI : τ ∈ Icc (τ - r) (τ + r) := ⟨by linarith, by linarith⟩
  have hpos : ∀ t ∈ Ico (τ - r) τ, 0 < x' t := fun t ht =>
    hτ ▸ hanti ⟨ht.1, by linarith [ht.2]⟩ hτI ht.2
  have hneg : ∀ t ∈ Ioc τ (τ + r), x' t < 0 := fun t ht =>
    hτ ▸ hanti hτI ⟨by linarith [ht.1], ht.2⟩ ht.1
  have hmono : StrictMonoOn x (Icc (τ - r) τ) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hxc.continuousOn
      (fun t _ => (hx t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        exact hpos t ⟨ht.1.le, ht.2⟩
  have hdec : StrictAntiOn x (Icc τ (τ + r)) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hxc.continuousOn
      (fun t _ => (hx t).hasDerivWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        exact hneg t ⟨ht.1, ht.2.le⟩
  -- the mean value of the slope over an arc
  have hmvt : ∀ a b, a < b → (∀ c ∈ Ioo a b, x' c ≠ 0) →
      ∃ c ∈ Ioo a b, z b - z a = y c * (x b - x a) := fun a b hab hne => by
    obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope z (fun t => y t * x' t) hab
      hzc.continuousOn (fun t _ => hz t) x x' hxc.continuousOn fun t _ => hx t
    exact ⟨c, hc, mul_right_cancel₀ (hne c hc) (by linear_combination -h)⟩
  -- the difference of heights decreases towards the cusp
  have hgap : ∀ {s s' t t'}, τ - r ≤ s → s < s' → s' ≤ τ → τ ≤ t' → t' < t → t ≤ τ + r →
      x s = x t → x s' = x t' → z s' - z t' < z s - z t := by
    intro s s' t t' h1 h2 h3 h4 h5 h6 e e'
    obtain ⟨c, hc, hzs⟩ := hmvt s s' h2 fun c hc =>
      (hpos c ⟨by linarith [hc.1], by linarith [hc.2]⟩).ne'
    obtain ⟨d, hd, hzt⟩ := hmvt t' t h5 fun c hc =>
      (hneg c ⟨by linarith [hc.1], by linarith [hc.2]⟩).ne
    have hΔ : 0 < x s' - x s :=
      sub_pos.2 (hmono ⟨h1, by linarith⟩ ⟨by linarith, h3⟩ h2)
    have hcd : y c < y d := hy ⟨by linarith [hc.1], by linarith [hc.2]⟩
      ⟨by linarith [hd.1], by linarith [hd.2]⟩ (by linarith [hc.2, hd.1])
    rw [← e, ← e'] at hzt
    nlinarith [mul_pos hΔ (sub_pos.2 hcd)]
  have horder : ∀ {s t}, s ∈ Icc (τ - r) (τ + r) → t ∈ Icc (τ - r) (τ + r) → x s = x t →
      s < t → s < τ ∧ τ < t := by
    intro s t hs ht e hlt
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · exact (hdec ⟨h, hs.2⟩ ⟨by linarith, ht.2⟩ hlt).ne' e
    · exact (hmono ⟨hs.1, by linarith⟩ ⟨ht.1, h⟩ hlt).ne e
  have hpair : ∀ {s t}, s ∈ Icc (τ - r) (τ + r) → t ∈ Icc (τ - r) (τ + r) → x s = x t →
      s < t → z t < z s ∧ y s < y t ∧ x' s * x' t < 0 := by
    intro s t hs ht e hlt
    obtain ⟨h1, h2⟩ := horder hs ht e hlt
    have := hgap hs.1 h1 le_rfl le_rfl h2 ht.2 e rfl
    exact ⟨by linarith, hy hs ht hlt,
      mul_neg_of_pos_of_neg (hpos s ⟨hs.1, h1⟩) (hneg t ⟨h2, ht.2⟩)⟩
  refine ⟨fun s hs t ht e hne => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨h1, h2, h3⟩ := hpair hs ht e h
      exact ⟨h2.ne, h1.ne', h3, fun _ => h1⟩
    · obtain ⟨h1, h2, h3⟩ := hpair ht hs e.symm h
      exact ⟨h2.ne', h1.ne, by rwa [mul_comm], fun h' => absurd h' h2.asymm⟩
  -- a starting point whose partner exists
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s₁ ∈ Ico (τ - r) τ, x (τ + r) ≤ x s₁ := by
    have hlt : x (τ + r) < x τ := hdec ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    have he : ∀ᶠ s in 𝓝[<] τ, s ∈ Ico (τ - r) τ ∧ x (τ + r) < x s := by
      refine Filter.Eventually.and (Ico_mem_nhdsLT (show τ - r < τ by linarith)) ?_
      exact (hxc.continuousAt.eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, h⟩ := he.exists
    exact ⟨s, hs, h.le⟩
  -- the partner depends continuously on the parameter
  have hsurj : ∀ s ∈ Icc s₁ τ, x s ∈ x '' Icc τ (τ + r) := fun s hs =>
    intermediate_value_Icc' (by linarith) hxc.continuousOn
      ⟨hs₁'.trans (hmono.monotoneOn ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₁.1.trans hs.1, hs.2⟩ hs.1),
        hmono.monotoneOn ⟨hs₁.1.trans hs.1, hs.2⟩ ⟨by linarith, le_rfl⟩ hs.2⟩
  let ψ : ℝ → ℝ := fun v => Function.invFunOn x (Icc τ (τ + r)) v
  have hψ : ∀ v ∈ x '' Icc τ (τ + r), ψ v ∈ Icc τ (τ + r) ∧ x (ψ v) = v := fun v hv =>
    ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have hψc : ContinuousOn ψ (x '' Icc τ (τ + r)) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨x '' (C ∩ Icc τ (τ + r)),
      ((isCompact_Icc.inter_left hC).image hxc).isClosed, ?_⟩
    ext v
    constructor
    · rintro ⟨hvC, hv⟩
      exact ⟨⟨ψ v, ⟨hvC, (hψ v hv).1⟩, (hψ v hv).2⟩, hv⟩
    · rintro ⟨⟨t, ⟨htC, ht⟩, rfl⟩, hv⟩
      exact ⟨by rwa [mem_preimage, hdec.injOn (hψ _ hv).1 ht (hψ _ hv).2], hv⟩
  have hDc : ContinuousOn (fun s => z s - z (ψ (x s))) (Icc s₁ τ) :=
    hzc.continuousOn.sub (hzc.comp_continuousOn (hψc.comp hxc.continuousOn hsurj))
  have hDτ : z τ - z (ψ (x τ)) = 0 := by
    have h := hψ (x τ) (hsurj τ ⟨hs₁.2.le, le_rfl⟩)
    rw [hdec.injOn h.1 ⟨le_rfl, by linarith⟩ h.2, sub_self]
  refine ⟨z s₁ - z (ψ (x s₁)), ?_, fun δ hδ => ?_⟩
  · have h := hψ (x s₁) (hsurj s₁ ⟨le_rfl, hs₁.2.le⟩)
    have := (hpair ⟨hs₁.1, by linarith [hs₁.2]⟩ ⟨by linarith [h.1.1], h.1.2⟩ h.2.symm
      (by linarith [hs₁.2, h.1.1])).1
    linarith
  obtain ⟨s, hs, hsD⟩ := intermediate_value_Ioo' hs₁.2.le hDc (by rwa [hDτ])
  obtain ⟨hsI, hsx⟩ := hψ (x s) (hsurj s (Ioo_subset_Icc_self hs))
  have hmem : s ∈ Icc (τ - r) (τ + r) ∧ ψ (x s) ∈ Icc (τ - r) (τ + r) :=
    ⟨⟨by linarith [hs.1, hs₁.1], by linarith [hs.2]⟩, by linarith [hsI.1], hsI.2⟩
  refine ⟨(s, ψ (x s)), ⟨hmem, ⟨hsx.symm, by linarith⟩,
    (hpair hmem.1 hmem.2 hsx.symm (by linarith [hs.2, hsI.1])).2.1⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, ⟨hab, hd⟩, hlt⟩
  have hab' : a < b := (hy.lt_iff_lt ha hb).1 hlt
  obtain ⟨ha', hb'⟩ := horder ha hb hab hab'
  have hψs : τ < ψ (x s) := (horder hmem.1 hmem.2 hsx.symm (by linarith [hs.2, hsI.1])).2
  rcases lt_trichotomy a s with h | h | h
  · exfalso
    have hb2 : ψ (x s) < b := by
      refine (hdec.lt_iff_gt ⟨hb'.le, hb.2⟩ hsI).1 ?_
      rw [hsx, ← hab]
      exact hmono ⟨ha.1, ha'.le⟩ ⟨hmem.1.1, hs.2.le⟩ h
    have := hgap ha.1 h hs.2.le hψs.le hb2 hb.2 hab hsx.symm
    linarith
  · subst h
    exact Prod.ext rfl (hdec.injOn ⟨hb'.le, hb.2⟩ hsI (hab.symm.trans hsx.symm))
  · exfalso
    have hb2 : b < ψ (x s) := by
      refine (hdec.lt_iff_gt hsI ⟨hb'.le, hb.2⟩).1 ?_
      rw [hsx, ← hab]
      exact hmono ⟨hmem.1.1, hs.2.le⟩ ⟨ha.1, ha'.le⟩ h
    have := hgap hmem.1.1 h ha'.le hb'.le hb2 hsI.2 hsx.symm hab
    linarith

section Cusp

variable {x x' y z : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x' t) t)
  (hz : ∀ t, HasDerivAt z (y t * x' t) t) {τ r : ℝ} (hr : 0 < r) (hτ : x' τ = 0)
  (hanti : StrictAntiOn x' (Icc (τ - r) (τ + r)))
  (hy : StrictMonoOn y (Icc (τ - r) (τ + r)) ∨ StrictAntiOn y (Icc (τ - r) (τ + r)))

include hx hz hr hτ hanti hy

/-- Near a semicubical cusp at a maximum of `x`, two parameters with the same `x` and with `y`
smaller at the first have `z` greater at the first, move oppositely in `x`, and are the only such
pair with their difference of `z`; every small positive difference occurs. -/
theorem exists_pos_cusp_translate :
    (∀ s ∈ Icc (τ - r) (τ + r), ∀ t ∈ Icc (τ - r) (τ + r), x s = x t → s ≠ t →
      y s ≠ y t ∧ z s ≠ z t ∧ x' s * x' t < 0 ∧ (y s < y t → z t < z s)) ∧
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∃! q, q ∈ Icc (τ - r) (τ + r) ×ˢ Icc (τ - r) (τ + r) ∧
      (x q.1 = x q.2 ∧ z q.1 = z q.2 + δ) ∧ y q.1 < y q.2 := by
  rcases hy with hy | hy
  · exact exists_pos_cusp_translate_of_strictMono hx hz hr hτ hanti hy
  · -- run the curve backwards
    obtain ⟨h1, δ₀, hδ₀, h2⟩ := exists_pos_cusp_translate_of_strictMono
      (x := fun t => x (-t)) (x' := fun t => -x' (-t)) (y := fun t => y (-t))
      (z := fun t => z (-t)) (τ := -τ)
      (fun t => by simpa [Function.comp_def] using (hx (-t)).comp t (hasDerivAt_neg t))
      (fun t => by simpa [Function.comp_def] using (hz (-t)).comp t (hasDerivAt_neg t)) hr
      (by simpa using hτ)
      (fun a ha b hb hab => by
        have := hanti (a := -b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
          (b := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)
        simpa using this)
      (fun a ha b hb hab => hy (a := -b) ⟨by linarith [hb.2], by linarith [hb.1]⟩
          (b := -a) ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith))
    refine ⟨fun s hs t ht hst hne => ?_, δ₀, hδ₀, fun δ hδ => ?_⟩
    · simpa using h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using hst) (by simpa using hne)
    · obtain ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab, hlt⟩, huniq⟩ := h2 δ hδ
      refine ⟨(-a, -b), ⟨⟨⟨by linarith [ha.2], by linarith [ha.1]⟩,
        by linarith [hb.2], by linarith [hb.1]⟩, hab, hlt⟩, ?_⟩
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hst, hlt'⟩
      have := huniq (-s, -t) ⟨⟨⟨by linarith [hs.2], by linarith [hs.1]⟩,
        by linarith [ht.2], by linarith [ht.1]⟩, by simpa using hst, by simpa using hlt'⟩
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

end Cusp

end GaussLinking

end

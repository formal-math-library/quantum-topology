/-
A circle of a surface and the circle which is slid over another one, with one parameter.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ArcParameter
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameCircles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlidePlace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The strand of a slide

A circle which runs along the line `x = 2` in the ring of a slide, and the circle after the slide,
are given parameters which agree off the strand in the ring. On the strand both are read at one
height.

## Main results

* `exists_slidStrand`: the two parameters.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

/-- A function with a positive derivative on an interval has an inverse with a positive
derivative. -/
theorem exists_inverse_of_deriv_pos {s : ℝ → ℝ} {a b : ℝ}
    (hs : ∀ r ∈ Ioo a b, ContDiffAt ℝ ∞ s r ∧ 0 < deriv s r) :
    StrictMonoOn s (Ioo a b) ∧ IsOpen (s '' Ioo a b) ∧ ∃ y : ℝ → ℝ, ∀ r ∈ Ioo a b,
      y (s r) = r ∧ ContDiffAt ℝ ∞ y (s r) ∧ 0 < deriv y (s r) := by
  have hm : StrictMonoOn s (Ioo a b) := strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (fun r hr => (hs r hr).1.continuousAt.continuousWithinAt)
    fun r hr => (hs r (interior_subset hr)).2
  refine ⟨hm, isOpen_iff_mem_nhds.2 ?_, invFunOn s (Ioo a b), fun r hr => ?_⟩
  · rintro - ⟨r, hr, rfl⟩
    rw [← ((hs r hr).1.hasStrictDerivAt (by simp)).map_nhds_eq (hs r hr).2.ne']
    exact image_mem_map (isOpen_Ioo.mem_nhds hr)
  have hr' : invFunOn s (Ioo a b) (s r) = r := hm.injOn.leftInvOn_invFunOn hr
  have hd : ContDiffAt ℝ ∞ (invFunOn s (Ioo a b)) (s r) := by
    refine contMDiffAt_iff_contDiffAt.1 (isLocalDiffeomorphAt_invFunOn isOpen_Ioo hm.injOn hr
      (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        ?_ ?_)).contMDiffAt
    · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using (hs x hx).1.contMDiffAt
    · rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
      show Bijective fun x : ℝ => x * deriv s r
      exact ⟨fun x x' e => mul_right_cancel₀ (hs r hr).2.ne' e,
        fun y => ⟨y / deriv s r, div_mul_cancel₀ y (hs r hr).2.ne'⟩⟩
  refine ⟨hr', hd, pos_of_mul_pos_left (b := deriv s r) ?_ (hs r hr).2.le⟩
  have h1 : deriv (invFunOn s (Ioo a b) ∘ s) r = 1 := by
    rw [EventuallyEq.deriv_eq (f := id), deriv_id]
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hm.injOn.leftInvOn_invFunOn hx
  rw [← deriv_comp r (hd.differentiableAt (by simp)) ((hs r hr).1.differentiableAt (by simp)), h1]
  exact one_pos

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The middle part of the line is in the ring. -/
theorem two_mem_slideRing {y : ℝ} (hy : |y| ≤ 5) : (⟨2, y⟩ : ℂ) ∈ slideRing := by
  have h1 := Complex.abs_re_le_norm ⟨2, y⟩
  have h2 := Complex.norm_le_abs_re_add_abs_im ⟨2, y⟩
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- A point of the slid line is in the ring exactly when the point of the line at its height is. -/
theorem slideProfile_mem_slideRing_iff {y : ℝ} :
    (⟨slideProfile y, y⟩ : ℂ) ∈ slideRing ↔ (⟨2, y⟩ : ℂ) ∈ slideRing := by
  rcases le_or_gt 3 |y| with h | h
  · rw [slideProfile_of_ge h]
  · have h1 := slideProfile_mem y
    have h2 := Complex.norm_le_abs_re_add_abs_im ⟨slideProfile y, y⟩
    have h3 : |slideProfile y| ≤ 2 := abs_le.2 h1
    simp only at h2
    exact iff_of_true ⟨by linarith [two_le_norm_slideProfile y], by linarith⟩
      (two_mem_slideRing (by linarith))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve in a plane chart of a surface along which the height falls is smooth and has a non-zero
velocity. -/
theorem contMDiffAt_of_height {κ : ℂ → M} {u y : ℝ → ℝ} {τ : ℝ}
    (hκ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ ⟨u τ, -y τ⟩ ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ ⟨u τ, -y τ⟩))
    (hu : ContDiffAt ℝ ∞ u τ) (hy : ContDiffAt ℝ ∞ y τ) (hy' : 0 < deriv y τ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => κ ⟨u s, -y s⟩) τ ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => κ ⟨u s, -y s⟩) τ (1 : ℝ) ≠ 0 := by
  set w : ℝ → ℂ := fun s => ⟨u s, -y s⟩
  have hw : ContDiffAt ℝ ∞ w τ :=
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp τ
      (hu.prodMk hy.neg)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => Complex.ext (by simp [w]) (by simp [w]))
  refine ⟨hκ.1.comp τ hw.contMDiffAt, fun h0 => hy'.ne' ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (κ ∘ w) τ (1 : ℝ) = 0 := h0
  rw [mfderiv_comp τ (hκ.1.mdifferentiableAt (by simp))
    (hw.contMDiffAt.mdifferentiableAt (by simp))] at hd
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) w τ (1 : ℝ) = (0 : ℂ) := hκ.2 (hd.trans (map_zero _).symm)
  rw [mfderiv_eq_fderiv] at h1
  have h2 : HasDerivAt (fun s => -y s) (Complex.imCLM (deriv w τ)) τ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hw.differentiableAt (by simp)).hasDerivAt
  have h3 : deriv w τ = 0 := h1
  rw [h3, map_zero] at h2
  rw [← neg_eq_zero, ← h2.deriv]
  exact (deriv.fun_neg).symm

/-- A circle with an arc along the line in the ring, run upwards or downwards. -/
theorem exists_strandParameter {κ : ℂ → M}
    (hκ : ∀ v ∈ slideRing, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ v ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ v)) (hinj : InjOn κ slideRing)
    {c : Circle → M} (hc : IsBasedCircle (𝓡 3) c)
    (hline : κ '' {v ∈ slideRing | v.re = 2} ⊆ range c) (h1 : c 1 = κ ⟨2, 5⟩) :
    ∃ (b : Circle → M) (s : ℝ → ℝ), IsBasedCircle (𝓡 3) b ∧ range b = range c ∧ b 1 = c 1 ∧
      ∀ r ∈ Ioo (-5 : ℝ) 5, s r ∈ Ioo 0 (2 * π) ∧ b (Circle.exp (s r)) = κ ⟨2, -r⟩ ∧
        ContDiffAt ℝ ∞ s r ∧ 0 < deriv s r := by
  have hmem : ∀ r ∈ Ioo (-5 : ℝ) 5, (⟨2, -r⟩ : ℂ) ∈ slideRing := fun r hr =>
    two_mem_slideRing ((abs_neg r).trans_le (abs_le.2 ⟨hr.1.le, hr.2.le⟩))
  have hδ : ∀ r ∈ Ioo (-5 : ℝ) 5, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r : ℝ => κ ⟨2, -r⟩) r ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r : ℝ => κ ⟨2, -r⟩) r (1 : ℝ) ≠ 0 ∧ κ ⟨2, -r⟩ ∈ range c ∧
        κ ⟨2, -r⟩ ≠ c 1 := fun r hr => by
    obtain ⟨a1, a2⟩ := contMDiffAt_of_height (u := fun _ => 2) (y := id) (hκ _ (hmem r hr))
      contDiffAt_const contDiffAt_id (by simp)
    refine ⟨a1, a2, hline ⟨_, ⟨hmem r hr, rfl⟩, rfl⟩, fun e => hr.1.ne' ?_⟩
    have := congrArg Complex.im (hinj (hmem r hr) (two_mem_slideRing (by norm_num)) (e.trans h1))
    simp only at this
    linarith
  obtain ⟨s, ε, rfl | rfl, hs⟩ := hc.exists_arcParameter (by norm_num) hδ fun r hr r' hr' e => by
    simpa using congrArg Complex.im (hinj (hmem r hr) (hmem r' hr') e)
  · exact ⟨c, s, hc, rfl, rfl, fun r hr => by simpa using hs r hr⟩
  · refine ⟨fun z => c z⁻¹, fun r => 2 * π - s r, hc.inv,
      (Equiv.inv Circle).surjective.range_comp c, by simp, fun r hr => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hs r hr
    refine ⟨⟨by linarith [a1.2], by linarith [a1.1]⟩, ?_, contDiffAt_const.sub a3, ?_⟩
    · simpa only [Manifold3.circle_exp_two_pi_sub, inv_inv] using a2
    · rw [deriv_const_sub]
      linarith

/-- **The strand of a slide.** A circle which meets the ring of a slide in the line, and the circle
after the slide, have parameters which agree off the strand. On the strand both are given by one
height, which falls. -/
theorem exists_slidStrand [T2Space M] {κ : ℂ → M}
    (hκ : ∀ v ∈ slideRing, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ κ v ∧
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) κ v)) (hinj : InjOn κ slideRing)
    {c : Circle → M} (hc : IsBasedCircle (𝓡 3) c)
    (hline : range c ∩ κ '' slideRing = κ '' {v ∈ slideRing | v.re = 2}) (h1 : c 1 = κ ⟨2, 5⟩) :
    ∃ (b γ : Circle → M) (y : ℝ → ℝ) (τ₀ τ₁ : ℝ), IsBasedCircle (𝓡 3) b ∧ IsBasedCircle (𝓡 3) γ ∧
      range b = range c ∧ b 1 = c 1 ∧ range γ = (range c \ κ '' {v ∈ slideRing | v.re = 2}) ∪
        κ '' {v ∈ slideRing | v.re = slideProfile v.im} ∧
      0 < τ₀ ∧ τ₀ < τ₁ ∧ τ₁ < 2 * π ∧ y τ₀ = -4 ∧ y τ₁ = 4 ∧
      (∀ τ ∈ Icc τ₀ τ₁, ContDiffAt ℝ ∞ y τ ∧ 0 < deriv y τ) ∧
      (∀ᶠ τ in 𝓝ˢ (Icc τ₀ τ₁), b (Circle.exp τ) = κ ⟨2, -y τ⟩ ∧
        γ (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩) ∧
      ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ →
        (fun s : ℝ => γ (Circle.exp s)) =ᶠ[𝓝 τ] fun s => b (Circle.exp s) := by
  obtain ⟨b, s, hb, hr, hb1, hs⟩ :=
    exists_strandParameter hκ hinj hc (hline ▸ inter_subset_left) h1
  obtain ⟨hm, hJ, y, hy⟩ := exists_inverse_of_deriv_pos fun r hr => (hs r hr).2.2
  have hmem : ∀ r ∈ Ioo (-5 : ℝ) 5, (⟨2, -r⟩ : ℂ) ∈ slideRing := fun r hr =>
    two_mem_slideRing ((abs_neg r).trans_le (abs_le.2 ⟨hr.1.le, hr.2.le⟩))
  -- the slid circle
  set γ : Circle → M := fun z =>
    implantOn κ slideRing (fun v => ⟨slideProfile v.im, v.im⟩) (b z) with hγ
  have hγ0 : ∀ z, b z ∉ κ '' slideRing → γ z = b z := fun z hz => implantOn_of_notMem _ hz
  have hγ1 : ∀ z, ∀ v ∈ slideRing, b z = κ v →
      v.re = 2 ∧ γ z = κ ⟨slideProfile v.im, v.im⟩ := fun z v hv e => by
    obtain ⟨w, hw, hwv⟩ : κ v ∈ κ '' {v ∈ slideRing | v.re = 2} :=
      hline ▸ ⟨hr ▸ e ▸ mem_range_self z, mem_image_of_mem κ hv⟩
    refine ⟨hinj hw.1 hv hwv ▸ hw.2, ?_⟩
    simp only [hγ, e]
    exact implantOn_apply hinj _ hv
  have hγs : ∀ r ∈ Ioo (-5 : ℝ) 5, γ (Circle.exp (s r)) = κ ⟨slideProfile r, -r⟩ := fun r hr => by
    rw [(hγ1 _ _ (hmem r hr) (hs r hr).2.1).2, slideProfile_neg]
  have h35 : ∀ {r : ℝ}, r ∈ Icc (-3 : ℝ) 3 → r ∈ Ioo (-5 : ℝ) 5 := fun {r} hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set K : Set Circle := (fun r => Circle.exp (s r)) '' Icc (-3) 3
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn fun r hr =>
    (Circle.exp.continuous.continuousAt.comp (hs r (h35 hr)).2.2.1.continuousAt).continuousWithinAt
  have hoff : ∀ z ∉ K, γ z = b z := fun z hz => by
    by_cases h : b z ∈ κ '' slideRing
    · obtain ⟨v, hv, hvz⟩ := h
      obtain ⟨h2, h3⟩ := hγ1 z v hv hvz.symm
      rcases le_or_gt 3 |v.im| with h4 | h4
      · rw [h3, slideProfile_of_ge h4, ← h2, ← hvz]
      · have h5 : -v.im ∈ Icc (-3 : ℝ) 3 := abs_le.1 ((abs_neg _).trans_le h4.le)
        refine absurd ⟨-v.im, h5, hb.isEmbedding.injective ?_⟩ hz
        rw [(hs _ (h35 h5)).2.1, ← hvz, neg_neg, ← h2]
    · exact hγ0 z h
  have hne : ∀ τ : ℝ, Circle.exp τ ∉ K →
      (fun s : ℝ => γ (Circle.exp s)) =ᶠ[𝓝 τ] fun s => b (Circle.exp s) := fun τ hτ => by
    filter_upwards [(hK.isClosed.isOpen_compl.preimage Circle.exp.continuous).mem_nhds hτ]
      with t ht using hoff _ ht
  have hin : ∀ r ∈ Ioo (-5 : ℝ) 5, ∀ᶠ τ in 𝓝 (s r), b (Circle.exp τ) = κ ⟨2, -y τ⟩ ∧
      γ (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩ := fun r hr => by
    filter_upwards [hJ.mem_nhds (mem_image_of_mem s hr)]
    rintro - ⟨r', hr', rfl⟩
    rw [(hy r' hr').1]
    exact ⟨(hs r' hr').2.1, hγs r' hr'⟩
  have hsm : ∀ r ∈ Ioo (-5 : ℝ) 5,
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => γ (Circle.exp t)) (s r) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => γ (Circle.exp t)) (s r) (1 : ℝ) ≠ 0 := fun r hr => by
    have e : (fun t : ℝ => γ (Circle.exp t)) =ᶠ[𝓝 (s r)]
      fun t => κ ⟨slideProfile (y t), -y t⟩ := (hin r hr).mono fun _ h => h.2
    have h2 : (⟨slideProfile (y (s r)), -y (s r)⟩ : ℂ) ∈ slideRing := by
      rw [(hy r hr).1, ← slideProfile_neg, slideProfile_mem_slideRing_iff]
      exact hmem r hr
    obtain ⟨a1, a2⟩ := contMDiffAt_of_height (u := slideProfile ∘ y) (hκ _ h2)
      (contDiff_slideProfile.contDiffAt.comp _ (hy r hr).2.1) (hy r hr).2.1 (hy r hr).2.2
    exact ⟨a1.congr_of_eventuallyEq e, by rw [e.mfderiv_eq]; exact a2⟩
  have heq : ∀ τ ∈ Icc 0 (2 * π), ∀ r ∈ Ioo (-5 : ℝ) 5, Circle.exp τ = Circle.exp (s r) →
      τ = s r := fun τ hτ r hr e => by
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 e
    have h1 := (hs r hr).1
    have h4 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [hτ.2, h1.1])
      (by positivity)
    have h5 : (-1 : ℝ) < m := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith [hτ.1, h1.2])
      (by positivity)
    have h6 : m < 1 := by exact_mod_cast h4
    have h7 : -1 < m := by exact_mod_cast h5
    obtain rfl : m = 0 := by omega
    simpa using hm'
  have hγc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => γ (Circle.exp t) := fun τ => by
    by_cases hτ : Circle.exp τ ∈ K
    · obtain ⟨r, hr, e⟩ := hτ
      obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 e
      have hp : (fun t : ℝ => γ (Circle.exp t)) =
          (fun t : ℝ => γ (Circle.exp t)) ∘ fun t => t + m * (2 * π) := by
        funext t
        exact congrArg γ (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)
      rw [hp]
      exact ContMDiffAt.comp τ (hm' ▸ (hsm r (h35 hr)).1)
        (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
    · exact hb.contMDiff.contMDiffAt.congr_of_eventuallyEq (hne τ hτ)
  have hpush : ∀ {v : ℂ}, v ∈ slideRing → v.re = 2 →
      (⟨slideProfile v.im, v.im⟩ : ℂ) ∈ slideRing := fun {v} hv h =>
    slideProfile_mem_slideRing_iff.2 (by rw [← h]; exact hv)
  have hγi : Injective γ := fun z z' e => by
    by_cases h : b z ∈ κ '' slideRing <;> by_cases h' : b z' ∈ κ '' slideRing
    · obtain ⟨v, hv, e1⟩ := h
      obtain ⟨v', hv', e2⟩ := h'
      obtain ⟨a1, a2⟩ := hγ1 z v hv e1.symm
      obtain ⟨b1, b2⟩ := hγ1 z' v' hv' e2.symm
      have := hinj (hpush hv a1) (hpush hv' b1) (a2.symm.trans (e.trans b2))
      refine hb.isEmbedding.injective (e1.symm.trans ((congrArg κ ?_).trans e2))
      exact Complex.ext (a1.trans b1.symm) (congrArg Complex.im this :)
    · obtain ⟨v, hv, e1⟩ := h
      obtain ⟨a1, a2⟩ := hγ1 z v hv e1.symm
      exact absurd ⟨_, hpush hv a1, a2.symm.trans (e.trans (hγ0 z' h'))⟩ h'
    · obtain ⟨v, hv, e1⟩ := h'
      obtain ⟨a1, a2⟩ := hγ1 z' v hv e1.symm
      exact absurd ⟨_, hpush hv a1, a2.symm.trans (e.symm.trans (hγ0 z h))⟩ h
    · exact hb.isEmbedding.injective (by rw [← hγ0 z h, ← hγ0 z' h', e])
  have hγt : Continuous γ := (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).continuous_iff.2 hγc.continuous
  have hvel : ∀ τ ∈ Ioo 0 (2 * π),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => γ (Circle.exp s)) τ (1 : ℝ) ≠ 0 := fun τ hτ => by
    by_cases h : Circle.exp τ ∈ K
    · obtain ⟨r, hr, e⟩ := h
      rw [heq τ ⟨hτ.1.le, hτ.2.le⟩ r (h35 hr) e.symm]
      exact (hsm r (h35 hr)).2
    · rw [(hne τ h).mfderiv_eq]
      exact hb.velocity_ne_zero τ hτ
  have hrange : range γ = (range c \ κ '' {v ∈ slideRing | v.re = 2}) ∪
      κ '' {v ∈ slideRing | v.re = slideProfile v.im} := by
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro - ⟨z, rfl⟩
      by_cases h : b z ∈ κ '' slideRing
      · obtain ⟨v, hv, e⟩ := h
        obtain ⟨a1, a2⟩ := hγ1 z v hv e.symm
        exact .inr ⟨_, ⟨hpush hv a1, rfl⟩, a2.symm⟩
      · rw [hγ0 z h]
        exact .inl ⟨hr ▸ mem_range_self z, fun h' => h (image_mono (sep_subset _ _) h')⟩
    · rintro x ⟨hx, hx'⟩
      obtain ⟨z, rfl⟩ := hr.ge hx
      exact ⟨z, hγ0 z fun h => hx' (hline ▸ ⟨hx, h⟩)⟩
    · rintro - ⟨v, ⟨hv, hv'⟩, rfl⟩
      have h2 : (⟨2, v.im⟩ : ℂ) ∈ slideRing :=
        slideProfile_mem_slideRing_iff.1 (by rw [← hv']; exact hv)
      obtain ⟨z, hz⟩ : κ ⟨2, v.im⟩ ∈ range b := hr ▸ (hline.ge ⟨_, ⟨h2, rfl⟩, rfl⟩).1
      exact ⟨z, by rw [(hγ1 z _ h2 hz).2, ← hv']⟩
  have h4 : (4 : ℝ) ∈ Ioo (-5 : ℝ) 5 := by norm_num
  have h4' : (-4 : ℝ) ∈ Ioo (-5 : ℝ) 5 := by norm_num
  have h45 : Icc (-4 : ℝ) 4 ⊆ Ioo (-5) 5 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hsub : Icc (s (-4)) (s 4) ⊆ s '' Ioo (-5) 5 :=
    (intermediate_value_Icc (by norm_num)
      fun r hr => (hs r (h45 hr)).2.2.1.continuousAt.continuousWithinAt).trans (image_mono h45)
  refine ⟨b, γ, y, s (-4), s 4, hb, ⟨(hγt.isClosedEmbedding hγi).isEmbedding, hγc, hvel⟩, hr, hb1,
    hrange, (hs _ h4').1.1, hm h4' h4 (by norm_num), (hs _ h4).1.2, (hy _ h4').1, (hy _ h4).1,
    fun τ hτ => ?_, eventually_nhdsSet_iff_forall.2 fun τ hτ => ?_, fun τ hτ hτ' => hne τ ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hsub hτ
    exact (hy r hr).2
  · obtain ⟨r, hr, rfl⟩ := hsub hτ
    exact hin r hr
  · rintro ⟨r, hr, e⟩
    obtain rfl := heq τ hτ r (h35 hr) e.symm
    exact hτ' ⟨hm h4' (h35 hr) (by linarith [hr.1]), hm (h35 hr) h4 (by linarith [hr.2])⟩

end FurtherProofs.KuperbergFramed

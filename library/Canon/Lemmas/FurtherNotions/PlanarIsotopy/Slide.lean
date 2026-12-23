/-
Slides of the plane.
-/
import Canon.Lemmas.PlaneIsotopy.Bijective
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Order.Fin.Basic

/-!
# Slides of the plane

Diffeomorphisms of the plane that move every point along its horizontal line, and their images in
polar coordinates.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsSlide`: the first coordinate of a slide.
* `FurtherNotions.PlanarIsotopy.Matches`: a slide matches two sets at a height.
* `FurtherNotions.PlanarIsotopy.polar`: polar coordinates, with angles measured clockwise from the top.

## Main results

* `FurtherNotions.PlanarIsotopy.exists_isOrientedDiffeo_of_bijective`: smooth bijections with positive
  Jacobian determinant are diffeomorphisms.
* `FurtherNotions.PlanarIsotopy.exists_increasing_germs`: an increasing function with given germs.
* `FurtherNotions.PlanarIsotopy.IsSlide.exists_isOrientedDiffeo`: the diffeomorphism of a slide.
* `FurtherNotions.PlanarIsotopy.exists_isSlide_germs`: a slide with given germs at points of one height.
* `FurtherNotions.PlanarIsotopy.IsSlide.mix`, `FurtherNotions.PlanarIsotopy.matches_mix`: convex
  combinations.
* `FurtherNotions.PlanarIsotopy.exists_isSlide_of_ends`: the glued slide.
* `FurtherNotions.PlanarIsotopy.IsSlide.exists_polar`: the diffeomorphism given by a slide.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Slides of the plane

A slide moves every point of the plane along its horizontal line, increasingly on each line, and
moves no point far from the imaginary axis. It is a diffeomorphism. -/

section Slide

open PlanarAlgebra

/-- The determinant of a real linear map of the complex plane. -/
theorem det_complex (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]

/-- A smooth bijection of the plane with positive Jacobian determinant is an orientation-preserving
diffeomorphism. -/
theorem exists_isOrientedDiffeo_of_bijective {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hb : Function.Bijective f) (hd : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ ∀ z, φ z = f z := by
  have hder : ∀ z, ∃ f' : ℂ ≃L[ℝ] ℂ, HasFDerivAt f (f' : ℂ →L[ℝ] ℂ) z := fun z => by
    refine ⟨(LinearMap.equivOfDetNeZero _ (hd z).ne').toContinuousLinearEquiv, ?_⟩
    refine ((hf.differentiable (by simp)) z).hasFDerivAt.congr_fderiv ?_
    ext
    rfl
  have hs := PlaneIsotopy.contDiff_symm_of_bijective hf hb hder
  exact ⟨⟨Equiv.ofBijective f hb, hf.continuous, hs.continuous⟩, ⟨hf, hs, hd⟩, fun z => rfl⟩

/-! #### Increasing functions -/

/-- An increasing diffeomorphism of the line with given germs at finitely many points, which moves
no point outside an interval. -/
theorem exists_increasing_germs {p q : ℝ} (hpq : p < q) (A : Finset ℝ) (m : ℝ → ℝ → ℝ)
    (hA : ∀ a ∈ A, p < a ∧ a < q) (hm : ∀ a ∈ A, ContDiff ℝ ∞ (m a))
    (hm' : ∀ a ∈ A, ∀ x, 0 < deriv (m a) x) (hmA : ∀ a ∈ A, p < m a a ∧ m a a < q)
    (hmono : StrictMonoOn (fun a => m a a) A) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x, x ≤ p → f x = x) ∧
      (∀ x, q ≤ x → f x = x) ∧ ∀ a ∈ A, ∀ᶠ x in 𝓝 a, f x = m a x := by
  -- a function with the right germs which is the identity on the left
  have key : ∀ B : Finset ℝ, B ⊆ A → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
      (∀ x, x ≤ p → f x = x) ∧ ∀ a ∈ B, ∀ᶠ x in 𝓝 a, f x = m a x := by
    intro B
    induction B using Finset.induction_on_max with
    | empty => exact fun _ => ⟨id, contDiff_id, fun x => by simp, fun x _ => rfl, by simp⟩
    | insert a s has ih =>
      intro hsub
      obtain ⟨f, hf, hf', hfp, hfs⟩ := ih fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have haA : a ∈ A := hsub (Finset.mem_insert_self a s)
      obtain ⟨b₀, hb₀, hmax⟩ := (insert p s).exists_max_image id (Finset.insert_nonempty p s)
      have hb₀a : b₀ < a ∧ f b₀ < m a a := by
        rcases Finset.mem_insert.1 hb₀ with rfl | h
        · rw [hfp _ le_rfl]
          exact ⟨(hA a haA).1, (hmA a haA).1⟩
        · have hbA : b₀ ∈ A := hsub (Finset.mem_insert_of_mem h)
          rw [(hfs b₀ h).self_of_nhds]
          exact ⟨has b₀ h, hmono hbA haA (has b₀ h)⟩
      obtain ⟨c, hc⟩ := exists_between hb₀a.2
      obtain ⟨b, hb, hbc⟩ : ∃ b, b₀ < b ∧ b < a ∧ f b < c := by
        have h1 : ∀ᶠ x in 𝓝[>] b₀, x < a ∧ f x < c :=
          nhdsWithin_le_nhds ((eventually_lt_nhds hb₀a.1).and
            (hf.continuous.continuousAt.eventually_lt continuousAt_const hc.1))
        obtain ⟨x, hx, hx'⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨x, hx', hx⟩
      obtain ⟨b', hb', hbc'⟩ : ∃ b', b' < a ∧ b < b' ∧ c < m a b' := by
        have h1 : ∀ᶠ x in 𝓝[<] a, b < x ∧ c < m a x :=
          nhdsWithin_le_nhds ((eventually_gt_nhds hbc.1).and
            (continuousAt_const.eventually_lt (hm a haA).continuous.continuousAt hc.2))
        obtain ⟨x, hx, hx'⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨x, hx', hx⟩
      obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf (hm a haA) hf'
        (hm' a haA) hbc'.1 (hbc.2.trans hbc'.2)
      have hp : p ≤ b₀ := hmax p (Finset.mem_insert_self p s)
      refine ⟨h, hh, hh', fun x hx => (hl x (hx.trans (hp.trans hb.le))).trans (hfp x hx), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · filter_upwards [eventually_gt_nhds hb'] with y hy
        exact hr y hy.le
      · have hxb : x < b := (hmax x (Finset.mem_insert_of_mem hx)).trans_lt hb
        filter_upwards [eventually_lt_nhds hxb, hfs x hx] with y hy hy'
        rw [hl y hy.le, hy']
  obtain ⟨f, hf, hf', hfp, hfs⟩ := key A subset_rfl
  obtain ⟨b₀, hb₀, hmax⟩ := (insert p A).exists_max_image id (Finset.insert_nonempty p A)
  have hb₀q : b₀ < q ∧ f b₀ < q := by
    rcases Finset.mem_insert.1 hb₀ with rfl | h
    · rw [hfp _ le_rfl]
      exact ⟨hpq, hpq⟩
    · rw [(hfs b₀ h).self_of_nhds]
      exact ⟨(hA b₀ h).2, (hmA b₀ h).2⟩
  obtain ⟨b, hb, hbc⟩ : ∃ b, b₀ < b ∧ b < q ∧ f b < q := by
    have h1 : ∀ᶠ x in 𝓝[>] b₀, x < q ∧ f x < q :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hb₀q.1).and
        (hf.continuous.continuousAt.eventually_lt continuousAt_const hb₀q.2))
    obtain ⟨x, hx, hx'⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf contDiff_id hf'
    (fun x => by simp) hbc.1 hbc.2
  have hp : p ≤ b₀ := hmax p (Finset.mem_insert_self p A)
  refine ⟨h, hh, hh', fun x hx => (hl x (hx.trans (hp.trans hb.le))).trans (hfp x hx),
    fun x hx => hr x hx, fun x hx => ?_⟩
  have hxb : x < b := (hmax x (Finset.mem_insert_of_mem hx)).trans_lt hb
  filter_upwards [eventually_lt_nhds hxb, hfs x hx] with y hy hy'
  rw [hl y hy.le, hy']

/-! #### Slides -/

/-- The first coordinate `F` of a map `z ↦ F z + i im z` of the plane which is increasing on every
horizontal line and does not move the points with `r ≤ |re z|`. -/
structure IsSlide (r : ℝ) (F : ℂ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ F
  deriv_pos : ∀ z, 0 < fderiv ℝ F z 1
  eq_re : ∀ z : ℂ, r ≤ |z.re| → F z = z.re

/-- The derivative of a function along a horizontal line. -/
theorem hasDerivAt_mk_left {F : ℂ → ℝ} (hF : Differentiable ℝ F) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => F ⟨x, y⟩) (fderiv ℝ F ⟨x, y⟩ 1) x := by
  have h1 : HasDerivAt (fun x : ℝ => (⟨x, y⟩ : ℂ)) 1 x := by
    have h2 := (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (⟨0, y⟩ : ℂ)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
    apply Complex.ext <;> simp
  exact (hF ⟨x, y⟩).hasFDerivAt.comp_hasDerivAt x h1

namespace IsSlide

variable {r : ℝ} {F : ℂ → ℝ}

/-- A slide is increasing on every horizontal line. -/
theorem strictMono (hF : IsSlide r F) (y : ℝ) : StrictMono fun x : ℝ => F ⟨x, y⟩ :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_mk_left (hF.contDiff.differentiable (by simp)) x y).deriv]
    exact hF.deriv_pos _

/-- A slide is onto on every horizontal line. -/
theorem surjective (hF : IsSlide r F) (y : ℝ) : Function.Surjective fun x : ℝ => F ⟨x, y⟩ := by
  have hc : Continuous fun x : ℝ => F ⟨x, y⟩ := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_mk_left (hF.contDiff.differentiable (by simp)) x y).continuousAt
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop (f₁ := fun x => x) ?_ tendsto_id
    filter_upwards [eventually_ge_atTop |r|] with x hx
    exact (hF.eq_re ⟨x, y⟩ ((le_abs_self r).trans (hx.trans (le_abs_self x)))).ge
  · refine tendsto_atBot_mono' atBot (f₁ := fun x => x) ?_ tendsto_id
    filter_upwards [eventually_le_atBot (-|r|)] with x hx
    refine (hF.eq_re ⟨x, y⟩ ((le_abs_self r).trans ?_)).le
    exact (le_neg_of_le_neg hx).trans (neg_le_abs x)

/-- The diffeomorphism of the plane given by a slide. -/
theorem exists_isOrientedDiffeo (hF : IsSlide r F) :
    ∃ φ : ℂ ≃ₜ ℂ, IsOrientedDiffeo φ ∧ ∀ z, φ z = ⟨F z, z.im⟩ := by
  have hd : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  have hs : ContDiff ℝ ∞ fun z : ℂ => (⟨F z, z.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hF.contDiff.prodMk Complex.imCLM.contDiff)
  refine exists_isOrientedDiffeo_of_bijective hs ⟨fun z w h => ?_, fun w => ?_⟩ fun z => ?_
  · obtain ⟨h1, h2⟩ := Complex.mk.inj h
    refine Complex.ext ((hF.strictMono z.im).injective ?_) h2
    have h3 : (⟨w.re, z.im⟩ : ℂ) = w := Complex.ext rfl h2
    change F z = F ⟨w.re, z.im⟩
    rw [h3, h1]
  · obtain ⟨x, hx⟩ := hF.surjective w.im w.re
    exact ⟨⟨x, w.im⟩, Complex.ext hx rfl⟩
  · have h1 : HasFDerivAt (fun z : ℂ => (⟨F z, z.im⟩ : ℂ))
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp ((fderiv ℝ F z).prod Complex.imCLM))
        z :=
      (Complex.equivRealProdCLM.symm.hasFDerivAt).comp z
        ((hd z).hasFDerivAt.prodMk Complex.imCLM.hasFDerivAt)
    rw [h1.fderiv, det_complex]
    simpa using hF.deriv_pos z

end IsSlide

/-- A slide with given germs at finitely many points of one height. -/
theorem exists_isSlide_germs {r y₀ : ℝ} (hr : 0 < r) (A : Finset ℝ) (μ : ℝ → ℂ → ℝ)
    (hA : ∀ a ∈ A, |a| < r) (hμ : ∀ a ∈ A, ContDiff ℝ ∞ (μ a))
    (hμ' : ∀ a ∈ A, ∀ z, 0 < fderiv ℝ (μ a) z 1) (hμA : ∀ a ∈ A, |μ a ⟨a, y₀⟩| < r)
    (hmono : StrictMonoOn (fun a => μ a ⟨a, y₀⟩) A) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧ ∀ a ∈ A, ∀ᶠ z in 𝓝 (⟨a, y₀⟩ : ℂ), F z = μ a z := by
  have hline : ContDiff ℝ ∞ fun x : ℝ => (⟨x, y₀⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hμd : ∀ a ∈ A, ∀ x y, HasDerivAt (fun x : ℝ => μ a ⟨x, y⟩) (fderiv ℝ (μ a) ⟨x, y⟩ 1) x :=
    fun a ha => hasDerivAt_mk_left ((hμ a ha).differentiable (by simp))
  obtain ⟨f, hf, hf', hfl, hfr, hfA⟩ := exists_increasing_germs (p := -r) (q := r) (by linarith) A
    (fun a x => μ a ⟨x, y₀⟩) (fun a ha => abs_lt.1 (hA a ha)) (fun a ha => (hμ a ha).comp hline)
    (fun a ha x => by rw [(hμd a ha x y₀).deriv]; exact hμ' a ha _)
    (fun a ha => abs_lt.1 (hμA a ha)) hmono
  -- cut-off functions near the points
  have hβ : ∀ a, ∃ β : ℝ → ℝ, a ∈ A → ContDiff ℝ ∞ β ∧ (∀ᶠ x in 𝓝 a, β x = 1) ∧
      (∀ x, r ≤ |x| → β x = 0) ∧ ∀ b ∈ A, b ≠ a → ∀ᶠ x in 𝓝 b, β x = 0 := by
    intro a
    by_cases ha : a ∈ A
    swap
    · exact ⟨0, fun h => absurd h ha⟩
    have hU : IsOpen ({x : ℝ | |x| < r} \ ↑(A.erase a)) :=
      (isOpen_lt continuous_abs continuous_const).sdiff (A.erase a).finite_toSet.isClosed
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU a ⟨hA a ha, by simp⟩
    let b : ContDiffBump a := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
    have h0 : ∀ x, δ / 2 ≤ dist x a → b x = 0 := fun x hx => b.zero_of_le_dist hx
    refine ⟨b, fun _ => ⟨b.contDiff, ?_, fun x hx => h0 x ?_, fun c hc hca => ?_⟩⟩
    · filter_upwards [Metric.closedBall_mem_nhds a b.rIn_pos] with x hx
      exact b.one_of_mem_closedBall hx
    · by_contra hlt
      have h1 := (hsub (Metric.mem_ball.2 (show dist x a < δ by linarith))).1
      exact absurd h1 (not_lt.2 hx)
    · have h1 : δ ≤ dist c a := by
        by_contra hlt
        exact (hsub (Metric.mem_ball.2 (not_le.1 hlt))).2 (Finset.mem_coe.2
          (Finset.mem_erase.2 ⟨hca, hc⟩))
      have h2 : ∀ᶠ x in 𝓝 c, δ / 2 < dist x a :=
        continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt
          (by linarith)
      filter_upwards [h2] with x hx using h0 x hx.le
  choose β hβ using hβ
  -- the function which is right near the height `y₀`
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℝ, H = fun z => f z.re +
      ∑ a ∈ A, β a z.re * (μ a z - μ a ⟨z.re, y₀⟩) := ⟨_, rfl⟩
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have hHs : ContDiff ℝ ∞ H := by
    rw [hH]
    refine (hf.comp hre).add (ContDiff.sum fun a ha => ((hβ a ha).1.comp hre).mul ?_)
    exact (hμ a ha).sub ((hμ a ha).comp (hline.comp hre))
  have hHr : ∀ z : ℂ, r ≤ |z.re| → H z = z.re := by
    intro z hz
    rw [hH]
    simp only
    rw [Finset.sum_eq_zero fun a ha => by rw [(hβ a ha).2.2.1 _ hz, zero_mul], add_zero]
    rcases le_abs.1 hz with h | h
    · exact hfr _ h
    · exact hfl _ (by linarith)
  have hH0 : ∀ x, H ⟨x, y₀⟩ = f x := fun x => by simp [hH]
  have hHA : ∀ a ∈ A, ∀ᶠ z in 𝓝 (⟨a, y₀⟩ : ℂ), H z = μ a z := by
    intro a ha
    have hc : Tendsto (fun z : ℂ => z.re) (𝓝 ⟨a, y₀⟩) (𝓝 a) :=
      Complex.continuous_re.tendsto' _ _ rfl
    have h1 : ∀ᶠ z : ℂ in 𝓝 ⟨a, y₀⟩, ∀ b ∈ A, b ≠ a → β b z.re = 0 := by
      refine (Finset.eventually_all A).2 fun b hb => ?_
      by_cases hba : b = a
      · exact Eventually.of_forall fun z h => absurd hba h
      · exact (hc.eventually ((hβ b hb).2.2.2 a ha (Ne.symm hba))).mono fun z hz _ => hz
    filter_upwards [h1, hc.eventually (hβ a ha).2.1, hc.eventually (hfA a ha)] with z h1 h2 h3
    rw [hH]
    simp only
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hba => by rw [h1 b hb hba, zero_mul], h2, h3]
    ring
  -- it increases along the lines near this height
  have hHd : Differentiable ℝ H := hHs.differentiable (by simp)
  have hpos : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc (-r) r, 0 < fderiv ℝ H ⟨x, y⟩ 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    have h0 : 0 < fderiv ℝ H ⟨x, y₀⟩ 1 := by
      rw [← (hasDerivAt_mk_left hHd x y₀).deriv, show (fun x => H ⟨x, y₀⟩) = f from funext hH0]
      exact hf' x
    have hc : Continuous fun q : ℝ × ℝ => fderiv ℝ H ⟨q.2, q.1⟩ 1 :=
      ((hHs.continuous_fderiv (by simp)).comp (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_snd.prodMk continuous_fst))).clm_apply continuous_const
    exact hc.continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨ε, hε, hεpos⟩ := Metric.eventually_nhds_iff.1 hpos
  have hpos' : ∀ x y, dist y y₀ < ε → 0 < fderiv ℝ H ⟨x, y⟩ 1 := by
    intro x y hy
    by_cases hx : |x| ≤ r
    · exact hεpos hy x (abs_le.1 hx)
    · have h1 : (fun x : ℝ => H ⟨x, y⟩) =ᶠ[𝓝 x] fun x => x := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hx)]
          with t ht
        exact hHr ⟨t, y⟩ (le_of_lt ht)
      rw [← (hasDerivAt_mk_left hHd x y).deriv, h1.deriv_eq]
      simp
  -- the height is pushed into the good range
  let b : ContDiffBump y₀ := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  set κ : ℝ → ℝ := fun y => y₀ + b y * (y - y₀) with hκ
  have hκs : ContDiff ℝ ∞ κ := contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hκε : ∀ y, dist (κ y) y₀ < ε := by
    intro y
    rw [Real.dist_eq, hκ]
    simp only [add_sub_cancel_left]
    rcases le_or_gt (ε / 2) (dist y y₀) with h | h
    · rw [b.zero_of_le_dist h]
      simpa using hε
    · rw [Real.dist_eq] at h
      rw [abs_mul, abs_of_nonneg b.nonneg]
      nlinarith [b.le_one (x := y), abs_nonneg (y - y₀), b.nonneg (x := y)]
  have hκ1 : ∀ᶠ y in 𝓝 y₀, κ y = y := by
    filter_upwards [Metric.closedBall_mem_nhds y₀ b.rIn_pos] with y hy
    rw [hκ]
    simp only [b.one_of_mem_closedBall hy]
    ring
  have hFs : ContDiff ℝ ∞ fun z : ℂ => H ⟨z.re, κ z.im⟩ :=
    hHs.comp (Complex.equivRealProdCLM.symm.contDiff.comp
      (hre.prodMk (hκs.comp Complex.imCLM.contDiff)))
  refine ⟨fun z => H ⟨z.re, κ z.im⟩, ⟨hFs, fun z => ?_, fun z hz => hHr _ hz⟩, fun a ha => ?_⟩
  · rw [← (hasDerivAt_mk_left (hFs.differentiable (by simp)) z.re z.im).deriv]
    simp only
    rw [(hasDerivAt_mk_left hHd z.re (κ z.im)).deriv]
    exact hpos' _ _ (hκε _)
  · have hc : Tendsto (fun z : ℂ => z.im) (𝓝 ⟨a, y₀⟩) (𝓝 y₀) :=
      Complex.continuous_im.tendsto' _ _ rfl
    filter_upwards [hc.eventually hκ1, hHA a ha] with z hz hz'
    rw [hz]
    exact hz'

end Slide

/-! ### Gluing slides along the height

A slide matches two sets of the plane at some height when it carries the points of the first set at
this height onto those of the second. Increasing bijections between finite sets of reals are
unique, so a convex combination of slides that match the sets matches them as well. Hence slides
that match them near single heights are glued to one slide. -/

section Glue

/-- The slide with first coordinate `F` carries the points of `S` of height `y` onto those of
`S'`. -/
def Matches (S S' : Set ℂ) (F : ℂ → ℝ) (y : ℝ) : Prop :=
  ∀ x : ℝ, (⟨x, y⟩ : ℂ) ∈ S ↔ (⟨F ⟨x, y⟩, y⟩ : ℂ) ∈ S'

/-- The combination of two functions of the plane with weights that depend on the height. -/
def mix (χ : ℝ → ℝ) (F G : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1 - χ z.im) * F z + χ z.im * G z

variable {r : ℝ} {F G : ℂ → ℝ} {χ : ℝ → ℝ} {S S' : Set ℂ}

/-- Where the weight is zero, the combination of two functions is the first one. -/
theorem mix_of_eq_zero {z : ℂ} (h : χ z.im = 0) : mix χ F G z = F z := by
  simp [mix, h]

/-- Where the weight is one, the combination of two functions is the second one. -/
theorem mix_of_eq_one {z : ℂ} (h : χ z.im = 1) : mix χ F G z = G z := by
  simp [mix, h]

/-- A convex combination of slides is a slide. -/
theorem IsSlide.mix (hF : IsSlide r F) (hG : IsSlide r G) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) : IsSlide r (mix χ F G) := by
  have hs : ContDiff ℝ ∞ (PlanarIsotopy.mix χ F G) :=
    ((contDiff_const.sub (hχ.comp Complex.imCLM.contDiff)).mul hF.contDiff).add
      ((hχ.comp Complex.imCLM.contDiff).mul hG.contDiff)
  refine ⟨hs, fun z => ?_, fun z hz => ?_⟩
  · have h1 := hasDerivAt_mk_left (hF.contDiff.differentiable (by simp)) z.re z.im
    have h2 := hasDerivAt_mk_left (hG.contDiff.differentiable (by simp)) z.re z.im
    have h3 := hasDerivAt_mk_left (hs.differentiable (by simp)) z.re z.im
    have h4 := (h1.const_mul (1 - χ z.im)).add (h2.const_mul (χ z.im))
    rw [show fderiv ℝ (PlanarIsotopy.mix χ F G) z 1 = _ from h3.unique h4]
    have h5 := hF.deriv_pos z
    have h6 := hG.deriv_pos z
    rcases (hχ0 z.im).eq_or_lt with h | h
    · rw [← h]
      simpa using h5
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ1 _)) h5.le) (mul_pos h h6)
  · rw [PlanarIsotopy.mix, hF.eq_re z hz, hG.eq_re z hz]
    ring

/-- Slides that match two sets at a height agree on the finitely many points of the first set. -/
theorem eq_of_matches {y : ℝ} (hF : IsSlide r F) (hG : IsSlide r G)
    (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite) (hFm : Matches S S' F y) (hGm : Matches S S' G y)
    {x : ℝ} (hx : (⟨x, y⟩ : ℂ) ∈ S) : F ⟨x, y⟩ = G ⟨x, y⟩ := by
  have := hfin.to_subtype
  let f : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} → ℝ := fun x => F ⟨x, y⟩
  let g : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} → ℝ := fun x => G ⟨x, y⟩
  have hf : StrictMono f := fun a b hab => hF.strictMono y hab
  have hg : StrictMono g := fun a b hab => hG.strictMono y hab
  have hrange : ∀ {K : ℂ → ℝ}, IsSlide r K → Matches S S' K y →
      range (fun x : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S} => K ⟨x, y⟩) = {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S'} := by
    intro K hK hKm
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact (hKm x).1 x.2
    · intro hw
      obtain ⟨x, rfl⟩ := hK.surjective y w
      exact ⟨⟨x, (hKm x).2 hw⟩, rfl⟩
  have h := (hf.range_inj hg).1 ((hrange hF hFm).trans (hrange hG hGm).symm)
  exact congrFun h ⟨x, hx⟩

/-- A convex combination of slides that match two sets matches them. -/
theorem matches_mix {y : ℝ} (hF : IsSlide r F) (hG : IsSlide r G) (hχ : ContDiff ℝ ∞ χ)
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1) (hfin : {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite)
    (hFm : χ y ≠ 1 → Matches S S' F y) (hGm : χ y ≠ 0 → Matches S S' G y) :
    Matches S S' (mix χ F G) y := by
  by_cases h0 : χ y = 0
  · intro x
    rw [mix_of_eq_zero (z := ⟨x, y⟩) h0]
    exact hFm (by simp [h0]) x
  by_cases h1 : χ y = 1
  · intro x
    rw [mix_of_eq_one (z := ⟨x, y⟩) h1]
    exact hGm h0 x
  have hK := hF.mix hG hχ hχ0 hχ1
  have heq : ∀ x : ℝ, (⟨x, y⟩ : ℂ) ∈ S → mix χ F G ⟨x, y⟩ = F ⟨x, y⟩ := fun x hx => by
    rw [mix, eq_of_matches hF hG hfin (hFm h1) (hGm h0) hx]
    ring
  intro x
  constructor
  · intro hx
    rw [heq x hx]
    exact (hFm h1 x).1 hx
  · intro hx
    obtain ⟨x', hx'⟩ := hF.surjective y (mix χ F G ⟨x, y⟩)
    have h2 : (⟨x', y⟩ : ℂ) ∈ S := (hFm h1 x').2 (by rw [show F ⟨x', y⟩ = _ from hx']; exact hx)
    have h3 : mix χ F G ⟨x', y⟩ = mix χ F G ⟨x, y⟩ := (heq x' h2).trans hx'
    exact (hK.strictMono y).injective h3 ▸ h2

/-- The identity is a slide. -/
theorem isSlide_re (r : ℝ) : IsSlide r fun z => z.re :=
  ⟨Complex.reCLM.contDiff, fun z => by
    rw [show (fun z : ℂ => z.re) = Complex.reCLM from rfl, Complex.reCLM.fderiv]
    simp, fun _ _ => rfl⟩

/-- **Slides that match two sets near single heights are glued to one slide.** Below `s` the slide
`F₀` matches the two sets, above `t` the slide `F₁`, and there the slide is the given one, as it is
near the heights in `H`. -/
theorem exists_isSlide_of_ends {F₀ F₁ : ℂ → ℝ} (hF₀ : IsSlide r F₀) (hF₁ : IsSlide r F₁)
    {s t s' t' : ℝ} (hs : s' < s) (ht : t < t') (hst : s' ≤ t)
    (hfin : ∀ y, {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite) (hbelow : ∀ y ≤ s, Matches S S' F₀ y)
    (habove : ∀ y, t ≤ y → Matches S S' F₁ y) (L : ℝ → ℂ → ℝ)
    (hL : ∀ y, IsSlide r (L y)) (hLm : ∀ y₀, ∀ᶠ y in 𝓝 y₀, Matches S S' (L y₀) y) (H : Finset ℝ)
    (hH : ∀ h ∈ H, s ≤ h ∧ h < t) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧ (∀ y, Matches S S' F y) ∧ (∀ z : ℂ, z.im ≤ s' → F z = F₀ z) ∧
      (∀ z : ℂ, t' ≤ z.im → F z = F₁ z) ∧ ∀ h ∈ H, ∀ᶠ y in 𝓝 h, ∀ x, F ⟨x, y⟩ = L h ⟨x, y⟩ := by
  set T : Set ℝ := {b | ∃ F : ℂ → ℝ, IsSlide r F ∧ (∀ y ≤ b, Matches S S' F y) ∧
    (∀ᶠ y in 𝓝 b, Matches S S' F y) ∧ (∀ z : ℂ, z.im ≤ s' → F z = F₀ z) ∧
    ∀ h ∈ H, h ≤ b → ∀ᶠ y in 𝓝 h, ∀ x, F ⟨x, y⟩ = L h ⟨x, y⟩} with hT
  have hlow : ∀ b < s, b ∈ T := fun b hb =>
    ⟨F₀, hF₀, fun y hy => hbelow y (hy.trans hb.le),
      (eventually_lt_nhds hb).mono fun y hy => hbelow y (le_of_lt hy), fun _ _ => rfl,
      fun h hh hhb => absurd (hH h hh).1 (not_le.2 (hhb.trans_lt hb))⟩
  have hdown : ∀ b ∈ T, ∀ c < b, c ∈ T := by
    rintro b ⟨F, hF, h1, -, h3, h4⟩ c hc
    exact ⟨F, hF, fun y hy => h1 y (hy.trans hc.le), (eventually_lt_nhds hc).mono fun y hy =>
      h1 y (le_of_lt hy), h3, fun h hh hhc => h4 h hh (hhc.trans hc.le)⟩
  have hopen : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun b hb => ?_
    obtain ⟨F, hF, h1, h2, h3, h4⟩ := hb
    have h5 : ∀ᶠ y in 𝓝 b, ∀ h ∈ H, h ≤ y → h ≤ b := by
      refine (Finset.eventually_all H).2 fun h _ => ?_
      by_cases hhb : h ≤ b
      · exact Eventually.of_forall fun y _ => hhb
      · exact (eventually_lt_nhds (not_le.1 hhb)).mono fun y hy hy' => absurd hy' (not_le.2 hy)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h2.and h5)
    refine Filter.mem_of_superset (Metric.ball_mem_nhds b hε) fun c hc => ?_
    refine ⟨F, hF, fun y hy => ?_, ?_, h3, fun h hh hhc => h4 h hh ((hball hc).2 h hh hhc)⟩
    · rcases le_or_gt y b with hyb | hyb
      · exact h1 y hyb
      · refine (hball ?_).1
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hc
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    · filter_upwards [Metric.isOpen_ball.mem_nhds hc] with y hy using (hball hy).1
  have hclosed : IsClosed T := by
    refine isClosed_of_closure_subset fun b hb => ?_
    by_cases hbs : b < s
    · exact hlow b hbs
    have h5 : ∀ᶠ y in 𝓝 b, ∀ h ∈ H, y ≤ h → b ≤ h := by
      refine (Finset.eventually_all H).2 fun h _ => ?_
      by_cases hhb : b ≤ h
      · exact Eventually.of_forall fun y _ => hhb
      · exact (eventually_gt_nhds (not_le.1 hhb)).mono fun y hy hy' => absurd hy' (not_le.2 hy)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (((hLm b).and h5).and (eventually_gt_nhds (hs.trans_le (not_lt.1 hbs))))
    obtain ⟨c, hc, hcT⟩ := mem_closure_iff_nhds.1 hb _ (Metric.ball_mem_nhds b hε)
    rcases lt_trichotomy b c with hbc | rfl | hcb
    · exact hdown c hcT b hbc
    · exact hcT
    obtain ⟨F, hF, h1, h2, h3, h4⟩ := hcT
    obtain ⟨d, hd, hdb⟩ : ∃ d, c < d ∧ d < b ∧ ∀ y ≤ d, Matches S S' F y := by
      obtain ⟨δ, hδ, hδm⟩ := Metric.eventually_nhds_iff.1 h2
      obtain ⟨d, hd, hd'⟩ := exists_between (lt_min hcb (lt_add_of_pos_right c hδ))
      refine ⟨d, hd, hd'.trans_le (min_le_left _ _), fun y hy => ?_⟩
      rcases le_or_gt y c with hyc | hyc
      · exact h1 y hyc
      · refine hδm ?_
        have := hd'.trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
    have hcε : ∀ y, c ≤ y → y ≤ b → dist y b < ε := fun y hy hyb => by
      have := Metric.mem_ball.1 hc
      rw [Real.dist_eq, abs_lt] at this ⊢
      constructor <;> linarith
    have hχ := RibbonGraphB.contDiff_smoothStep c d
    have hχ0 := RibbonGraphB.smoothStep_nonneg c d
    have hχ1 := RibbonGraphB.smoothStep_le_one c d
    have hK : ∀ y, y < b + ε → Matches S S' (mix (RibbonGraphB.smoothStep c d) F (L b)) y := by
      intro y hy
      refine matches_mix hF (hL b) hχ hχ0 hχ1 (hfin y) (fun h => hdb.2 y ?_) fun h => ?_
      · by_contra hcon
        exact h (RibbonGraphB.smoothStep_of_ge hd (not_le.1 hcon).le)
      · have hcy : c < y := by
          by_contra hcon
          exact h (RibbonGraphB.smoothStep_of_le hd (not_lt.1 hcon))
        refine (hball ?_).1.1
        rcases le_or_gt y b with hyb | hyb
        · exact hcε y hcy.le hyb
        · rw [Real.dist_eq, abs_lt]
          constructor <;> linarith
    refine ⟨_, hF.mix (hL b) hχ hχ0 hχ1, fun y hy => hK y (by linarith),
      (eventually_lt_nhds (show b < b + ε by linarith)).mono hK, fun z hz => ?_, fun h hh hhb => ?_⟩
    · have hzc : z.im ≤ c := hz.trans (hball (hcε c le_rfl hcb.le)).2.le
      rw [mix_of_eq_zero (RibbonGraphB.smoothStep_of_le hd hzc), h3 z hz]
    · rcases lt_or_ge h c with hhc | hhc
      · filter_upwards [h4 h hh hhc.le, eventually_lt_nhds hhc] with y hy hyc x
        rw [mix_of_eq_zero (RibbonGraphB.smoothStep_of_le hd (le_of_lt hyc)), hy x]
      · have hbh : b = h := le_antisymm ((hball (hcε c le_rfl hcb.le)).1.2 h hh hhc) hhb
        subst hbh
        filter_upwards [eventually_gt_nhds hdb.1] with y hy x
        exact mix_of_eq_one (RibbonGraphB.smoothStep_of_ge hd (le_of_lt hy))
  have huniv : T = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s - 1, hlow _ (by linarith)⟩
  obtain ⟨F, hF, h1, -, h3, h4⟩ : t' ∈ T := huniv ▸ mem_univ _
  have hχ := RibbonGraphB.contDiff_smoothStep t t'
  have hχ0 := RibbonGraphB.smoothStep_nonneg t t'
  have hχ1 := RibbonGraphB.smoothStep_le_one t t'
  refine ⟨_, hF.mix hF₁ hχ hχ0 hχ1, fun y => matches_mix hF hF₁ hχ hχ0 hχ1
    (hfin y) (fun h => h1 y ?_) (fun h => habove y ?_), fun z hz => ?_, fun z hz => ?_,
    fun h hh => ?_⟩
  · by_contra hcon
    exact h (RibbonGraphB.smoothStep_of_ge ht (not_le.1 hcon).le)
  · by_contra hcon
    exact h (RibbonGraphB.smoothStep_of_le ht (not_le.1 hcon).le)
  · rw [mix_of_eq_zero (RibbonGraphB.smoothStep_of_le ht (hz.trans hst)), h3 z hz]
  · exact mix_of_eq_one (RibbonGraphB.smoothStep_of_ge ht hz)
  · filter_upwards [h4 h hh ((hH h hh).2.trans ht).le, eventually_lt_nhds (hH h hh).2]
      with y hy hyt x
    rw [mix_of_eq_zero (RibbonGraphB.smoothStep_of_le ht (le_of_lt hyt)), hy x]

/-- Slides that match two sets near single heights are glued to one slide. The two sets agree
below `s` and above `t`, and the slide moves no point below `s'` or above `t'`. Near the heights in
`H` it is the given one. -/
theorem exists_isSlide_matches {s t s' t' : ℝ} (hs : s' < s) (ht : t < t')
    (hfin : ∀ y, {x : ℝ | (⟨x, y⟩ : ℂ) ∈ S}.Finite)
    (hbelow : ∀ y ≤ s, Matches S S' (fun z => z.re) y)
    (habove : ∀ y, t ≤ y → Matches S S' (fun z => z.re) y) (L : ℝ → ℂ → ℝ)
    (hL : ∀ y, IsSlide r (L y)) (hLm : ∀ y₀, ∀ᶠ y in 𝓝 y₀, Matches S S' (L y₀) y) (H : Finset ℝ)
    (hH : ∀ h ∈ H, s ≤ h ∧ h < t) :
    ∃ F : ℂ → ℝ, IsSlide r F ∧ (∀ y, Matches S S' F y) ∧ (∀ z : ℂ, z.im ≤ s' → F z = z.re) ∧
      (∀ z : ℂ, t' ≤ z.im → F z = z.re) ∧ ∀ h ∈ H, ∀ᶠ y in 𝓝 h, ∀ x, F ⟨x, y⟩ = L h ⟨x, y⟩ := by
  rcases le_or_gt s' t with hst | hst
  · exact exists_isSlide_of_ends (isSlide_re r) (isSlide_re r) hs ht hst hfin hbelow habove L hL hLm
      H hH
  · exact ⟨fun z => z.re, isSlide_re r, fun y => (le_total y s).elim (hbelow y) fun h =>
      habove y (hst.le.trans (hs.le.trans h)), fun _ _ => rfl, fun _ _ => rfl,
      fun h hh => absurd (hH h hh) (by rintro ⟨h1, h2⟩; linarith)⟩

end Glue

/-! ### Slides in polar coordinates

In logarithmic polar coordinates a slide turns every circle about the origin, each of its points by
an angle of its own. -/

section Polar

open Complex

/-- The point at the distance `exp (im w)` from the origin whose angle, measured clockwise from the
top, is `re w`. -/
def polar (w : ℂ) : ℂ :=
  I * exp (-(I * w))

/-- Polar coordinates of a point: the angle is taken between `-π` and `π`. -/
def angleLog (z : ℂ) : ℂ :=
  I * log (-(I * z))

/-- The distance from the origin of the point with polar coordinates `w`. -/
theorem norm_polar (w : ℂ) : ‖polar w‖ = Real.exp w.im := by
  rw [polar, norm_mul, norm_I, one_mul, norm_exp]
  simp

/-- The origin has no polar coordinates. -/
theorem polar_ne_zero (w : ℂ) : polar w ≠ 0 :=
  mul_ne_zero I_ne_zero (exp_ne_zero _)

/-- On the unit circle the angles `π` and `-π` belong to the lowest point. -/
theorem polar_of_abs_eq_pi {a : ℝ} (ha : |a| = Real.pi) : polar a = -I := by
  have h1 : exp (-(I * a)) = -1 := by
    rw [mul_comm]
    rcases (abs_eq Real.pi_pos.le).1 ha with rfl | rfl
    · rw [exp_neg, exp_pi_mul_I]
      norm_num
    · rw [ofReal_neg, neg_mul, neg_neg, exp_pi_mul_I]
  rw [polar, h1, mul_neg_one]

/-- The second polar coordinate of a point is the logarithm of its distance from the origin. -/
theorem angleLog_im (z : ℂ) : (angleLog z).im = Real.log ‖z‖ := by
  simp [angleLog, log_re]

/-- The first polar coordinate of a point is its angle, measured clockwise from the top. -/
theorem angleLog_re (z : ℂ) : (angleLog z).re = -arg (-(I * z)) := by
  simp [angleLog, log_im]

/-- The first polar coordinate of a point is at least `-π` and less than `π`. -/
theorem angleLog_re_mem (z : ℂ) : (angleLog z).re ∈ Ico (-Real.pi) Real.pi := by
  rw [angleLog_re]
  exact ⟨neg_le_neg (arg_le_pi _), neg_lt.1 (neg_pi_lt_arg _)⟩

/-- A point other than the origin is given by its polar coordinates. -/
theorem polar_angleLog {z : ℂ} (hz : z ≠ 0) : polar (angleLog z) = z := by
  have h : -(I * z) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero hz)
  rw [polar, angleLog, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg, exp_log h, mul_neg, ← mul_assoc,
    I_mul_I, neg_one_mul, neg_neg]

/-- Coordinates with an angle from `-π` up to but not including `π` are the polar coordinates of the
point that they give. -/
theorem angleLog_polar {w : ℂ} (hw : w.re ∈ Ico (-Real.pi) Real.pi) : angleLog (polar w) = w := by
  have h : -(I * polar w) = exp (-(I * w)) := by
    rw [polar, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
  rw [angleLog, h, log_exp, mul_neg, ← mul_assoc, I_mul_I, neg_one_mul, neg_neg]
  · simpa using neg_lt_neg hw.2
  · simpa using neg_le_neg hw.1

/-- A diffeomorphism of the plane which is the identity near a point preserves the orientation. -/
theorem isOrientedDiffeo_of_eventually_eq {φ : ℂ ≃ₜ ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ContDiff ℝ ∞ φ.symm) {a : ℂ} (ha : ∀ᶠ z in 𝓝 a, φ z = z) :
    PlanarAlgebra.IsOrientedDiffeo φ := by
  refine ⟨hφ, hφ', fun z => ?_⟩
  set d : ℂ → ℝ := fun z => (fderiv ℝ φ z).det with hd
  have h0 : ∀ z, d z ≠ 0 := fun z h => by
    have h1 := fderiv_comp z (hφ'.differentiable (by simp) (φ z)) (hφ.differentiable (by simp) z)
    rw [φ.symm_comp_self, fderiv_id] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id,
      show ((fderiv ℝ φ.symm (φ z)).comp (fderiv ℝ φ z)).det = (fderiv ℝ φ.symm (φ z)).det * d z
        from LinearMap.det_comp _ _, h, mul_zero] at h2
    exact one_ne_zero h2
  have h1 : d a = 1 := by
    have h2 : fderiv ℝ φ a = ContinuousLinearMap.id ℝ ℂ :=
      (Filter.EventuallyEq.fderiv_eq (f := id) ha).trans fderiv_id
    rw [hd]
    simp only [h2]
    exact LinearMap.det_id
  by_contra h2
  obtain ⟨w, hw⟩ := intermediate_value_univ z a
    (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv (by simp)))
    (show (0 : ℝ) ∈ Icc (d z) (d a) from ⟨not_lt.1 h2, h1 ▸ zero_le_one⟩)
  exact h0 w hw

/-- The map which changes the angle `re w` of a point into `F w`. -/
def turn (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  z * exp (-(I * (F (angleLog z) - (angleLog z).re : ℝ)))

variable {F G : ℂ → ℝ} {r l : ℝ}

/-- A point whose angle is not changed stays where it is. -/
theorem turn_of_eq {z : ℂ} (h : F (angleLog z) = (angleLog z).re) : turn F z = z := by
  simp [turn, h]

/-- In polar coordinates the map `turn F` changes the angle `re w` into `F w` and keeps the
distance. -/
theorem turn_polar {w : ℂ} (hw : w.re ∈ Ico (-Real.pi) Real.pi) :
    turn F (polar w) = polar ⟨F w, w.im⟩ := by
  rw [turn, angleLog_polar hw, polar, polar, mul_assoc, ← exp_add]
  congr 2
  apply Complex.ext <;> simp
  ring

/-- The angle is large near the points of the negative imaginary axis. -/
theorem eventually_le_abs_angleLog_re (hr : 0 ≤ r) (hrπ : r < Real.pi) {z : ℂ} (hz : z ≠ 0)
    (hz' : -(I * z) ∉ slitPlane) : ∀ᶠ w in 𝓝 z, r ≤ |(angleLog w).re| := by
  have h1 : Continuous fun w : ℂ => Real.cos r * ‖w‖ - w.im := by fun_prop
  have h2 : 0 < Real.cos r * ‖z‖ - z.im := by
    have h3 : ‖z‖ = -z.im := by
      rw [mem_slitPlane_iff, not_or] at hz'
      have h4 : z.im ≤ 0 := by simpa using hz'.1
      have h5 : z.re = 0 := by simpa using hz'.2
      have h6 : z = (z.im : ℂ) * I := Complex.ext (by simp [h5]) (by simp)
      rw [h6, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonpos h4]
      simp
    have h4 : -1 < Real.cos r := by
      rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hr le_rfl hrπ
    nlinarith [norm_pos_iff.2 hz]
  filter_upwards [h1.continuousAt.eventually (lt_mem_nhds h2), eventually_ne_nhds hz] with w hw hw0
  by_contra h
  have h3 : -(I * w) ≠ 0 := neg_ne_zero.2 (mul_ne_zero I_ne_zero hw0)
  have h4 := cos_arg h3
  rw [angleLog_re, abs_neg, not_le] at h
  have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hrπ.le h
  rw [Real.cos_abs, h4, norm_neg, norm_mul, norm_I, one_mul, lt_div_iff₀ (norm_pos_iff.2 hw0)] at h5
  have h6 : (-(I * w)).re = w.im := by simp
  linarith

/-- The map `turn F` is smooth if `F` is smooth and changes no angle near the origin or near the
lower half of the vertical axis. -/
theorem contDiff_turn (hF : ContDiff ℝ ∞ F) (hr : 0 ≤ r) (hrπ : r < Real.pi)
    (hFr : ∀ w : ℂ, r ≤ |w.re| → F w = w.re) (hFl : ∀ w : ℂ, w.im ≤ l → F w = w.re) :
    ContDiff ℝ ∞ (turn F) := by
  have hid : ∀ z, (∀ᶠ w in 𝓝 z, turn F w = w) → ContDiffAt ℝ ∞ (turn F) z := fun z h =>
    contDiffAt_id.congr_of_eventuallyEq h
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ‖z‖ < Real.exp l
  · refine hid z ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [turn]
    · refine turn_of_eq (hFl _ ?_)
      rw [angleLog_im]
      exact ((Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)).2 hw).le
  have hz0 : z ≠ 0 := fun h => hz (by simpa [h] using Real.exp_pos l)
  by_cases hz' : -(I * z) ∈ slitPlane
  · have h1 : ContDiffAt ℝ ∞ angleLog z := by
      have h2 : ContDiffAt ℂ ∞ angleLog z :=
        contDiffAt_const.mul ((contDiffAt_log hz').comp z (contDiffAt_const.mul contDiffAt_id).neg)
      exact h2.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun z => F (angleLog z) - (angleLog z).re) z :=
      (hF.contDiffAt.comp z h1).sub (reCLM.contDiff.contDiffAt.comp z h1)
    exact contDiffAt_id.mul ((contDiffAt_const.mul
      (ofRealCLM.contDiff.contDiffAt.comp z h2)).neg.cexp)
  · exact hid z ((eventually_le_abs_angleLog_re hr hrπ hz0 hz').mono fun w hw =>
      turn_of_eq (hFr _ hw))

/-- If `G` undoes the change of angles that `F` makes, then `turn G` undoes `turn F`. -/
theorem turn_turn (hr : r < Real.pi) (hFr : ∀ w : ℂ, r ≤ |w.re| → F w = w.re)
    (hF : ∀ w : ℂ, |w.re| < r → |F w| < r) (hG : ∀ w : ℂ, G ⟨F w, w.im⟩ = w.re) (z : ℂ) :
    turn G (turn F z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [turn]
  have h1 := angleLog_re_mem z
  have h2 : F (angleLog z) ∈ Ico (-Real.pi) Real.pi := by
    rcases lt_or_ge |(angleLog z).re| r with h | h
    · have h3 := abs_lt.1 (hF _ h)
      exact ⟨by linarith, by linarith⟩
    · rwa [hFr _ h]
  rw [← polar_angleLog hz, turn_polar h1, turn_polar h2]
  congr 1
  exact Complex.ext (hG _) rfl

/-- **Slides in polar coordinates.** A slide that does not move the points below some height gives a
diffeomorphism of the plane that turns every circle about the origin. -/
theorem IsSlide.exists_polar (hF : IsSlide r F) (hr : 0 ≤ r) (hrπ : r < Real.pi)
    (hFl : ∀ w : ℂ, w.im ≤ l → F w = w.re) :
    ∃ P : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo P ∧ (∀ z, ‖P z‖ = ‖z‖) ∧
      P (-I) = -I ∧
      ∀ w : ℂ, w.re ∈ Ico (-Real.pi) Real.pi → P (polar w) = polar ⟨F w, w.im⟩ := by
  obtain ⟨φ, hφ, hφF⟩ := hF.exists_isOrientedDiffeo
  have hsymm : ∀ w, φ.symm w = ⟨(φ.symm w).re, w.im⟩ := fun w => by
    have h := congrArg im (hφF (φ.symm w))
    rw [φ.apply_symm_apply] at h
    exact Complex.ext rfl h.symm
  have hFG : ∀ w : ℂ, F ⟨(φ.symm w).re, w.im⟩ = w.re := fun w => by
    have h := congrArg re (hφF (φ.symm w))
    rw [φ.apply_symm_apply, ← hsymm] at *
    exact h.symm
  have hGF : ∀ w : ℂ, (φ.symm ⟨F w, w.im⟩).re = w.re := fun w => by
    rw [← hφF, φ.symm_apply_apply]
  have hid : ∀ w : ℂ, F w = w.re → (φ.symm w).re = w.re := fun w h => by
    conv_rhs => rw [← hGF w, h]
  have hFr' : ∀ w : ℂ, |w.re| < r → |F w| < r := fun w hw => by
    have h1 : ∀ x : ℝ, |x| = r → F ⟨x, w.im⟩ = x := fun x hx => hF.eq_re ⟨x, w.im⟩ hx.ge
    have h2 := abs_lt.1 hw
    have h3 := hF.strictMono w.im h2.1
    have h4 := hF.strictMono w.im h2.2
    simp only at h3 h4
    rw [h1 _ (by rw [abs_neg, abs_of_nonneg hr])] at h3
    rw [h1 _ (abs_of_nonneg hr)] at h4
    exact abs_lt.2 ⟨h3, h4⟩
  have hGr' : ∀ w : ℂ, |w.re| < r → |(φ.symm w).re| < r := fun w hw => by
    by_contra h
    have h1 := hF.eq_re ⟨(φ.symm w).re, w.im⟩ (not_lt.1 h)
    rw [hFG] at h1
    exact h (h1 ▸ hw)
  have hs := contDiff_turn hF.contDiff hr hrπ hF.eq_re hFl
  have hs' := contDiff_turn (F := fun w => (φ.symm w).re) (reCLM.contDiff.comp hφ.2.1) hr hrπ
    (fun w hw => hid w (hF.eq_re w hw)) fun w hw => hid w (hFl w hw)
  let P : ℂ ≃ₜ ℂ :=
    { toFun := turn F
      invFun := turn fun w => (φ.symm w).re
      left_inv := turn_turn hrπ hF.eq_re hFr' hGF
      right_inv := turn_turn hrπ (fun w hw => hid w (hF.eq_re w hw)) hGr' hFG
      continuous_toFun := hs.continuous
      continuous_invFun := hs'.continuous }
  have hP0 : P 0 = 0 := zero_mul _
  have hP : ∀ z, ‖z‖ ≤ Real.exp l → P z = z := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hP0
    · refine turn_of_eq (hFl _ ?_)
      rw [angleLog_im]
      exact (Real.log_le_iff_le_exp (norm_pos_iff.2 hz0)).2 hz
  refine ⟨P, isOrientedDiffeo_of_eventually_eq hs hs' (a := 0) ?_, fun z => ?_, ?_,
    fun w hw => turn_polar hw⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (Real.exp_pos l)] with z hz
    exact hP z (mem_closedBall_zero_iff.1 hz)
  · rcases eq_or_ne z 0 with rfl | hz
    · rw [hP0]
    · conv_lhs => rw [← polar_angleLog hz]
      rw [show P (polar _) = _ from turn_polar (angleLog_re_mem z), norm_polar, angleLog_im,
        Real.exp_log (norm_pos_iff.2 hz)]
  · have h1 : polar ((-Real.pi : ℝ) : ℂ) = -I :=
      polar_of_abs_eq_pi (by rw [abs_neg, abs_of_pos Real.pi_pos])
    conv_lhs => rw [← h1]
    rw [show P (polar _) = _ from turn_polar ⟨le_rfl, by simp [Real.pi_pos]⟩,
      hF.eq_re _ (by simpa [abs_of_pos Real.pi_pos] using hrπ.le)]
    exact h1

end Polar

end FurtherNotions.PlanarIsotopy

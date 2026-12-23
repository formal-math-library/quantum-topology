/-
Pluriharmonic functions near a branch locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Cone
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.Slice
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Basic
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.LogarithmicPole
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.PuncturedDisc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pluriharmonic functions near a branch locus

Let `q (t, η)` be a map to a complex vector space that is even in the last variable `η`, a complex
number, and otherwise injective and open.  A function that is pluriharmonic off the points
`q (t, 0)` is, near `q 0`, a multiple of the logarithm of the distance from these points, up to a
bounded function, if the negative part of its composition with `q` is integrable: on the complex
lines in one direction it has a logarithm at a single point, with a coefficient that does not depend
on the line.

## Main results

* `FurtherNotions.HitchinFormula.exists_straight`: coordinates in which `q (t, η) = (A t, W (t, η))`.
* `FurtherNotions.HitchinFormula.exists_log_of_slices`: the logarithm.
-/

open Filter MeasureTheory Metric Module Set Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A function is integrable near `x` along a local diffeomorphism if it is integrable near the
image. -/
theorem integrableAtFilter_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ψ : E → E} {x : E} (hΨ : ContDiffAt ℝ 1 Ψ x) {e : E ≃L[ℝ] E}
    (he : HasFDerivAt Ψ (e : E →L[ℝ] E) x) {φ : E → ℝ} (hφ : IntegrableAtFilter φ (𝓝 (Ψ x)) μ) :
    IntegrableAtFilter (fun y => φ (Ψ y)) (𝓝 x) μ := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨s, hs, hφs⟩ := hφ
  have hdet : (fderiv ℝ Ψ x).det ≠ 0 := by
    rw [he.fderiv]
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hdetc : ∀ y, ContDiffAt ℝ 1 Ψ y → ContinuousAt (fun y => (fderiv ℝ Ψ y).det) y := fun y hy =>
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hy.fderiv_right (m := 0) (by simp)).continuousAt
  let O := hΨ.toOpenPartialHomeomorph Ψ he one_ne_zero
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ O.source ∧ ContDiffAt ℝ 1 Ψ y ∧ Ψ y ∈ s ∧
      |(fderiv ℝ Ψ x).det| / 2 < |(fderiv ℝ Ψ y).det| :=
    (O.open_source.eventually_mem (hΨ.mem_toOpenPartialHomeomorph_source he one_ne_zero)).and
      ((hΨ.eventually (by simp)).and ((hΨ.continuousAt.eventually hs).and
        ((hdetc x hΨ).abs.eventually_const_lt (half_lt_self (abs_pos.2 hdet)))))
  obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.1 h1
  have h2 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hUo.measurableSet
    (fun y hy => ((hU y hy).2.1.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (O.injOn.mono fun y hy => (hU y hy).1) φ).1
      (hφs.mono_set (image_subset_iff.2 fun y hy => (hU y hy).2.2.1))
  have h0 : ∀ y ∈ U, 0 < |(fderiv ℝ Ψ y).det| := fun y hy =>
    (by positivity : 0 ≤ |(fderiv ℝ Ψ x).det| / 2).trans_lt (hU y hy).2.2.2
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  have h3 : ContinuousOn (fun y => |(fderiv ℝ Ψ y).det|⁻¹) U := fun y hy =>
    ((hdetc y (hU y hy).2.1).abs.inv₀ (h0 y hy).ne').continuousWithinAt
  have h4 : IntegrableOn (fun y => |(fderiv ℝ Ψ y).det|⁻¹ * (|(fderiv ℝ Ψ y).det| • φ (Ψ y)))
      U μ := by
    refine Integrable.bdd_mul (c := (|(fderiv ℝ Ψ x).det| / 2)⁻¹) h2
      (h3.aestronglyMeasurable hUo.measurableSet) ?_
    filter_upwards [ae_restrict_mem hUo.measurableSet] with y hy
    rw [norm_inv, Real.norm_eq_abs, abs_abs]
    exact inv_anti₀ (by positivity) (hU y hy).2.2.2.le
  refine h4.congr_fun (fun y hy => ?_) hUo.measurableSet
  beta_reduce
  rw [smul_eq_mul, inv_mul_cancel_left₀ (h0 y hy).ne']

/-- A map that identifies points only by `σ` maps small open sets that are invariant under `σ` to
open sets, if it maps a compact neighbourhood of one point to a neighbourhood. -/
theorem exists_isOpen_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {σ : X → X} {Q : X → Y} {x : X} {K : Set X} (hK : IsCompact K) (hKx : K ∈ 𝓝 x)
    (hQ : ContinuousOn Q K) (hinj : ∀ y ∈ K, ∀ y' ∈ K, Q y = Q y' → y' = y ∨ y' = σ y)
    (hopen : Q '' K ∈ 𝓝 (Q x)) :
    ∃ U ∈ 𝓝 x, ∀ O ⊆ U, IsOpen O → (∀ y ∈ O, σ y ∈ O) → IsOpen (Q '' O) := by
  refine ⟨K ∩ Q ⁻¹' interior (Q '' K), inter_mem hKx ((hQ.continuousAt hKx).preimage_mem_nhds
    (interior_mem_nhds.2 hopen)), fun O hO hOo hσ => ?_⟩
  have h1 : Q '' O = interior (Q '' K) ∩ (Q '' (K \ O))ᶜ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨(hO hy).2, ?_⟩
      rintro ⟨y', ⟨hy', hyO⟩, h⟩
      rcases hinj y (hO hy).1 y' hy' h.symm with rfl | rfl
      · exact hyO hy
      · exact hyO (hσ y hy)
    · rintro z ⟨hz, hz'⟩
      obtain ⟨y, hy, rfl⟩ := interior_subset hz
      exact ⟨y, by_contra fun h => hz' ⟨y, ⟨hy, h⟩, rfl⟩, rfl⟩
  rw [h1]
  exact isOpen_interior.inter ((hK.diff hOo).image_of_continuousOn
    (hQ.mono sdiff_subset)).isClosed.isOpen_compl

section

variable {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Coordinates in which a map that is even in the last variable has the form
`(t, η) ↦ (A t, W (t, η))`. -/
theorem exists_straight (hdim : finrank ℝ T = 2 * finrank ℂ E) {q : T × ℂ → E × ℂ}
    (hq : ContDiffAt ℝ 2 q 0) (hq0 : q 0 = 0) (hη : ∀ η, (fderiv ℝ q 0 (0, η)).1 = 0)
    (ht : ∀ t, (fderiv ℝ q 0 (t, 0)).1 = 0 → t = 0) {N : Set (T × ℂ)} (hN : N ∈ 𝓝 0)
    (hinj : ∀ y ∈ N, ∀ y' ∈ N, q y = q y' ↔ y' = y ∨ y' = (y.1, -y.2))
    (hopen : ∀ N ∈ 𝓝 (0 : T × ℂ), q '' N ∈ 𝓝 0) :
    ∃ (A : T ≃L[ℝ] E) (O : OpenPartialHomeomorph (T × ℂ) (T × ℂ)) (W : T × ℂ → ℂ),
      (0 ∈ O.source ∧ O 0 = 0 ∧ ContDiffAt ℝ 1 O.symm 0 ∧
        ∃ e : (T × ℂ) ≃L[ℝ] T × ℂ, HasFDerivAt O.symm (e : T × ℂ →L[ℝ] T × ℂ) 0) ∧
      (∀ x ∈ O.target, (O.symm x).2 = x.2 ∧ q (O.symm x) = (A x.1, W x)) ∧
      ∃ ρ > 0, ball 0 ρ ⊆ O.target ∧ ContDiffOn ℝ 2 W (ball 0 ρ) ∧
        (∀ x ∈ ball 0 ρ, ∀ x' ∈ ball 0 ρ, (A x.1, W x) = (A x'.1, W x') ↔
          x' = x ∨ x' = (x.1, -x.2)) ∧
        ∀ U ⊆ ball 0 ρ, IsOpen U → (∀ x ∈ U, (x.1, -x.2) ∈ U) →
          IsOpen ((fun x : T × ℂ => (A x.1, W x)) '' U) := by
  have := FiniteDimensional.complete ℝ T
  have := FiniteDimensional.proper ℝ (T × ℂ)
  obtain ⟨A, hA⟩ := FurtherTheory.Faithful.exists_equiv_of_injective
    (G' := (ContinuousLinearMap.fst ℝ E ℂ).comp
      ((fderiv ℝ q 0).comp (ContinuousLinearMap.inl ℝ T ℂ)))
    ((injective_iff_map_eq_zero _).2 fun t h => ht t h) hdim
  have hAt : ∀ t, A t = (fderiv ℝ q 0 (t, 0)).1 := fun t => DFunLike.congr_fun hA t
  let Φ : T × ℂ → T × ℂ := fun y => (A.symm (q y).1, y.2)
  have hΦ : ContDiffAt ℝ 2 Φ 0 :=
    (A.symm.contDiff.contDiffAt.comp 0 hq.fst).prodMk contDiffAt_snd
  have hΦ' : HasFDerivAt Φ (ContinuousLinearEquiv.refl ℝ (T × ℂ) : T × ℂ →L[ℝ] T × ℂ) 0 := by
    refine ((A.symm.hasFDerivAt.comp 0 (hasFDerivAt_fst.comp 0
      (hq.differentiableAt two_ne_zero).hasFDerivAt)).prodMk hasFDerivAt_snd).congr_fderiv
        (ContinuousLinearMap.ext fun y => Prod.ext ?_ rfl)
    change A.symm (fderiv ℝ q 0 y).1 = y.1
    have h1 : y = (y.1, 0) + (0, y.2) := by simp
    rw [h1, map_add, Prod.fst_add, hη, add_zero, ← hAt, A.symm_apply_apply, Prod.fst_add, add_zero]
  let O := hΦ.toOpenPartialHomeomorph Φ hΦ' two_ne_zero
  have hO : ∀ y, O y = (A.symm (q y).1, y.2) := fun y => rfl
  have h0 : (0 : T × ℂ) ∈ O.source := hΦ.mem_toOpenPartialHomeomorph_source hΦ' two_ne_zero
  have hO0 : O 0 = 0 := by rw [hO, hq0, Prod.fst_zero, map_zero]; rfl
  have h0' : (0 : T × ℂ) ∈ O.target := hO0 ▸ O.map_source h0
  have hs0 : O.symm 0 = 0 := by conv_lhs => rw [← hO0, O.left_inv h0]
  have hΨ : ContDiffAt ℝ 2 O.symm 0 := O.contDiffAt_symm h0' (by rw [hs0]; exact hΦ')
    (by rw [hs0]; exact hΦ)
  have htar : ∀ x ∈ O.target, (O.symm x).2 = x.2 ∧ (q (O.symm x)).1 = A x.1 := fun x hx => by
    have h1 : (A.symm (q (O.symm x)).1, (O.symm x).2) = x := O.right_inv hx
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact ⟨h3, by rw [← h2, A.apply_symm_apply]⟩
  let W : T × ℂ → ℂ := fun x => (q (O.symm x)).2
  have hW : ∀ x ∈ O.target, q (O.symm x) = (A x.1, W x) := fun x hx => Prod.ext (htar x hx).2 rfl
  refine ⟨A, O, W, ⟨h0, hO0, hΨ.of_le (by norm_num), _,
    O.hasFDerivAt_symm h0' (by rw [hs0]; exact hΦ')⟩, fun x hx => ⟨(htar x hx).1, hW x hx⟩, ?_⟩
  have hσ : ContinuousAt (fun y : T × ℂ => (y.1, -y.2)) 0 := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 (0 : T × ℂ), y ∈ N ∧ (y.1, -y.2) ∈ N ∧ (y.1, -y.2) ∈ O.source ∧
      ContDiffAt ℝ 2 q y :=
    (eventually_mem_set.2 hN).and ((hσ.eventually_mem (by simpa [Prod.mk_zero_zero] using hN)).and
      ((hσ.eventually_mem (O.open_source.mem_nhds (by simpa [Prod.mk_zero_zero] using h0))).and
        (hq.eventually (by simp))))
  have h2 : ∀ᶠ x in 𝓝 (0 : T × ℂ), x ∈ O.target ∧ ContDiffAt ℝ 2 O.symm x ∧ (O.symm x ∈ N ∧
      ((O.symm x).1, -(O.symm x).2) ∈ N ∧ ((O.symm x).1, -(O.symm x).2) ∈ O.source ∧
        ContDiffAt ℝ 2 q (O.symm x)) :=
    (O.open_target.eventually_mem h0').and ((hΨ.eventually (by simp)).and
      (hΨ.continuousAt.eventually (hs0.symm ▸ h1)))
  obtain ⟨ρ₀, hρ₀, hK⟩ := nhds_basis_closedBall.eventually_iff.1 h2
  have hKσ : ∀ x ∈ closedBall (0 : T × ℂ) ρ₀, (x.1, -x.2) ∈ closedBall (0 : T × ℂ) ρ₀ := by
    intro x hx
    rw [mem_closedBall_zero_iff, Prod.norm_def] at hx ⊢
    rwa [norm_neg]
  have hσΨ : ∀ x ∈ closedBall (0 : T × ℂ) ρ₀, O.symm (x.1, -x.2) = ((O.symm x).1, -(O.symm x).2) :=
    fun x hx => by
      obtain ⟨h3, -, h4, h5, h6, -⟩ := hK hx
      rw [← O.left_inv h6, hO, ← (hinj _ h4 _ h5).2 (.inr rfl)]
      have h7 : (A.symm (q (O.symm x)).1, (O.symm x).2) = x := O.right_inv h3
      rw [← congrArg Prod.fst h7, (htar x h3).1]
  have hQ : ∀ x ∈ closedBall (0 : T × ℂ) ρ₀, ∀ x' ∈ closedBall (0 : T × ℂ) ρ₀,
      (A x.1, W x) = (A x'.1, W x') ↔ x' = x ∨ x' = (x.1, -x.2) := fun x hx x' hx' => by
    obtain ⟨h3, -, h4, -⟩ := hK hx
    obtain ⟨h3', -, h4', -⟩ := hK hx'
    rw [← hW x h3, ← hW x' h3', hinj _ h4 _ h4', ← hσΨ x hx, O.symm.injOn.eq_iff h3' h3,
      O.symm.injOn.eq_iff h3' (hK (hKσ x hx)).1]
  have hWs : ∀ x ∈ closedBall (0 : T × ℂ) ρ₀, ContDiffAt ℝ 2 W x := fun x hx => by
    obtain ⟨-, h3, -, -, -, h4⟩ := hK hx
    exact (h4.comp x h3).snd
  obtain ⟨U, hU, hUo⟩ := exists_isOpen_image (σ := fun x : T × ℂ => (x.1, -x.2))
    (Q := fun x : T × ℂ => (A x.1, W x)) (isCompact_closedBall 0 ρ₀) (closedBall_mem_nhds 0 hρ₀)
    (fun x hx => ((A.continuous.comp continuous_fst).continuousAt.prodMk
      (hWs x hx).continuousAt).continuousWithinAt) (fun x hx x' hx' => (hQ x hx x' hx').1) (by
      have h3 := hopen _ (hs0 ▸ O.symm.image_mem_nhds h0' (closedBall_mem_nhds 0 hρ₀))
      have h4 : (A (0 : T × ℂ).1, W 0) = 0 := by rw [← hW 0 h0', hs0, hq0]
      rw [h4]
      refine mem_of_superset h3 ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (hW x (hK hx).1).symm⟩)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 (inter_mem hU (closedBall_mem_nhds 0 hρ₀))
  exact ⟨ρ, hρ, fun x hx => (hK (hρU hx).2).1, fun x hx => (hWs x (hρU hx).2).contDiffWithinAt,
    fun x hx x' hx' => hQ x (hρU hx).2 x' (hρU hx').2,
    fun V hV => hUo V (hV.trans fun x hx => (hρU hx).1)⟩

/-- **A pluriharmonic function near a branch locus** whose negative part is integrable upstairs is a
multiple of the logarithm of a distance, up to a bounded function. -/
theorem exists_log_of_prod [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ T = 2 * finrank ℂ E) {q : T × ℂ → E × ℂ} (hq : ContDiffAt ℝ 2 q 0)
    (hq0 : q 0 = 0) (hη : ∀ η, (fderiv ℝ q 0 (0, η)).1 = 0)
    (ht : ∀ t, (fderiv ℝ q 0 (t, 0)).1 = 0 → t = 0) {N : Set (T × ℂ)} (hN : N ∈ 𝓝 0)
    (hinj : ∀ y ∈ N, ∀ y' ∈ N, q y = q y' ↔ y' = y ∨ y' = (y.1, -y.2))
    (hopen : ∀ N ∈ 𝓝 (0 : T × ℂ), q '' N ∈ 𝓝 0) {H : E × ℂ → ℝ}
    (hH : ∀ᶠ y in 𝓝 (0 : T × ℂ), y.2 ≠ 0 → IsPluriharmonicAt H (q y))
    (hint : IntegrableAtFilter (fun y => min (H (q y)) 0) (𝓝 0) (μ.prod volume)) :
    ∃ (a C : ℝ) (d : E × ℂ → ℝ), (∀ᶠ z in 𝓝 0, ContinuousAt d z) ∧ (∀ z, 0 ≤ d z) ∧
      ∀ᶠ y in 𝓝 (0 : T × ℂ), (d (q y) = 0 ↔ y.2 = 0) ∧
        (y.2 ≠ 0 → |H (q y) - a * Real.log (d (q y))| ≤ C) := by
  obtain ⟨A, O, W, ⟨h0, hO0, hΨ, e, he⟩, htar, ρ, hρ, hρt, hW, hWi, hWo⟩ :=
    exists_straight hdim hq hq0 hη ht hN hinj hopen
  have hs0 : O.symm 0 = 0 := by conv_lhs => rw [← hO0, O.left_inv h0]
  have hW0 : W 0 = 0 := by
    have h1 := (htar 0 (hO0 ▸ O.map_source h0)).2
    rw [hs0, hq0] at h1
    exact (congrArg Prod.snd h1).symm
  -- the function and its integral in the coordinates
  have hH' : ∀ᶠ x in 𝓝 (0 : T × ℂ), x.2 ≠ 0 → IsPluriharmonicAt H (A x.1, W x) := by
    filter_upwards [hΨ.continuousAt.eventually (hs0.symm ▸ hH),
      (O.open_target.eventually_mem (hO0 ▸ O.map_source h0))] with x h1 h2
    rwa [(htar x h2).1, (htar x h2).2] at h1
  obtain ⟨s, hs, hsi⟩ := integrableAtFilter_comp (μ := μ.prod volume) hΨ he (hs0.symm ▸ hint)
  obtain ⟨ρ₁, hρ₁, hρ₁s⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem (inter_mem hs hH') (ball_mem_nhds 0 hρ))
  have hint' : IntegrableOn (fun x : T × ℂ => min (H (A x.1, W x)) 0) (ball 0 ρ₁) (μ.prod volume) :=
    (hsi.mono_set fun x hx => (hρ₁s hx).1.1).congr_fun (fun x hx => by
      beta_reduce
      rw [(htar x (hρt (hρ₁s hx).2)).2]) measurableSet_ball
  have hmem : ∀ {ε : ℝ} {t : T} {η : ℂ}, (t, η) ∈ ball (0 : T × ℂ) ε ↔ ‖t‖ < ε ∧ ‖η‖ < ε := by
    simp [Prod.norm_def]
  have hρ₁ρ : ∀ {x : T × ℂ}, x ∈ ball (0 : T × ℂ) ρ₁ → x ∈ ball (0 : T × ℂ) ρ :=
    fun hx => (hρ₁s hx).2
  have hnorm : ∀ t : T, ‖t‖ < ρ₁ → ‖t‖ < ρ := fun t ht =>
    (hmem.1 (hρ₁ρ (hmem.2 ⟨ht, by rwa [norm_zero (E := ℂ)]⟩))).1
  have hWc : ∀ x ∈ ball (0 : T × ℂ) ρ, ContinuousAt W x := fun x hx =>
    hW.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)
  -- a neighbourhood covered by the coordinates
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 (hWo (ball 0 ρ₁) (fun _ => hρ₁ρ) isOpen_ball
    fun x hx => hmem.2 ⟨(hmem.1 hx).1, by rw [norm_neg]; exact (hmem.1 hx).2⟩)
    0 ⟨0, mem_ball_self hρ₁, by simp [hW0]⟩
  obtain ⟨g, hg⟩ : ∃ g : E → ℂ, ∀ z, g z = W (A.symm z, 0) := ⟨_, fun _ => rfl⟩
  have hg0 : g 0 = 0 := by rw [hg, map_zero, Prod.mk_zero_zero, hW0]
  have hgc : ∀ z, ‖A.symm z‖ < ρ → ContinuousAt g z := fun z hz => by
    rw [funext hg]
    exact (hWc (A.symm z, 0) (hmem.2 ⟨hz, by rwa [norm_zero]⟩)).comp
      (f := fun z => (A.symm z, (0 : ℂ))) (by fun_prop)
  have h1 : ∀ᶠ z in 𝓝 (0 : E), ‖A.symm z‖ < ρ₁ ∧ ‖g z‖ < ε / 2 ∧ ‖z‖ < ε := by
    have h2 : ContinuousAt (fun z => ‖A.symm z‖) 0 := by fun_prop
    refine (h2.eventually_lt_const (by simpa)).and
      (((hgc 0 (by simpa)).norm.eventually_lt_const (by simpa [hg0])).and
        (continuous_norm.continuousAt.eventually_lt_const (by simpa)))
  obtain ⟨δ, hδ, hδz⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hcov : ∀ z ∈ ball (0 : E) δ, ∀ w ∈ ball (0 : ℂ) ε, ∃ η, ‖η‖ < ρ₁ ∧ w = W (A.symm z, η) :=
    fun z hz w hw => by
      obtain ⟨x, hx, hxz⟩ := hεW (show (z, w) ∈ ball 0 ε by
        rw [mem_ball_zero_iff, Prod.norm_def]
        exact max_lt (hδz z hz).2.2 (mem_ball_zero_iff.1 hw))
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxz
      exact ⟨x.2, (hmem.1 hx).2, by rw [A.symm_apply_apply]⟩
  have hHL : ∀ z ∈ ball (0 : E) δ, ∀ w ∈ ball (0 : ℂ) (2 * (ε / 2)), w ≠ g z →
      IsPluriharmonicAt H (z, w) := fun z hz w hw hwg => by
    obtain ⟨η, hη, rfl⟩ := hcov z hz w (by rwa [mul_div_cancel₀ ε two_ne_zero] at hw)
    have h2 := (hρ₁s (hmem.2 ⟨(hδz z hz).1, hη⟩)).1.2 fun h3 => hwg (by
      change η = 0 at h3
      rw [hg, h3])
    rwa [A.apply_symm_apply] at h2
  -- almost all slices have integrals
  have hae : ∀ᵐ t ∂μ, t ∈ ball (0 : T) ρ₁ →
      IntegrableOn (fun η => min (H (A t, W (t, η))) 0) (ball 0 ρ₁) := by
    rw [IntegrableOn, ← Prod.mk_zero_zero, ← ball_prod_same, ← Measure.prod_restrict] at hint'
    exact (ae_restrict_iff' measurableSet_ball).1 hint'.prod_right_ae
  have hD : ball 0 δ ⊆ closure
      (A '' {t | IntegrableOn (fun η => min (H (A t, W (t, η))) 0) (ball 0 ρ₁)}) := fun z hz => by
    have h2 := (Measure.dense_of_ae hae).open_subset_closure_inter isOpen_ball
      (mem_ball_zero_iff.2 (hδz z hz).1)
    rw [← A.apply_symm_apply z]
    exact image_closure_subset_closure_image A.continuous
      (mem_image_of_mem A (closure_mono (fun t ht => ht.2 ht.1) h2))
  have hlog : ∀ z ∈ A '' {t | IntegrableOn (fun η => min (H (A t, W (t, η))) 0) (ball 0 ρ₁)} ∩
      ball 0 δ, ∃ a C : ℝ, ∀ᶠ w in 𝓝[≠] g z, |H (z, w) - a * Real.log ‖w - g z‖| ≤ C := by
    rintro _ ⟨⟨t, hti, rfl⟩, hz⟩
    obtain ⟨h2, h3, h4⟩ := hδz _ hz
    rw [A.symm_apply_apply] at h2
    have hgt : g (A t) = W (t, 0) := by rw [hg, A.symm_apply_apply]
    have hWt : ∀ η : ℂ, ‖η‖ < ρ₁ → ContDiffAt ℝ 2 (fun η => W (t, η)) η := fun η hη =>
      (hW.contDiffAt (isOpen_ball.mem_nhds (hρ₁ρ (hmem.2 ⟨h2, hη⟩)))).comp η (by fun_prop)
    obtain ⟨r, hr, hrW⟩ := Metric.eventually_nhds_iff_ball.1
      ((((hWt 0 (by simpa)).continuousAt.sub continuousAt_const).norm.eventually_lt_const
        (by simpa [hgt] : ‖W (t, 0) - g (A t)‖ < ε / 2)).and
          (continuous_norm.continuousAt.eventually_lt_const (by simpa : ‖(0 : ℂ)‖ < ρ₁)))
    have hhar : InnerProductSpace.HarmonicOnNhd (fun w => H (A t, g (A t) + w))
        (ball 0 (ε / 2) \ {0}) := fun w ⟨hw, hw0⟩ => by
      rw [mem_ball_zero_iff] at hw
      have h5 : ContinuousAt (fun x : E × ℂ => x.2 - g x.1) (A t, g (A t) + w) :=
        continuousAt_snd.sub ((hgc (A t) (by
          rw [A.symm_apply_apply]
          exact hnorm t h2)).comp (f := Prod.fst) continuousAt_fst)
      have h6 : (A t, g (A t)) + w • ((0 : E), (1 : ℂ)) = (A t, g (A t) + w) := by simp
      have h7 := harmonicAt_line (f := H) (z := (A t, g (A t))) (v := (0, 1)) (w := w) (by
        rw [h6]
        filter_upwards [h5.eventually_ne (y := 0) (by simpa using hw0),
          (isOpen_ball.prod isOpen_ball).mem_nhds (show (A t, g (A t) + w) ∈
            ball 0 δ ×ˢ ball 0 (2 * (ε / 2)) from ⟨hz, mem_ball_zero_iff.2
              ((norm_add_le _ _).trans_lt (by linarith))⟩)] with x h8 h9
        exact hHL x.1 h9.1 x.2 h9.2 (sub_ne_zero.1 h8))
      simpa using h7
    obtain ⟨a, C, haC⟩ := exists_abs_sub_log_le_of_integrableOn (half_pos hε) hr hhar
      (W := fun η => W (t, η) - g (A t))
      (fun η hη => ((hWt η (hrW η hη).2).sub contDiffAt_const).contDiffWithinAt)
      (fun η hη => mem_ball_zero_iff.2 (hrW η hη).1) (by rw [hgt, sub_self])
      (fun η hη => by
        have h5 := hρ₁ρ (hmem.2 ⟨h2, (hrW η hη).2⟩)
        have h6 := hρ₁ρ (hmem.2 ⟨h2, (norm_neg η).trans_lt (hrW η hη).2⟩)
        exact congrArg (· - g (A t)) (congrArg Prod.snd ((hWi _ h5 _ h6).2 (.inr rfl))).symm)
      (fun η hη η' hη' h => by
        have h5 := hρ₁ρ (hmem.2 ⟨h2, (hrW η hη).2⟩)
        have h6 := hρ₁ρ (hmem.2 ⟨h2, (hrW η' hη').2⟩)
        simpa using (hWi _ h5 _ h6).1 (Prod.ext rfl (sub_left_injective h)))
      (fun s hs => by
        have h5 : ∀ x ∈ ball (0 : T) ρ₁ ×ˢ ball (0 : ℂ) s, x ∈ ball (0 : T × ℂ) ρ := fun x hx =>
          hρ₁ρ (hmem.2 ⟨mem_ball_zero_iff.1 hx.1, (hrW x.2 (ball_subset_ball hs.2.le hx.2)).2⟩)
        have h6 := (hWo _ h5 (isOpen_ball.prod isOpen_ball) fun x hx => ⟨hx.1, by
          rw [mem_ball_zero_iff, norm_neg]
          exact mem_ball_zero_iff.1 hx.2⟩).preimage
            (by fun_prop : Continuous fun w : ℂ => (A t, g (A t) + w))
        refine (congrArg IsOpen (Set.ext fun w => ⟨?_, ?_⟩)).mpr h6
        · rintro ⟨η, hη, rfl⟩
          exact ⟨(t, η), ⟨mem_ball_zero_iff.2 h2, hη⟩, by simp⟩
        · rintro ⟨⟨t', η⟩, hη, h7⟩
          obtain ⟨h8, h9⟩ := Prod.ext_iff.1 h7
          obtain rfl : t' = t := A.injective h8
          exact ⟨η, hη.2, sub_eq_iff_eq_add'.2 h9⟩)
      (hti.mono_set (fun η hη => mem_ball_zero_iff.2 (hrW η hη).2) |>.congr_fun (fun η _ => by
        beta_reduce
        rw [add_sub_cancel]) measurableSet_ball)
    refine ⟨a, C, ?_⟩
    have h5 : Tendsto (fun w => w - g (A t)) (𝓝[≠] g (A t)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        ((continuous_sub_right (g (A t))).tendsto' _ _ (sub_self _)),
        eventually_mem_nhdsWithin.mono fun w hw => sub_ne_zero.2 hw⟩
    filter_upwards [h5.eventually haC] with w hw
    rwa [add_sub_cancel] at hw
  obtain ⟨a, C, haC⟩ := exists_abs_sub_log_le (H := H) (g := g) hδ (half_pos hε)
    (fun z hz => (hgc z (hnorm _ (hδz z hz).1)).continuousWithinAt)
    (fun z hz => mem_ball_zero_iff.2 (hδz z hz).2.1) hHL hD hlog
  refine ⟨a, C, fun z => ‖z.2 - g z.1‖, ?_, fun z => norm_nonneg _, ?_⟩
  · have h2 : ContinuousAt (fun z : E × ℂ => ‖A.symm z.1‖) 0 := by fun_prop
    exact (h2.eventually_lt_const (by simpa : ‖A.symm (0 : E × ℂ).1‖ < ρ)).mono fun z hz =>
      (continuousAt_snd.sub ((hgc z.1 hz).comp continuousAt_fst)).norm
  · have h2 : ContinuousAt (fun x : T × ℂ => ‖A x.1‖) 0 := by fun_prop
    have h3 := (isOpen_ball.eventually_mem (mem_ball_self hρ₁)).and
      ((h2.eventually_lt_const (by simpa : ‖A (0 : T × ℂ).1‖ < δ / 2)).and
        ((hWc 0 (mem_ball_self hρ)).norm.eventually_lt_const (by simpa [hW0] : ‖W 0‖ < ε / 2)))
    filter_upwards [(O.continuousAt h0).eventually (by rwa [hO0]),
      O.open_source.eventually_mem h0] with y ⟨h4, h5, h6⟩ hy
    obtain ⟨h7, h8⟩ := htar (O y) (O.map_source hy)
    rw [O.left_inv hy] at h7 h8
    rw [h7, h8]
    generalize O y = x at h4 h5 h6
    have h9 := hWi x (hρ₁ρ h4) (x.1, 0) (hρ₁ρ (hmem.2 ⟨(hmem.1 h4).1, by rwa [norm_zero]⟩))
    have h10 : ‖W x - g (A x.1)‖ = 0 ↔ x.2 = 0 := by
      rw [norm_eq_zero, sub_eq_zero, hg, A.symm_apply_apply]
      refine ⟨fun h => ?_, fun h => by rw [← h]⟩
      rcases h9.1 (Prod.ext rfl h) with h11 | h11
      · exact (congrArg Prod.snd h11).symm
      · exact neg_eq_zero.1 (congrArg Prod.snd h11).symm
    exact ⟨h10, fun h => haC _ (mem_ball_zero_iff.2 h5) _ (mem_ball_zero_iff.2 h6) fun h11 => h
      (h10.1 (by rw [h11, sub_self, norm_zero]))⟩

/-- **A pluriharmonic function near a branch locus of codimension one** whose negative part is
integrable upstairs is a multiple of the logarithm of a distance, up to a bounded function. -/
theorem exists_log_of_slices {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [μ.IsAddHaarMeasure]
    (hdim : finrank ℝ V = finrank ℝ T + 2) {q : T × ℂ → V} (hq : ContDiffAt ℝ 2 q 0)
    (hη : ∀ η, fderiv ℝ q 0 (0, η) = 0) (ht : ∀ t, fderiv ℝ q 0 (t, 0) = 0 → t = 0)
    {N : Set (T × ℂ)} (hN : N ∈ 𝓝 0)
    (hinj : ∀ y ∈ N, ∀ y' ∈ N, q y = q y' ↔ y' = y ∨ y' = (y.1, -y.2))
    (hopen : ∀ N ∈ 𝓝 (0 : T × ℂ), q '' N ∈ 𝓝 (q 0)) {f : V → ℝ}
    (hf : ∀ᶠ y in 𝓝 (0 : T × ℂ), y.2 ≠ 0 → IsPluriharmonicAt f (q y))
    (hint : IntegrableAtFilter (fun y => min (f (q y)) 0) (𝓝 0) (μ.prod volume)) :
    ∃ (a C : ℝ) (d : V → ℝ), (∀ᶠ z in 𝓝 (q 0), ContinuousAt d z) ∧ (∀ z, 0 ≤ d z) ∧
      ∀ᶠ y in 𝓝 (0 : T × ℂ), (d (q y) = 0 ↔ y.2 = 0) ∧
        (y.2 ≠ 0 → |f (q y) - a * Real.log (d (q y))| ≤ C) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  obtain ⟨v, hv⟩ := FurtherTheory.Faithful.exists_transversal
    (L := (fderiv ℝ q 0).comp (ContinuousLinearMap.inl ℝ T ℂ))
    ((injective_iff_map_eq_zero _).2 ht) (by omega)
  have hv0 : v ≠ 0 := fun h => one_ne_zero (hv 1 0 (by rw [h, smul_zero, map_zero])).1
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv0
  let Λ := (ContinuousLinearEquiv.equivOfRightInverse ℓ (ContinuousLinearMap.toSpanSingleton ℂ v)
    fun a => by simp [hℓ]).trans (ContinuousLinearEquiv.prodComm ℂ ℂ ℓ.ker)
  have hΛ : ∀ z, (Λ z).1 = 0 → z = ℓ z • v := fun z hz => sub_eq_zero.1 (congrArg Subtype.val hz)
  let ΛR : V →L[ℝ] ℓ.ker × ℂ := (Λ : V →L[ℂ] ℓ.ker × ℂ).restrictScalars ℝ
  have hq' : HasFDerivAt (fun y => Λ (q y - q 0)) (ΛR.comp (fderiv ℝ q 0)) 0 :=
    ΛR.hasFDerivAt.comp 0 ((hq.differentiableAt two_ne_zero).hasFDerivAt.sub_const (q 0))
  have hdim' : finrank ℝ T = 2 * finrank ℂ ℓ.ker := by
    have h1 := Λ.toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_self] at h1
    have h2 := finrank_real_of_complex V
    omega
  obtain ⟨a, C, d, hd, hd0, hdf⟩ := exists_log_of_prod (μ := μ) (q := fun y => Λ (q y - q 0))
    (H := fun z => f (q 0 + Λ.symm z)) hdim'
    (ΛR.contDiff.contDiffAt.comp 0 (hq.sub contDiffAt_const)) (by rw [sub_self, map_zero])
    (fun η => by
      rw [hq'.fderiv, ContinuousLinearMap.comp_apply, hη, map_zero, Prod.fst_zero]) (fun t h => by
      rw [hq'.fderiv] at h
      exact (hv _ _ (hΛ _ h).symm).2) hN (fun y hy y' hy' => by
      rw [← hinj y hy y' hy', Λ.injective.eq_iff, sub_left_inj]) (fun N hN => by
      have h1 := (Λ.toHomeomorph.isOpenMap.comp (isOpenMap_sub_right (q 0))).image_mem_nhds
        (hopen N hN)
      rw [Function.comp_apply, sub_self, ← image_comp] at h1
      simpa using h1) (hf.mono fun y hy h => by
      have h1 : q 0 + Λ.symm (Λ (q y - q 0)) = q y := by simp
      exact (h1.symm ▸ hy h).comp (κ := fun z => q 0 + Λ.symm z)
        (contDiffAt_const.add Λ.symm.contDiff.contDiffAt)) (by simpa using hint)
  refine ⟨a, C, fun z => d (Λ (z - q 0)), ?_, fun z => hd0 _,
    hdf.mono fun y hy => by simpa using hy⟩
  have h1 : Continuous fun z => Λ (z - q 0) := by fun_prop
  exact ((h1.tendsto' (q 0) 0 (by simp)).eventually hd).mono fun z hz =>
    hz.comp (f := fun z => Λ (z - q 0)) h1.continuousAt

end

end FurtherNotions.HitchinFormula

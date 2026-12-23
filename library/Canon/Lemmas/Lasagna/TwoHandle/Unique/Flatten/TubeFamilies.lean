/-
Families of the tubes carrying the flat discs to moving sheets.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Flatten.Motion
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedPerturbationFibre

/-!
# The families of the tubes

Sheets `z s` with fields of normal parts `b s`, flat at both ends, are reached from the flat discs
through the strands by families of thin tubes: the motions `Θ` of the points and of the normal
parts at the centres, cut off radially, followed at each time by a small perturbation of the
fibres, which is the identity at both ends.

## Main results

* `Lasagna.exists_tubeFamilies`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The normal parts of a smooth family of fields along a smooth family of graphs are smooth. -/
theorem contDiffOn_graphNormalPart_family {U : Set ℂ} (hU : IsOpen U) {z : ℝ → ℂ → ℂ}
    {ν : ℝ → ℂ → ℂ × ℂ} (hz : ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ U))
    (hν : ContDiffOn ℝ ∞ (uncurry ν) (univ ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => Manifold.graphNormalPart (z p.1) p.2 (ν p.1 p.2))
      (univ ×ˢ U) := by
  have hd : ∀ p ∈ (univ : Set ℝ) ×ˢ U, ∀ u,
      fderiv ℝ (z p.1) p.2 u = fderiv ℝ (uncurry z) p ((0 : ℝ), u) := by
    rintro ⟨s, w⟩ hp u
    have h1 : HasFDerivAt (uncurry z) (fderiv ℝ (uncurry z) (s, w)) (s, w) :=
      ((hz.contDiffAt ((isOpen_univ.prod hU).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (z s) ((fderiv ℝ (uncurry z) (s, w)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) w := by
      simpa [Function.comp_def] using h1.comp w (hasFDerivAt_prodMk_right s w)
    rw [h2.fderiv]
    simp
  refine (hν.snd.sub ((hz.fderiv_of_isOpen (isOpen_univ.prod hU) le_rfl).clm_apply
    ((contDiffOn_const (c := (0 : ℝ))).prodMk hν.fst))).congr fun p hp => ?_
  simp only [Manifold.graphNormalPart, hd p hp]
  rfl

/-- A radial cut-off of the discs: `1` up to the radius `δ` and `0` from `3δ/2` on. -/
theorem exists_radialCutOff {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ ContDiff ℝ ∞ (fun w : ℂ => β ‖w‖) ∧ (∀ s ≤ δ, β s = 1) ∧
      (∀ s, 3 / 2 * δ ≤ s → β s = 0) ∧ ∀ s, β s ∈ Icc (0 : ℝ) 1 := by
  let β : ℝ → ℝ := fun s => Real.smoothTransition ((3 / 2 * δ - s) / (δ / 2))
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hβ1 : ∀ s ≤ δ, β s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (half_pos hδ)]; linarith)
  refine ⟨β, hβ, contDiff_iff_contDiffAt.2 fun w => ?_, hβ1, fun s hs => ?_,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · rcases eq_or_ne w 0 with rfl | hw
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with y hy
        using hβ1 _ (mem_ball_zero_iff.1 hy).le
    · exact hβ.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ).le)

/-- A smooth parameter over a smaller disc, cut off inside it, is smooth everywhere. -/
theorem contDiff_cutParameter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D U : Set ℂ} (hD : IsClosed D) (hU : IsOpen U) (hDU : D ⊆ U) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ w ∉ D, χ w = 0) {v : ℝ → ℂ → P}
    (hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ U)) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContDiff ℝ ∞ (uncurry fun t w => χ w • v (τ t) w) :=
  contDiff_iff_contDiffAt.2 fun ⟨t, w⟩ => by
    by_cases hw : w ∈ D
    · exact (hχ.contDiffAt.comp (t, w) contDiffAt_snd).smul
        (ContDiffAt.comp (g := uncurry v) (f := fun p : ℝ × ℂ => (τ p.1, p.2)) (t, w)
          (hv.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hDU hw⟩))
          ((hτ.contDiffAt.comp (t, w) contDiffAt_fst).prodMk contDiffAt_snd))
    · refine (contDiffAt_const (c := (0 : P))).congr_of_eventuallyEq ?_
      filter_upwards [(hD.isOpen_compl.preimage continuous_snd).mem_nhds (x := (t, w)) hw] with p hp
      show χ p.2 • v (τ p.1) p.2 = 0
      rw [hχ0 p.2 hp, zero_smul]

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Small cut-off displacements around the points of one component, with parameters from a base,
are supported families. -/
theorem exists_fibreShift (i : Fin m) {B : ContDiffBump (0 : ℂ)}
    (hB : ∀ a : Strand k, B.rOut < 1 - ‖a.point‖) :
    ∃ η > (0 : ℝ), ∀ {V D : Set ℂ} (q : ℝ → ℂ → Strand k → ℂ × ℂ), ContDiff ℝ ∞ (uncurry q) →
      (∀ w, q 0 w = 0) → IsCompact D → D ⊆ V → (∀ t, ∀ w ∉ D, q t w = 0) →
      (∀ t w, ‖q t w‖ < η) →
      Manifold.IsSupportedFamily (V ×ˢ ball (0 : ℂ) 1) fun t (p : ℂ × ℂ) => (p.1, p.2 +
        bumpShift B (fun a : {a : Strand k // a.1 = i} => a.1.point) (fun a => q t p.1 a.1) p.2) := by
  let p : {a : Strand k // a.1 = i} → ℂ := fun a => a.1.point
  have hv : ContDiff ℝ ∞ fun q : (Strand k → ℂ × ℂ) × ℂ =>
      fun a : {a : Strand k // a.1 = i} => q.1 a.1 :=
    contDiff_pi.2 fun a => (contDiff_apply ℝ (ℂ × ℂ) a.1).comp contDiff_fst
  have hG : ContDiff ℝ ∞ (uncurry fun (q : Strand k → ℂ × ℂ) (x : ℂ) =>
      bumpShift B p (fun a => q a.1) x) :=
    ContDiff.comp (g := uncurry (bumpShift B p))
      (f := fun q : (Strand k → ℂ × ℂ) × ℂ => (fun a => q.1 a.1, q.2))
      contDiff_bumpShift (hv.prodMk contDiff_snd)
  exact Manifold.exists_forall_isSupportedFamily_add_fibre (A := ℂ)
    (O := ball (0 : ℂ) 1)
    (G := fun (q : Strand k → ℂ × ℂ) (x : ℂ) => bumpShift B p (fun a => q a.1) x) hG
    (fun x => bumpShift_zero x)
    (isCompact_iUnion fun a : {a : Strand k // a.1 = i} => isCompact_closedBall (p a) B.rOut)
    (iUnion_subset fun a => closedBall_subset_ball' (by
      rw [dist_zero_right]; linarith [hB a.1]))
    fun q x hx => bumpShift_eq_zero _ hx

/-- Near a point of a strand the perturbed and moved fibres are affine, with the value and factor
of the sheet. -/
theorem eventually_shift_eq {a : Strand k} {B : ContDiffBump (0 : ℂ)}
    (hsep : ∀ c : Strand k, a.1 = c.1 → a ≠ c → B.rOut + B.rIn ≤ dist a.point c.point)
    {Φ : ℂ → ℂ} {z₀ b₀ : ℂ} {ρ : ℝ} (hb₀ : b₀ ≠ 0)
    (hΦ : ∀ y ∈ ball a.point ρ, Φ y = z₀ + -Complex.I * b₀ * (y - a.point))
    {z b : ℂ → ℂ} {v : ℂ → Strand k → ℂ × ℂ} {w : ℂ} (hz : ContDiffAt ℝ ∞ z w)
    (hb : ContDiffAt ℝ ∞ b w)
    (hv : ∀ y, v y a = ((z y - z₀) * (-Complex.I * b₀)⁻¹, b y * b₀⁻¹ - 1))
    (hsmall : ‖(v w a).1‖ < ρ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (w, a.point),
      Φ (p.2 + bumpShift B (fun c : {c : Strand k // c.1 = a.1} => c.1.point)
        (fun c => v p.1 c.1) p.2) = z p.1 + b p.1 * -Complex.I * (p.2 - a.point) := by
  have hsep' : ∀ c : {c : Strand k // c.1 = a.1}, c ≠ ⟨a, rfl⟩ →
      B.rOut + B.rIn ≤ dist a.point c.1.point := fun c hc =>
    hsep c.1 c.2.symm fun e => hc (Subtype.ext e.symm)
  have hca : ContinuousAt (fun p : ℂ × ℂ => v p.1 a) (w, a.point) := by
    simp only [hv]
    exact ((((hz.continuousAt.comp' continuousAt_fst).sub continuousAt_const).mul
      continuousAt_const)).prodMk
      (((hb.continuousAt.comp' continuousAt_fst).mul continuousAt_const).sub continuousAt_const)
  have hin : ∀ᶠ p : ℂ × ℂ in 𝓝 (w, a.point),
      p.2 + ((v p.1 a).1 + (v p.1 a).2 * (p.2 - a.point)) ∈ ball a.point ρ := by
    refine (continuousAt_snd.add (hca.fst.add (hca.snd.mul
      (continuousAt_snd.sub continuousAt_const)))).preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
    simpa [mem_ball_iff_norm] using hsmall
  filter_upwards [hin, continuousAt_snd.preimage_mem_nhds (ball_mem_nhds a.point B.rIn_pos)]
    with p hp hp2
  rw [bumpShift_apply (p := fun c : {c : Strand k // c.1 = a.1} => c.1.point) (a := ⟨a, rfl⟩)
    hsep' _ hp2, hΦ _ hp, hv]
  have hI := Complex.I_ne_zero
  field_simp
  ring

/-- **The families of the tubes.**  Over the discs of radius `δ` the stage `Ξ i t` carries the flat
discs through the points of the strands to the sheets at the time `τ t` and the normal part `I` to
the given ones; at the end it is the product of `Θ i 1` and the discs, cut off by `β`. -/
theorem exists_tubeFamilies {ε : ℝ} (hε : 0 < ε) {z : ℝ → Strand k → ℂ → ℂ}
    {b : ℝ → Strand k → ℂ → ℂ}
    (hz : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => z p.1 a p.2) (univ ×ˢ ball 0 ε))
    (hb : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => b p.1 a p.2) (univ ×ˢ ball 0 ε))
    (hb0 : ∀ s a, b s a 0 ≠ 0) (hlt : ∀ s a, ‖z s a 0‖ < 1)
    (hinj : ∀ s a a', a.1 = a'.1 → z s a 0 = z s a' 0 → a = a') {π : Strand k → Strand k}
    (h0 : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, z 0 a w = a.point ∧ b 0 a w = Complex.I)
    (h1 : ∀ a, ∀ w ∈ ball (0 : ℂ) ε, z 1 a w = (π a).point ∧ b 1 a w = Complex.I) :
    ∃ (δ : ℝ) (Θ : Fin m → ℝ → ℂ → ℂ) (β τ : ℝ → ℝ)
      (S Ξ : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ),
      0 < δ ∧ 2 * δ ≤ 1 ∧ 2 * δ ≤ ε ∧
      (∀ i, Manifold.IsSupportedFamily (ball (0 : ℂ) 1) (Θ i)) ∧
      (∀ a : Strand k, ∀ᶠ x in 𝓝 a.point, Θ a.1 1 x = x + ((π a).point - a.point)) ∧
      ContDiff ℝ ∞ β ∧ (∀ s ≤ δ, β s = 1) ∧ (∀ s, 2 * δ ≤ s → β s = 0) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ i, Manifold.IsSupportedFamily (handleTube (2 * δ)) (S i)) ∧
      (∀ i u q, S i u q = (q.1, Θ i (u * β ‖q.1‖) q.2)) ∧
      (∀ i, Manifold.IsSupportedFamily (handleTube (2 * δ)) (Ξ i)) ∧
      (∀ i u q, (Ξ i u q).1 = q.1) ∧ (∀ i q, Ξ i 1 q = S i 1 q) ∧
      ∀ (a : Strand k) t, ∀ w ∈ ball (0 : ℂ) δ, Ξ a.1 t (w, a.point) = (w, z (τ t) a w) ∧
        ∀ u, fderiv ℝ (Ξ a.1 t) (w, a.point) (u, Complex.I) =
          (u, fderiv ℝ (z (τ t) a) w u + b (τ t) a w) := by
  classical
  have hmem : ∀ s : ℝ, (s, (0 : ℂ)) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) ε :=
    fun s => ⟨trivial, mem_ball_self hε⟩
  have hz0 : ∀ a, ContDiff ℝ ∞ fun s => z s a 0 := fun a => contDiffOn_univ.1
    ((hz a).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s _ => hmem s)
  have hb0s : ∀ a, ContDiff ℝ ∞ fun s => b s a 0 := fun a => contDiffOn_univ.1
    ((hb a).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s _ => hmem s)
  -- the motion of the points, the discs turning with the normal parts at the centres
  obtain ⟨B, Θ, τ, hB1, hB2, hΘ, hτ, hτ0, hτ1, hτI, hΘev⟩ :=
    exists_strandMotion (z := fun s a => z s a 0) (μ := fun s a => -Complex.I * b s a 0) hz0
      (fun a => contDiff_const.mul (hb0s a))
      (fun s a => mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hb0 s a)) hlt hinj fun a =>
      ⟨(h0 a 0 (mem_ball_self hε)).1, by rw [(h0 a 0 (mem_ball_self hε)).2]; simp⟩
  obtain ⟨ρ, hρ, hΘρ⟩ : ∃ ρ > 0, ∀ a : Strand k, ∀ y ∈ ball a.point ρ, ∀ t, Θ a.1 t y =
      z (τ t) a 0 + -Complex.I * b (τ t) a 0 * (y - a.point) := by
    have key : ∀ a : Strand k, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball a.point ρ, ∀ t, Θ a.1 t y =
        z (τ t) a 0 + -Complex.I * b (τ t) a 0 * (y - a.point) := fun a => by
      obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 (hΘev a)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds he)] with ρ hρ y hy
      exact h (lt_trans hy hρ)
    obtain ⟨ρ, h1, h2⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  -- the rest, read in the moved discs
  let v : ℝ → ℂ → Strand k → ℂ × ℂ := fun s w a =>
    ((z s a w - z s a 0) * (-Complex.I * b s a 0)⁻¹, b s a w * (b s a 0)⁻¹ - 1)
  have hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ ball 0 ε) := contDiffOn_pi.2 fun a =>
    (((hz a).sub ((hz0 a).comp contDiff_fst).contDiffOn).mul
      ((contDiff_const.mul ((hb0s a).comp contDiff_fst)).contDiffOn.inv fun p _ =>
        mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hb0 p.1 a))).prodMk
      (((hb a).mul (((hb0s a).comp contDiff_fst).contDiffOn.inv fun p _ => hb0 p.1 a)).sub
        contDiffOn_const)
  have hv0 : ∀ s, v s 0 = 0 := fun s => funext fun a => by simp [v, hb0 s a]
  have hvend : ∀ w ∈ ball (0 : ℂ) ε, v 0 w = 0 ∧ v 1 w = 0 := fun w hw =>
    ⟨funext fun a => by
      simp [v, (h0 a w hw).1, (h0 a w hw).2, (h0 a 0 (mem_ball_self hε)).1,
        (h0 a 0 (mem_ball_self hε)).2],
    funext fun a => by
      simp [v, (h1 a w hw).1, (h1 a w hw).2, (h1 a 0 (mem_ball_self hε)).1,
        (h1 a 0 (mem_ball_self hε)).2]⟩
  -- small parameters for the fibres
  choose η hη hfib using fun i : Fin m => exists_fibreShift i hB1
  obtain ⟨δ, hδ, hδ1, hδε, hsmall⟩ : ∃ δ > 0, 2 * δ ≤ 1 ∧ 2 * δ ≤ ε ∧
      ∀ w ∈ ball (0 : ℂ) (2 * δ), ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ i, ‖v s w‖ < η i) ∧ ‖v s w‖ < ρ := by
    have key : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) 1, (∀ i, ‖v s w‖ < η i) ∧ ‖v s w‖ < ρ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : ContinuousAt (fun p : ℂ × ℝ => ‖v p.2 p.1‖) (0, s) :=
        (ContinuousAt.comp (g := uncurry v) (f := fun p : ℂ × ℝ => (p.2, p.1)) (x := ((0 : ℂ), s))
          (hv.continuousOn.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds (hmem s)))
          continuous_swap.continuousAt).norm
      have hn : ‖v s 0‖ = 0 := by simp [hv0]
      exact (eventually_all.2 fun i => hc.eventually_lt continuousAt_const
        (by rw [hn]; exact hη i)).and (hc.eventually_lt continuousAt_const (by rw [hn]; exact hρ))
    obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 key
    refine ⟨min e (min ε 1) / 2, half_pos (lt_min he (lt_min hε one_pos)), ?_, ?_,
      fun w hw => h (lt_of_lt_of_le hw ?_)⟩ <;>
    linarith [min_le_left e (min ε 1), min_le_right e (min ε 1), min_le_left ε 1,
      min_le_right ε 1]
  -- the profile and the parameters of the fibres
  obtain ⟨β, hβ, hχ, hβ1, hβ0, hβI⟩ := exists_radialCutOff hδ
  set D : Set ℂ := closedBall 0 (3 / 2 * δ)
  have hDsub : D ⊆ ball 0 (2 * δ) := closedBall_subset_ball (by linarith)
  have hχ0 : ∀ w ∉ D, β ‖w‖ = 0 := fun w hw =>
    hβ0 _ (not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)).le
  let q : ℝ → ℂ → Strand k → ℂ × ℂ := fun t w => β ‖w‖ • v (τ t) w
  have hqD : ∀ t, ∀ w ∉ D, q t w = 0 := fun t w hw => by simp [q, hχ0 w hw]
  have hq : ContDiff ℝ ∞ (uncurry q) := contDiff_cutParameter isClosed_closedBall isOpen_ball
    (hDsub.trans (ball_subset_ball hδε)) hχ hχ0 hv hτ
  have hq01 : ∀ w, q 0 w = 0 ∧ q 1 w = 0 := fun w => by
    by_cases hw : w ∈ D
    · obtain ⟨e0, e1⟩ := hvend w (ball_subset_ball hδε (hDsub hw))
      simp [q, hτ0, hτ1, e0, e1]
    · exact ⟨hqD _ w hw, hqD _ w hw⟩
  have hqs : ∀ i t w, ‖q t w‖ < η i := fun i t w => by
    by_cases hw : w ∈ D
    · refine lt_of_le_of_lt ?_ ((hsmall w (hDsub hw) (τ t) (hτI t)).1 i)
      rw [norm_smul, Real.norm_of_nonneg (hβI _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hβI _).2
    · simp [hqD t w hw, hη i]
  have hR := fun i => hfib i (V := ball (0 : ℂ) (2 * δ)) q hq (fun w => (hq01 w).1)
    (isCompact_closedBall _ _) hDsub hqD (hqs i)
  have hS := fun i => (hΘ i).fibre_snd hχ (isCompact_closedBall _ _) hDsub hχ0
  refine ⟨δ, Θ, β, τ, _, _, hδ, hδ1, hδε, hΘ, fun a => ?_, hβ, hβ1,
    fun s hs => hβ0 s (by linarith), hτ, hτ0, hτ1, hτI, hS, fun i u p => rfl,
    fun i => (hS i).comp (hR i), fun i u p => rfl, fun i p => ?_, fun a t w hw => ?_⟩
  · filter_upwards [ball_mem_nhds a.point hρ] with x hx
    rw [hΘρ a x hx 1, hτ1, (h1 a 0 (mem_ball_self hε)).1, (h1 a 0 (mem_ball_self hε)).2]
    rw [neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    ring
  · simp [(hq01 p.1).2, bumpShift]
  -- near the flat discs the composition is affine in the fibres
  have hw2 : w ∈ ball (0 : ℂ) (2 * δ) := ball_subset_ball (by linarith) hw
  have hwε : w ∈ ball (0 : ℂ) ε := ball_subset_ball hδε hw2
  set s := τ t
  have hzc : ContDiffAt ℝ ∞ (z s a) w :=
    ((hz a).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hwε⟩)).comp w
      (contDiffAt_const.prodMk contDiffAt_id)
  have hbc : ContDiffAt ℝ ∞ (b s a) w :=
    ((hb a).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, hwε⟩)).comp w
      (contDiffAt_const.prodMk contDiffAt_id)
  have hone : ∀ y ∈ ball (0 : ℂ) δ, β ‖y‖ = 1 := fun y hy => hβ1 _ (mem_ball_zero_iff.1 hy).le
  have hloc := eventually_shift_eq (hB2 a) (hb0 s a) (fun y hy => hΘρ a y hy t) hzc hbc
    (v := v s) (fun y => rfl)
    (((norm_fst_le (v s w a)).trans (norm_le_pi_norm _ a)).trans_lt (hsmall w hw2 s (hτI t)).2)
  have heq : ∀ᶠ p : ℂ × ℂ in 𝓝 (w, a.point),
      ((p.1, Θ a.1 (t * β ‖p.1‖) (p.2 + bumpShift B
        (fun c : {c : Strand k // c.1 = a.1} => c.1.point) (fun c => q t p.1 c.1) p.2)) : ℂ × ℂ) =
      (p.1, z s a p.1 + b s a p.1 * -Complex.I * (p.2 - a.point)) := by
    filter_upwards [hloc, continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds hw)]
      with p hp hp1
    rw [← hp, hone _ hp1, mul_one, show q t p.1 = v s p.1 by simp [q, hone _ hp1, s]]
  refine ⟨?_, fun u => ?_⟩
  · exact (heq.self_of_nhds).trans (by simp)
  · have hd : HasFDerivAt (fun p : ℂ × ℂ =>
        (p.1, z s a p.1 + b s a p.1 * -Complex.I * (p.2 - a.point))) _ (w, a.point) :=
      hasFDerivAt_fst.prodMk (((hzc.differentiableAt (by simp)).hasFDerivAt.comp (w, a.point)
        hasFDerivAt_fst).add ((((hbc.differentiableAt (by simp)).hasFDerivAt.comp (w, a.point)
          hasFDerivAt_fst).mul_const (-Complex.I)).mul'
            (hasFDerivAt_snd.sub_const a.point)))
    rw [Filter.EventuallyEq.fderiv_eq heq, hd.fderiv]
    simp [mul_assoc, s]

end Lasagna

end

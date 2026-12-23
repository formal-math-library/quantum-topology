/-
Frames of a bifold bundle which are parallel along the time.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.GaugeAnalysis.CritFinite.RotationRetraction
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnedBundle

/-!
# Frames which are parallel along the time

In a chart which is a product with an interval of times, a connection has no component along the
time in suitable frames.  The changes between such frames do not depend on the time.

## Main results

* `FurtherProofs.FoamMaps.exists_temporal`: the frames.
* `FurtherProofs.Orbifold.Official.IsFrameChange.timeCons_eq`: the changes of frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection
open FurtherProofs.Orbifold.Official (timeEquiv timeEquiv_apply IsFrameChange)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isRotation_star)
open InstantonWeb.FlatModel (zero_smul_end smul_zero_end)

noncomputable section

/-- The path of points over one point of space. -/
private theorem hasDerivAt_timeCons (t : ℝ) (x : Coord 3) :
    HasDerivAt (fun s => timeCons s x) (EuclideanSpace.single 0 1) t := by
  have h1 := timeEquiv.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
    (hasDerivAt_const t x))
  refine h1.congr_deriv ?_
  ext k
  cases k using Fin.cases <;> simp [timeCons]

/-- **Changes of parallel frames** do not depend on the time. -/
theorem FurtherProofs.Orbifold.Official.IsFrameChange.timeCons_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {S : Set W}
    {A : BifoldAtlas 4 I W S} {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {a b : A.Index} (ha : ∀ z ∈ A.domain a, B a z 0 = 0) (hb : ∀ z ∈ A.domain b, B b z 0 = 0)
    {T : Set ℝ} (hT : Convex ℝ T) {D : Set (Coord 3)} {θ : ℝ → ℝ} {ψ : Coord 3 → Coord 3}
    {h : Coord 4 → End3} (hh : IsFrameChange P a b {z | z 0 ∈ T ∧ spacePart z ∈ D}
      (fun z => timeCons (θ (z 0)) (ψ (spacePart z))) h) {t t' : ℝ} (ht : t ∈ T) (ht' : t' ∈ T)
    {x : Coord 3} (hx : x ∈ D) : h (timeCons t x) = h (timeCons t' x) := by
  have h0 {s : ℝ} (hs : s ∈ T) : timeCons s x ∈ {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ D} :=
    ⟨hs, hx⟩
  have hO : IsOpen T := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [(hasDerivAt_timeCons s x).continuousAt.eventually_mem
      (hh.isLift.1.mem_nhds (h0 hs))] with s' hs' using hs'.1
  have h1 {s : ℝ} (hs : s ∈ T) : HasDerivAt (fun s => h (timeCons s x)) 0 s := by
    have h2 := ((hh.contDiffOn.contDiffAt (hh.isLift.1.mem_nhds (h0 hs))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_timeCons s x)
    have h3 := ((hh.contDiffAt (h0 hs)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_timeCons s x)
    have h5 (k : Fin 3) : jacobian (fun z => timeCons (θ (z 0)) (ψ (spacePart z))) (timeCons s x)
        k.succ 0 = 0 :=
      ((EuclideanSpace.proj k.succ : Coord 4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h3).unique
        (hasDerivAt_const s (ψ x k))
    have h4 := hh.mul_connection hB (h0 hs) 0
    rw [ha _ (hh.isLift.2.1 (h0 hs)), Fin.sum_univ_succ, hb _ (hh.isLift.2.2.1 (h0 hs))] at h4
    exact h2.congr_deriv (by simpa [h5, zero_smul_end, smul_zero_end, pderiv] using h4)
  exact hO.is_const_of_deriv_eq_zero hT.isPreconnected
    (fun s hs => (h1 hs).differentiableAt.differentiableWithinAt) (fun s hs => (h1 hs).deriv) ht ht'

namespace FurtherProofs.FoamMaps

private theorem mul_neg_mul_add {R : Type*} [Ring R] (a b c : R) :
    a * -b * c + a * (b * c) = 0 := by
  noncomm_ring

/-- Solutions of linear equations with skew coefficients are rotations. -/
private theorem isRotation_of_hasDerivAt {c u : ℝ → End3} (hc : ∀ s, star (c s) = -c s)
    (h0 : u 0 = 1) (hu : ∀ s, HasDerivAt u (c s * u s) s) (s : ℝ) : IsRotation (u s) := by
  have h1 (s) : star (u s) * u s = 1 := by
    have h2 (s) : HasDerivAt (fun s => star (u s) * u s) 0 s := by
      have h3 := (starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt s (hu s)
      refine (h3.fun_mul (hu s)).congr_deriv ?_
      show star (c s * u s) * u s + star (u s) * (c s * u s) = 0
      rw [star_mul, hc]
      exact mul_neg_mul_add _ _ _
    have h3 : star (u s) * u s = star (u 0) * u 0 :=
      is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt) (fun s => (h2 s).deriv) s 0
    rw [h3, h0, star_one, one_mul]
  have h2 (s) : (u s).det = 1 ∨ (u s).det = -1 := by
    have h2 := congrArg ContinuousLinearMap.det (h1 s)
    rw [det_mul_end, det_star_end, det_one_end] at h2
    exact mul_self_eq_one_iff.1 h2
  have h3 : Continuous fun s => (u s).det := ContinuousLinearMap.continuous_det.comp
    (continuous_iff_continuousAt.2 fun s => (hu s).continuousAt)
  have h4 := isPreconnected_univ.constant_of_mapsTo (toFinite ({1, -1} : Set ℝ)).isDiscrete
    h3.continuousOn (fun s _ => h2 s) (mem_univ s) (mem_univ 0)
  exact ⟨h1 s, h4.trans (by rw [h0, det_one_end])⟩

/-- An open interval is the image of the line under a smooth map with a smooth inverse. -/
private theorem exists_line {T : Set ℝ} (hT : IsOpen T) (hT' : Convex ℝ T) (hT0 : T.Nonempty) :
    ∃ χ ψ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiffOn ℝ ∞ ψ T ∧ (∀ s, χ s ∈ T) ∧
      ∀ t ∈ T, χ (ψ t) = t := by
  have h1 : (∃ a b, T = Ioo a b) ∨ (∃ a, T = Ioi a) ∨ (∃ b, T = Iio b) ∨ T = univ := by
    have h1 {s : Set ℝ} (h : T = s) : T = interior s := h ▸ hT.interior_eq.symm
    rcases hT'.isPreconnected.mem_intervals with h | h | h | h | h | h | h | h | h | h
    exacts [.inl ⟨_, _, (h1 h).trans interior_Icc⟩, .inl ⟨_, _, (h1 h).trans interior_Ico⟩,
      .inl ⟨_, _, (h1 h).trans interior_Ioc⟩, .inl ⟨_, _, h⟩,
      .inr (.inl ⟨_, (h1 h).trans interior_Ici⟩), .inr (.inl ⟨_, h⟩),
      .inr (.inr (.inl ⟨_, (h1 h).trans interior_Iic⟩)), .inr (.inr (.inl ⟨_, h⟩)),
      .inr (.inr (.inr h)), absurd h hT0.ne_empty]
  obtain ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl := h1
  · have h2 : 0 < (b - a) / 2 := half_pos (sub_pos.2 (nonempty_Ioo.1 hT0))
    rw [Real.Ioo_eq_ball]
    let e := OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2)
    have h3 : e.target = Metric.ball ((a + b) / 2) ((b - a) / 2) :=
      OpenPartialHomeomorph.univBall_target _ h2
    exact ⟨e, e.symm, OpenPartialHomeomorph.contDiff_univBall,
      OpenPartialHomeomorph.contDiffOn_univBall_symm, fun s => h3 ▸ e.map_source
        ((OpenPartialHomeomorph.univBall_source _ _).ge trivial),
          fun t ht => e.right_inv (h3.ge ht)⟩
  · refine ⟨fun s => a + Real.exp s, fun t => Real.log (t - a),
      contDiff_const.add Real.contDiff_exp, (contDiff_id.sub contDiff_const).contDiffOn.log
        fun t ht => (sub_pos.2 ht).ne', fun s => lt_add_of_pos_right a (Real.exp_pos s),
          fun t ht => ?_⟩
    beta_reduce
    rw [Real.exp_log (sub_pos.2 ht), add_sub_cancel]
  · refine ⟨fun s => b - Real.exp s, fun t => Real.log (b - t),
      contDiff_const.sub Real.contDiff_exp, (contDiff_const.sub contDiff_id).contDiffOn.log
        fun t ht => (sub_pos.2 ht).ne', fun s => sub_lt_self b (Real.exp_pos s), fun t ht => ?_⟩
    beta_reduce
    rw [Real.exp_log (sub_pos.2 ht), sub_sub_cancel]
  · exact ⟨id, id, contDiff_id, contDiffOn_id, fun _ => trivial, fun _ _ => rfl⟩

/-- Rotations which are parallel along the time. -/
private theorem exists_parallel {T : Set ℝ} (hT : IsOpen T) (hT' : Convex ℝ T)
    {D : Set (Coord 3)} (hD : IsOpen D) {b : Coord 4 → End3}
    (hb : ContDiffOn ℝ ∞ b {z | z 0 ∈ T ∧ spacePart z ∈ D}) (hs : ∀ z, star (b z) = -b z) :
    ∃ τ : Coord 4 → End3, ContDiffOn ℝ ∞ τ {z | z 0 ∈ T ∧ spacePart z ∈ D} ∧
      ∀ z, z 0 ∈ T → spacePart z ∈ D → IsRotation (τ z) ∧ pderiv 0 τ z = τ z * b z := by
  obtain rfl | hT0 := T.eq_empty_or_nonempty
  · exact ⟨0, contDiffOn_const, fun z hz => hz.elim⟩
  obtain ⟨χ, ψ, hχ, hψ, hχT, hχψ⟩ := exists_line hT hT' hT0
  let c (p : ℝ × Coord 3) : End3 := -(deriv χ p.1 • b (timeCons (χ p.1) p.2))
  have hc : ContDiffOn ℝ ∞ c (univ ×ˢ D) :=
    (((hχ.iterate_deriv 1).comp contDiff_fst).contDiffOn.smul (hb.comp (timeEquiv.contDiff.comp
      ((hχ.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
        fun p hp => ⟨hχT p.1, hp.2⟩)).neg
  have hc' (p) : star (c p) = -c p := by
    refine (map_neg (starL' ℝ : End3 ≃L[ℝ] End3) _).trans (congrArg Neg.neg ?_)
    refine (map_smul (starL' ℝ : End3 ≃L[ℝ] End3) _ _).trans ?_
    exact (congrArg (deriv χ p.1 • ·) (hs _)).trans (smul_neg _ _)
  have hu (x : Coord 3) : ∃ u : ℝ → End3, x ∈ D → u 0 = 1 ∧
      ∀ s, HasDerivAt u (c (s, x) * u s) s := by
    by_cases hx : x ∈ D
    · have h1 : Continuous fun s => c (s, x) := hc.continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun s => ⟨trivial, hx⟩
      obtain ⟨u, hu⟩ := LinearEquationLine.exists_solution h1
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose u hu using hu
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => u p.2 p.1) (univ ×ˢ D) := by
    have h2 := InstantonKnot.contMDiffOn_linearSolution (I := 𝓘(ℝ, Coord 3)) hD (c := c)
      (u := fun p => u p.2 p.1)
      (by rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn])
      (fun y hy => (hu y hy).1) fun t y hy => (hu y hy).2 t
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at h2
  have hψ' (t : ℝ) (ht : t ∈ T) : HasDerivAt ψ (deriv ψ t) t ∧ deriv χ (ψ t) * deriv ψ t = 1 := by
    have h2 := ((hψ.contDiffAt (hT.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    refine ⟨h2, (((hχ.differentiable (by simp) _).hasDerivAt.comp t h2).congr_of_eventuallyEq
      ?_).unique (hasDerivAt_id t)⟩
    filter_upwards [hT.mem_nhds ht] with s hs using (hχψ s hs).symm
  have h2 : ContDiffOn ℝ ∞ (fun z : Coord 4 => u (spacePart z) (ψ (z 0)))
      {z | z 0 ∈ T ∧ spacePart z ∈ D} :=
    h1.comp ((hψ.comp (contDiff_fst.comp timeEquiv.symm.contDiff).contDiffOn
      fun z hz => hz.1).prodMk (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn)
        fun z hz => ⟨trivial, hz.2⟩
  refine ⟨fun z => star (u (spacePart z) (ψ (z 0))), contDiff_star.comp_contDiffOn h2,
    fun z hz hzD => ⟨isRotation_star (isRotation_of_hasDerivAt (fun s => hc' (s, spacePart z))
      (hu _ hzD).1 (hu _ hzD).2 _), ?_⟩⟩
  have hz' : timeCons (z 0) (spacePart z) = z := timeEquiv.apply_symm_apply z
  have h3 := ((hu _ hzD).2 (ψ (z 0))).scomp (z 0) (hψ' _ hz).1
  have h4 := (starL' ℝ : End3 ≃L[ℝ] End3).hasFDerivAt.comp_hasDerivAt (z 0) h3
  have hO : IsOpen {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ D} :=
    (hT.prod hD).preimage timeEquiv.symm.continuous
  have h5 := (((contDiff_star.comp_contDiffOn h2).contDiffAt (hO.mem_nhds
    ⟨hz, hzD⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (z 0)
      (hasDerivAt_timeCons (z 0) (spacePart z)) hz'.symm
  refine (h5.unique h4).trans ?_
  have h6 : deriv ψ (z 0) • c (ψ (z 0), spacePart z) = -b z := by
    refine (smul_neg (deriv ψ (z 0)) (deriv χ (ψ (z 0)) • b _)).trans (congrArg Neg.neg ?_)
    rw [smul_smul, mul_comm, (hψ' _ hz).2, one_smul, hχψ _ hz, hz']
  have h7 : deriv ψ (z 0) • (c (ψ (z 0), spacePart z) * u (spacePart z) (ψ (z 0))) =
      star (b z) * u (spacePart z) (ψ (z 0)) := by
    rw [hs, ← h6]
    rfl
  show star (deriv ψ (z 0) • (c (ψ (z 0), spacePart z) * u (spacePart z) (ψ (z 0)))) = _
  rw [h7, star_mul, star_star]

/-- **Frames which are parallel along the time** in the charts `K`, which are products with
intervals of times. -/
theorem exists_temporal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] {S : Set W} {A : BifoldAtlas 4 I W S} {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) {K : Set A.Index}
    (hK : ∀ a ∈ K, ∃ T D, IsOpen T ∧ Convex ℝ T ∧ IsOpen D ∧
      A.domain a = {z | z 0 ∈ T ∧ spacePart z ∈ D}) :
    ∃ Q τ, P.IsBundleIso Q τ ∧ (∀ a ∉ K, τ a = 1) ∧
      ∀ a ∈ K, ∀ z ∈ A.domain a, Marking.carriedForm τ B a z 0 = 0 := by
  have h1 (a : A.Index) : ∃ τ : Coord 4 → End3, ContDiffOn ℝ ∞ τ (A.domain a) ∧
      (∀ z ∈ A.domain a, IsRotation (τ z)) ∧ (a ∉ K → τ = 1) ∧
        (a ∈ K → ∀ z ∈ A.domain a, pderiv 0 τ z = τ z * B a z 0) := by
    by_cases ha : a ∈ K
    · obtain ⟨T, D, hT, hT', hD, h⟩ := hK a ha
      obtain ⟨τ, h1, h2⟩ := exists_parallel hT hT' hD (b := fun z => B a z 0) (h ▸ hB.1 a 0)
        fun z => hB.2.2.1 a z 0
      rw [h]
      exact ⟨τ, h1, fun z hz => (h2 z hz.1 hz.2).1, fun h => absurd ha h,
        fun _ z hz => (h2 z hz.1 hz.2).2⟩
    · exact ⟨1, contDiffOn_const, fun _ _ => FlatModel.isRotation_one, fun _ => rfl,
        fun h => absurd h ha⟩
  choose τ h1 h2 h3 h4 using h1
  obtain ⟨Q, hQ⟩ := P.exists_isBundleIso h1 h2
  refine ⟨Q, τ, hQ, h3, fun a ha z hz => ?_⟩
  have h5 := Marking.carries_carriedForm hQ (B := B) a z hz 0
  rw [h4 a ha z hz, sub_self] at h5
  have h6 := congrArg (· * star (τ a z)) h5
  beta_reduce at h6
  rwa [mul_assoc, mul_star_of_isRotation (h2 a z hz), mul_one, zero_mul] at h6

end FurtherProofs.FoamMaps

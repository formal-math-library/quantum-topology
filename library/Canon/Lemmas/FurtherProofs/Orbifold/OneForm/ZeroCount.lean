/-
The zeros of an imaginary section over a closed three-dimensional orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.ZeroCount
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Volume

/-!
# The number of zeros of an imaginary section

The imaginary parts of a bundle of quaternion algebras over a closed three-dimensional orbifold form
a bundle whose rank is the dimension.  Let `u` be a section with zeros at regular points only, none
of them degenerate.  Counted with signs their number is zero: the section `t + u` over the cylinder,
divided by its norm, changes the charge by this number, and it is `-1` or `1` far out.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.sum_sign_eq_zero`
-/

open scoped ContDiff Quaternion
open Set Manifold MeasureTheory Module Topology
open FurtherProofs.PropertyP (quaternionBasis)
open FurtherProofs.InstantonKnot (liftForm pathForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {S : InstantonKnot.MetricFrame J M 4}
  {G : InstantonKnot.QuaternionBundle S} {r : M → X}
  (h : F.toMetricBundle.IsBelow G.toMetricBundle r) {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M}
include h

/-- The density of the charge over a manifold above an orbifold. -/
private theorem chargeDensity_above (hA : F.forms.IsDiffAt A (r x)) :
    G.chargeDensity (A ∘ r) x = F.chargeDensity A (r x) := by
  obtain ⟨e, hx, he, h1⟩ := h x
  have h2 : A ∘ r =ᶠ[𝓝 x] (A ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy using congrArg A (he y hy).symm
  rw [← he x hx] at hA ⊢
  rw [InstantonKnot.QuaternionBundle.chargeDensity_congr h2,
    InstantonKnot.QuaternionBundle.chargeDensity_comp (F := F.onCover) h1 hx hA.cover,
    QuaternionBundle.chargeDensity_proj hA]

omit [FiniteDimensional ℝ E'] [J.Boundaryless] in
/-- Gauge transformations over a manifold above an orbifold. -/
private theorem gaugeTransform_above {u : X → ℍ[ℝ]} (hu : F.IsDiffAt u (r x)) :
    G.gaugeTransform (u ∘ r) (A ∘ r) x = F.gaugeTransform u A (r x) :=
  PiLp.ext fun i => by
    rw [InstantonKnot.QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
      h.deriv_comp hu]
    rfl

end

variable {T : MetricFrame I X 3} {F : QuaternionBundle T} {u : X → ℍ[ℝ]} [T2Space X]
  [CompactSpace X]

/-- **The number of zeros** of an imaginary section, counted with signs, is zero. -/
theorem QuaternionBundle.sum_sign_eq_zero (hE : finrank ℝ E = 3) (hu : F.IsSmooth u)
    (hre : ∀ x, (u x).re = 0) (hreg : ∀ x, lift x ∉ (regular : Set (Cover I X)) → u x ≠ 0)
    (hd : ∀ y : RegularPart I X, u y.val = 0 → LinearIndependent ℝ fun i => F.deriv i u y.val)
    (hfin : {y : RegularPart I X | u y.val = 0}.Finite) :
    ∑ y ∈ hfin.toFinset, (SignType.sign (quaternionBasis.det
      (Fin.cons 1 fun i => F.deriv i u y.val)) : ℝ) = 0 := by
  borelize E X
  have := locallyCompactSpace_quotient I X
  -- the section over the cylinder
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let v : ℝ × X → ℍ[ℝ] := fun p => p.1 • 1 + χ p.1 • u p.2
  have ht : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × X => p.1 := contMDiff_fst
  have hv : F.cylinder.IsSmooth v := (isSmooth_one.smul ht).add
    (hu.comp_snd.smul (χ.contDiff.contMDiff.comp contMDiff_fst))
  have hv0 (p : ℝ × X) : v p = 0 ↔ p.1 = 0 ∧ u p.2 = 0 := by
    refine ⟨fun h => ?_, fun h => by simp [v, h.1, h.2]⟩
    have h1 : p.1 = 0 := by simpa [v, hre] using congrArg (fun q : ℍ[ℝ] => q.re) h
    refine ⟨h1, ?_⟩
    have h2 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    simpa [v, h1, h2] using h
  let w : ℝ × X → ℍ[ℝ] := fun p => ‖v p‖⁻¹ • v p
  -- the regular part of the cylinder
  let r : ℝ × RegularPart I X → ℝ × X := Prod.map id val
  have hr : F.cylinder.toMetricBundle.IsBelow F.onRegular.cylinder.toMetricBundle r :=
    F.toMetricBundle.isBelow_onRegular.cylinder
  have hro : IsOpenEmbedding r := IsOpenEmbedding.id.prodMap isOpenEmbedding_val
  have hZ : {p | v p = 0} ⊆ range r := fun p hp => by
    have h1 := ((hv0 p).1 hp).2
    exact ⟨(p.1, ⟨p.2, not_not.1 fun h => hreg _ h h1⟩), rfl⟩
  have hZf : {p | v p = 0}.Finite := by
    refine (hfin.image fun y => ((0 : ℝ), y.val)).subset fun p hp => ?_
    obtain ⟨y, rfl⟩ := hZ hp
    obtain ⟨h1, h2⟩ := (hv0 _).1 hp
    exact ⟨y.2, h2, Prod.ext h1.symm rfl⟩
  -- the connection
  obtain ⟨K, hK, hZK, hKr⟩ := exists_compact_between hZf.isCompact hro.isOpen_range hZ
  obtain ⟨η, hη, hη1, hη0, -⟩ := exists_isSmoothFunction_one_nhds (𝓘(ℝ, ℝ).prod I)
    hZf.isClosed hZK
  let B : ℝ × X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun p =>
    (1 - η p) • F.cylinder.gaugeTransform w 0 p
  have hw (p : ℝ × X) (hp : v p ≠ 0) : F.cylinder.IsSmoothAt w p ∧ ‖w p‖ = 1 :=
    ⟨isSmoothAt_normalize (hv.isSmoothAt p) hp, norm_smul_inv_norm (𝕜 := ℝ) hp⟩
  have hη' : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p => 1 - η p := contMDiff_const.sub hη
  have hB : F.cylinder.IsConnection B := by
    have h1 (p : ℝ × X) : F.cylinder.forms.IsSmoothAt B p ∧ ∀ i, (B p i).re = 0 := by
      by_cases hp : p ∈ {p | v p = 0}
      · have h2 : B =ᶠ[𝓝 p] 0 := by
          filter_upwards [hη1.filter_mono (nhds_le_nhdsSet hp)] with q hq
          simp [B, hq]
        refine ⟨(MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq h2, fun i => ?_⟩
        rw [h2.self_of_nhds]
        rfl
      · have h2 := F.cylinder.isConnection_zero.isSmoothAt_gaugeTransform (x := p) (u := w)
          ((hZf.isClosed.isOpen_compl.eventually_mem hp).mono fun q hq => hw q hq)
        exact ⟨h2.1.smul (hη'.isSmoothFunctionAt p), fun i => by simp [B, h2.2 i]⟩
    exact ⟨MetricBundle.isSmooth_iff.2 fun p => (h1 p).1, fun p => (h1 p).2⟩
  have hfar (c : ℝ) {p : ℝ × X} (h : ∀ᶠ q in 𝓝 p, w q = c • 1) : B p = liftForm 0 := by
    have h1 : F.cylinder.gaugeTransform w 0 p = 0 := PiLp.ext fun i => by
      rw [gaugeTransform_apply, MetricBundle.deriv_congr_of_eventuallyEq h,
        MetricBundle.deriv_const_smul (isSmooth_one.isDiffAt p), deriv_one]
      simp
    refine (congrArg _ h1).trans ((smul_zero _).trans (PiLp.ext fun i => ?_))
    exact Fin.cases rfl (fun _ => rfl) i
  have hfar' (p : ℝ × X) (hp : 2 < |p.1|) : w p = (|p.1|⁻¹ * p.1) • 1 := by
    have h1 : χ p.1 = 0 := χ.zero_of_le_dist (by rw [Real.dist_0_eq_abs]; exact hp.le)
    simp [w, v, h1, norm_smul, smul_smul]
  have h0 := charge_cylinder F.isConnection_zero F.isConnection_zero hB (R := 2)
    (fun t x ht => hfar (-1) ?_) fun t x ht => hfar 1 ?_
  · rw [chernSimonsDifference_self, charge, mul_eq_zero_iff_left (by positivity)] at h0
    have h4 : finrank ℝ (ℝ × E) = 4 := by rw [finrank_prod, hE, finrank_self]
    have hvr (p : ℝ × RegularPart I X) (hp : v (r p) = 0) :
        (fun i => F.onRegular.cylinder.deriv i (v ∘ r) p) =
          Fin.cons 1 fun i => F.deriv i u p.2.val := by
      obtain ⟨h1, h2⟩ := (hv0 _).1 hp
      have h3 : p.1 = 0 := h1
      have h5 : u p.2.val = 0 := h2
      funext i
      rw [hr.deriv_comp (hv.isDiffAt _)]
      refine Fin.cases ?_ (fun i => ?_) i
      · refine (MetricBundle.cylinder_deriv_zero (hv.isDiffAt (r p))).trans ?_
        simp only [v, r, Prod.map_snd, h5, smul_zero, add_zero]
        exact ((hasDerivAt_id p.1).smul_const (1 : ℍ[ℝ])).deriv.trans (one_smul ℝ 1)
      · refine (MetricBundle.cylinder_deriv_succ (hv.isDiffAt (r p)) i).trans ?_
        have h6 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
        simp [v, r, h3, h6]
    have hwf : {p ∈ univ | (v ∘ r) p = 0}.Finite := by
      simpa using hZf.preimage hro.injective.injOn
    have h1 := InstantonKnot.QuaternionBundle.setIntegral_chargeDensity_sub_eq_sum
      (F := F.onRegular.cylinder) (w := v ∘ r) (L := r ⁻¹' K) h4
      F.onRegular.cylinder.isConnection_zero (B := B ∘ r)
      ⟨hr.forms.isSmooth_comp hB.1, fun p => hB.2 (r p)⟩ (hr.isSmooth_comp hv) isOpen_univ ?_ hwf
      (hro.isInducing.isCompact_preimage' hK hKr) (subset_univ _) ?_
    · -- the integral
      have h2 : MeasurePreserving r T.onRegular.cylinder.volume T.cylinder.volume := by
        rw [T.volume_cylinder, T.onRegular.volume_cylinder]
        exact (MeasurePreserving.id _).prod T.measurePreserving_val
      have h3 (p) : F.onRegular.cylinder.chargeDensity (B ∘ r) p -
          F.onRegular.cylinder.chargeDensity 0 p = F.cylinder.chargeDensity B (r p) := by
        have h5 := chargeDensity_above hr (A := 0) (x := p)
          (F.cylinder.isConnection_zero.1.isDiffAt _)
        have h6 : pathForm (fun _ => (0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) = 0 :=
          funext fun p => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
        have h7 := (F.isConnection_zero.exists_energyDensity_pathForm_le.choose_spec.2 (r p)).1
        rw [h6] at h7
        exact (congrArg₂ (· - ·) (chargeDensity_above hr (hB.1.isDiffAt _)) (h5.trans h7)).trans
          (sub_zero _)
      simp only [Measure.restrict_univ, h3] at h1
      rw [h2.integral_comp hro.measurableEmbedding, h0] at h1
      have h5 := (mul_eq_zero_iff_left (by positivity)).1 h1.symm
      rw [← h5]
      refine (Finset.sum_nbij (fun p => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
        (fun y hy => ?_) fun p hp => ?_).symm
      · have h6 : v (r p) = 0 := by simpa using hp
        exact hfin.mem_toFinset.2 ((hv0 _).1 h6).2
      · have h6 : v (r p) = 0 := by simpa using hp
        have h7 : v (r q) = 0 := by simpa using hq
        exact Prod.ext (((hv0 _).1 h6).1.trans ((hv0 _).1 h7).1.symm) hpq
      · exact ⟨(0, y), by simpa [hv0, r] using hy, rfl⟩
      · rw [hvr p (by simpa using hp)]
    · -- the zeros are not degenerate
      intro p _ h0
      rw [hvr p h0, linearIndependent_finCons]
      refine ⟨hd _ ((hv0 _).1 h0).2, fun h => ?_⟩
      have h1 : Submodule.span ℝ (range fun i => F.deriv i u p.2.val) ≤
          LinearMap.ker (innerₗ ℍ[ℝ] 1) := Submodule.span_le.2 <| by
        rintro _ ⟨i, rfl⟩
        simp [Quaternion.inner_def, re_deriv_eq_zero (hu.isDiffAt _) hre]
      simpa using h1 h
    · intro p _ hp
      have h1 : v (r p) ≠ 0 := fun h => hp (show r p ∈ K from interior_subset (hZK h))
      refine (congrArg (· • F.cylinder.gaugeTransform w 0 (r p)) (by rw [hη0 _ hp, sub_zero])).trans
        ((one_smul ℝ _).trans (gaugeTransform_above hr (hw _ h1).1.isDiffAt).symm)
  · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds ht] with q hq
    have h1 : q.1 < 0 := by linarith [show q.1 < -2 from hq]
    rw [hfar' q (by rw [abs_of_neg h1]; linarith [show q.1 < -2 from hq]), abs_of_neg h1, inv_neg,
      neg_mul, inv_mul_cancel₀ h1.ne]
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht] with q hq
    have h1 : 0 < q.1 := two_pos.trans hq
    rw [hfar' q (by rwa [abs_of_pos h1]), abs_of_pos h1, inv_mul_cancel₀ h1.ne']

end FurtherProofs.Orbifold

/-
The temporal gauge of a family over a cylinder, starting at the time minus infinity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TransportAtBot
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The temporal gauge of a family

Let `a` be the component in the direction of the line of connections on a cylinder which depend on a
parameter.  If it decays at the time `-∞`, it is removed by the gauge transformations `u` with
`u' = -a u` that begin with `1` at this time.  They are smooth in the parameter as well, and their
covariant derivatives begin with `0`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_transport`: these gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Solutions with an imaginary coefficient which begin with one at the time `-∞`. -/
theorem star_mul_eq_one {c u v : ℝ → ℍ[ℝ]} (hc : ∀ t, (c t).re = 0)
    (hu : ∀ t, HasDerivAt u (c t * u t) t) (hv : ∀ t, HasDerivAt v (c t * v t) t)
    (hu' : Tendsto u atBot (𝓝 1)) (hv' : Tendsto v atBot (𝓝 1)) (t : ℝ) : star (u t) * v t = 1 := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun _ _ => by ext <;> simp⟩
  have h (s : ℝ) : HasDerivAt (fun s => star (u s) * v s) 0 s := by
    refine ((hu s).star.mul (hv s)).congr_deriv ?_
    have h1 : star (c s) = -c s := by
      ext <;> simp [hc s]
    rw [StarMul.star_mul, h1]
    noncomm_ring
  have h1 : Tendsto (fun s => star (u s) * v s) atBot (𝓝 1) := by
    simpa using hu'.star.mul hv'
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun s => ?_) h1
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F : QuaternionBundle T}
  {U : Set P} {a : P → ℝ × N → ℍ[ℝ]}

/-- The solutions near a point of the slice. -/
private theorem exists_local [I.Boundaryless] (hU : IsOpen U)
    (ha : F.toMetricBundle.IsDecayingFamily U a) (y : N) :
    ∃ (O : Set E) (v : ℝ × P × E → ℍ[ℝ]), IsOpen O ∧ extChartAt I y y ∈ O ∧
      O ⊆ (extChartAt I y).target ∧ ContDiffOn ℝ ∞ v (univ ×ˢ U ×ˢ O) ∧ ∀ p ∈ U ×ˢ O,
        (∀ t, HasDerivAt (fun s => v (s, p)) (-F.localFamily a y (t, p) * v (t, p)) t) ∧
          Tendsto (fun t => F.localFamily a y (t, p)) atBot (𝓝 0) ∧
            Tendsto (fun t => v (t, p)) atBot (𝓝 1) ∧
              Tendsto (fun t => fderiv ℝ v (t, p)) atBot (𝓝 0) := by
  obtain ⟨O, hO, hyO, h, h'⟩ := ha y
  have hO' : IsOpen (O ∩ (extChartAt I y).target) := hO.inter (isOpen_extChartAt_target y)
  have hV : IsOpen (U ×ˢ (O ∩ (extChartAt I y).target)) := hU.prod hO'
  have hsub : U ×ˢ (O ∩ (extChartAt I y).target) ⊆ U ×ˢ O := prod_mono_right inter_subset_left
  obtain ⟨v, hv, hv', hd⟩ := exists_transport_of_exp_decay hV
    (h.neg.mono (prod_mono_right hsub)) fun K hK hKc m => by
      obtain ⟨C, δ, hδ, hC⟩ := h' K (hK.trans hsub) hKc m
      refine ⟨C, δ, hδ, fun t ht x hx => ?_⟩
      have h1 := hC t x hx
      rw [abs_of_nonpos ht, neg_mul_neg] at h1
      rwa [show (fun p => -F.localFamily a y p) = -F.localFamily a y from rfl,
        iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  have hexp {C δ : ℝ} (hδ : 0 < δ) : Tendsto (fun t => C * Real.exp (δ * t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul C
  refine ⟨_, v, hO', ⟨hyO, mem_extChartAt_target y⟩, inter_subset_right, hv, fun p hp =>
    ⟨fun t => hv' t p hp, ?_, ?_, ?_⟩⟩
  · obtain ⟨C, δ, hδ, hC⟩ := h' {p} (singleton_subset_iff.2 (hsub hp)) isCompact_singleton 0
    refine squeeze_zero_norm' ((eventually_le_atBot (0 : ℝ)).mono fun t ht => ?_) (hexp (C := C) hδ)
    simpa [abs_of_nonpos ht] using hC t p rfl
  · obtain ⟨C, δ, hδ, hC⟩ := hd {p} (singleton_subset_iff.2 hp) isCompact_singleton 0
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ((eventually_le_atBot (0 : ℝ)).mono
      fun t ht => ?_) (hexp (C := C) hδ))
    simpa using hC t ht p rfl
  · obtain ⟨C, δ, hδ, hC⟩ := hd {p} (singleton_subset_iff.2 hp) isCompact_singleton 1
    have h1 : ∀ t ≤ 0, ‖fderiv ℝ v (t, p)‖ ≤ C * Real.exp (δ * t) := fun t ht => by
      have h2 := hC t ht p rfl
      rwa [norm_iteratedFDeriv_one, fderiv_sub_const] at h2
    exact squeeze_zero_norm' (E := ℝ × P × E →L[ℝ] ℍ[ℝ]) ((eventually_le_atBot (0 : ℝ)).mono h1)
      (hexp hδ)

namespace QuaternionBundle

/-- **Transport from the time `-∞`** along the slices, for a family of temporal components. -/
theorem exists_transport [I.Boundaryless] (hU : IsOpen U)
    (ha : F.toMetricBundle.IsDecayingFamily U a) (ha0 : ∀ s ∈ U, ∀ p, (a s p).re = 0) :
    ∃ u : P → ℝ × N → ℍ[ℝ], F.cylinder.IsSmoothFamily U u ∧ ∀ s ∈ U, u s ∈ F.cylinder.gaugeGroup ∧
      (∀ t x, HasDerivAt (fun t => u s (t, x)) (-a s (t, x) * u s (t, x)) t) ∧
      ∀ x, Tendsto (fun t => u s (t, x)) atBot (𝓝 1) ∧
        ∀ i, Tendsto (fun t => F.cylinder.deriv i (u s) (t, x)) atBot (𝓝 0) := by
  choose O v hO hyO hOt hv hv' using fun y => exists_local hU ha y
  let u : P → ℝ × N → ℍ[ℝ] := fun s p =>
    (F.turn (T.index p.2) p.2).symm (v p.2 (p.1, s, extChartAt I p.2 p.2))
  have hu {s : P} (hs : s ∈ U) (x : N) :
      (∀ t, HasDerivAt (fun t => u s (t, x)) (-a s (t, x) * u s (t, x)) t) ∧
        Tendsto (fun t => u s (t, x)) atBot (𝓝 1) ∧ Tendsto (fun t => a s (t, x)) atBot (𝓝 0) := by
    obtain ⟨h1, h2, h3, -⟩ := hv' x (s, extChartAt I x x) ⟨hs, hyO x⟩
    set L := F.turn (T.index x) x with hL
    have h4 (t : ℝ) : F.localFamily a x (t, s, extChartAt I x x) = L (a s (t, x)) := by
      simp only [MetricBundle.localFamily, extChartAt_to_inv, hL]
    refine ⟨fun t => ?_, ?_, ?_⟩
    · refine (L.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (h1 t)).congr_deriv ?_
      apply L.injective
      show L (L.symm _) = L (-a s (t, x) * L.symm _)
      rw [F.turn_mul, map_neg, L.apply_symm_apply, L.apply_symm_apply, h4]
    · exact (L.symm.continuous.tendsto' 1 1 (L.symm_apply_eq.2 (F.turn_one _ x).symm)).comp h3
    · exact ((L.symm.continuous.tendsto' 0 0 (map_zero _)).comp h2).congr fun t => by
        rw [Function.comp_apply, h4, L.symm_apply_apply]
  have heq {s : P} (hs : s ∈ U) {x y : N} (hx : x ∈ (extChartAt I y).source)
      (hxO : extChartAt I y x ∈ O y) (t : ℝ) :
      F.turn (T.index y) x (u s (t, x)) = v y (t, s, extChartAt I y x) := by
    obtain ⟨h1, -, h3, -⟩ := hv' y (s, extChartAt I y x) ⟨hs, hxO⟩
    obtain ⟨k1, k2, -⟩ := hu hs x
    set L := F.turn (T.index y) x with hL
    have h4 (t : ℝ) : F.localFamily a y (t, s, extChartAt I y x) = L (a s (t, x)) := by
      simp only [MetricBundle.localFamily, (extChartAt I y).left_inv hx, hL]
    have h5 (t : ℝ) :
        HasDerivAt (fun t => L (u s (t, x))) (-L (a s (t, x)) * L (u s (t, x))) t := by
      refine (L.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (k1 t)).congr_deriv ?_
      show L (-a s (t, x) * u s (t, x)) = _
      rw [F.turn_mul, map_neg]
    have h6 : Tendsto (fun t => L (u s (t, x))) atBot (𝓝 1) :=
      (L.continuous.tendsto' 1 1 (F.turn_one _ x)).comp k2
    have h7 (t : ℝ) : (-L (a s (t, x))).re = 0 := by
      simp [hL, ha0 s hs]
    simp only [h4] at h1
    have h8 := star_mul_eq_one h7 h5 h5 h6 h6 t
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h8)
      (h8.trans (star_mul_eq_one h7 h5 h1 h6 h3 t).symm)
  have hus : F.cylinder.IsSmoothFamily U u :=
    MetricBundle.isSmoothFamily_of_localFamily hU fun y => ⟨O y, hO y, hyO y, (hv y).congr
      fun ⟨t, s, e⟩ ⟨_, hs, he⟩ => by
        have h1 := (extChartAt I y).right_inv (hOt y he)
        refine (heq hs ((extChartAt I y).map_target (hOt y he)) (by rwa [h1]) t).trans ?_
        rw [h1]⟩
  refine ⟨u, hus, fun s hs => ⟨⟨hus.isSmooth hs, fun p => ?_⟩, fun t x => (hu hs x).1 t, fun x =>
    ⟨(hu hs x).2.1, fun i => ?_⟩⟩⟩
  · obtain ⟨k1, k2, -⟩ := hu hs p.2
    have h := congrArg norm (star_mul_eq_one (fun t => by simp [ha0 s hs]) k1 k1 k2 k2 p.1)
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (u s p)]
  · have hd (t : ℝ) := (hus.isSmooth hs).isDiffAt (t, x)
    refine Fin.cases ?_ (fun i => ?_) i
    · obtain ⟨k1, k2, k3⟩ := hu hs x
      refine Tendsto.congr (fun t => ((MetricBundle.cylinder_deriv_zero (hd t)).trans
        (k1 t).deriv).symm) ?_
      simpa using k3.neg.mul k2
    · refine Tendsto.congr (fun t => (MetricBundle.cylinder_deriv_succ (hd t) i).symm) ?_
      obtain ⟨-, -, -, h1⟩ := hv' x (s, extChartAt I x x) ⟨hs, hyO x⟩
      set k := T.index x
      set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x) x (T.frame i x)
      have h2 (t : ℝ) : frameDeriv T.frame i (F.read k fun y => u s (t, y)) x =
          fderiv ℝ (v x) (t, s, extChartAt I x x) (0, 0, w) := by
        have h3 : F.read k (fun y => u s (t, y)) =ᶠ[𝓝 x] fun y => v x (t, s, extChartAt I x y) := by
          filter_upwards [extChartAt_source_mem_nhds (I := I) x,
            (continuousAt_extChartAt x).preimage_mem_nhds ((hO x).mem_nhds (hyO x))] with y hy hy'
          exact heq hs hy hy' t
        have h4 : HasFDerivAt (v x) (fderiv ℝ (v x) (t, s, extChartAt I x x))
            (t, s, extChartAt I x x) := (((hv x).contDiffAt ((isOpen_univ.prod (hU.prod
              (hO x))).mem_nhds ⟨mem_univ t, hs, hyO x⟩)).differentiableAt (by simp)).hasFDerivAt
        have h5 := HasFDerivAt.comp (f := fun e : E => (t, s, e)) (extChartAt I x x) h4
          ((hasFDerivAt_const t _).prodMk ((hasFDerivAt_const s _).prodMk (hasFDerivAt_id _)))
        have h6 := HasMFDerivAt.comp x h5.hasMFDerivAt (mdifferentiableAt_extChartAt (I := I)
          (mem_chart_source H x)).hasMFDerivAt
        exact congrArg (fun L => L (T.frame i x)) (h3.mfderiv_eq.trans h6.mfderiv)
      have h7 : Tendsto (fun t => F.read k (fun y => u s (t, y)) x) atBot (𝓝 1) :=
        ((F.turn k x).continuous.tendsto' 1 1 (F.turn_one _ x)).comp (hu hs x).2.1
      have h8 := ((ContinuousLinearMap.apply ℝ ℍ[ℝ] ((0, 0, w) : ℝ × P × E)).continuous.tendsto' 0 0
        (map_zero _)).comp h1
      have h9 := (LinearMap.continuous_of_finiteDimensional (F.form k i x)).tendsto' 1 0
        (F.form_one k i x) |>.comp h7
      exact ((F.turn k x).symm.continuous.tendsto' (0 + 0) 0 (by simp)).comp
        ((h8.congr fun t => (h2 t).symm).add h9)

end QuaternionBundle

end FurtherProofs.InstantonKnot

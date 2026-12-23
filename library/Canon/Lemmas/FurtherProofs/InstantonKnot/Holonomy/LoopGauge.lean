/-
Gauges of a bundle of quaternion algebras which are parallel along a family of curves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge.Basic

/-!
# Gauges along families of curves

Let `q (t, y)` be curves in the manifold with parameters `y`.  A loop gauge identifies the fibres of
the bundle at their points with the quaternions, smoothly, and so that the covariant derivative
along the curves becomes the derivative in the time.  A one-form is then a function of `(t, y)`, its
value on the velocity.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopGauge F q s`: gauges over the set `s` of times and parameters.
* `FurtherProofs.InstantonKnot.LoopGauge.along`: the values of a one-form on the velocities.
* `FurtherProofs.InstantonKnot.LoopGauge.dual`: the one-forms dual to the velocity.

## Main results

* `FurtherProofs.InstantonKnot.LoopGauge.contDiffOn_along`: they are smooth, also in families.
* `FurtherProofs.InstantonKnot.LoopGauge.inner_dual`: the dual form represents the values.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {Y : Type*} [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Gauges of the bundle along the curves `q (·, y)` which are parallel in the time. -/
structure LoopGauge (F : QuaternionBundle T) (q : ℝ × Y → N) (s : Set (ℝ × Y)) where
  /-- The identification of the fibre with the quaternions. -/
  turn : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  turn_mul (p : ℝ × Y) (u v : ℍ[ℝ]) : turn p (u * v) = turn p u * turn p v
  contDiffOn_turn (k : T.Index) (v : ℍ[ℝ]) :
    ContDiffOn ℝ ∞ (fun p => turn p ((F.turn k (q p)).symm v)) (s ∩ q ⁻¹' T.source k)
  hasDerivAt_turn {f : N → ℍ[ℝ]} {p : ℝ × Y} : F.IsSmooth f → p ∈ s →
    HasDerivAt (fun t => turn (t, p.2) (f (q (t, p.2))))
      (turn p (T.value (F.gradient f (q p)) (q p) (velocity I q p))) p.1

namespace LoopGauge

variable {F : QuaternionBundle T} {q : ℝ × Y → N} {s : Set (ℝ × Y)} (G : LoopGauge F q s)

/-- The values of a one-form on the velocities, in the gauge. -/
def along (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Y) : ℍ[ℝ] :=
  G.turn p (T.value (a (q p)) (q p) (velocity I q p))

theorem along_apply (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Y) :
    G.along a p = ∑ i, T.coeff i (q p) (velocity I q p) • G.turn p (a (q p) i) := by
  simp only [along, T.value_apply, map_sum, map_smul]

theorem turn_one (p : ℝ × Y) : G.turn p 1 = 1 := by
  have h := G.turn_mul p 1 1
  rw [one_mul] at h
  exact (mul_eq_left₀ fun h0 => one_ne_zero ((G.turn p).map_eq_zero_iff.1 h0)).1 h.symm

theorem re_turn (p : ℝ × Y) (u : ℍ[ℝ]) : (G.turn p u).re = u.re := by
  have h := (G.turn p).inner_map_map 1 u
  simpa [G.turn_one, Quaternion.inner_def] using h

theorem re_along {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {p : ℝ × Y}
    (ha : ∀ i, (a (q p) i).re = 0) : (G.along a p).re = 0 := by
  rw [along_apply]
  exact (map_sum PropertyP.realPart _ _).trans (Finset.sum_eq_zero fun i _ => by
    rw [map_smul, PropertyP.realPart_apply, re_turn, ha, smul_zero])

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z}

/-- A function which is smooth in a gauge of the bundle is smooth in the loop gauge. -/
theorem contDiffOn_turn_apply {k : T.Index} {w : Z × (ℝ × Y) → ℍ[ℝ]}
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ (s ∩ q ⁻¹' T.source k))) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => G.turn z.2 ((F.turn k (q z.2)).symm (w z)))
      (U ×ˢ (s ∩ q ⁻¹' T.source k)) := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h (z : Z × (ℝ × Y)) : G.turn z.2 ((F.turn k (q z.2)).symm (w z)) =
      ∑ l, inner ℝ (b l) (w z) • G.turn z.2 ((F.turn k (q z.2)).symm (b l)) := by
    conv_lhs => rw [← b.sum_repr (w z)]
    simp only [map_sum, map_smul, b.repr_apply_apply]
  simp only [h]
  exact ContDiffOn.sum fun l _ => ((innerSL ℝ (b l)).contDiff.comp_contDiffOn hw).smul
    ((G.contDiffOn_turn k (b l)).comp contDiffOn_snd fun z hz => hz.2)

/-- A smooth function in the loop gauge is smooth in the gauges of the bundle. -/
theorem contDiffOn_symm_apply {k : T.Index} {w : Z × (ℝ × Y) → ℍ[ℝ]}
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ (s ∩ q ⁻¹' T.source k))) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => F.turn k (q z.2) ((G.turn z.2).symm (w z)))
      (U ×ˢ (s ∩ q ⁻¹' T.source k)) := by
  let b := stdOrthonormalBasis ℝ ℍ[ℝ]
  have h (z : Z × (ℝ × Y)) : F.turn k (q z.2) ((G.turn z.2).symm (w z)) =
      ∑ l, inner ℝ (G.turn z.2 ((F.turn k (q z.2)).symm (b l))) (w z) • b l := by
    conv_lhs => rw [← b.sum_repr (F.turn k (q z.2) ((G.turn z.2).symm (w z)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [b.repr_apply_apply, ← (F.turn k (q z.2)).symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply, ← (G.turn z.2).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  simp only [h]
  exact ContDiffOn.sum fun l _ => (((G.contDiffOn_turn k (b l)).comp contDiffOn_snd
    fun z hz => hz.2).inner ℝ hw).smul contDiffOn_const

/-- A function which is smooth in the loop gauge near the points over each gauge is smooth. -/
theorem contDiffOn_of_forall {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {w : Z × (ℝ × Y) → W}
    (h : ∀ k, ContDiffOn ℝ ∞ w (U ×ˢ (s ∩ q ⁻¹' T.source k))) : ContDiffOn ℝ ∞ w (U ×ˢ s) := by
  rintro ⟨z, p⟩ ⟨hz, hp⟩
  have hk := T.mem_source_index (q p)
  refine (h _ (z, p) ⟨hz, hp, hk⟩).mono_of_mem_nhdsWithin ?_
  have ho := (T.isOpen_source (T.index (q p))).preimage hq.continuous
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((ho.preimage continuous_snd).mem_nhds (show (z, p) ∈ _ from hk))] with x hx hx'
  exact ⟨hx.1, hx.2, hx'⟩

/-- A smooth family of sections is smooth in the loop gauge. -/
theorem contDiffOn_section (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {f : Z → N → ℍ[ℝ]}
    (hf : F.IsSmoothFamily U f) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => G.turn z.2 (f z.1 (q z.2))) (U ×ˢ s) := by
  refine contDiffOn_of_forall (T := T) hq fun k => ?_
  have h1 : ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => F.read k (f z.1) (q z.2))
      (U ×ˢ (s ∩ q ⁻¹' T.source k)) := by
    have h2 : ContMDiff 𝓘(ℝ, Z × (ℝ × Y)) (𝓘(ℝ, Z).prod I) ∞
        fun z : Z × (ℝ × Y) => (z.1, q z.2) :=
      contDiff_fst.contMDiff.prodMk (hq.comp contDiff_snd.contMDiff)
    exact ((hf k).comp h2.contMDiffOn fun z hz => ⟨hz.1, hz.2.2⟩).contDiffOn
  refine (G.contDiffOn_turn_apply h1).congr fun z _ => ?_
  exact congrArg _ ((F.turn k (q z.2)).symm_apply_apply _).symm

/-- **The values on the velocities of a smooth family of one-forms** are smooth. -/
theorem contDiffOn_along [FiniteDimensional ℝ E] [CompleteSpace E]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {a : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily U a) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => G.along (a z.1) z.2) (U ×ˢ s) := by
  refine contDiffOn_of_forall (T := T) hq fun k => ?_
  have h2 : ContMDiff 𝓘(ℝ, Z × (ℝ × Y)) (𝓘(ℝ, Z).prod I) ∞
      fun z : Z × (ℝ × Y) => (z.1, q z.2) :=
    contDiff_fst.contMDiff.prodMk (hq.comp contDiff_snd.contMDiff)
  have h1 (i : Fin n) : ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) =>
      (T.isLocalFrameOn k).coeff i (q z.2) (velocity I q z.2)) (U ×ˢ (s ∩ q ⁻¹' T.source k)) :=
    fun z hz => ((contDiffAt_coeff_velocity hq hz.2.2 i).comp z contDiffAt_snd).contDiffWithinAt
  have h3 (i : Fin n) : ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => F.forms.read k (a z.1) (q z.2) i)
      (U ×ˢ (s ∩ q ⁻¹' T.source k)) :=
    (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn
      ((ha k).comp h2.contMDiffOn fun z hz => ⟨hz.1, hz.2.2⟩).contDiffOn
  refine (G.contDiffOn_turn_apply (ContDiffOn.sum fun i (_ : i ∈ Finset.univ) =>
    (h1 i).smul (h3 i))).congr fun z hz => ?_
  exact congrArg (G.turn z.2) (((F.turn k (q z.2)).symm_apply_apply _).symm.trans
    (congrArg _ (F.toMetricBundle.turn_value hz.2.2 (a z.1) _)))

/-- The values on the velocities are bounded by the form, uniformly on compact sets. -/
theorem exists_norm_along_le [FiniteDimensional ℝ E] [CompleteSpace E]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {K : Set (ℝ × Y)} (hK : IsCompact K) :
    ∃ C : NNReal, ∀ p ∈ K, ∀ a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ],
      ‖G.along a p‖ ≤ C * ‖a (q p)‖ := by
  refine hK.induction_on (p := fun S => ∃ C : NNReal, ∀ p ∈ S,
    ∀ a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ], ‖G.along a p‖ ≤ C * ‖a (q p)‖) ⟨0, by simp⟩
    (fun S S' h ⟨C, hC⟩ => ⟨C, fun p hp => hC p (h hp)⟩) (fun S S' ⟨C, hC⟩ ⟨C', hC'⟩ =>
      ⟨max C C', fun p hp a => ?_⟩) fun p _ => ?_
  · rcases hp with hp | hp
    · exact (hC p hp a).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
    · exact (hC' p hp a).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))
  set k := T.index (q p)
  have hk : q p ∈ T.source k := T.mem_source_index (q p)
  set c : ℝ × Y → ℝ := fun p =>
    ∑ i, ‖(T.isLocalFrameOn k).coeff i (q p) (velocity I q p)‖ with hc
  have h1 : ContinuousAt c p := tendsto_finsetSum _ fun i _ =>
    (contDiffAt_coeff_velocity hq hk i).continuousAt.norm
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
    (((T.isOpen_source k).preimage hq.continuous).mem_nhds hk)
    (h1.eventually (gt_mem_nhds (lt_add_one (c p))))), ⟨c p + 1, by positivity⟩,
    fun r ⟨hr, hr'⟩ a => ?_⟩
  have h2 : ‖G.along a r‖ = ‖∑ i, (T.isLocalFrameOn k).coeff i (q r) (velocity I q r) •
      F.forms.read k a (q r) i‖ := by
    rw [← F.toMetricBundle.turn_value hr, LinearIsometryEquiv.norm_map]
    exact LinearIsometryEquiv.norm_map _ _
  have h3 : ‖F.forms.read k a (q r)‖ = ‖a (q r)‖ := LinearIsometryEquiv.norm_map _ _
  rw [h2, ← h3]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_lt hr')
    (norm_nonneg _)))
  rw [hc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (norm_nonneg _)

/-- The one-form at a point of a curve dual to the velocity, times a value in the gauge. -/
def dual (p : ℝ × Y) : ℍ[ℝ] →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℍ[ℝ]).symm : (Fin n → ℍ[ℝ]) →L[ℝ] _) ∘L
    ContinuousLinearMap.pi fun i => T.coeff i (q p) (velocity I q p) •
      ((G.turn p).symm.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])

theorem dual_apply (p : ℝ × Y) (v : ℍ[ℝ]) (i : Fin n) :
    G.dual p v i = T.coeff i (q p) (velocity I q p) • (G.turn p).symm v := rfl

/-- **The dual form represents the values on the velocity.** -/
theorem inner_dual (p : ℝ × Y) (v : ℍ[ℝ]) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ⟪G.dual p v, a (q p)⟫ = ⟪v, G.along a p⟫ := by
  rw [PiLp.inner_apply, along_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dual_apply, real_inner_smul_left, real_inner_smul_right, ← (G.turn p).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply]

theorem re_dual {v : ℍ[ℝ]} (hv : v.re = 0) (p : ℝ × Y) (i : Fin n) : (G.dual p v i).re = 0 := by
  have h := G.re_turn p ((G.turn p).symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, hv] at h
  rw [dual_apply, Quaternion.re_smul, ← h, smul_zero]

theorem mul_dual (p : ℝ × Y) (u v : ℍ[ℝ]) (i : Fin n) :
    u * G.dual p v i = G.dual p (G.turn p u * v) i := by
  rw [dual_apply, dual_apply, mul_smul_comm]
  congr 1
  refine (G.turn p).injective ?_
  rw [G.turn_mul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

theorem dual_mul (p : ℝ × Y) (u v : ℍ[ℝ]) (i : Fin n) :
    G.dual p v i * u = G.dual p (v * G.turn p u) i := by
  rw [dual_apply, dual_apply, smul_mul_assoc]
  congr 1
  refine (G.turn p).injective ?_
  rw [G.turn_mul, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The dual form of a smooth function is smooth. -/
theorem contDiffOn_dual [FiniteDimensional ℝ E] [CompleteSpace E]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {k : T.Index} {w : Z × (ℝ × Y) → ℍ[ℝ]}
    (hw : ContDiffOn ℝ ∞ w (U ×ˢ (s ∩ q ⁻¹' T.source k))) :
    ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) => F.forms.turn k (q z.2) (G.dual z.2 (w z)))
      (U ×ˢ (s ∩ q ⁻¹' T.source k)) := by
  refine contDiffOn_piLp 2 |>.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun z : Z × (ℝ × Y) =>
      (T.isLocalFrameOn k).coeff i (q z.2) (velocity I q z.2)) (U ×ˢ (s ∩ q ⁻¹' T.source k)) :=
    fun z hz => ((contDiffAt_coeff_velocity hq hz.2.2 i).comp z contDiffAt_snd).contDiffWithinAt
  refine (h1.smul (G.contDiffOn_symm_apply hw)).congr fun z hz => ?_
  refine (F.forms_turn_apply k _ _ i).trans (Eq.trans ?_ (congrArg
    (· • F.turn k (q z.2) ((G.turn z.2).symm (w z))) (T.coeff_gauge hz.2.2 i _).symm))
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dual_apply, map_smul, smul_smul]

/-- The dual form is bounded, uniformly on compact sets. -/
theorem exists_norm_dual_le [FiniteDimensional ℝ E] [CompleteSpace E]
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) {K : Set (ℝ × Y)} (hK : IsCompact K) :
    ∃ C : NNReal, ∀ p ∈ K, ∀ v, ‖G.dual p v‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := G.exists_norm_along_le hq hK
  refine ⟨C, fun p hp v => ?_⟩
  rcases (norm_nonneg (G.dual p v)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  refine le_of_mul_le_mul_right ?_ h0
  rw [← real_inner_self_eq_norm_mul_norm]
  refine ((G.inner_dual p v fun _ => G.dual p v).trans_le (real_inner_le_norm _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hC p hp _) (norm_nonneg v)).trans_eq ?_
  ring

end LoopGauge

end FurtherProofs.InstantonKnot

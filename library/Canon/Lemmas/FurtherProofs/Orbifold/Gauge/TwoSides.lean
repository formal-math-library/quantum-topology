/-
Parallel sections over orbifolds on the two sides of a hypersurface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TemporalGauge

/-!
# Parallel sections on the two sides of a hypersurface

A connection over an orbifold has parallel unit sections with imaginary values on the two sides of
a closed connected hypersurface with a collar.  These extend over the hypersurface, where their
inner product is constant.  So they agree there up to their sign, or they are independent
everywhere.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_section_of_sides`: cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_section_of_sides`: collars.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap formMap_formMap re_apply_of_map_mul timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- Unit quaternions whose sum has constant length agree up to a constant sign, or they are
independent. -/
private theorem eq_smul_or_linearIndependent {S : Type*} {ξ ξ' : S → ℍ[ℝ]} (hξ : ∀ y, ‖ξ y‖ = 1)
    (hξ' : ∀ y, ‖ξ' y‖ = 1) (h : ∀ y z, ‖ξ y + ξ' y‖ = ‖ξ z + ξ' z‖) :
    (∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ y, ξ' y = c • ξ y) ∨ ∀ y, LinearIndependent ℝ ![ξ y, ξ' y] := by
  refine or_iff_not_imp_right.2 fun h0 => ?_
  obtain ⟨y, hy⟩ := not_forall.1 h0
  rw [LinearIndependent.pair_iff' (norm_ne_zero_iff.1 (by simp [hξ]))] at hy
  obtain ⟨c, hc⟩ := not_forall_not.1 hy
  have h1 := congrArg norm hc
  rw [norm_smul, hξ, hξ', mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at h1
  refine ⟨c, h1, fun z => ?_⟩
  rcases h1 with rfl | rfl
  · rw [one_smul]
    refine (eq_of_norm_eq_of_norm_add_eq ((hξ z).trans (hξ' z).symm) ?_).symm
    rw [h z y, ← hc, one_smul, ← two_smul ℝ, norm_smul, hξ, hξ, hξ', Real.norm_two]
    norm_num
  · rw [neg_one_smul]
    refine eq_neg_of_add_eq_zero_right (norm_eq_zero.1 ?_)
    rw [h z y, ← hc, neg_one_smul, add_neg_cancel, norm_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
  [TopologicalSpace S] [OrbifoldSpace I S] {n : ℕ} {T : MetricFrame I S n} {F : QuaternionBundle T}
  {B : ℝ × S → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {ψ : ℝ × S → ℍ[ℝ]}

/-- In the temporal gauge a section which is parallel at the times of an interval is constant. -/
private theorem eq_of_covForm_eq_zero {O : Set ℝ} (hO : IsOpen O) (hO' : IsPreconnected O)
    (hB0 : ∀ p, B p 0 = 0) (hψ : ∀ p : ℝ × S, p.1 ∈ O → F.cylinder.IsSmoothAt ψ p ∧
      F.cylinder.covForm B ψ p = 0) {s t : ℝ} (hs : s ∈ O) (ht : t ∈ O) (y : S) :
    ψ (s, y) = ψ (t, y) := by
  have h1 (t : ℝ) (ht : t ∈ O) : HasDerivAt (fun t => ψ (t, y)) 0 t := by
    obtain ⟨h1, h2⟩ := hψ (t, y) ht
    have h3 := congrArg (fun a : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] => a 0) h2
    rw [covForm_apply, hB0, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero] at h3
    exact (MetricBundle.hasDerivAt_cylinder h1.isDiffAt).congr_deriv h3
  exact hO.is_const_of_deriv_eq_zero hO'
    (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h1 t ht).deriv)
      hs ht

variable [I.Boundaryless]

/-- In the temporal gauge a section which is parallel at the times of an interval is parallel on the
slices at its ends. -/
private theorem covForm_timeSlice_eq_zero (hB : F.cylinder.IsConnection B) {O : Set ℝ}
    {ξ : S → ℍ[ℝ]} (hψ : ∀ p : ℝ × S, p.1 ∈ O → F.cylinder.IsSmoothAt ψ p ∧
      F.cylinder.covForm B ψ p = 0) (hξ : ∀ t ∈ O, ∀ y, ψ (t, y) = ξ y) {t : ℝ}
    (ht : t ∈ closure O) : F.covForm (timeSlice B t) ξ = 0 := by
  refine funext fun y => PiLp.ext fun i => ?_
  have h1 (s : ℝ) (hs : s ∈ O) : F.covForm (timeSlice B s) ξ y i = 0 := by
    obtain ⟨h1, h2⟩ := hψ (s, y) hs
    have h3 := congrArg (fun a : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] => a i.succ) h2
    rw [covForm_apply] at h3 ⊢
    rw [← funext (hξ s hs)]
    exact (congrArg (· + _) (MetricBundle.cylinder_deriv_succ h1.isDiffAt i)).symm.trans h3
  have h2 : Continuous fun s => timeSlice B s y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℍ[ℝ]) i).comp (continuous_iff_continuousAt.2 fun s =>
      (MetricBundle.hasDerivAt_cylinder
        (hB.isConnectionPath_timeSlice.isSmooth.isDiffAt (s, y))).continuousAt)
  have h3 : Continuous fun s => F.covForm (timeSlice B s) ξ y i :=
    continuous_const.add ((h2.mul continuous_const).sub (continuous_const.mul h2))
  exact (isClosed_eq h3 continuous_const).closure_subset_iff.2 h1 ht

/-- A section is parallel if it is a multiple of a parallel section near each point off the slice at
the time zero. -/
private theorem covForm_eq_zero_of_ne (hB : F.cylinder.IsConnection B) {f : ℝ × S → ℍ[ℝ]}
    (hf : F.cylinder.IsSmooth f) (hf0 : ∀ p, (f p).re = 0) (hψ : ∀ p : ℝ × S, p.1 ≠ 0 →
      F.cylinder.IsSmoothAt ψ p ∧ F.cylinder.covForm B ψ p = 0)
    (h : ∀ p : ℝ × S, p.1 ≠ 0 → ∃ c : ℝ, ∀ᶠ q in 𝓝 p, f q = c • ψ q) :
    F.cylinder.covForm B f = 0 := by
  have h1 : Continuous fun p => ‖F.cylinder.covForm B f p‖ := (hB.covForm hf hf0).1.continuous_norm
  have h2 : Dense {p : ℝ × S | p.1 ≠ 0} := (dense_compl_singleton (0 : ℝ)).preimage isOpenMap_fst
  refine funext fun p => norm_eq_zero.1 (congrFun (h1.ext_on h2 continuous_const fun p hp => ?_) p)
  obtain ⟨c, hc⟩ := h p hp
  obtain ⟨h3, h4⟩ := hψ p hp
  refine norm_eq_zero.2 (PiLp.ext fun i => ?_)
  have h5 := congrArg (fun a : PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ] => c • a i) h4
  rw [covForm_apply] at h5 ⊢
  rw [MetricBundle.deriv_congr_of_eventuallyEq hc i, hc.self_of_nhds,
    MetricBundle.deriv_const_smul h3.isDiffAt, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
    ← smul_sub, ← smul_add]
  exact h5.trans (smul_zero c)

/-- **Parallel sections on the two sides** of the slice at the time zero agree there up to their
sign, or there are two sections which are independent everywhere. -/
theorem exists_section_of_sides [PreconnectedSpace S] (hB : F.cylinder.IsConnection B)
    (hψ : ∀ p : ℝ × S, p.1 ≠ 0 → F.cylinder.IsSmoothAt ψ p ∧ ‖ψ p‖ = 1 ∧ (ψ p).re = 0 ∧
      F.cylinder.covForm B ψ p = 0) :
    ∃ f, F.cylinder.IsSmooth f ∧ (∀ p, ‖f p‖ = 1 ∧ (f p).re = 0) ∧
      ((F.cylinder.covForm B f = 0 ∧ ∀ p, p.1 ≠ 0 → ψ p = f p ∨ ψ p = -f p) ∨
        ∃ f', F.cylinder.IsSmooth f' ∧ (∀ p, (f' p).re = 0) ∧
          ∀ p, LinearIndependent ℝ ![f p, f' p]) := by
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hB
  have hne := ne_zero_of_mem_gaugeGroup hu
  have hB' : F.cylinder.IsConnection (F.cylinder.gaugeTransform u B) := hB.gaugeTransform hu
  have h1 (p : ℝ × S) (hp : p.1 ≠ 0) :
      F.cylinder.IsSmoothAt (fun p => (u p)⁻¹ * ψ p * u p) p ∧
        F.cylinder.covForm (F.cylinder.gaugeTransform u B) (fun p => (u p)⁻¹ * ψ p * u p) p =
          0 := by
    obtain ⟨h1, -, -, h2⟩ := hψ p hp
    have h3 := hu.1.isSmoothAt p
    refine ⟨isSmoothAt_mul (isSmoothAt_mul (isSmoothAt_inv h3 (hne p)) h1) h3, PiLp.ext fun i => ?_⟩
    rw [covForm_gaugeTransform h3 (hne p) h1.isDiffAt, h2]
    simp
  -- the sections over the slices
  let ξ (t : ℝ) (y : S) : ℍ[ℝ] := (u (t, y))⁻¹ * ψ (t, y) * u (t, y)
  have hre (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
    simp only [Quaternion.re_mul]
    ring
  have hξ (t : ℝ) (ht : t ≠ 0) (y) : ‖ξ t y‖ = 1 ∧ (ξ t y).re = 0 := by
    obtain ⟨-, h2, h3, -⟩ := hψ (t, y) ht
    exact ⟨by simp [ξ, hu.2, h2], by rw [hre, mul_inv_cancel_left₀ (hne _), h3]⟩
  have hξs (t : ℝ) (ht : t ≠ 0) : F.IsSmooth (ξ t) :=
    MetricBundle.isSmooth_slice_of_isSmoothAt fun y => (h1 (t, y) ht).1
  have h2 {O : Set ℝ} (hO : IsOpen O) (hO' : IsPreconnected O) (h0 : (0 : ℝ) ∉ O) {s : ℝ}
      (hs : s ∈ O) (t : ℝ) (ht : t ∈ O) (y : S) : ξ t y = ξ s y :=
    eq_of_covForm_eq_zero hO hO' hu0 (fun p hp => h1 p (ne_of_mem_of_not_mem hp h0)) ht hs y
  have h3 {O : Set ℝ} (hO : IsOpen O) (hO' : IsPreconnected O) (h0 : (0 : ℝ) ∉ O)
      (h0' : (0 : ℝ) ∈ closure O) {s : ℝ} (hs : s ∈ O) :
      F.covForm (timeSlice (F.cylinder.gaugeTransform u B) 0) (ξ s) = 0 :=
    covForm_timeSlice_eq_zero hB' (fun p hp => h1 p (ne_of_mem_of_not_mem hp h0))
      (h2 hO hO' h0 hs) h0'
  have h4 := h3 isOpen_Ioi isPreconnected_Ioi self_notMem_Ioi (by simp) (mem_Ioi.2 one_pos)
  have h5 := h3 isOpen_Iio isPreconnected_Iio self_notMem_Iio (by simp) (mem_Iio.2 neg_one_lt_zero)
  have h6 (y z : S) : ‖ξ 1 y + ξ (-1) y‖ = ‖ξ 1 z + ξ (-1) z‖ := by
    have hA := (hB'.isConnectionPath_timeSlice.isConnection 0).1
    have h7 := (hξs 1 (by norm_num)).isDiffAt
    have h8 := (hξs (-1) (by norm_num)).isDiffAt
    refine MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre hA).toMetricBundle)
      (f := fun y => ξ 1 y + ξ (-1) y) isOpen_univ isPreconnected_univ
      (fun y _ => (h7 y).add (h8 y)) (fun y _ i => ?_) (mem_univ y) (mem_univ z)
    have h9 {f : S → ℍ[ℝ]}
        (hf : F.covForm (timeSlice (F.cylinder.gaugeTransform u B) 0) f = 0) :
        (F.recentre hA).deriv i f y = 0 :=
      (deriv_recentre hA i f y).trans
        (congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun hf y))
    exact (MetricBundle.deriv_add (F := (F.recentre hA).toMetricBundle) (h7 y) (h8 y)).trans
      (by rw [h9 h4, h9 h5, add_zero])
  -- the sections over the cylinder
  have h7 (t : ℝ) (ht : t ≠ 0) : F.cylinder.IsSmooth fun p => u p * ξ t p.2 * (u p)⁻¹ :=
    isSmooth_mul (isSmooth_mul hu.1 (hξs t ht).comp_snd) (inv_mem_gaugeGroup hu).1
  have h8 (t : ℝ) (ht : t ≠ 0) (p : ℝ × S) : ‖u p * ξ t p.2 * (u p)⁻¹‖ = 1 ∧
      (u p * ξ t p.2 * (u p)⁻¹).re = 0 := by
    obtain ⟨h8, h9⟩ := hξ t ht p.2
    exact ⟨by simp [hu.2, h8], by rw [hre, inv_mul_cancel_left₀ (hne _), h9]⟩
  have h9 (p : ℝ × S) : ψ p = u p * ξ p.1 p.2 * (u p)⁻¹ := by simp [ξ, mul_assoc, hne p]
  refine ⟨_, h7 1 one_ne_zero, h8 1 one_ne_zero, ?_⟩
  have h10 (p : ℝ × S) (hp : 0 < p.1) : ψ p = u p * ξ 1 p.2 * (u p)⁻¹ := by
    rw [h9, h2 isOpen_Ioi isPreconnected_Ioi self_notMem_Ioi (mem_Ioi.2 one_pos) _ hp]
  have h11 (p : ℝ × S) (hp : p.1 < 0) : ψ p = u p * ξ (-1) p.2 * (u p)⁻¹ := by
    rw [h9, h2 isOpen_Iio isPreconnected_Iio self_notMem_Iio (mem_Iio.2 neg_one_lt_zero) _ hp]
  rcases eq_smul_or_linearIndependent (fun y => (hξ 1 (by norm_num) y).1)
    (fun y => (hξ (-1) (by norm_num) y).1) h6 with ⟨c, hc, h⟩ | h
  · have h12 (p : ℝ × S) (hp : p.1 < 0) : u p * ξ 1 p.2 * (u p)⁻¹ = c • ψ p := by
      rw [h11 p hp, h]
      rcases hc with rfl | rfl <;> simp
    refine .inl ⟨covForm_eq_zero_of_ne hB (h7 1 one_ne_zero) (fun p => (h8 1 one_ne_zero p).2)
      (fun p hp => ⟨(hψ p hp).1, (hψ p hp).2.2.2⟩) fun p hp => ?_, fun p hp => ?_⟩
    · rcases hp.lt_or_gt with hp | hp
      · exact ⟨c, (continuous_fst.continuousAt.eventually_lt_const hp).mono h12⟩
      · exact ⟨1, (continuous_fst.continuousAt.eventually_const_lt hp).mono fun q hq =>
          (h10 q hq).symm.trans (one_smul ℝ _).symm⟩
    · rcases hp.lt_or_gt with hp | hp
      · rw [h12 p hp]
        rcases hc with rfl | rfl <;> simp
      · exact .inl (h10 p hp)
  · refine .inr ⟨_, h7 (-1) (by norm_num), fun p => (h8 (-1) (by norm_num) p).2, fun p => ?_⟩
    refine LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 (h p.2) s t ?_
    simpa [mul_add, add_mul, mul_assoc, hne p] using congrArg (fun q => (u p)⁻¹ * q * u p) hst

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I' Y] {T' : MetricFrame I' Y (n + 1)}
  {G : QuaternionBundle T'} {w : OpenPartialHomeomorph (ℝ × S) Y}
  {U : ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : ℝ × S → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b a : _ → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {φ : Y → ℍ[ℝ]}

/-- **Parallel sections on the two sides of a hypersurface** with a collar agree there up to their
sign, or there are two sections over the collar which are independent everywhere. -/
theorem IsBundleMap.exists_section_of_sides [PreconnectedSpace S]
    (h : F.cylinder.IsBundleMap G w U R b) (hw : T.cylinder.IsPositive T' w)
    (hs : w.source = univ) (ha : G.IsConnection a)
    (hφ : ∀ p : ℝ × S, p.1 ≠ 0 → G.IsSmoothAt φ (w p) ∧ ‖φ (w p)‖ = 1 ∧ (φ (w p)).re = 0 ∧
      G.covForm a φ (w p) = 0) :
    ∃ f : Y → ℍ[ℝ], (∀ y ∈ w.target, G.IsSmoothAt f y ∧ ‖f y‖ = 1 ∧ (f y).re = 0) ∧
      ((∀ p, G.covForm a f (w p) = 0 ∧ (p.1 ≠ 0 → φ (w p) = f (w p) ∨ φ (w p) = -f (w p))) ∨
        ∃ f' : Y → ℍ[ℝ], ∀ y ∈ w.target, G.IsSmoothAt f' y ∧ (f' y).re = 0 ∧
          LinearIndependent ℝ ![f y, f' y]) := by
  have hx (p : ℝ × S) : p ∈ w.source := hs ▸ mem_univ p
  have hU (p : ℝ × S) (x : ℍ[ℝ]) : ((U p).symm x).re = x.re :=
    re_apply_of_map_mul (fun x y => (U p).injective (by simp [h.map_mul])) x
  -- sections over the cylinder as sections over the collar
  let push (f : ℝ × S → ℍ[ℝ]) (y : Y) : ℍ[ℝ] := U (w.symm y) (f (w.symm y))
  have hpush (f : ℝ × S → ℍ[ℝ]) (p : ℝ × S) : (U p).symm (push f (w p)) = f p := by
    simp only [push, w.left_inv (hx p), LinearIsometryEquiv.symm_apply_apply]
  have h1 {f : ℝ × S → ℍ[ℝ]} (hf : F.cylinder.IsSmooth f) {y : Y} (hy : y ∈ w.target) :
      G.IsSmoothAt (push f) y := (h.symm hw).isSmoothAt_comp hy (hf.isSmoothAt _)
  have h2 (f : ℝ × S → ℍ[ℝ]) (y : Y) : (push f y).re = (f (w.symm y)).re := by
    rw [← hU (w.symm y), LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨f, hf, hf0, hf1⟩ := QuaternionBundle.exists_section_of_sides
    (h.isConnection hs ha) (ψ := fun p => (U p).symm (φ (w p))) fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hφ p hp
      exact ⟨h.isSmoothAt_comp (hx p) h1, by rw [LinearIsometryEquiv.norm_map, h2],
        (hU _ _).trans h3, (h.covForm_comp (hx p) h1.isDiffAt).trans (by rw [h4, map_zero])⟩
  refine ⟨push f, fun y hy => ⟨h1 hf hy, ((U _).norm_map _).trans (hf0 _).1,
    (h2 f y).trans (hf0 _).2⟩, hf1.imp (fun ⟨h3, h4⟩ p => ⟨?_, fun hp => ?_⟩)
      fun ⟨f', hf', h3, h4⟩ => ⟨push f', fun y hy => ⟨h1 hf' hy, (h2 f' y).trans (h3 _), ?_⟩⟩⟩
  · have h5 := h.covForm_comp (A := a) (hx p) (h1 hf (w.map_source (hx p))).isDiffAt
    simp only [hpush] at h5
    have h6 := congrArg (formMap (R p)⁻¹ (U p : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (h5.symm.trans (congrFun h3 p))
    rw [formMap_formMap, Matrix.nonsing_inv_mul _ (h.det_pos hw (hx p)).ne'.isUnit, Pi.zero_apply,
      map_zero] at h6
    simpa using h6
  · refine (h4 p hp).imp (fun h5 => (U p).symm.injective (h5.trans (hpush f p).symm)) fun h5 => ?_
    exact (U p).symm.injective (h5.trans (by rw [map_neg, hpush]))
  · refine LinearIndependent.pair_iff.2 fun s t hst =>
      LinearIndependent.pair_iff.1 (h4 (w.symm y)) s t ((U (w.symm y)).injective ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hst

end FurtherProofs.Orbifold.QuaternionBundle

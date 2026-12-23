/-
Limits of connections for two bundles over the same four-orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Limits of connections for two bundles over the same four-orbifold

Far out on each end an isomorphism of two bundles is a gauge transformation of the slice. Then
connections which tend to a critical connection are carried to connections which tend to its
transform. So connections which correspond have the same classes of limits.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsTurned W' W U u R`: on the ends the
  isomorphisms `U` are the gauge transformations `u`.
* `FurtherProofs.Orbifold.SliceDatum.transform`: transforms of critical connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsTurned.exists_isTurn`: such isomorphisms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_map`: the connections on the ends.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.carry_mem_withLimits`: **connections which
  correspond have the same limits**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold Filter Function MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_apply pushFun pushFun_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace RegularPart

/-- Fields of linear maps carry measurable sections to measurable sections. -/
private theorem aestronglyMeasurable_apply {X V W : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {L : X → V →L[ℝ] W} (hL : AEStronglyMeasurable L μ) {f : X → V}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun x => L x (f x)) μ :=
  (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).aestronglyMeasurable_comp₂ hL hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace} {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}

/-- The ends of the bundles `F'` and `F` are the same, and on the end `k` the isomorphisms `U` are
given by the gauge transformation `u k` of the slice after the time `R`, at the regular points. -/
structure Ends.IsTurned (W' : F'.Ends S ε) (W : F.Ends S ε) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (u : ∀ k, (S k).Slice → ℍ[ℝ]) (R : ℝ) : Prop where
  time_eq : W'.time = W.time
  map_eq (k : κ) {p : ℝ × (S k).Slice} : 0 < ε k * p.1 → (W'.endAt k).map p = (W.endAt k).map p
  mem_gaugeGroup (k : κ) : u k ∈ (S k).bundle.gaugeGroup
  nonneg : 0 ≤ R
  symm_apply (k : κ) {p : ℝ × (S k).Slice} (q : ℍ[ℝ]) : R < ε k * p.1 →
    lift ((W.endAt k).map p) ∈ (regular : Set (Cover I M)) →
      (U ((W.endAt k).map p)).symm q = (u k p.2)⁻¹ * q * u k p.2

variable {W' : F'.Ends S ε} {W : F.Ends S ε} {u : ∀ k, (S k).Slice → ℍ[ℝ]} {R : ℝ}

/-- Where a connection over a cylinder is static, its transform is so. -/
theorem _root_.FurtherProofs.Orbifold.SliceDatum.gaugeTransform_eq_liftForm
    {N : SliceDatum J} {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup)
    {A : ℝ × N.Slice → FormSpace} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {p : ℝ × N.Slice}
    (h : A p = liftForm (B p.2)) : N.bundle.cylinder.gaugeTransform (fun p => u p.2) A p =
      liftForm (N.bundle.gaugeTransform u B p.2) := by
  refine Eq.trans (PiLp.ext fun i => ?_) (gaugeTransform_static (A := fun p => liftForm (B p.2)) hu
    (fun _ => rfl) p.1 p.2)
  rw [gaugeTransform_apply, gaugeTransform_apply, h]

variable [J.Boundaryless]

/-- The inverse isomorphisms of the fibres. -/
theorem Ends.IsTurned.symm (hW : W'.IsTurned W U u R) :
    W.IsTurned W' (fun x => (U x).symm) (fun k y => (u k y)⁻¹) R where
  time_eq := hW.time_eq.symm
  map_eq k _ hp := (hW.map_eq k hp).symm
  mem_gaugeGroup k := inv_mem_gaugeGroup (hW.mem_gaugeGroup k)
  nonneg := hW.nonneg
  symm_apply k p q hp hr := by
    have h0 := ne_zero_of_mem_gaugeGroup (hW.mem_gaugeGroup k) p.2
    rw [hW.map_eq k (hW.nonneg.trans_lt hp)] at hr ⊢
    rw [LinearIsometryEquiv.symm_symm, inv_inv, ← LinearIsometryEquiv.eq_symm_apply,
      hW.symm_apply k _ hp hr]
    simp [mul_assoc, h0]

/-- The transform of a critical connection. -/
def _root_.FurtherProofs.Orbifold.SliceDatum.transform {N : SliceDatum J}
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    {B // N.term.IsCritical B} := ⟨N.bundle.gaugeTransform u B.1, B.2.gaugeTransform hu⟩

theorem _root_.FurtherProofs.Orbifold.SliceDatum.mk_transform {N : SliceDatum J}
    {u : N.Slice → ℍ[ℝ]} (hu : u ∈ N.bundle.gaugeGroup) (B : {B // N.term.IsCritical B}) :
    (⟦SliceDatum.transform hu B⟧ : N.CriticalClass) = ⟦B⟧ :=
  Quotient.sound (IsGaugeEquivalent.symm ⟨u, hu, rfl⟩)

private theorem carry_sub (h : F'.IsTurn F U b) (A B : M → FormSpace) :
    (fun x => h.carry A x - h.carry B x) = fun x =>
      (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x - B x) : FormSpace) := funext fun x => by
  rw [h.carry_apply, h.carry_apply, add_sub_add_right_eq_sub, map_sub]

variable [I.Boundaryless]

/-- Sections which agree at regular points agree where they are smooth. -/
theorem _root_.FurtherProofs.Orbifold.MetricBundle.eq_of_regular {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} {T : MetricFrame I M n}
    {F : MetricBundle T V} {f g : M → V} {x : M} (hf : F.IsSmoothAt f x) (hg : F.IsSmoothAt g x)
    (h : ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I M)) → f y = g y) : f x = g x := by
  rw [← proj_lift (I := I) x] at h
  have h1 : ∀ᶠ z in 𝓝 (lift x : Cover I M), z ∈ regular → f (proj z) = g (proj z) :=
    (continuous_proj.continuousAt.eventually h).mono fun z hz hr => hz (lift_mem_regular_iff.2 hr)
  have h2 := eq_of_eventually_regular (ContMDiffAt.continuousAt hf) (ContMDiffAt.continuousAt hg)
    (h1.mono fun z hz hr => congrArg (F.cover.turn _ z) (hz hr))
  have h3 := (F.cover.turn _ _).injective h2
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h3

/-- At regular points there are sections with given values. -/
private theorem exists_isSmoothAt {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) {x : M}
    (hx : lift x ∈ (regular : Set (Cover I M))) (v : ℍ[ℝ]) :
    ∃ φ : M → ℍ[ℝ], F.IsSmoothAt φ x ∧ φ x = v := by
  set y : RegularPart I M := ⟨x, hx⟩
  set k := T.onRegular.index y
  let φ (z : RegularPart I M) : ℍ[ℝ] := (F.onRegular.turn k z).symm (F.onRegular.turn k y v)
  have hφ : F.onRegular.IsSmoothAt φ y :=
    (InstantonKnot.MetricBundle.isSmoothAt_iff (T.onRegular.mem_source_index y)).2
      ((contMDiffAt_const (c := F.onRegular.turn k y v)).congr_of_eventuallyEq
        (.of_forall fun z => (F.onRegular.turn k z).apply_symm_apply _))
  refine ⟨extend val φ 0, (F.isBelow_onRegular.isSmoothAt_comp_iff (x := y)).1 ?_,
    (isOpenEmbedding_val.injective.extend_apply φ 0 y).trans
      ((F.onRegular.turn k y).symm_apply_apply v)⟩
  rwa [extend_comp isOpenEmbedding_val.injective]

/-- The gauge transformation of a slice carries connections to smooth ones near the end. -/
private theorem isSmoothAt_gaugeTransform {W : F.Ends S ε} {k : κ} {v : (S k).Slice → ℍ[ℝ]}
    (hv : v ∈ (S k).bundle.gaugeGroup) {A : M → FormSpace} (hA : F.IsConnection A)
    {p : ℝ × (S k).Slice} (hp : p ∈ (W.endAt k).map.source) :
    (S k).bundle.cylinder.forms.IsSmoothAt ((S k).bundle.cylinder.gaugeTransform (fun p => v p.2)
      (A ∘ (W.endAt k).map)) p := by
  have hu := static_mem_gaugeGroup hv
  set w : M → ℍ[ℝ] := pushFun (W.endAt k).map 0 fun p => v p.2
  have hw {q : ℝ × (S k).Slice} (hq : q ∈ (W.endAt k).map.source) :
      w ∘ (W.endAt k).map =ᶠ[𝓝 q] fun p => v p.2 := by
    filter_upwards [(W.endAt k).map.open_source.mem_nhds hq] with z hz
    exact pushFun_apply 0 (fun p : ℝ × (S k).Slice => v p.2) hz
  have hws {q : ℝ × (S k).Slice} (hq : q ∈ (W.endAt k).map.source) :
      F.IsSmoothAt w ((W.endAt k).map q) := ((W.endAt k).isIdentification.isSmoothAt_comp_iff hq).1
    ((hu.1.isSmoothAt q).congr_of_eventuallyEq (hw hq))
  have h1 : ∀ᶠ y in 𝓝 ((W.endAt k).map p), F.IsSmoothAt w y ∧ ‖w y‖ = 1 := by
    filter_upwards [(W.endAt k).map.open_target.mem_nhds ((W.endAt k).map.map_source hp)] with y hy
    obtain ⟨q, hq, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hy
    exact ⟨hws hq, (congrArg norm (hw hq).eq_of_nhds).trans (hu.2 q)⟩
  refine (((W.endAt k).isIdentification.forms.isSmoothAt_comp_iff hp).2
    (hA.isSmoothAt_gaugeTransform h1).1).congr_of_eventuallyEq ?_
  filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq
  ext i : 1
  have h2 := (MetricBundle.deriv_congr_of_eventuallyEq (hw hq) i).symm.trans
    ((W.endAt k).isIdentification.deriv_comp hq (hws hq).isDiffAt i)
  have h3 : w ((W.endAt k).map q) = v q.2 := (hw hq).eq_of_nhds
  rw [Function.comp_apply, gaugeTransform_apply, gaugeTransform_apply, h3, ← h2]
  rfl

/-- At the regular points of the ends the reference connection is moved by the gauge
transformation. -/
private theorem shift_map_of_regular (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hW : W'.IsTurned W U u R) (k : κ) {p : ℝ × (S k).Slice} (hp : R < ε k * p.1)
    (hr : lift ((W.endAt k).map p) ∈ (regular : Set (Cover I M))) (i : Fin 4) :
    b ((W.endAt k).map p) i = (u k p.2)⁻¹ * (S k).bundle.cylinder.deriv i (fun p => u k p.2) p := by
  set x := (W.endAt k).map p with hx
  have hu := static_mem_gaugeGroup (hW.mem_gaugeGroup k)
  have h0 := ne_zero_of_mem_gaugeGroup hu p
  have hs : p ∈ (W.endAt k).map.source := ((W.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)
  have hs' : p ∈ (W'.endAt k).map.source :=
    ((W'.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)
  have hx' : (W'.endAt k).map p = x := hW.map_eq k (hW.nonneg.trans_lt hp)
  have h1 : ((u k p.2)⁻¹ * (S k).bundle.cylinder.deriv i (fun p => u k p.2) p).re = 0 := by
    have h2 := (isConnection_zero (F := (S k).bundle.cylinder)).gaugeTransform hu
    simpa [gaugeTransform_apply] using h2.2 p i
  refine sub_eq_zero.1 (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, h1, sub_zero]
    exact h.re_eq_zero x i
  -- a section with the value `v` after the isomorphism
  obtain ⟨φ, hφ', hφx⟩ := exists_isSmoothAt F hr (U x v)
  have hφ : F.IsDiffAt φ x := hφ'.isDiffAt
  set ψ : M → ℍ[ℝ] := fun y => (U y).symm (φ y) with hψd
  have hψ : F'.IsDiffAt ψ x := (h.isSmoothAt_comp (x := x) trivial hφ').isDiffAt
  have h2 := h.deriv_comp (x := x) i trivial hφ
  have h3 : (S k).bundle.cylinder.deriv i (φ ∘ (W.endAt k).map) p = F.deriv i φ x :=
    (W.endAt k).isIdentification.deriv_comp hs hφ i
  have h4 : (S k).bundle.cylinder.deriv i (ψ ∘ (W'.endAt k).map) p = F'.deriv i ψ x := by
    rw [← hx']
    exact (W'.endAt k).isIdentification.deriv_comp hs' (hx' ▸ hψ) i
  have h5 : (fun p => u k p.2 * (ψ ∘ (W'.endAt k).map) p) =ᶠ[𝓝 p]
      fun p => (φ ∘ (W.endAt k).map) p * u k p.2 := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      hp, ((W.endAt k).map.continuousAt hs).eventually
        (isOpenEmbedding_val.isOpen_range.mem_nhds ⟨⟨x, hr⟩, rfl⟩)] with q hq ⟨y, hy⟩
    show u k q.2 * (U ((W'.endAt k).map q)).symm (φ ((W'.endAt k).map q)) =
      φ ((W.endAt k).map q) * u k q.2
    rw [hW.map_eq k (hW.nonneg.trans_lt hq), hW.symm_apply k _ hq (hy ▸ y.2),
      mul_assoc (u k q.2)⁻¹, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu q)]
  have h6 := MetricBundle.deriv_congr_of_eventuallyEq (F := (S k).bundle.cylinder.toMetricBundle)
    (i := i) h5
  rw [deriv_mul (hu.1.isDiffAt p) (((W'.endAt k).isIdentification.isDiffAt_comp_iff hs').2
    (hx' ▸ hψ)), deriv_mul (((W.endAt k).isIdentification.isDiffAt_comp_iff hs).2 hφ)
      (hu.1.isDiffAt p), h3, h4] at h6
  have h7 : ψ x = v := by simp [hψd, hφx]
  have h8 (q : ℍ[ℝ]) : (U x).symm q = (u k p.2)⁻¹ * q * u k p.2 := hW.symm_apply k q hp hr
  have h9 : φ x * u k p.2 = u k p.2 * v := by
    rw [← h7, hψd]
    beta_reduce
    rw [h8, mul_assoc (u k p.2)⁻¹, mul_inv_cancel_left₀ h0]
  have h10 : F'.deriv i ψ x = (u k p.2)⁻¹ * F.deriv i φ x * u k p.2 - ⁅b x i, v⁆ := by
    refine h2.trans ?_
    rw [← h7, ← h8]
    simp [Matrix.one_apply, hψd]
  have h11 : φ x = u k p.2 * v * (u k p.2)⁻¹ := by rw [← h9, mul_inv_cancel_right₀ h0]
  have h12 : (ψ ∘ (W'.endAt k).map) p = v := (congrArg ψ hx').trans h7
  rw [h10, h12, show (φ ∘ (W.endAt k).map) p = φ x from rfl, h11] at h6
  set D := (S k).bundle.cylinder.deriv i (fun p => u k p.2) p
  have h13 := congrArg ((u k p.2)⁻¹ * ·) h6
  simp only [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ h0, one_mul] at h13
  have h14 (q r : ℍ[ℝ]) : ⁅q - r, v⁆ = ⁅q, v⁆ - (r * v - v * r) := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [h14, ← neg_eq_zero, ← sub_eq_zero.2 h13, mul_assoc v]
  abel

/-- On the ends connections are moved by the gauge transformation. -/
private theorem carry_map (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (hW : W'.IsTurned W U u R) {A : M → FormSpace} (hA : F.IsConnection A) (k : κ)
    {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) :
    formMap 1 ((U ((W.endAt k).map p)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A ((W.endAt k).map p)) +
      b ((W.endAt k).map p) =
        (S k).bundle.cylinder.gaugeTransform (fun p => u k p.2) (A ∘ (W.endAt k).map) p := by
  have hs {q : ℝ × (S k).Slice} (hq : R < ε k * q.1) : q ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map q).2 (hW.nonneg.trans_lt hq)
  have hs' : p ∈ (W'.endAt k).map.source :=
    ((W'.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)
  have hnear : ∀ᶠ q : ℝ × (S k).Slice in 𝓝 p, R < ε k * q.1 :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp
  set A' : M → FormSpace := fun x =>
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x
  have h1 (x : M) : F'.forms.IsSmoothAt A' x :=
    (h.isSmoothAt_form (x := x) trivial (hA.1.isSmoothAt x)).add (h.isSmoothAt_shift trivial)
  have h2 : (S k).bundle.cylinder.forms.IsSmoothAt (A' ∘ (W.endAt k).map) p := by
    refine (((W'.endAt k).isIdentification.forms.isSmoothAt_comp_iff hs').2
      (h1 _)).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with q hq
    exact congrArg A' (hW.map_eq k (hW.nonneg.trans_lt hq)).symm
  refine MetricBundle.eq_of_regular h2
    (isSmoothAt_gaugeTransform (hW.mem_gaugeGroup k) hA (hs hp)) ?_
  filter_upwards [hnear] with q hq hr
  have hr' : lift ((W.endAt k).map q) ∈ (regular : Set (Cover I M)) :=
    ((W.endAt k).isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff (hs hq)).2 hr
  ext i : 1
  rw [Function.comp_apply, PiLp.add_apply, formMap_one_apply, shift_map_of_regular h hW k hq hr',
    gaugeTransform_apply, hW.symm_apply k _ hq hr']
  rfl

/-- **Isomorphisms of bundles** which are gauge transformations of the slices on the ends: the
reference connections differ by a bounded one-form. -/
theorem Ends.IsTurned.exists_isTurn (hW : W'.IsTurned W U u R)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : ∀ x, ∃ e V, F'.IsCoveredLift F.toMetricBundle (.refl M) U x e V ∧
      T.cover.derivMatrix T.cover e (lift x) = 1) : ∃ b, F'.IsTurn F U b := by
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix
    (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive hmul fun x _ => hU x
  have h1 : F'.forms.IsSmooth b := MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift trivial
  obtain ⟨C, hC⟩ := (W.isEndSystem.isCompact_le (R + 1)).exists_bound_of_continuousOn
    h1.continuous_norm.continuousOn
  have h2 (k : κ) (t : ℝ) (y : (S k).Slice) (ht : R < ε k * t) : b ((W.endAt k).map (t, y)) =
      liftForm ((S k).bundle.gaugeTransform (u k) 0 y) := by
    have h3 := carry_map hb hW isConnection_zero k (p := (t, y)) ht
    rw [Pi.zero_apply, map_zero, zero_add] at h3
    exact h3.trans (gaugeTransform_static (hW.mem_gaugeGroup k) (fun _ => rfl) t y)
  refine ⟨b, hb, C, fun x => ?_⟩
  obtain hx | hx := le_or_gt (W.time x) (R + 1)
  · simpa using hC x hx
  have hR := hW.nonneg
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (by linarith : 0 < W.time x)
  have hx : R + 1 < ε k * t := hx.trans_eq (W.isEndSystem.apply_map k (t, y) hp)
  -- the same point of the slice at an earlier time
  have h3 : ε k * (ε k * (R + 1)) = R + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : W.time ((W.endAt k).map (ε k * (R + 1), y)) = R + 1 :=
    (W.isEndSystem.apply_map k (ε k * (R + 1), y) (((W.endAt k).mem_source_map _).2
      (h3.symm ▸ by linarith))).trans h3
  have h5 : b ((W.endAt k).map (t, y)) = b ((W.endAt k).map (ε k * (R + 1), y)) := by
    rw [h2 k t y (by linarith), h2 k _ y (by linarith)]
  have h6 := hC _ h4.le
  rw [norm_norm, ← h5] at h6
  exact h6

/-- **On the ends** connections are carried by the gauge transformation. -/
theorem IsTurn.carry_map (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R)
    {A : M → FormSpace} (hA : F.IsConnection A) (k : κ) {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) :
    h.carry A ((W.endAt k).map p) =
      (S k).bundle.cylinder.gaugeTransform (fun p => u k p.2) (A ∘ (W.endAt k).map) p :=
  Orbifold.QuaternionBundle.carry_map h.isBundleMap hW hA k hp

/-- On the ends the values of one-forms are conjugated by the gauge transformation. -/
theorem IsTurn.symm_apply (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {A : M → FormSpace}
    (hA : F.IsConnection A) (k : κ) {p : ℝ × (S k).Slice} (hp : R < ε k * p.1) (i : Fin 4) :
    (U ((W.endAt k).map p)).symm (A ((W.endAt k).map p) i) =
      (u k p.2)⁻¹ * A ((W.endAt k).map p) i * u k p.2 := by
  have h1 := congrArg (fun a : FormSpace => a i) (h.carry_map hW hA k hp)
  have h2 := congrArg (fun a : FormSpace => a i) (h.carry_map hW isConnection_zero k hp)
  beta_reduce at h1 h2
  rw [h.carry_apply, PiLp.add_apply, formMap_one_apply, gaugeTransform_apply] at h1 h2
  simp only [Pi.zero_apply, Function.comp_apply, PiLp.zero_apply, map_zero, zero_add, mul_zero,
    zero_mul] at h1 h2
  exact add_right_cancel (h1.trans (congrArg _ h2.symm))

theorem IsTurn.symm_carry (h : F'.IsTurn F U b) (A : M → FormSpace) :
    h.symm.carry A = h.carry.symm A := by
  funext x
  show formMap 1 (((U x).symm.symm : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) +
    -formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) = formMap 1 (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x - b x)
  rw [map_sub, ← sub_eq_add_neg, LinearIsometryEquiv.symm_symm]

section Near

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (h : F'.IsTurn F U b) {A B : M → FormSpace}
include h

private theorem aestronglyMeasurable_carry {f : M → FormSpace}
    (hf : AEStronglyMeasurable f T.volume) : AEStronglyMeasurable
      (fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f x) : FormSpace)) T.volume := by
  have h1 : MetricBundle.IsFibreMap F'.forms F.forms (.refl M) fun y =>
      formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) := h.isBundleMap.isFibreMap_forms
  exact aestronglyMeasurable_apply (h1.aestronglyMeasurable rfl (.id _)) hf

private theorem aestronglyMeasurable_iff {f : M → FormSpace} :
    AEStronglyMeasurable (fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (f x) : FormSpace))
      T.volume ↔ AEStronglyMeasurable f T.volume := by
  refine ⟨fun hf => (aestronglyMeasurable_carry h.symm hf).congr (ae_of_all _ fun x => ?_),
    aestronglyMeasurable_carry h⟩
  beta_reduce
  rw [LinearIsometryEquiv.symm_symm, formMap_formMap]
  simp

/-- The distances agree. -/
theorem IsTurn.sectionDist_carry :
    T.sectionDist (h.carry A) (h.carry B) = T.sectionDist A B := by
  simp only [MetricFrame.sectionDist,
    eLpNorm_congr_norm_ae (ae_of_all T.volume (h.norm_carry_sub A B))]
  rw [carry_sub h]
  simp only [aestronglyMeasurable_iff h]

theorem IsTurn.isNear_carry : T.IsNear (h.carry A) (h.carry B) ↔ T.IsNear A B := by
  have h1 : MemLp (fun x => h.carry A x - h.carry B x) 2 T.volume ↔
      MemLp (fun x => A x - B x) 2 T.volume := by
    rw [MemLp, MemLp, eLpNorm_congr_norm_ae (ae_of_all _ (h.norm_carry_sub A B)), carry_sub h,
      aestronglyMeasurable_iff h]
  refine ⟨fun ⟨h2, C, hC⟩ => ⟨h1.1 h2, C, fun x => ?_⟩,
    fun ⟨h2, C, hC⟩ => ⟨h1.2 h2, C, fun x => ?_⟩⟩
  · rw [← h.norm_carry_sub]
    exact hC x
  · rw [h.norm_carry_sub]
    exact hC x

/-- Connections which differ by a square integrable form, up to gauge transformations. -/
theorem IsTurn.inClass_carry : F'.InClass (h.carry A) (h.carry B) ↔ F.InClass A B := by
  constructor
  · rintro ⟨u, hu, hn⟩
    obtain ⟨B', hB'⟩ := h.carry.surjective (F'.gaugeTransform u (h.carry B))
    rw [← hB'] at hn
    obtain ⟨v, hv, rfl⟩ := h.isGaugeEquivalent_carry.1 ⟨u, hu, hB'.symm⟩
    exact ⟨v, hv, h.isNear_carry.1 hn⟩
  · rintro ⟨u, hu, hn⟩
    obtain ⟨v, hv, h1⟩ := (h.isGaugeEquivalent_carry (B := F.gaugeTransform u B)).2 ⟨u, hu, rfl⟩
    refine ⟨v, hv, ?_⟩
    rw [h1]
    exact h.isNear_carry.2 hn

end Near

/-! ### Limits -/

/-- On the ends static connections become static ones. -/
private theorem carry_map_static (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R)
    {A : M → FormSpace} (hA : F.IsConnection A) {k : κ}
    {B : (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {y : (S k).Slice} (ht : R < ε k * t)
    (hB : A ((W.endAt k).map (t, y)) = liftForm (B y)) :
    h.carry A ((W'.endAt k).map (t, y)) = liftForm ((S k).bundle.gaugeTransform (u k) B y) := by
  rw [hW.map_eq k (hW.nonneg.trans_lt ht), h.carry_map hW hA k ht]
  exact SliceDatum.gaugeTransform_eq_liftForm (hW.mem_gaugeGroup k) hB

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  (h : F'.IsTurn F U b) (hW : W'.IsTurned W U u R) {A : M → FormSpace}

/-- **Connections near one which is constant on the ends** correspond. -/
theorem IsTurn.carry_mem_near {B : ∀ k, {B // (S k).term.IsCritical B}} (hA : A ∈ W.near B) :
    h.carry A ∈ W'.near fun k => SliceDatum.transform (hW.mem_gaugeGroup k) (B k) := by
  obtain ⟨A₀, R₀, h1, h2, h3⟩ := hA
  exact ⟨h.carry A₀, max R₀ R, h.isConnection_carry.2 h1, h.isNear_carry.2 h2, fun k t y ht =>
    carry_map_static h hW h1 ((le_max_right _ _).trans_lt ht)
      (h3 k t y ((le_max_left _ _).trans_lt ht))⟩

include hW in
private theorem carry_mem_withLimits_of_mem {x : ∀ k, (S k).CriticalClass}
    (hA : A ∈ W.withLimits x) : h.carry A ∈ W'.withLimits x := by
  obtain ⟨A₀, R₀, h1, h2, h3⟩ := hA
  refine ⟨h.carry A₀, max R₀ R, h.isConnection_carry.2 h1, h.inClass_carry.2 h2, fun k => ?_⟩
  obtain ⟨B, hB, h4⟩ := h3 k
  exact ⟨SliceDatum.transform (hW.mem_gaugeGroup k) B, (SliceDatum.mk_transform _ B).trans hB,
    fun t y ht => carry_map_static h hW h1 ((le_max_right _ _).trans_lt ht)
      (h4 t y ((le_max_left _ _).trans_lt ht))⟩

include hW in
/-- **Connections which correspond have the same limits.** -/
theorem IsTurn.carry_mem_withLimits {x : ∀ k, (S k).CriticalClass} :
    h.carry A ∈ W'.withLimits x ↔ A ∈ W.withLimits x := by
  refine ⟨fun hA => ?_, carry_mem_withLimits_of_mem h hW⟩
  rw [← h.carry.symm_apply_apply A, ← h.symm_carry]
  exact carry_mem_withLimits_of_mem h.symm hW.symm hA

end FurtherProofs.Orbifold.QuaternionBundle

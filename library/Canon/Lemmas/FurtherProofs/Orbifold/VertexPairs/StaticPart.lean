/-
Four-orbifolds with ends with a part over which nothing depends on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitEnergies
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TermSupport
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationIntegral

/-!
# Four-orbifolds with a static part

A part of a four-orbifold with cylindrical ends is the product of the line and an open part `O` of a
closed three-orbifold.  It runs from an incoming to an outgoing end.  The equation of
anti-self-duality is perturbed by a term of the three-orbifold which only depends on the connection
on a closed part `K` of `O`.  Then the energy of a solution up to a time, which is defined by its
charge and by the functions of the ends, is the integral of the square of its curvature in the
direction of the first vector of the frame.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart`: four-orbifolds with a static part.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.function_congr`: terms which depend on a part of the slice.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.energy_eq`: **the energy**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **The function of a slice term** only depends on the values in a closed set if its majorant
does. -/
theorem SliceTerm.function_congr (S : SliceTerm F) {K : Set N} (hK : IsClosed K)
    (hS : DependsOn S.majorant.toFun K) {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (h : EqOn A B K) :
    S.function A = S.function B := by
  have ha : F.IsConnection (B - A) := hB.sub hA
  have h1 (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • (B - A))) 0 s := by
    refine (S.hasDerivAt_function s (hA.line ha)).congr_deriv ?_
    refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
    have h2 : deriv (fun s : ℝ => (A + s • (B - A)) y) s = (B - A) y := by
      simpa using (((hasDerivAt_id s).smul_const ((B - A) y)).const_add (A y)).deriv
    beta_reduce
    rw [h2]
    by_cases hy : y ∈ K
    · rw [Pi.sub_apply, h hy, sub_self, inner_zero_right]
    · rw [S.toFun_eq_zero_of_notMem hK hS ((hA.line ha).isConnection s) hy, inner_zero_left]
  simpa using is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
    (fun s => (h1 s).deriv) 0 1

end Slice

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The four-orbifold with the ends `W` has a static part, by the map `j`: the product of the line
and the open part `O` of the slice `Y`.  It runs from the incoming end `e false` to the outgoing end
`e true`, into whose slices `i` carries `O`.  On this part the term `τ` of the equation is that of
`Y`, which only depends on the connection on the closed part `K` of `O`.  There are no other terms.
-/
structure QuaternionBundle.Ends.HasStaticPart (W : F.Ends N ε)
    (τ : (M → FormSpace) → M → FormSpace) (Y : SliceDatum J)
    (j : OpenPartialHomeomorph (ℝ × Y.Slice) M) (O K : Set Y.Slice) (e : Bool → κ)
    (i : ∀ b, Y.Slice → (N (e b)).Slice) : Prop where
  isIdentification : Y.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j
  source_eq : j.source = univ ×ˢ O
  isClosed : IsClosed K
  subset : K ⊆ O
  isClosed_image : IsClosed (j '' (univ ×ˢ K))
  dependsOn : DependsOn Y.term.majorant.toFun K
  term_apply {A : M → FormSpace} {D : ℝ × Y.Slice → FormSpace} : F.IsConnection A →
    Y.bundle.cylinder.IsConnection D → (∀ t, ∀ y ∈ K, D (t, y) = A (j (t, y))) → ∀ t, ∀ y ∈ O,
      τ A (j (t, y)) = liftForm (Y.term.toFun (timeSlice D t) y)
  term_eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → x ∉ j '' (univ ×ˢ K) → τ A x = 0
  sign_eq (b : Bool) : ε (e b) = cond b 1 (-1)
  endAt_map (b : Bool) {t : ℝ} {y : Y.Slice} : y ∈ O → 0 < ε (e b) * t →
    (W.endAt (e b)).map (t, i b y) = j (t + ε (e b), y)
  time_le {t : ℝ} {y : Y.Slice} : y ∈ O → |t| ≤ 1 → W.time (j (t, y)) ≤ 0
  function_eq (b : Bool) {A : (N (e b)).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {B : Y.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : (N (e b)).bundle.IsConnection A →
      Y.bundle.IsConnection B → (∀ y ∈ K, A (i b y) = B y) →
        (N (e b)).term.function A = Y.term.function B
  function_eq_zero {k : κ} {A : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : k ∉ range e →
    (N k).bundle.IsConnection A → (N k).term.function A = 0

namespace QuaternionBundle.Ends.HasStaticPart

variable {W : F.Ends N ε} {τ : (M → FormSpace) → M → FormSpace} {Y : SliceDatum J}
  {j : OpenPartialHomeomorph (ℝ × Y.Slice) M} {O K : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} (h : W.HasStaticPart τ Y j O K e i) {A : M → FormSpace}
include h

theorem mem_source {p : ℝ × Y.Slice} (hp : p.2 ∈ O) : p ∈ j.source :=
  h.source_eq ▸ ⟨mem_univ p.1, hp⟩

/-- The time on the static part. -/
theorem time_apply {t : ℝ} {y : Y.Slice} (hy : y ∈ O) (ht : 1 < |t|) :
    W.time (j (t, y)) = |t| - 1 := by
  have key (b : Bool) (h0 : 0 < ε (e b) * (t - ε (e b))) :
      W.time (j (t, y)) = ε (e b) * (t - ε (e b)) := by
    have h1 := h.endAt_map b hy h0
    rw [sub_add_cancel] at h1
    rw [← h1]
    exact W.isEndSystem.apply_map (e b) (t - ε (e b), i b y)
      (((W.endAt (e b)).mem_source_map _).2 h0)
  rcases lt_abs.1 ht with h1 | h1
  · have h2 := key true
    rw [h.sign_eq, cond_true, one_mul] at h2
    rw [h2 (sub_pos.2 h1), abs_of_pos (one_pos.trans h1)]
  · have h2 := key false
    rw [h.sign_eq, cond_false, neg_one_mul, sub_neg_eq_add, neg_add] at h2
    rw [h2 (by linarith), abs_of_neg (by linarith)]
    rfl

/-- The part of the static part before a time. -/
theorem time_le_iff {t R : ℝ} {y : Y.Slice} (hy : y ∈ O) (hR : 0 ≤ R) :
    W.time (j (t, y)) ≤ R ↔ t ∈ Icc (-(R + 1)) (R + 1) := by
  rw [mem_Icc, ← abs_le]
  rcases le_or_gt |t| 1 with h1 | h1
  · exact iff_of_true ((h.time_le hy h1).trans hR) (by linarith)
  · rw [h.time_apply hy h1, sub_le_iff_le_add]

variable [J.Boundaryless] [I.Boundaryless]

/-- **Connections on the static part** as connections on the cylinder. -/
theorem exists_isConnection (hA : F.IsConnection A) : ∃ D, Y.bundle.cylinder.IsConnection D ∧
    ∀ t, ∀ y ∈ K, D =ᶠ[𝓝 (t, y)] A ∘ j := by
  obtain ⟨D, hD, hDA⟩ := exists_isConnection_comp (F' := Y.bundle.cylinder) h.isIdentification hA
    (isClosed_univ.prod h.isClosed) (h.source_eq ▸ prod_mono_right h.subset)
  exact ⟨D, hD, fun t y hy => hDA (t, y) ⟨mem_univ t, hy⟩⟩

variable {D : ℝ × Y.Slice → FormSpace} (hA : F.IsConnection A)
  (hD : Y.bundle.cylinder.IsConnection D) (hDA : ∀ t, ∀ y ∈ K, D =ᶠ[𝓝 (t, y)] A ∘ j)
include hA hDA

/-- The curvature on the static part. -/
theorem curvature_eq {t : ℝ} {y : Y.Slice} (hy : y ∈ K) (l m : Fin 4) :
    Y.bundle.cylinder.curvature D l m (t, y) = F.curvature A l m (j (t, y)) := by
  rw [curvature_congr (hDA t y hy)]
  exact curvature_comp (F' := Y.bundle.cylinder) h.isIdentification
    (h.mem_source (p := (t, y)) (h.subset hy)) (hA.1.isDiffAt _) l m

include hD

/-- The functions of the slices at the two ends. -/
theorem function_slice (b : Bool) {R : ℝ} (hR : 0 < R) :
    (N (e b)).term.function ((W.toEnd (e b)).slice A (ε (e b) * R)) =
      Y.term.function (timeSlice D (ε (e b) * (R + 1))) := by
  have h0 : 0 < ε (e b) * (ε (e b) * R) := by rwa [← mul_assoc, W.sign_mul_self, one_mul]
  refine h.function_eq b ((W.toEnd (e b)).isConnection_slice hA h0)
    (hD.isConnectionPath_timeSlice.isConnection _) fun y hy => PiLp.ext fun l => ?_
  have h1 := h.endAt_map b (h.subset hy) h0
  have h2 := (hDA (ε (e b) * R + ε (e b)) y hy).eq_of_nhds
  rw [mul_add_one]
  exact congrArg (fun v : FormSpace => v l.succ) ((congrArg A h1).trans h2.symm)

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The pairing of the curvature and the term** up to a time. -/
theorem integral_inner {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun x => ∑ l : Fin 3, ⟪τ A x l.succ, F.curvature A 0 l.succ x⟫)
        {x | W.time x ≤ R} T.volume ∧
      ∫ x in {x | W.time x ≤ R}, ∑ l : Fin 3, ⟪τ A x l.succ, F.curvature A 0 l.succ x⟫ ∂T.volume =
        Y.term.function (timeSlice D (R + 1)) - Y.term.function (timeSlice D (-(R + 1))) := by
  have := OrbifoldSpace.secondCountableTopology_quotient J Y.Slice
  set q : M → ℝ := fun x => ∑ l : Fin 3, ⟪τ A x l.succ, F.curvature A 0 l.succ x⟫
  set g : ℝ × Y.Slice → ℝ := fun p => ∑ l : Fin 3, ⟪Y.term.toFun (timeSlice D p.1) p.2 l,
    Y.bundle.cylinder.curvature D 0 l.succ p⟫
  set S : Set (ℝ × Y.Slice) := Icc (-(R + 1)) (R + 1) ×ˢ K
  have hp := hD.isConnectionPath_timeSlice
  have hg : Continuous g := by
    refine ((Y.term.isConnectionPath hp).isSmooth.contMDiff_inner
      hD.isSmooth_curvature_cylinder_zero).continuous.congr fun p => ?_
    rw [PiLp.inner_apply]
  have hSj : S ⊆ j.source := fun p hp => h.mem_source (h.subset hp.2)
  have hS : IsCompact S := isCompact_Icc.prod h.isClosed.isCompact
  have hjS : IsCompact (j '' S) := hS.image_of_continuousOn (j.continuousOn.mono hSj)
  have hq0 (x : M) (hx : x ∉ j '' (univ ×ˢ K)) : q x = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [h.term_eq_zero hA hx, PiLp.zero_apply, inner_zero_left]
  have hqg (p : ℝ × Y.Slice) (hp : p ∈ S) : q (j p) = g p := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h.curvature_eq hA hDA (t := p.1) (y := p.2) hp.2]
    exact congrArg (fun v : FormSpace => ⟪v l.succ, F.curvature A 0 l.succ (j p)⟫)
      (h.term_apply hA hD (fun t y hy => (hDA t y hy).eq_of_nhds) p.1 p.2 (h.subset hp.2))
  have hS' : {x | W.time x ≤ R} ∩ j '' (univ ×ˢ K) = j '' S := by
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨(h.time_le_iff (h.subset hp.2) hR).1 hx, hp.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(h.time_le_iff (h.subset hp.2) hR).2 hp.1, p, ⟨mem_univ _, hp.2⟩, rfl⟩
  have hi : IntegrableOn q (j '' S) T.volume := by
    refine (((hg.comp_continuousOn j.continuousOn_symm).mono
      (image_subset_iff.2 fun p hp => j.map_source (hSj hp))).integrableOn_compact hjS).congr_fun
        ?_ hjS.measurableSet
    rintro _ ⟨p, hp, rfl⟩
    exact (congrArg g (j.left_inv (hSj hp))).trans (hqg p hp).symm
  have hm : MeasurableSet {x | W.time x ≤ R} :=
    measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const
  have hd (x : M) (hx : x ∈ {x | W.time x ≤ R} \ j '' S) : q x = 0 :=
    hq0 x fun hx' => hx.2 (hS' ▸ ⟨hx.1, hx'⟩)
  refine ⟨hi.of_forall_sdiff_eq_zero hm hd, ?_⟩
  have hg0 (p : ℝ × Y.Slice) (hp : p ∈ (Icc (-(R + 1)) (R + 1) ×ˢ univ) \ S) : g p = 0 :=
    Finset.sum_eq_zero fun l _ => by
      rw [Y.term.toFun_eq_zero_of_notMem h.isClosed h.dependsOn
        (hD.isConnectionPath_timeSlice.isConnection _) fun h' => hp.2 ⟨hp.1.1, h'⟩,
        PiLp.zero_apply, inner_zero_left]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm (hS' ▸ inter_subset_left) hd,
    h.isIdentification.toIsIdentification.setIntegral_image hSj,
    setIntegral_congr_fun hS.measurableSet hqg, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod .univ) (prod_mono_right (subset_univ K)) hg0]
  have h1 := hg.continuousOn.integrableOn_compact (μ := Y.frame.cylinder.volume)
    ((isCompact_Icc (a := -(R + 1)) (b := R + 1)).prod (isCompact_univ (X := Y.Slice)))
  have hc : Continuous fun t => ∫ y, g (t, y) ∂Y.frame.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := Y.frame.volume)
      (f := fun t y => g (t, y)) hg isCompact_univ
  rw [MetricFrame.volume_cylinder] at h1 ⊢
  rw [setIntegral_prod _ h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  simp only [Measure.restrict_univ]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Y.term.hasDerivAt_function_timeSlice hD t) (hc.intervalIntegrable _ _)

omit hD hDA in
/-- **The energy of a solution** up to a time is the integral of the square of its curvature in the
direction of the first vector of the frame. -/
theorem energy_eq [Fintype κ] {R : ℝ} (hR : 0 < R) (hs : ∀ x, W.time x ≤ R → ∀ l : Fin 3,
      F.selfDualCurvature A l x + τ A x l.succ = 0) : W.energy A R =
    ∫ x in {x | W.time x ≤ R}, ∑ l : Fin 3, ‖F.curvature A 0 l.succ x‖ ^ 2 ∂T.volume := by
  classical
  obtain ⟨D, hD, hDA⟩ := h.exists_isConnection hA
  obtain ⟨h1, h2⟩ := h.integral_inner hA hD hDA hR.le
  have hm : MeasurableSet {x | W.time x ≤ R} :=
    measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const
  have he : Function.Injective e := fun b c hbc => by
    have h3 : cond b (1 : ℝ) (-1) = cond c 1 (-1) :=
      (h.sign_eq b).symm.trans ((congrArg ε hbc).trans (h.sign_eq c))
    cases b <;> cases c <;> first | rfl | norm_num at h3
  -- the functions of the slices
  have h3 : ∑ k, ε k * (N k).term.function ((W.toEnd k).slice A (ε k * R)) =
      Y.term.function (timeSlice D (R + 1)) - Y.term.function (timeSlice D (-(R + 1))) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun k _ hk => ?_,
      Finset.sum_image he.injOn, Fintype.sum_bool, h.function_slice hA hD hDA true hR,
      h.function_slice hA hD hDA false hR, h.sign_eq, h.sign_eq]
    · simp only [cond_true, cond_false, one_mul, neg_one_mul]
      rfl
    · rw [h.function_eq_zero (fun ⟨b, hb⟩ => hk (Finset.mem_image.2 ⟨b, Finset.mem_univ b, hb⟩))
        ((W.toEnd k).isConnection_slice hA ?_), mul_zero]
      show 0 < ε k * (ε k * R)
      rwa [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : IntegrableOn (F.chargeDensity A) {x | W.time x ≤ R} T.volume :=
    (continuous_chargeDensity hA).continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le R)
  rw [energy, h3, ← h2, ← integral_sub h4 h1]
  refine setIntegral_congr_fun hm fun x hx => ?_
  beta_reduce
  rw [chargeDensity, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h5 : F.curvature A 0 l.succ x + F.curvature A (l + 1).succ (l + 2).succ x +
    τ A x l.succ = 0 := hs x hx l
  rw [real_inner_comm _ (τ A x l.succ), ← inner_neg_right, ← inner_sub_right,
    ← real_inner_self_eq_norm_sq]
  congr 1
  rw [← sub_eq_zero, ← neg_eq_zero, ← h5]
  abel

omit hD hDA in
/-- The energy of a solution up to a time is not negative. -/
theorem energy_nonneg [Fintype κ] {R : ℝ} (hR : 0 < R) (hs : ∀ x, W.time x ≤ R → ∀ l : Fin 3,
    F.selfDualCurvature A l x + τ A x l.succ = 0) : 0 ≤ W.energy A R := by
  rw [h.energy_eq hA hR hs]
  exact integral_nonneg fun x => Finset.sum_nonneg fun l _ => sq_nonneg _

end QuaternionBundle.Ends.HasStaticPart

end FurtherProofs.Orbifold

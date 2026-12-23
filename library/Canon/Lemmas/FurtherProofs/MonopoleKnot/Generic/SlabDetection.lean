/-
Self-dual forms and tame perturbations on a slab which detect the cokernel of the monopole
equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Slices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Forms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SpinorDetection

/-!
# Detection on a slab

Consider a solution of the monopole equations of a family, whose spinor is not zero on any
component, and a slab of a neck, on which perturbations of the slices may act.  A section orthogonal
to the range of the linearised equations is zero, if it is orthogonal to the self-dual forms with
support in the slab, and to the products of a sequence of tame perturbations with functions of the
time.  Its function vanishes in any case, its form by the self-dual forms.  Its spinor is orthogonal
to the gauge orbits on the slices, as the derivative of the equations in the direction of the time
shows, so it is detected by the tame perturbations.  The rest is unique continuation.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Detects`: sequences of perturbations which detect
  spinors.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_detects`: such sequences exist.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsNeckSystem.ae_eq_zero_of_slab`: detection.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal Topology
open Set Manifold MeasureTheory Function MonopoleFloer WithLp
open SeibergWitten (direction spinorSMul)
open FurtherProofs.PropertyP (IsExhaustion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Detection of spinors.**  At each pair with a spinor `Φ ≠ 0` a spinor is zero if it is
orthogonal to `i Φ` and to the spinors of the values of all `q j`. -/
def SliceDatum.Detects (D : SliceDatum)
    (q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) : Prop :=
  ∀ x, IsSmoothField x → x.2 ≠ 0 → ∀ ψ : D.Slice → ℍ[ℝ], Integrable ψ (frameVolume D.frame) →
    ∫ y, ⟪spinorSMul (direction D.isLocalFrameOn D.field y) Complex.I (x.2 y), ψ y⟫
      ∂frameVolume D.frame = 0 →
        (∀ j, ∫ y, ⟪(q j x).2 y, ψ y⟫ ∂frameVolume D.frame = 0) → ψ =ᵐ[frameVolume D.frame] 0

/-- **Tame perturbations detect spinors.** -/
theorem SliceDatum.exists_detects (D : SliceDatum) :
    ∃ q, (∀ j, IsTame D.isLocalFrameOn D.field (q j)) ∧ D.Detects q :=
  exists_detecting_isTame D.isLocalFrameOn ⟨D.contMDiff_field, D.field_ne_zero⟩

/-- Detection by the spinors on a cylinder. -/
private theorem SliceDatum.Detects.ae_eq_zero {D : SliceDatum}
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.Detects q)
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hx0 : x.2 ≠ 0) {ψ : D.Slice → ℍ[ℝ]}
    (hψ : Integrable ψ (frameVolume D.frame))
    (h0 : ∫ y, ⟪ψ y, phase Complex.I (toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      x.2 y)⟫ ∂frameVolume D.frame = 0)
    (h : ∀ j, ∫ y, ⟪ψ y, toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (q j x).2 y⟫
      ∂frameVolume D.frame = 0) : ψ =ᵐ[frameVolume D.frame] 0 := by
  set he := D.isLocalFrameOn
  set hu := D.contMDiff_field
  set hn := D.field_ne_zero
  set s := toSpinor he hu hn 1
  have hs : StronglyMeasurable s :=
    ((isSmooth_toSpinor he hu hn).2 contMDiff_const).stronglyMeasurable
  have h1 (a : ℍ[ℝ]) (Φ : D.Slice → ℍ[ℝ]) (y : D.Slice) :
      ⟪a, toSpinor he hu hn Φ y⟫ = ⟪Φ y, a * star (s y)⟫ := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu hn y
    have h2 : s y = r := (hr 1).trans (one_mul _)
    rw [real_inner_comm, hr, h2, Quaternion.inner_def, Quaternion.inner_def, star_mul, star_star,
      mul_assoc]
  have h2 (a : ℍ[ℝ]) (y : D.Slice) : ‖a * star (s y)‖ = ‖a‖ := by
    have h3 : ‖s y‖ = 1 := (norm_toSpinor he hu hn).trans norm_one
    rw [norm_mul, norm_star, h3, mul_one]
  simp only [phase_toSpinor, h1] at h0 h
  filter_upwards [hq x hx hx0 _ (hψ.mono (hψ.1.mul hs.star.aestronglyMeasurable)
    (ae_of_all _ fun y => (h2 _ y).le)) h0 h] with y hy
  exact norm_eq_zero.1 ((h2 _ y).symm.trans (norm_eq_zero.2 hy))

namespace SpincBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The mean over the slices vanishes if it is orthogonal to the functions of the time. -/
private theorem Neck.ae_integral_eq_zero (N : S.Neck) {J : Set ℝ} (hJ : IsOpen J)
    (hJN : J ⊆ N.times) {f : M → ℝ}
    (h : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ J →
      Integrable (N.map.target.indicator fun x => β (N.map.symm x).1 * f x) T.volume ∧
        ∫ x, N.map.target.indicator (fun x => β (N.map.symm x).1 * f x) x ∂T.volume = 0) :
    ∀ᵐ t, t ∈ J → ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame = 0 := by
  have h1 (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) (hβJ : tsupport β ⊆ J) :
      IntegrableOn (fun t => β t * ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame) N.times ∧
        ∫ t, β t * ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame = 0 := by
    obtain ⟨h2, h3⟩ := h β hβ hc hβJ
    obtain ⟨h4, h5⟩ := N.setIntegral_target h2
    have h6 : EqOn (fun t => ∫ y, N.map.target.indicator (fun x => β (N.map.symm x).1 * f x)
        (N.map (t, y)) ∂frameVolume N.datum.frame)
          (fun t => β t * ∫ y, f (N.map (t, y)) ∂frameVolume N.datum.frame) N.times := by
      intro t ht
      have h7 (y : N.datum.Slice) : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, mem_univ y⟩
      simp only [indicator_of_mem (N.map.map_source (h7 _)), N.map.left_inv (h7 _),
        integral_const_mul]
    refine ⟨h4.congr_fun h6 N.isOpen_times.measurableSet, ?_⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := N.times) fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport fun h => ht (hJN (hβJ h)), zero_mul],
      ← setIntegral_congr_fun N.isOpen_times.measurableSet h6, h5,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => indicator_of_notMem hx _, h3]
  refine hJ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (fun t ht => ?_) fun β hβ hc hβJ =>
    (h1 β hβ hc hβJ).2
  obtain ⟨r, hr, hrJ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds ht)
  let χ : ContDiffBump t := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨Metric.ball t (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr)),
    ((h1 χ χ.contDiff χ.hasCompactSupport (χ.tsupport_eq.trans_subset hrJ)).1.mono_set
      fun s hs => hJN (hrJ ?_)).congr_fun (fun s hs => ?_) Metric.isOpen_ball.measurableSet⟩
  · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le) hs)
  · simp only [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs), one_mul]

/-- Almost all slices of a square integrable function are integrable. -/
private theorem Neck.ae_integrable (N : S.Neck) {V : Type*} [NormedAddCommGroup V]
    {p : M → V} (hp : MemLp p 2 T.volume) :
    ∀ᵐ t, t ∈ N.times → Integrable (fun y => p (N.map (t, y))) (frameVolume N.datum.frame) := by
  have : SecondCountableTopology N.datum.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.datum.Slice
  have := SeibergWitten.isFiniteMeasure_frameVolume N.datum.isLocalFrameOn
  have h1 := N.isIdentification_plus.toIsIdentification.memLp_indicator_comp hp
  rw [MetricFrame.volume_cylinder] at h1
  filter_upwards [h1.1.prodMk_left, ((memLp_two_iff_integrable_sq_norm h1.1).1 h1).prod_right_ae]
    with t h2 h3 ht
  have h4 (y : N.datum.Slice) : N.map.source.indicator (p ∘ N.map) (t, y) = p (N.map (t, y)) :=
    indicator_of_mem (N.source_map ▸ ⟨ht, mem_univ y⟩) _
  simp only [h4] at h2 h3
  exact ((memLp_two_iff_integrable_sq_norm h2).2 h3).integrable one_le_two

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The gradient of the time on a neck. -/
private theorem Neck.gradient_time (N : S.Neck) {t : M → ℝ} {U : Set M} {J : Set ℝ}
    (hU : T.IsProduct t U J) (hUN : U ⊆ N.map.target) (ht : ∀ x ∈ U, (N.map.symm x).1 = t x) {x : M}
    (hx : x ∈ U) :
    (MetricBundle.trivial T ℝ).gradient t x = EuclideanSpace.single 0 1 := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
    ⟨_, N.map.map_target (hUN hx), N.map.right_inv (hUN hx)⟩
  have h1 : t ∘ N.map =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [N.map.open_source.mem_nhds hp, (N.map.continuousAt hp).preimage_mem_nhds
      (hU.isOpen.mem_nhds hx)] with q hq hqU
    exact (ht _ hqU).symm.trans (congrArg Prod.fst (N.map.left_inv hq))
  refine PiLp.ext fun i => ?_
  rw [MetricBundle.gradient_apply, MetricBundle.deriv_trivial,
    ← N.isIdentification_plus.toIsIdentification.frameDeriv_comp hp i ((hU.contMDiffOn.contMDiffAt
      (hU.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)), frameDeriv, h1.mfderiv_eq]
  exact (N.datum.metric.frameDeriv_fst i p).trans (by simp)

/-- The pair of a multiple of the first covector of the frame and the spinor zero. -/
private def timeForm (θ : M → ℝ) (x : M) : PairSpace :=
  toLp 2 (θ x • EuclideanSpace.single 0 1, 0)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}
  {u : M → PairSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The perturbations do not depend on the component of the connection along the necks. -/
private theorem Family.term_add_smul (θ : M → ℝ) (s : ℝ) (x : M) :
    P.term l (u + s • timeForm θ) x = P.term l u x := by
  have h1 (N : S.Neck) (r : ℝ) : N.slice (timeForm θ) r = 0 := by
    refine (N.time_slice_eq (c := fun _ y => θ (N.map (r, y))) (z := 0) fun y => ?_).2
    obtain ⟨q, -, hq⟩ := exists_toSpinor_eq N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero y
    refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ((hq 0).trans (zero_mul _)).symm)
    exact Fin.cases (by simp [timeForm, SliceDatum.pathEquiv, toPath])
      (fun i => by simp [timeForm, SliceDatum.pathEquiv, toPath]) i
  refine congrArg (P.form l x + ·) (Finset.sum_congr rfl fun m _ => ?_)
  refine congrArg (P.coefficient m l • ·) ?_
  unfold Neck.term
  by_cases hx : x ∈ (P.neckTerm m).map.target
  · obtain ⟨A, hA⟩ := (P.neckTerm m).datum.exists_pathEquiv_eq ((P.neckTerm m).map.symm x)
    simp only [if_pos hx, hA, Neck.slice_add_smul, h1, smul_zero, add_zero]
  · simp only [if_neg hx]

variable [BoundarylessManifold I M] [T2Space M] {κ : Type*} {Ω : Set M}
  {t : κ → M → ℝ} {N : κ → Set M} {J : κ → Set ℝ} {Φ : Type*} [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {c : Λ → (M → PairSpace) → Φ}

/-- **The linearised equation in the direction of the time** on a neck. -/
private theorem Family.IsNeckSystem.exists_apply_time (hN : P.IsNeckSystem l Ω t N J)
    (hu : S.pairs.IsSmooth u) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, u) L) {k : κ}
    (hk : ∀ x ∈ N k, (MetricBundle.trivial T ℝ).gradient (t k) x = EuclideanSpace.single 0 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hJ : tsupport χ ⊆ J k) :
    ∃ K : S.pairs.jets, ∀ᵐ x ∂T.volume,
      (x ∉ N k ∩ t k ⁻¹' tsupport χ → ((L (0, K)).1 x).fst = 0) ∧ ((L (0, K)).1 x).snd =
        (N k).indicator (fun x => χ (t k x)) x • phase Complex.I (u x).snd := by
  have hP := hN.isProductSystem.isProduct k
  obtain ⟨h1, h2, h3⟩ := hP.contMDiff_indicator hχ hc hJ
  set θ := (N k).indicator fun x => χ (t k x)
  have hθ (x : M) (hx : x ∉ tsupport θ) : timeForm θ x = 0 := by
    simp [timeForm, image_eq_zero_of_notMem_tsupport hx]
  have hw : S.pairs.IsSmooth (timeForm θ) := by
    refine MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_of_isClosed (isClosed_tsupport θ)
      (fun x hx => ?_) fun x hx => congrArg WithLp.fst (hθ x hx), MetricBundle.isSmooth_zero⟩
    have h4 := hP.isOpen.mem_nhds (h3 hx).1
    refine ((MetricBundle.isSmoothAt_trivial.2 (hP.contMDiffOn.contMDiffAt h4)).gradient.smul
      (h1 x)).congr_of_eventuallyEq ?_
    filter_upwards [h4] with y hy
    rw [hk y hy]
    rfl
  obtain ⟨K, hK⟩ := hw.exists_isJet (.intro h2 hθ)
  refine ⟨K, ?_⟩
  filter_upwards [(hL 0 K _ hK).1] with x hx
  have h4 : (L (0, K)).1 x = (S.stretch (P.metric l)).linearisation (stretchPair (P.metric l) u)
      (stretchPair (P.metric l) (timeForm θ)) x :=
    (hx.unique (hasDerivAt_sliceEquation_zero (P := P.problem c) (z := (l, u)) hu hw
      ((hasDerivAt_const (0 : ℝ) (P.term l u x)).congr_of_eventuallyEq
        (.of_forall fun s => Family.term_add_smul θ s x)))).trans (add_zero _)
  rw [linearisation_eq ((S.isSmooth_stretchPair (P.metric l) hw).isDiffAt x)] at h4
  have h6 (y : M) : (stretchPair (P.metric l) (timeForm θ) y).snd = 0 := rfl
  have h7 (k : Fin 4) : (S.stretch (P.metric l)).plus.deriv k (fun _ => 0) x = 0 :=
    MetricBundle.deriv_eq_zero_of_notMem_tsupport k (by simp [tsupport])
  have h8 (y : M) : (stretchPair (P.metric l) (timeForm θ) y).fst =
      θ y • EuclideanSpace.single 0 1 := by
    rw [← matrixMap_apply]
    by_cases hy : y ∈ N k
    · rw [hN.metric_eq_one k hy, matrixMap_one]
      rfl
    · have h9 : θ y = 0 := indicator_of_notMem hy _
      rw [hθ y fun h => hy (h3 h).1, map_zero, h9, zero_smul]
      rfl
  simp only [h6, h7, h8, map_zero, map_smul, Finset.sum_const_zero, zero_add, add_zero,
    LinearMap.smul_apply, clifford_single_zero] at h4
  rw [h4]
  refine ⟨fun hx => ?_, rfl⟩
  simp only [toLp_fst]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i fun h =>
    hx (h3 (tsupport_smul_subset_left _ _ h)), map_zero]

/-- **Slices of the cokernel** on a neck. -/
private theorem Family.IsNeckSystem.ae_slice_eq_zero (hN : P.IsNeckSystem l Ω t N J)
    (hu : S.pairs.IsSmooth u) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, u) L) {k : κ} (Q : S.Neck) (hQ : N k ⊆ Q.map.target)
    (ht : ∀ x ∈ N k, (Q.map.symm x).1 = t k x) {O : Set ℝ} (hO : IsOpen O) (hOQ : O ⊆ Q.times)
    (hON : Q.map '' (O ×ˢ univ) ⊆ N k)
    {q : ℕ → MonopoleFloer.Field Q.datum.Slice → MonopoleFloer.Field Q.datum.Slice}
    (hq : ∀ j, IsTame Q.datum.isLocalFrameOn Q.datum.field (q j)) (hq' : Q.datum.Detects q)
    {p : Lp PairSpace 2 T.volume} (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0)
    (hp0 : ∀ᵐ x ∂T.volume, x ∈ N k → t k x ∈ O → (p x).fst = 0)
    (hβ : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ O → ∀ j,
      ∫ x, ⟪p x, (Q.perturb (hq j)).term β u x⟫ ∂T.volume = 0) :
    ∀ᵐ s, s ∈ O → (Q.slice u s).2 ≠ 0 →
      (fun y => (p (Q.map (s, y))).snd) =ᵐ[frameVolume Q.datum.frame] 0 := by
  have hP := hN.isProductSystem.isProduct k
  have h1 (x : M) (hx : x ∈ Q.map.target) (hxO : (Q.map.symm x).1 ∈ O) : x ∈ N k :=
    hON ⟨_, ⟨hxO, mem_univ _⟩, Q.map.right_inv hx⟩
  have hs {s : ℝ} (hs : s ∈ O) (y : Q.datum.Slice) : (s, y) ∈ Q.map.source :=
    Q.source_map ▸ ⟨hOQ hs, mem_univ y⟩
  have hpi (a b : PairSpace) : ⟪a, b⟫ = ⟪a.fst, b.fst⟫ + ⟪a.snd, b.snd⟫ :=
    WithLp.prod_inner_apply a b
  have hOJ : O ⊆ J k := fun s hs' => by
    have h2 := h1 _ (Q.map.map_source (hs hs' (Classical.arbitrary _)))
      (by rwa [Q.map.left_inv (hs hs' _)])
    have h3 := hP.mapsTo h2
    rwa [← ht _ h2, Q.map.left_inv (hs hs' _)] at h3
  have h2 := Q.ae_integral_eq_zero hO hOQ (f := fun x => ⟪(p x).snd, phase Complex.I (u x).snd⟫)
    fun β hβ hc hβO => ?_
  · have h3 (j : ℕ) := Q.ae_integral_eq_zero hO hOQ (f := fun x => ⟪(p x).snd, (Q.datum.pathEquiv
      (0, fun s => q j (Q.slice u s)) (Q.map.symm x)).snd⟫) fun β hβ' hc hβO => ?_
    · filter_upwards [h2, ae_all_iff.2 h3, Q.ae_integrable (p := fun x => (p x).snd)
        ((sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' (Lp.memLp p))]
        with s h4 h5 h6 hsO hs0
      refine hq'.ae_eq_zero (Neck.isSmoothField_slice hu (hOQ hsO)) hs0 (h6 (hOQ hsO)) ?_
        fun j => ?_
      · have h7 (y : Q.datum.Slice) : (u (Q.map (s, y))).snd = toSpinor Q.datum.isLocalFrameOn
            Q.datum.contMDiff_field Q.datum.field_ne_zero (Q.slice u s).2 y :=
          congrArg WithLp.snd (Q.toPath_time_slice u (s, y)).symm
        have h8 := h4 hsO
        simp only [h7] at h8
        exact h8
      · have h7 := h5 j hsO
        simp only [Q.map.left_inv (hs hsO _)] at h7
        exact h7
    · have hA : IsCompact (Q.map '' (tsupport β ×ˢ univ)) := (hc.isCompact.prod
        isCompact_univ).image_of_continuousOn (Q.map.continuousOn.mono fun x hx => hs (hβO hx.1) _)
      let A : S.NeckTerm :=
        { toNeck := Q.perturb (hq j)
          weight := β
          contDiff_weight := hβ'
          tsupport_weight_subset := hβO.trans hOQ
          isClosed_image := hA.isClosed }
      have h4 : Q.map.target.indicator (fun x => β (Q.map.symm x).1 * ⟪(p x).snd,
          (Q.datum.pathEquiv (0, fun s => q j (Q.slice u s)) (Q.map.symm x)).snd⟫) =ᵐ[T.volume]
            fun x => ⟪p x, A.term β u x⟫ := by
        filter_upwards [hp0] with x hx
        by_cases hxt : x ∈ Q.map.target
        · have h4 : A.term β u x = β (Q.map.symm x).1 • Q.datum.pathEquiv
            (0, fun s => q j (Q.slice u s)) (Q.map.symm x) := if_pos hxt
          rw [indicator_of_mem hxt, h4, real_inner_smul_right, hpi]
          by_cases hxO : (Q.map.symm x).1 ∈ O
          · have h5 := h1 x hxt hxO
            rw [hx h5 (ht x h5 ▸ hxO), inner_zero_left, zero_add]
          · rw [image_eq_zero_of_notMem_tsupport fun h => hxO (hβO h), zero_mul, zero_mul]
        · have h4 : A.term β u x = 0 := if_neg hxt
          rw [indicator_of_notMem hxt, h4, inner_zero_right]
      exact ⟨(integrable_inner_of_memLp (Lp.memLp p) ((A.isSmooth_term hu).memLp 2
        (.intro hA fun x hx => A.term_eq_zero u hx))).congr h4.symm,
          (integral_congr_ae h4).trans (hβ β hβ' hc hβO j)⟩
  · obtain ⟨K, hK⟩ := hN.exists_apply_time hu hL (fun x hx => Q.gradient_time hP hQ ht hx) hβ hc
      (hβO.trans hOJ)
    have h4 : Q.map.target.indicator (fun x => β (Q.map.symm x).1 *
        ⟪(p x).snd, phase Complex.I (u x).snd⟫) =ᵐ[T.volume] fun x => ⟪p x, (L (0, K)).1 x⟫ := by
      filter_upwards [hp0, hK] with x hx ⟨h3, h4⟩
      rw [hpi, h4, real_inner_smul_right]
      by_cases hxk : x ∈ N k
      · have h5 : ⟪(p x).fst, ((L (0, K)).1 x).fst⟫ = 0 := by
          by_cases hxO : t k x ∈ O
          · rw [hx hxk hxO, inner_zero_left]
          · rw [h3 fun h => hxO (hβO h.2), inner_zero_right]
        rw [h5, zero_add, indicator_of_mem hxk, indicator_of_mem (hQ hxk), ht x hxk]
      · rw [h3 fun h => hxk h.1, inner_zero_right, indicator_of_notMem hxk, zero_mul, add_zero]
        refine indicator_apply_eq_zero.2 fun hxt => ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hxk (h1 x hxt (hβO h)), zero_mul]
    exact ⟨(L2.integrable_inner p _).congr h4.symm,
      (integral_congr_ae h4).trans ((L2.inner_def _ _).symm.trans (hp K))⟩

/-- Sections with the same integrals agree where the measures do. -/
private theorem ae_eq_of_integral_inner {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {μ ν : Measure X} {p : Lp V 2 μ} {q : Lp V 2 ν}
    (h : ∀ f : X → V, ∫ x, ⟪q x, f x⟫ ∂ν = ∫ x, ⟪p x, f x⟫ ∂μ) {s : Set X} (hs : MeasurableSet s)
    (hμ : ν.restrict s = μ.restrict s) : q =ᵐ[μ.restrict s] p := by
  have hp := (Lp.memLp p).restrict s
  have hq := hμ ▸ (Lp.memLp q).restrict s
  have h1 := h (s.indicator (⇑q - ⇑p))
  have h2 (r : X → V) : (fun x => ⟪r x, s.indicator (⇑q - ⇑p) x⟫) =
      s.indicator fun x => ⟪r x, (⇑q - ⇑p) x⟫ := funext fun x => by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h2, h2, integral_indicator hs, integral_indicator hs, hμ, ← sub_eq_zero, ← integral_sub
    (integrable_inner_of_memLp hq (hq.sub hp)) (integrable_inner_of_memLp hp (hq.sub hp))] at h1
  simp only [← inner_sub_left] at h1
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm (hq.sub hp).1).1 (hq.sub hp))).1 ((integral_congr_ae
      (ae_of_all _ fun x => (real_inner_self_eq_norm_sq _).symm)).trans h1)] with x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx))

/-- Sections with the same integrals vanish on the same sets. -/
private theorem ae_eq_zero_of_integral_inner {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ ν : Measure X} {p : Lp V 2 μ} {q : Lp V 2 ν}
    (h : ∀ f : X → V, ∫ x, ⟪q x, f x⟫ ∂ν = ∫ x, ⟪p x, f x⟫ ∂μ) {s : Set X} (hs : MeasurableSet s)
    (h0 : ∀ᵐ x ∂ν, x ∈ s → q x = 0) : ∀ᵐ x ∂μ, x ∈ s → p x = 0 := by
  have hp := (Lp.memLp p).restrict s
  have h1 : ∫ x in s, ‖p x‖ ^ 2 ∂μ = 0 := by
    rw [← integral_indicator hs]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans ((h (s.indicator p)).symm.trans
      (integral_eq_zero_of_ae ?_))
    · by_cases hx : x ∈ s <;> simp [hx]
    · filter_upwards [h0] with x hx
      by_cases hxs : x ∈ s
      · rw [hx hxs, inner_zero_left, Pi.zero_apply]
      · simp [hxs]
  refine (ae_restrict_iff' hs).1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hp.1).1 hp)).1 h1] with x hx
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

variable [SigmaCompactSpace M] (hN : P.IsNeckSystem l Ω t N J) (hu : P.IsCentre u)
  (h0 : (P.problem c).equation (l, u) = 0)
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
  (hL : (P.problem c).IsLinearization (l, u) L) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ}
  (hR : S.targets.IsCurvatureBound R)
include hN hu h0 hL hτ hR

/-- **The function in the cokernel** vanishes on the necks. -/
private theorem Family.IsNeckSystem.ae_fst_zero_eq_zero
    (hM : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ x ∈ V, (u x).snd ≠ 0)
    {p : Lp PairSpace 2 T.volume} (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0) (k : κ) :
    ∀ᵐ x ∂T.volume, x ∈ N k → (p x).fst 0 = 0 := by
  have hm : MeasurableSet (N k) := (hN.isProductSystem.isProduct k).isOpen.measurableSet
  have h1 : ∀ x ∉ P.core, (P.metric l).toFun x = 1 := fun x => P.metric_eq_one l
  have h2 : ∀ x ∈ N k, (P.metric l).toFun x = 1 := fun x => hN.metric_eq_one k
  obtain ⟨B, hY, p', -, h3, hp', hpp'⟩ := hN.exists_orthogonal hu h0 hL hp
  generalize P.metric l = G at *
  have hμ := G.restrict_volume hm h2
  obtain ⟨R', hR'⟩ := S.exists_isCurvatureBound_stretch h1 P.isCompact_core hR
  obtain ⟨C, hC⟩ := hu.exists_norm_le
  have h4 := ae_restrict_of_ae (s := N k) (h3.ae_fst_zero_eq_zero (S.isSmooth_stretchPair G
    hu.isSmooth) (fun x => (WithLp.norm_snd_le _ (u x)).trans (hC x)) hM
      (hτ.stretch P.isCompact_core h1) hR' hp')
  rw [hμ] at h4
  refine (ae_restrict_iff' hm).1 ?_
  filter_upwards [h4, ae_eq_of_integral_inner hpp' hm hμ] with x h5 h6
  rw [← h6, h5]

/-- **Unique continuation for the cokernel** from some slices of a neck. -/
private theorem Family.IsNeckSystem.ae_eq_zero_of_slices {p : Lp PairSpace 2 T.volume}
    (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0) {k : κ} {O : Set ℝ} (hO : IsOpen O) {y : M} (hy : y ∈ N k)
    (hyO : t k y ∈ O) (hpO : ∀ᵐ x ∂T.volume, x ∈ N k → t k x ∈ O → p x = 0) {D : Set M}
    (hD : IsPreconnected D) (hDN : (D ∩ N k).Nonempty) : ∀ᵐ x ∂T.volume, x ∈ D → p x = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have hm : MeasurableSet (N k) := (hN.isProductSystem.isProduct k).isOpen.measurableSet
  have h1 : ∀ x ∉ P.core, (P.metric l).toFun x = 1 := fun x => P.metric_eq_one l
  have h2 : ∀ x ∈ N k, (P.metric l).toFun x = 1 := fun x => hN.metric_eq_one k
  have hP := (MetricFrame.isProductSystem_stretch (P.metric l)).2 hN.isProductSystem
  obtain ⟨B, hY, p', hB, -, hp', hpp'⟩ := hN.exists_orthogonal hu h0 hL hp
  generalize P.metric l = G at *
  have hμ := G.restrict_volume hm h2
  obtain ⟨R', hR'⟩ := S.exists_isCurvatureBound_stretch h1 P.isCompact_core hR
  have hpO' : ∀ᵐ x ∂(T.stretch G).volume, x ∈ N k → t k x ∈ O → p' x = 0 := by
    refine (ae_restrict_iff' hm).1 ?_
    rw [hμ]
    filter_upwards [ae_restrict_of_ae hpO, ae_eq_of_integral_inner hpp' hm hμ, ae_restrict_mem hm]
      with x h3 h4 hx hxO
    rw [h4, h3 hx hxO]
  obtain ⟨x, hxD, hx⟩ := hDN
  have hu' := S.isSmooth_stretchPair G hu.isSmooth
  filter_upwards [ae_eq_zero_of_integral_inner hpp'
    isClopen_connectedComponent.isOpen.measurableSet (hB.ae_eq_zero_of_mem hP
      (S.stretch G).isParallelSymbol_pairSymbol isDiracSymbol_pairSymbol
      (hτ.stretch P.isCompact_core h1) hR' hY hp'
      (fun v hv => (S.stretch G).isParallelPairing_pairProduct.isSmooth hu' hv)
      isPreconnected_connectedComponent ⟨x, mem_connectedComponent, hx⟩ hO hy hyO hpO')]
    with z hz hzD using hz (hD.subset_connectedComponent hxD hzD)

/-- **Detection on a slab** of a neck.  A section which is orthogonal to the range of the linearised
equations vanishes on each connected set which meets the neck, if it is orthogonal to the self-dual
forms and to the perturbations `q j` with support in the slab. -/
theorem Family.IsNeckSystem.ae_eq_zero_of_slab
    (hM : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ x ∈ V, (u x).snd ≠ 0) {k : κ} (Q : S.Neck)
    (hQ : N k ⊆ Q.map.target) (ht : ∀ x ∈ N k, (Q.map.symm x).1 = t k x) {O : Set ℝ} (hO : IsOpen O)
    (hne : O.Nonempty) (hOQ : O ⊆ Q.times) (hON : Q.map '' (O ×ˢ univ) ⊆ N k)
    {q : ℕ → MonopoleFloer.Field Q.datum.Slice → MonopoleFloer.Field Q.datum.Slice}
    (hq : ∀ j, IsTame Q.datum.isLocalFrameOn Q.datum.field (q j)) (hq' : Q.datum.Detects q)
    {p : Lp PairSpace 2 T.volume} (hp : ∀ K, ⟪p, (L (0, K)).1⟫ = 0)
    (hη : ∀ η, S.IsForm η → tsupport η ⊆ N k ∩ t k ⁻¹' O → ∫ x, ⟪p x, η x⟫ ∂T.volume = 0)
    (hβ : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ O → ∀ j,
      ∫ x, ⟪p x, (Q.perturb (hq j)).term β u x⟫ ∂T.volume = 0) {D : Set M} (hD : IsPreconnected D)
    (hDN : (D ∩ N k).Nonempty) : ∀ᵐ x ∂T.volume, x ∈ D → p x = 0 := by
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  have hP := hN.isProductSystem.isProduct k
  have hs {s : ℝ} (hs : s ∈ O) (y : Q.datum.Slice) : (s, y) ∈ Q.map.source :=
    Q.source_map ▸ ⟨hOQ hs, mem_univ y⟩
  -- the first part of the pair
  have h1 : ∀ᵐ x ∂T.volume, x ∈ N k → t k x ∈ O → (p x).fst = 0 := by
    filter_upwards [hN.ae_fst_zero_eq_zero hu h0 hL hτ hR hM hp k, ae_fst_succ_eq_zero (S := S)
      (w := p) (hP.contMDiffOn.continuousOn.isOpen_inter_preimage hP.isOpen hO) fun η h1 h2 h3 h4 =>
        hη η ⟨h1, h2, h4⟩ h3] with x h1 h2 hx hxO
    exact PiLp.ext fun i => Fin.cases (h1 hx) (h2 ⟨hx, hxO⟩) i
  -- slices where the spinor of the solution is not zero
  obtain ⟨y, hy, hyO, hyu⟩ : ∃ y ∈ N k, t k y ∈ O ∧ (u y).snd ≠ 0 := by
    obtain ⟨s, hsO⟩ := hne
    set x := Q.map (s, Classical.arbitrary _)
    have hx : x ∈ N k := hON ⟨_, ⟨hsO, mem_univ _⟩, rfl⟩
    have hxs : t k x = s := by rw [← ht _ hx, Q.map.left_inv (hs hsO _)]
    have hV : IsClopen (connectedComponent x) := isClopen_connectedComponent
    obtain ⟨z, hz, hz0⟩ := hM _ hV ⟨x, mem_connectedComponent⟩
    exact hN.exists_ne_zero_of_slices hu.isSmooth h0 hV.isOpen isPreconnected_connectedComponent hz
      hz0 ⟨x, mem_connectedComponent, hx⟩ hO ⟨s, hxs ▸ hP.mapsTo hx, hsO⟩
  obtain ⟨O', hO', hO'o, hyO'⟩ : ∃ O' ⊆ {s | (Q.slice u s).2 ≠ 0} ∩ O, IsOpen O' ∧ t k y ∈ O' := by
    set z := (Q.map.symm y).2
    have h2 : Q.map (t k y, z) = y := by
      rw [← ht y hy]
      exact Q.map.right_inv (hQ hy)
    have h3 : ContinuousAt (fun s => ‖(u (Q.map (s, z))).snd‖) (t k y) :=
      (MetricBundle.isSmooth_prod.1 hu.isSmooth).2.continuous_norm.continuousAt.comp
        ((Q.map.continuousAt (hs hyO z)).comp (f := (·, z)) (by fun_prop))
    refine mem_nhds_iff.1 (Filter.inter_mem ?_ (hO.mem_nhds hyO))
    filter_upwards [h3.eventually_ne (y := 0) (by rwa [h2, norm_ne_zero_iff])] with s h4 h5
    have h6 : (u (Q.map (s, z))).snd = toSpinor Q.datum.isLocalFrameOn Q.datum.contMDiff_field
        Q.datum.field_ne_zero (Q.slice u s).2 z :=
      congrArg WithLp.snd (Q.toPath_time_slice u (s, z)).symm
    exact h4 (by rw [h6, norm_toSpinor, h5, Pi.zero_apply, norm_zero])
  refine hN.ae_eq_zero_of_slices hu h0 hL hτ hR hp hO'o hy hyO' ?_ hD hDN
  -- the pair vanishes on these slices
  have hS : IsOpen (N k ∩ t k ⁻¹' O') :=
    hP.contMDiffOn.continuousOn.isOpen_inter_preimage hP.isOpen hO'o
  have h2 : Integrable ((N k ∩ t k ⁻¹' O').indicator fun x => ‖(p x).snd‖ ^ 2) T.volume := by
    have h2 := (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).comp_memLp' (Lp.memLp p)
    exact ((memLp_two_iff_integrable_sq_norm h2.1).1 h2).indicator hS.measurableSet
  have h3 := (Q.setIntegral_target h2).2.symm.trans (integral_eq_zero_of_ae ?_)
  · filter_upwards [h1, (ae_restrict_iff' Q.map.open_target.measurableSet).1
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x =>
        indicator_nonneg (fun x _ => sq_nonneg _) x) h2.integrableOn).1 h3)] with x h4 h5 hx hxO
    have h6 := h5 (hQ hx)
    rw [indicator_of_mem (show x ∈ N k ∩ t k ⁻¹' O' from ⟨hx, hxO⟩)] at h6
    exact ofLp_injective 2 (Prod.ext (h4 hx (hO' hxO).2)
      (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)))
  · refine (ae_restrict_iff' Q.isOpen_times.measurableSet).2 ?_
    filter_upwards [hN.ae_slice_eq_zero hu.isSmooth hL Q hQ ht hO hOQ hON hq hq' hp h1 hβ]
      with s h4 hsQ
    refine integral_eq_zero_of_ae ?_
    by_cases hsO : s ∈ O'
    · filter_upwards [h4 (hO' hsO).2 (hO' hsO).1] with y hy
      refine indicator_apply_eq_zero.2 fun _ => ?_
      rw [hy, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
    · refine ae_of_all _ fun y => indicator_of_notMem (fun h => hsO ?_) _
      have h5 := h.2
      rwa [mem_preimage, ← ht _ h.1, Q.map.left_inv (Q.source_map ▸ ⟨hsQ, mem_univ y⟩)] at h5

end SpincBundle

end FurtherProofs.MonopoleKnot

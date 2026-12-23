/-
Approximate solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateCount
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ConditionModel

/-!
# Approximate solutions with insertions

An approximate solution with insertions solves the perturbed equation of anti-self-duality up to a
small error and the conditions exactly, the linearised problem is invertible, and the conditions
change nearby as it says, all with given constants.

## Main definitions

* `FurtherProofs.PropertyP.IsApproximateInsertion he P C A ψ l K c ε δ`: approximate solutions.
* `FurtherProofs.PropertyP.insertionRadius K₀ K c δ`: the distance up to which solutions are
  counted.

## Main results

* `FurtherProofs.PropertyP.IsApproximateInsertion.isConditionChart`: the conditions near an
  approximate solution.
* `FurtherProofs.PropertyP.IsEndSystem.insertionCount_eq_sum`: the number of solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

section Border

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V}
  {T : (E × W) ≃L[ℝ] (F × V)}

/-- An approximate element of the kernel is determined by the values of the conditions, up to a
small error. -/
theorem norm_sub_symm_le_of_border (hT : border D l m = T) {c θ : ℝ} (hc : 0 ≤ c)
    (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (hθ0 : 0 ≤ θ) (hθ : 2 * (c * θ) ≤ 1) {x : E} {w : W}
    (hx : ‖D x‖ ≤ θ * ‖x‖) : ‖(x, w)‖ ≤ 2 * c * ‖l x + m w‖ ∧
      ‖(x, w) - T.symm (0, l x + m w)‖ ≤ 2 * (c ^ 2 * θ) * ‖l x + m w‖ := by
  have h1 : (x, w) = T.symm (D x, l x + m w) := by
    rw [← border_apply D l m (x, w), hT, ContinuousLinearEquiv.coe_coe, T.symm_apply_apply]
  have h2 : ‖(x, w) - T.symm (0, l x + m w)‖ ≤ c * (θ * ‖(x, w)‖) := by
    have h3 : (x, w) - T.symm (0, l x + m w) = T.symm (D x, 0) := by
      rw [sub_eq_iff_eq_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact h1
    rw [h3]
    refine (hTc _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    exact hx.trans (mul_le_mul_of_nonneg_left (norm_fst_le (x, w)) hθ0)
  have h3 : ‖T.symm (0, l x + m w)‖ ≤ c * ‖l x + m w‖ := by
    refine (hTc _).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have h4 : ‖(x, w)‖ ≤ 2 * c * ‖l x + m w‖ := by
    have h5 := norm_le_norm_add_norm_sub' (x, w) (T.symm (0, l x + m w))
    nlinarith [norm_nonneg (x, w)]
  refine ⟨h4, h2.trans ?_⟩
  calc c * (θ * ‖(x, w)‖) ≤ c * (θ * (2 * c * ‖l x + m w‖)) := by gcongr
    _ = _ := by ring

end Border

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ}

variable (he P C) in
/-- The connection `A` solves the perturbed equation of anti-self-duality up to an error of norm `ε`
and without error on the regions, and it satisfies the conditions of the insertions at the points
`ψ 0`.  Its constants are at most `K`, the inverse of the linearised problem with the conditions `l`
is at most `c`, and up to the distance `δ` the conditions change as this problem says. -/
structure IsApproximateInsertion (A : Fin 4 → M → ℍ[ℝ]) (ψ : (ι → ℍ[ℝ]) → ι → M)
    (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ) (K c ε δ : ℝ≥0) :
    Prop where
  isConnection : IsConnection I q A
  isSliceBound : IsSliceBound he P A K
  eLpNorm_le : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ ε
  selfDualCurvature_eq_zero {x : M} : x ∈ ⋃ i, C.region i → ∀ i, selfDualCurvature he A i x = 0
  mem_domain {v : ι → ℍ[ℝ]} : ‖v‖ ≤ δ → ∀ i, ψ v i ∈ C.domain i
  value_eq_zero : C.value q A (ψ 0) = 0
  eq_zero {J : TwistedJets (twistForm q) imaginaryForms he} :
    J ∈ vanishingJets he (⋃ i, C.region i) → l J = 0
  exists_equiv : ∃ (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
    (T : (TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])) ≃L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) × (ι → ℍ[ℝ] × Φ)),
    IsLinearization he P A D ∧ border D l (C.derivPoints q A (ψ 0)) = T ∧
      (∀ w, ‖T.symm w‖ ≤ c * ‖w‖) ∧ IsConditionModel he A C ψ (T.symm.toContinuousLinearMap ∘L
        .inr ℝ (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) _) (1 / 4) δ

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] {K₀ K c ε δ η : ℝ≥0}
  {A : Fin 4 → M → ℍ[ℝ]} {ψ : (ι → ℍ[ℝ]) → ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

/-- **The linear conditions approximate the conditions** near an approximate solution. -/
theorem IsApproximateInsertion.isConditionChart
    (h : IsApproximateInsertion he P C A ψ l K c ε δ) (hC : C.IsAdmissible P) (ht : IsTwist e q)
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hη : η ≤ δ) (hηc : 4 * (c * (sliceBound P K₀ * η)) ≤ 1)
    (hηδ : 4 * (c ^ 2 * (sliceBound P K₀ * η)) ≤ δ) :
    IsConditionChart he P C A ψ l (C.derivPoints q A (ψ 0)) η := by
  obtain ⟨D, T, hD, hT, hTc, hmod⟩ := h.exists_equiv
  have hA := h.isConnection
  have hm := h.isSliceBound.memLp_deformationPotential hA
  have hDS := (isLinearization_sliceDeriv ht hA hm hK₀ hd).eq hd hD
  have hO : IsOpen (⋃ i, C.region i) := isOpen_iUnion hC.isOpen_region
  have hP : Disjoint (⋃ i, C.region i) P.support := disjoint_iUnion_left.2 hC.disjoint_support
  have hloc : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace},
      IsSmoothJet J w → sliceEquation he P A w = 0 → IsLocalSolution he A (⋃ i, C.region i) w :=
    fun hw h0 => isLocalSolution_of_sliceEquation hA hw.contMDiff
      (fun x _ j => hw.isCarried.mem x j) (fun x _ => congrFun h0 x) hP
      fun x hx => h.selfDualCurvature_eq_zero hx
  set β := sliceBound P K₀ with hβ
  have hηc' : (4 * (c * (β * η)) : ℝ) ≤ 1 := by exact_mod_cast hηc
  have hηδ' : (4 * (c ^ 2 * (β * η)) : ℝ) ≤ δ := by exact_mod_cast hηδ
  have hη' : (η : ℝ) ≤ δ := by exact_mod_cast hη
  -- approximate elements of the kernel
  have key : ∀ {x : TwistedJets (twistForm q) imaginaryForms he} {w : ι → ℍ[ℝ]} {t : ℝ}, 0 < t →
      ‖D x‖ ≤ 2 * (β * η) * ‖x‖ → ‖(x, w) - T.symm (0, l x + C.derivPoints q A (ψ 0) w)‖ ≤
        δ * (‖l x + C.derivPoints q A (ψ 0) w‖ + t) := fun {x w t} ht0 hx => by
    refine (norm_sub_symm_le_of_border hT c.coe_nonneg hTc (by positivity) (by linarith)
      hx).2.trans ?_
    calc _ = 4 * (c ^ 2 * (β * η)) * ‖l x + C.derivPoints q A (ψ 0) w‖ := by ring
      _ ≤ δ * (‖l x + C.derivPoints q A (ψ 0) w‖ + t) := by gcongr; linarith
  have hsub : ∀ x : TwistedJets (twistForm q) imaginaryForms he,
      x - x ∈ vanishingJets he (⋃ i, C.region i) := fun x => by
    rw [sub_self]
    exact zero_mem _
  refine ⟨fun hv => h.mem_domain (hv.trans hη'), fun {J J' w w' v v'} hw hw' h0 h0' hJ hJ' hv hv' =>
    le_of_forall_pos_le_add fun t ht0 => ?_, fun {J w v} hw h0 hm' hJ hv D' hD' K u hK hu ξ =>
    le_of_forall_pos_le_add fun t ht0 => ?_⟩
  · have h1 : sliceMap P ht hA hm hK₀ hd J = sliceMap P ht hA hm hK₀ hd J' := by
      refine Subtype.ext (Lp.ext ?_)
      filter_upwards [coeFn_sliceMap (P := P) ht hA hm hK₀ hd hw,
        coeFn_sliceMap (P := P) ht hA hm hK₀ hd hw'] with x h1 h2
      rw [h1, h2, h0, h0']
    have h2 : ‖D (J - J')‖ ≤ β * (‖J‖ + ‖J'‖) * ‖J - J'‖ := by
      have h3 := norm_remainder_sub_le (NNReal.coe_nonneg β)
        (hasFDerivAt_sliceMap (P := P) ht hA hm hK₀ hd)
        (norm_sliceDeriv_sub_le ht hA hm hK₀ hd) J J'
      rw [h1, sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub, hDS] at h3
      exact h3
    have h3 : (β * (‖J‖ + ‖J'‖) : ℝ) ≤ 2 * (β * η) := by
      have h4 : ‖J‖ + ‖J'‖ ≤ η + η := add_le_add hJ hJ'
      calc (β * (‖J‖ + ‖J'‖) : ℝ) ≤ β * (η + η) := by gcongr
        _ = _ := by ring
    have h6 := key (w := v - v') ht0 (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
    set y := l (J - J') + C.derivPoints q A (ψ 0) (v - v')
    set z := T.symm (0, y)
    have h7 := hmod.norm_value_sub_le (F := J - J' - z.1) (y := y) (r := ‖y‖ + t) hw hw'
      (hloc hw h0) (hloc hw' h0') (hJ.trans hη') (hJ'.trans hη') (hv.trans hη') (hv'.trans hη')
      (by positivity) (by linarith) ((norm_fst_le ((J - J', v - v') - z)).trans h6) (hsub _)
      ((norm_snd_le ((J - J', v - v') - z)).trans h6)
    linarith [norm_nonneg y]
  · have hB := hA.add hw.isConnection
    have hDS' := (isLinearization_sliceDeriv ht hB hm' hK₀ hd).eq hd hD'
    have h1 : ‖D' - D‖ ≤ β * ‖J‖ := by
      rw [← hDS', ← hDS]
      exact norm_sliceDeriv_add_sub_le ht hA hm hK₀ hd hw hm'
    have h2 : ‖D K‖ ≤ 2 * (β * η) * ‖K‖ := by
      have h3 := (D' - D).le_of_opNorm_le h1 K
      rw [sub_apply, hK, zero_sub, norm_neg] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc (β * ‖J‖ : ℝ) ≤ β * η := by gcongr
        _ ≤ 2 * (β * η) := by linarith [mul_nonneg β.coe_nonneg η.coe_nonneg]
    have h6 := key (w := ξ) ht0 h2
    set y := l K + C.derivPoints q A (ψ 0) ξ
    set z := T.symm (0, y)
    obtain ⟨u', hu'⟩ := exists_isKernelValue_of_isLinearization ht hB hm' hK₀ hd hD' hO hP hK
    have h7 := hmod.norm_deriv_sub_le (F := K - z.1) (y := y) (r := ‖y‖ + t) hw (hloc hw h0) hu'
      (hJ.trans hη') (hv.trans hη') (by positivity) (by linarith) ((norm_fst_le
        ((K, ξ) - z)).trans h6) (hsub _) ((norm_snd_le ((K, ξ) - z)).trans h6)
    have h8 : C.derivForm q (A + components w) (components u) (ψ v) =
        C.derivForm q (A + components w) (components u') (ψ v) := by
      have := isOpenPosMeasure_frameVolume he
      have hu'c : ∀ i, ContinuousOn u' (C.region i) := fun i =>
        hu'.contMDiffOn.continuousOn.mono (subset_iUnion C.region i)
      have hc : ∀ i j, ContinuousOn (components u' j) (C.region i) := fun i j =>
        (PiLp.continuous_apply 2 _ j).comp_continuousOn (hu'c i)
      have h9 := hC.derivForm_add_smul (c := components u) hB
        (fun i => hC.domain_subset i (h.mem_domain (hv.trans hη') i)) hc hc 0 fun i j y hy => by
          have h10 : EqOn u u' (C.region i) := by
            refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) ?_ (hC.isOpen_region i) (hu i).1
              (hu'c i)
            filter_upwards [(hu i).2, ae_restrict_mem (hC.isOpen_region i).measurableSet,
              ae_restrict_of_ae hu'.ae_eq] with z h1 h2 h3
            rw [← h1, h3 (mem_iUnion_of_mem i h2)]
          rw [zero_smul, add_zero]
          exact congrArg (fun a : FormSpace => a j) (h10 hy)
      rwa [zero_smul, add_zero] at h9
    rw [h8]
    linarith [norm_nonneg y]

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The conditions at solutions near an approximate one. -/
theorem IsApproximateInsertion.norm_value_le (h : IsApproximateInsertion he P C A ψ l K c ε δ)
    (hC : C.IsAdmissible P) {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
    (hw : IsSmoothJet J w) (h0 : sliceEquation he P A w = 0) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hJ : ‖J‖ ≤ δ * r) {v : ι → ℍ[ℝ]} (hv : ‖v‖ ≤ δ * r) :
    ‖C.value q (A + components w) (ψ v)‖ ≤ 1 / 4 * r := by
  obtain ⟨D, T, -, -, -, hmod⟩ := h.exists_equiv
  have h1 : IsSmoothJet (0 : TwistedJets (twistForm q) imaginaryForms he) (0 : M → FormSpace) := by
    simpa using hw.smul 0
  have hδ : (δ * r : ℝ) ≤ δ := mul_le_of_le_one_right δ.coe_nonneg hr1
  have h2 := hmod.norm_value_sub_le (F := J) (y := 0) (v := v) (v' := 0) hw h1
    (isLocalSolution_of_sliceEquation h.isConnection hw.contMDiff
      (fun x _ j => hw.isCarried.mem x j) (fun x _ => congrFun h0 x)
      (disjoint_iUnion_left.2 hC.disjoint_support) fun x hx => h.selfDualCurvature_eq_zero hx)
    isLocalSolution_zero (hJ.trans hδ) (by simp) (hv.trans hδ) (by simp) hr (by simpa using hr.le)
    hJ (by
      rw [map_zero, sub_zero, Prod.fst_zero, sub_zero, sub_self]
      exact zero_mem _) (by rwa [map_zero, sub_zero, Prod.snd_zero, sub_zero])
  have h3 : A + components (0 : M → FormSpace) = A := add_zero A
  rwa [h3, h.value_eq_zero, sub_zero, sub_zero] at h2

/-- The norm up to which the equation in the slice is nearly linear. -/
private def chartRadius (K₀ K c δ : ℝ≥0) : ℝ≥0 :=
  min δ (min 1 δ / (4 * ((c + 1) ^ 2 * (32 * K₀ ^ 2 + (4 * K + (4 * K * K₀) ^ 2))) + 1))

/-- **The distance up to which solutions with insertions are counted** by approximate solutions with
the constants `K`, `c` and `δ`, if `K₀` is the constant of the embedding in `L⁴`. -/
def insertionRadius (K₀ K c δ : ℝ≥0) : ℝ≥0 :=
  min (sliceRadius (max K₀ K) (chartRadius K₀ K c δ))
    (min 1 δ * chartRadius K₀ K c δ / (2 * (c + 1) ^ 2))

private theorem chartRadius_pos {K₀ K c δ : ℝ≥0} (hδ : 0 < δ) : 0 < chartRadius K₀ K c δ :=
  lt_min hδ (by positivity)

theorem insertionRadius_pos {K₀ K c δ : ℝ≥0} (hδ : 0 < δ) : 0 < insertionRadius K₀ K c δ := by
  have h := chartRadius_pos (K₀ := K₀) (K := K) (c := c) hδ
  exact lt_min (sliceRadius_pos _ h) (by positivity)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- **The constants near approximate solutions**: up to the distance `η` the equation in the slice
is nearly linear, and all solutions which are counted are transforms of forms of norm at most `η` in
the slice. -/
theorem exists_insertionRadius_le (hPK : P.majorant.bound ≤ K) (hδ : 0 < δ) : ∃ η : ℝ≥0, 0 < η ∧
    η ≤ δ ∧ η ≤ 1 ∧ insertionRadius K₀ K c δ ≤ sliceRadius (max K₀ K) η ∧
      2 * (c + 1) ^ 2 * insertionRadius K₀ K c δ ≤ min 1 δ * η ∧
        4 * ((c + 1) ^ 2 * (sliceBound P K₀ * η)) ≤ min 1 δ := by
  set S : ℝ≥0 := 32 * K₀ ^ 2 + (4 * K + (4 * K * K₀) ^ 2) with hS
  have h1 : (4 * ((c + 1) ^ 2 * S) + 1) * chartRadius K₀ K c δ ≤ min 1 δ := by
    have h2 : chartRadius K₀ K c δ ≤ min 1 δ / (4 * ((c + 1) ^ 2 * S) + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  refine ⟨chartRadius K₀ K c δ, chartRadius_pos hδ, min_le_left _ _, (le_mul_of_one_le_left'
    le_add_self).trans (h1.trans (min_le_left _ _)), min_le_left _ _, ?_, ?_⟩
  · have h2 : insertionRadius K₀ K c δ ≤ min 1 δ * chartRadius K₀ K c δ / (2 * (c + 1) ^ 2) :=
      min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  · have h2 : sliceBound P K₀ ≤ S := by
      rw [sliceBound, perturbationBound, hS]
      gcongr
    calc 4 * ((c + 1) ^ 2 * (sliceBound P K₀ * chartRadius K₀ K c δ)) ≤
          4 * ((c + 1) ^ 2 * (S * chartRadius K₀ K c δ)) := by gcongr
      _ = 4 * ((c + 1) ^ 2 * S) * chartRadius K₀ K c δ := by ring
      _ ≤ (4 * ((c + 1) ^ 2 * S) + 1) * chartRadius K₀ K c δ := by gcongr; exact le_self_add
      _ ≤ min 1 δ := h1

variable {ν : Type*} [Finite ν] {τ : M → ℝ} {Ψ : ν → TorusEnd e G} {A₀ : Fin 4 → M → ℍ[ℝ]}
  [FiniteDimensional ℂ Φ] {α : Type*} [Fintype α]

/-- **The number of solutions with insertions from approximate solutions** on a manifold with torus
ends. -/
theorem IsEndSystem.insertionCount_eq_sum (hτ : IsEndSystem τ Ψ) (hE : finrank ℝ E = 4)
    (ht : IsTwist e q) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hK₀ : IsEmbedded he q K₀)
    {R : ℝ} (hP : P.HasCompactDomain) (hPK : P.majorant.bound ≤ K)
    (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible P) {A : α → Fin 4 → M → ℍ[ℝ]}
    {ψ : α → (ι → ℍ[ℝ]) → ι → M}
    {l : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ} (hδ : 0 < δ)
    (hA : ∀ k, IsApproximateInsertion he P C (A k) (ψ k) (l k) K c ε δ)
    (hε : ε ≤ insertionRadius K₀ K c δ)
    (hAb : ∀ k, ∃ K, ∀ i x, ‖A k i x‖ ≤ K) (hcls : ∀ k, InClass e q A₀ (A k))
    (hint : ∀ k, Integrable (energyDensity he (A k)) (frameVolume e))
    (hR : ∀ k i x, R < τ x → selfDualCurvature he (A k) i x = 0)
    (hclose : ∀ z ∈ insertionsNear he P C A₀, ∃ k B v, IsGaugeEquivalent e q z.1 B ∧
      z.2 = ψ k v ∧ ‖v‖ ≤ insertionRadius K₀ K c δ ∧
      eLpNorm (toForm (B - A k)) 2 (frameVolume e) ≤ insertionRadius K₀ K c δ ∧
      eLpNorm (toForm (B - A k)) 4 (frameVolume e) ≤ insertionRadius K₀ K c δ)
    (hsep : ∀ k j, k ≠ j → (∀ u ∈ gaugeGroup I q,
      (2 * δ : ℝ≥0) < eLpNorm (toForm (gaugeTransform e u (A k) - A j)) 2 (frameVolume e)) ∨
        ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ → ψ k v ≠ ψ j v')
    {D : α → TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : ∀ k, IsLinearization he P (A k) (D k)) :
    insertionCount P C A₀ ht hs = ∑ k,
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (D k) (l k) (C.derivPoints q (A k) (ψ k 0))) := by
  have hτ' := hτ.isExhaustion he
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) :=
    denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ'
  obtain ⟨V, hV⟩ := hτ.exists_frameVolume_le he
  obtain ⟨χ, hχ⟩ := hτ'.exists_isSlowCutoff hτ.smul hV
  obtain ⟨N, hN⟩ := (hτ.hasTranslations he).exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨η, hη0, hηδ, hη1, h1, h3, h4⟩ := exists_insertionRadius_le (K₀ := K₀) (c := c) hPK hδ
  have h2 : ∀ {r}, r ≤ insertionRadius K₀ K c δ → 2 * (c + 1) ^ 2 * r ≤ min 1 δ * η := fun h =>
    (mul_le_mul_right h _).trans h3
  have h5 : c + 1 ≤ (c + 1) ^ 2 := le_self_pow₀ (by simp) two_ne_zero
  have h6 : 4 * ((c + 1) * (sliceBound P K₀ * η)) ≤ 1 :=
    (by gcongr : _ ≤ 4 * ((c + 1) ^ 2 * (sliceBound P K₀ * η))).trans (h4.trans (min_le_left _ _))
  have h7 : ∀ {r}, r ≤ insertionRadius K₀ K c δ → 2 * ((c + 1) * r) ≤ η := fun {r} hr => by
    calc 2 * ((c + 1) * r) ≤ 2 * ((c + 1) ^ 2 * r) := by gcongr
      _ = 2 * (c + 1) ^ 2 * r := (mul_assoc _ _ _).symm
      _ ≤ min 1 δ * η := h2 hr
      _ ≤ 1 * η := by gcongr; exact min_le_left _ _
      _ = η := one_mul η
  have hm := fun k => (hA k).isSliceBound.memLp_deformationPotential (hA k).isConnection
  choose D' L hD' hL hLc _ using fun k => (hA k).exists_equiv
  have hDS := fun k =>
    (isLinearization_sliceDeriv ht (hA k).isConnection (hm k) hK₀ hd).eq hd (hD k)
  have hDD := fun k => (hD' k).eq hd (hD k)
  have hψ := fun k => (hA k).isConditionChart hC ht hK₀ hd hηδ
    ((mul_le_mul_right (mul_le_mul_left le_self_add _) 4).trans h6)
    ((mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' le_self_add 2) _) 4).trans
      (h4.trans (min_le_right _ _)))
  rw [insertionCount_eq_sum_complexSign ht hs hK₀ hd hP hN hτ' hχ hA₀
    (fun k => (hA k).isConnection) hAb hcls hint hm
    (fun k => (hA k).isSliceBound.mono (le_max_right K₀ K)) (le_max_left K₀ K) hη0 hC hψ
    (fun k => by rw [hDS, ← hDD, hL]) (c := c + 1) (by positivity)
    (fun k w => (hLc k w).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg w)))
    (by rwa [mul_assoc]) (fun k => (hA k).eLpNorm_le) (hε.trans h1) (h7 hε)
    (fun k J w v hw h0 hJ hv => ?_)
    (fun k J _ hJ => hτ.exists_isSmoothJet hE ht (hA k).isConnection (hA k).isSliceBound hK₀ hd
      (hR k) hJ) (fun z hz => ?_) fun k j hkj => ?_]
  · exact Finset.sum_congr rfl fun k _ => by rw [hDS]
  · have h8 : 2 * ((c + 1) * ε) ≤ δ * (η / (c + 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc 2 * ((c + 1) * ε) * (c + 1) = 2 * (c + 1) ^ 2 * ε := by ring
        _ ≤ min 1 δ * η := h2 hε
        _ ≤ δ * η := by gcongr; exact min_le_right _ _
    have h9 : η / (c + 1) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      exact hη1.trans le_add_self
    have h8' : (2 * ((c + 1) * ε) : ℝ) ≤ δ * (η / (c + 1)) := by exact_mod_cast h8
    have h10 := (hA k).norm_value_le hC hw h0 (r := η / (c + 1)) (by positivity)
      (by exact_mod_cast h9) (hJ.trans (by exact_mod_cast h8')) (hv.trans (by exact_mod_cast h8'))
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at h10
    rw [NNReal.coe_add, NNReal.coe_one, mul_comm (c + 1 : ℝ)]
    linarith
  · obtain ⟨k, B, v, hB, hv, hvr, h2', h4'⟩ := hclose z hz
    have h8 : (insertionRadius K₀ K c δ : ℝ≥0∞) ≤ sliceRadius (max K₀ K) η :=
      ENNReal.coe_le_coe.2 h1
    have h9 : insertionRadius K₀ K c δ ≤ η := by
      refine le_trans ?_ (h7 le_rfl)
      calc insertionRadius K₀ K c δ ≤ 2 * insertionRadius K₀ K c δ :=
            le_mul_of_one_le_left' one_le_two
        _ ≤ 2 * ((c + 1) * insertionRadius K₀ K c δ) := by
            gcongr
            exact le_mul_of_one_le_left' le_add_self
    exact ⟨k, B, v, hB, hvr.trans (by exact_mod_cast h9), hv, h2'.trans h8, h4'.trans h8⟩
  · have h8 : (η : ℝ) ≤ δ := by exact_mod_cast hηδ
    refine (hsep k j hkj).imp (fun h u hu => lt_of_le_of_lt ?_ (h u hu))
      fun h v v' hv hv' => h v v' (hv.trans h8) (hv'.trans h8)
    exact ENNReal.coe_le_coe.2 (mul_le_mul_right hηδ 2)

end FurtherProofs.PropertyP

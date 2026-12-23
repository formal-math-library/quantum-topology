/-
Spectral flows of shifted operators of a slice over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Completion
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ShiftFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceFlow

/-!
# Shifts and symmetries of spectral flows over orbifolds

## Main results

* `FurtherProofs.Orbifold.IsSliceFlow.even`: the flow between operators which commute with a
  complex structure is even.
* `FurtherProofs.Orbifold.eventually_isSliceFlow_zero`: no eigenvalue of an operator without
  kernel passes zero during a small shift.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (even_boundedFlow)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D D' J : Module.End ℝ (SmoothSection F)} {m : ℤ}

/-- An operator which differs by a bounded one has a part of order zero too. -/
theorem IsExtension.exists_of_norm_sub_le (hβ : IsParallelSymbol F F β) (h : IsExtension β K D)
    {C : ℝ} (hD : ∀ v, ‖D' v - D v‖ ≤ C * ‖v‖) : ∃ K', IsExtension β K' D' := by
  refine hβ.exists_isExtension (C := C + ‖K‖) fun v => ?_
  have h1 : SmoothSection.toLp F (D v - hβ.operator v) = K (SmoothSection.toLp F v) := by
    have h2 := h.perturbed_jet v
    have h3 := (hβ.isExtension_add_smul 0).perturbed_jet v
    rw [zero_smul, zero_smul, add_zero] at h3
    rw [map_sub, ← h2, ← h3, perturbed_apply, perturbed_apply, SmoothSection.jetValue_jet]
    simp
  rw [← sub_add_sub_cancel (D' v) (D v), add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hD v) ?_)
  rw [← (SmoothSection.toLp F).norm_map, ← (SmoothSection.toLp F).norm_map v, h1]
  exact K.le_opNorm _

omit [T2Space N] in
/-- The part of order zero of a shifted operator. -/
theorem IsExtension.sub_smul (h : IsExtension β K D) (γ : ℝ) :
    IsExtension β (K - γ • ContinuousLinearMap.id ℝ _) (D - γ • LinearMap.id) := by
  intro J v hJ
  have h1 : F.diracOperator β (K - γ • ContinuousLinearMap.id ℝ _) J =
      F.diracOperator β K J - γ • F.jetValue J := by
    rw [F.diracOperator_eq_add, F.diracOperator_eq_add (B := K)]
    exact (add_sub_assoc _ _ _).symm
  rw [h1]
  filter_upwards [Lp.coeFn_sub (F.diracOperator β K J) (γ • F.jetValue J), h J v hJ,
    Lp.coeFn_smul γ (F.jetValue J), hJ.fst_ae_eq] with y h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply]
  exact congrArg (D v y - γ • ·) h4

variable (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
  (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
include hβ hβ' hβs

/-- An operator without a term of order zero has a compact resolvent. -/
theorem IsParallelSymbol.compactResolvent_zero :
    SpectralFlow.CompactResolvent F.jetValue (F.diracOperator β 0) :=
  hβ.compactResolvent hβ' hβs fun f g => by simp

/-- The flow between operators which commute with a complex structure is even. -/
theorem IsSliceFlow.even (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (h : IsSliceFlow β D D' m)
    (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hDJ : ∀ u, D (J u) = J (D u))
    (hDJ' : ∀ u, D' (J u) = J (D' u)) : Even m := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  have hF := hβ.compactResolvent_zero hβ' hβs
  exact even_boundedFlow hF (hasCore_jet hF) SmoothSection.jetValue_jet (hK.mem_symmOps hF hD)
    (hK'.mem_symmOps hF hD') hK.perturbed_jet hK'.perturbed_jet hJJ hJ hJJ hJ (fun _ => rfl)
    hDJ hDJ'

/-- The flow backwards. -/
theorem IsSliceFlow.symm (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (h : IsSliceFlow β D D' m) :
    IsSliceFlow β D' D (-m) := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  have hF := hβ.compactResolvent_zero hβ' hβs
  have h1 := boundedFlow_add hF (hK.mem_symmOps hF hD) (hK'.mem_symmOps hF hD')
    (hK.mem_symmOps hF hD)
  rw [boundedFlow_self hF (hK.mem_symmOps hF hD)] at h1
  exact ⟨K', K, hK', hK, eq_neg_of_add_eq_zero_right h1⟩

/-- **Small shifts** of an operator without kernel have no flow. -/
theorem eventually_isSliceFlow_zero (hD : D.IsSymmetric) (hK : IsExtension β K D)
    (hs : Function.Surjective D) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow β (D - γ • LinearMap.id) D 0 := by
  have hF := hβ.compactResolvent_zero hβ' hβs
  have hKs := hK.mem_symmOps hF hD
  have hL (γ : ℝ) : K - γ • ContinuousLinearMap.id ℝ (Lp V 2 T.volume) ∈ symmOps _ :=
    fun v w => by
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
        inner_sub_right, hKs v w, real_inner_smul_left, real_inner_smul_right]
  have h1 := SpectralFlow.CompactResolvent.eventually_segmentFlow_eq
    (S := perturbed F.jetValue (F.diracOperator β 0)) (C := symmOps (Lp V 2 T.volume))
    convex_symmOps (continuous_perturbed _ _).continuousOn
    (fun p hp => compactResolvent_perturbed hF hp) hKs hKs
    (MonopoleKnot.injective_of_denseRange (SmoothSection.toLp F) SmoothSection.denseRange_toLp hs
      (compactResolvent_perturbed hF hKs) hK.perturbed_jet)
  have h2 : Tendsto (fun γ : ℝ => K - γ • ContinuousLinearMap.id ℝ (Lp V 2 T.volume)) (𝓝[>] 0)
      (𝓝[symmOps (Lp V 2 T.volume)] K) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hL⟩
    refine ((by fun_prop : Continuous fun γ : ℝ =>
      K - γ • ContinuousLinearMap.id ℝ (Lp V 2 T.volume)).tendsto' 0 K (by simp)).mono_left
        nhdsWithin_le_nhds
  filter_upwards [h2.eventually h1] with γ hγ
  have h3 : boundedFlow F.jetValue (F.diracOperator β 0) K
      (K - γ • ContinuousLinearMap.id ℝ (Lp V 2 T.volume)) = 0 :=
    hγ.trans (boundedFlow_self hF hKs)
  have h4 := boundedFlow_add hF (hL γ) hKs (hL γ)
  rw [h3, add_zero, boundedFlow_self hF (hL γ)] at h4
  exact ⟨_, _, hK.sub_smul γ, hK, h4⟩

/-- **Two flows from operators which commute with a complex structure** to operators less a small
number differ, modulo two, by the flow between these operators. -/
theorem IsSliceFlow.even_sub {C C' : Module.End ℝ (SmoothSection F)} {p q : ℤ} (hD : D.IsSymmetric)
    (hD' : D'.IsSymmetric) (hC : C.IsSymmetric) (hC' : C'.IsSymmetric) (hDs : Function.Surjective D)
    (hDs' : Function.Surjective D') (hJJ : ∀ u, J (J u) = -u) (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hCJ : ∀ u, C (J u) = J (C u)) (hCJ' : ∀ u, C' (J u) = J (C' u)) (h : IsSliceFlow β D D' m)
    (hp : ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow β (C - γ • LinearMap.id) (D - γ • LinearMap.id) p)
    (hq : ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow β (C' - γ • LinearMap.id) (D' - γ • LinearMap.id) q) :
    Even (q - p - m) := by
  have hs {A : Module.End ℝ (SmoothSection F)} (hA : A.IsSymmetric) (γ : ℝ) :
      (A - γ • LinearMap.id).IsSymmetric := fun u v => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, hA u v, real_inner_smul_left, real_inner_smul_right]
  have hc {A : Module.End ℝ (SmoothSection F)} (hA : ∀ u, A (J u) = J (A u)) (γ : ℝ) (u) :
      (A - γ • LinearMap.id : Module.End ℝ (SmoothSection F)) (J u) =
        J ((A - γ • LinearMap.id : Module.End ℝ (SmoothSection F)) u) := by simp [hA]
  obtain ⟨K, K', hK, hK', -⟩ := id h
  obtain ⟨γ, ⟨h1, h2⟩, h3, h4⟩ := ((hp.and hq).and
    ((eventually_isSliceFlow_zero hβ hβ' hβs hD hK hDs).and
      (eventually_isSliceFlow_zero hβ hβ' hβs hD' hK' hDs'))).exists
  have h5 := (((h1.add hβ hβ' hβs (hs hC γ) (hs hD γ) hD h3).add hβ hβ' hβs (hs hC γ) hD hD' h).add
    hβ hβ' hβs (hs hC γ) hD' (hs hD' γ) (h4.symm hβ hβ' hβs (hs hD' γ) hD')).add hβ hβ' hβs
      (hs hC γ) (hs hD' γ) (hs hC' γ) (h2.symm hβ hβ' hβs (hs hC' γ) (hs hD' γ))
  have h6 := h5.even hβ hβ' hβs (hs hC γ) (hs hC' γ) hJJ hJ (hc hCJ γ) (hc hCJ' γ)
  rwa [← even_neg, show -(q - p - m) = p + 0 + m + -0 + -q by ring]

end FurtherProofs.Orbifold

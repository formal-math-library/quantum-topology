/-
Spectral flows between operators on the smooth sections over a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.SpectralFlow.Quaternionic

/-!
# Spectral flows over a closed slice

Two symmetric operators on the smooth sections of a metric bundle over a closed manifold, with the
same parallel symbol and bounded parts of order zero, have a spectral flow.  A flow is even if each
of its ends commutes with a complex structure and the two complex structures commute.  This is
stated for the sum of the flows over two bundles.

## Main definition

* `FurtherProofs.InstantonKnot.IsSliceFlow β D D' m`: the flow from `D` to `D'` is `m`.

## Main results

* `FurtherProofs.InstantonKnot.even_boundedFlow`: even flows of operators with compact resolvent.
* `FurtherProofs.InstantonKnot.four_dvd_boundedFlow`: quaternionic flows are multiples of four.
* `FurtherProofs.InstantonKnot.boundedFlow_pair`: the flow of a pair is the sum of the flows.
* `FurtherProofs.InstantonKnot.IsSliceFlow.add`: flows add up.
* `FurtherProofs.InstantonKnot.IsSliceFlow.unique`: the flow is unique.
* `FurtherProofs.InstantonKnot.IsSliceFlow.even_add`: even sums of flows.
* `FurtherProofs.InstantonKnot.IsSliceFlow.four_dvd`: quaternionic flows over a closed slice.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Manifold MeasureTheory Module AffineMap
open FarTopology.InstantonClosed
open SpectralFlow (CompactResolvent segmentFlow_congr)
open SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherProofs.InstantonKnot

section Symmetry

variable {X 𝓗 S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace X] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {K K' L M : 𝓗 →L[ℝ] 𝓗}

/-- A flow is even if the operators commute with a complex structure. -/
private theorem even_boundedFlow_of_comm (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (hL : ∀ v, L (L v) = -v) {l : X → X} (hl : ∀ a, j (l a) = L (j a))
    (hl' : ∀ a, perturbed j T K (l a) = L (perturbed j T K a))
    (h : ∀ a, (K' - K) (L (j a)) = L ((K' - K) (j a))) : Even (boundedFlow j T K K') := by
  unfold boundedFlow
  refine even_segmentFlow (S := perturbed j T) convex_symmOps
    (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp) hK hK'
    L.toLinearMap l (fun v => ?_) hl (fun t _ a => ?_) fun t _ a ha => ?_
  · simp only [ContinuousLinearMap.coe_coe, hL, neg_neg]
  · have h1 (b : X) :
        perturbed j T (lineMap K K' t) b = perturbed j T K b + t • (K' - K) (j b) := by
      rw [perturbed_apply, perturbed_apply, lineMap_apply_module', _root_.add_apply,
        _root_.smul_apply, add_comm (t • _), add_assoc]
    rw [h1, h1, hl', hl, h, ContinuousLinearMap.coe_coe, map_add, map_smul]
  · have h1 : j a = 0 := (smul_eq_zero_iff_right (two_ne_zero' ℝ)).1
      ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 (ha.symm.trans (hL _))))
    rw [hT.injective (h1.trans (map_zero j).symm), map_zero, map_zero]

/-- A flow is even if each end commutes with a complex structure and these two commute. -/
private theorem even_boundedFlow_of_map (hT : CompactResolvent j T) (hK : K ∈ symmOps 𝓗)
    (hK' : K' ∈ symmOps 𝓗) (hLL : ∀ v, L (L v) = -v) (hMM : ∀ v, M (M v) = -v)
    (hMs : ∀ v w, ⟪M v, w⟫ = -⟪v, M w⟫) (hLM : ∀ v, L (M v) = M (L v))
    (hL : ∀ a, ∃ b, j b = L (j a) ∧ perturbed j T K b = L (perturbed j T K a))
    (hM : ∀ a, ∃ b, j b = M (j a) ∧ perturbed j T K' b = M (perturbed j T K' a)) :
    Even (boundedFlow j T K K') := by
  choose l hl hl' using hL
  choose m hm hm' using hM
  -- the operator `(D - M D M) / 2` commutes with both complex structures
  set Z := K - K' with hZd
  set W := Z + M ∘L Z ∘L M
  have hZ : Z ∈ symmOps 𝓗 := fun v w => by
    simp only [Z, _root_.sub_apply, inner_sub_left, inner_sub_right, hK v w, hK' v w]
  have hW : W ∈ symmOps 𝓗 := fun v w => by
    have h1 : ⟪M (Z (M v)), w⟫ = ⟪v, M (Z (M w))⟫ := by rw [hMs, hZ, hMs, neg_neg]
    simp only [W, _root_.add_apply, ContinuousLinearMap.comp_apply, inner_add_left, inner_add_right,
      h1, hZ v w]
  have hC : K + (-(1 / 2) : ℝ) • W ∈ symmOps 𝓗 := add_mem_symmOps hK (smul_mem_symmOps hW _)
  have h1 (a : X) : W (j a) = perturbed j T K a + M (perturbed j T K (m a)) := by
    have e1 := congrArg M (hm' a)
    simp only [perturbed_apply, hMM, map_add] at e1
    simp only [W, Z, _root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ← hm,
      perturbed_apply, map_add, map_sub]
    linear_combination (norm := module) -e1
  have h2 (a : X) : m (l a) = l (m a) := hT.injective (by rw [hm, hl, hl, hm, hLM])
  have h3 : Even (boundedFlow j T K (K + (-(1 / 2) : ℝ) • W)) := by
    refine even_boundedFlow_of_comm hT hK hC hLL hl hl' fun a => ?_
    rw [add_sub_cancel_left, _root_.smul_apply, _root_.smul_apply, map_smul, ← hl, h1, h1, h2, hl',
      hl', map_add, hLM]
  have h4 : Even (boundedFlow j T K' (K + (-(1 / 2) : ℝ) • W)) := by
    refine even_boundedFlow_of_comm hT hK' hC hMM hm hm' fun a => ?_
    have e1 : K + (-(1 / 2) : ℝ) • W - K' = Z + (-(1 / 2) : ℝ) • W := by
      rw [hZd]
      abel
    simp only [e1, W, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_add,
      map_smul, hMM, map_neg]
    module
  have h5 := boundedFlow_add hT hK hC hK'
  have h6 := boundedFlow_add hT hK' hC hK'
  rw [boundedFlow_self hT hK'] at h6
  rw [← h5, eq_neg_of_add_eq_zero_right h6]
  exact h3.add h4.neg

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] {t : S →ₗᵢ[ℝ] 𝓗} {c : S → X}

omit [CompleteSpace X] in
/-- A core is dense. -/
theorem denseRange_of_hasCore (hT : CompactResolvent j T) (hc : HasCore j T c)
    (ht : ∀ u, j (c u) = t u) : DenseRange t := by
  have h1 : (LinearMap.range t.toLinearMap)ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun d hd =>
    eq_zero_of_hasCore hT hc fun u => by
      rw [ht, real_inner_comm]
      exact hd _ ⟨u, rfl⟩
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 h1)

omit [CompleteSpace X] in
/-- A map which commutes with an operator on a core commutes with it. -/
private theorem exists_map_of_hasCore (hT : CompactResolvent j T) (hc : HasCore j T c)
    (ht : ∀ u, j (c u) = t u) {D J : End ℝ S} (hD : ∀ u, T (c u) = t (D u))
    (hL : ∀ u, L (t u) = t (J u)) (hDJ : ∀ u, D (J u) = J (D u)) (a : X) :
    ∃ b, j b = L (j a) ∧ T b = L (T a) := by
  refine hT.exists_eq_of_forall_inner fun b => ?_
  obtain ⟨d, hd, hd'⟩ := hc (ContinuousLinearMap.adjoint L (j b))
    (ContinuousLinearMap.adjoint L (T b)) fun u => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, hD, hL,
        ← hDJ, ← hD, ← hT.symm, ht, ht, hL]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← hd', ← hT.symm, hd,
    ContinuousLinearMap.adjoint_inner_right]

/-- **A complex structure on a core** extends.  It commutes with all operators with which it
commutes on the core. -/
private theorem exists_extension_of_hasCore (hT : CompactResolvent j T) (hc : HasCore j T c)
    (ht : ∀ u, j (c u) = t u) {J : End ℝ S} (hJJ : ∀ u, J (J u) = -u)
    (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) : ∃ L : 𝓗 →L[ℝ] 𝓗, (∀ u, L (t u) = t (J u)) ∧
      ∀ {K : 𝓗 →L[ℝ] 𝓗} {D : End ℝ S}, K ∈ symmOps 𝓗 → (∀ u, perturbed j T K (c u) = t (D u)) →
        (∀ u, D (J u) = J (D u)) →
          ∀ a, ∃ b, j b = L (j a) ∧ perturbed j T K b = L (perturbed j T K a) := by
  have hn (u : S) : ‖J u‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hJs, hJJ,
      inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have hL := LinearMap.extendOfNorm_eq (f := t.toLinearMap ∘ₗ J) (e := t.toLinearMap)
    (denseRange_of_hasCore hT hc ht) ⟨1, fun u => by simp [hn]⟩
  refine ⟨_, hL, fun {K D} hK hD hDJ => ?_⟩
  refine exists_map_of_hasCore (compactResolvent_perturbed hT hK) (fun h k hw => ?_) ht hD hL hDJ
  obtain ⟨a, ha, ha'⟩ := hc h (k - K h) fun u => by
    have h1 := hw u
    rw [perturbed_apply, inner_add_right, ← hK] at h1
    rw [inner_sub_left, ← h1, add_sub_cancel_right]
  exact ⟨a, ha, by rw [perturbed_apply, ha, ha', sub_add_cancel]⟩

variable (hT : CompactResolvent j T) (hc : HasCore j T c) (ht : ∀ u, j (c u) = t u)
  (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) {D D' J R : End ℝ S}
  (hD : ∀ u, perturbed j T K (c u) = t (D u)) (hD' : ∀ u, perturbed j T K' (c u) = t (D' u))
  (hJJ : ∀ u, J (J u) = -u) (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hRR : ∀ u, R (R u) = -u)
  (hRs : ∀ u v, ⟪R u, v⟫ = -⟪u, R v⟫)
include hT hc ht hK hK' hD hD' hJJ hJs hRR hRs

/-- **Even flows.**  Each of two operators commutes with a complex structure on a core, and these
complex structures commute. -/
theorem even_boundedFlow (hJR : ∀ u, J (R u) = R (J u)) (hDJ : ∀ u, D (J u) = J (D u))
    (hDR : ∀ u, D' (R u) = R (D' u)) : Even (boundedFlow j T K K') := by
  have hd := denseRange_of_hasCore hT hc ht
  obtain ⟨L, hL, hL'⟩ := exists_extension_of_hasCore hT hc ht hJJ hJs
  obtain ⟨M, hM, hM'⟩ := exists_extension_of_hasCore hT hc ht hRR hRs
  refine even_boundedFlow_of_map (L := L) (M := M) hT hK hK'
    (fun v => hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_)
    (fun v => hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_)
    (fun v w => hd.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) (fun u u' => ?_) v w)
    (fun v => hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_)
    (hL' hK hD hDJ) (hM' hK' hD' hDR)
  · rw [hL, hL, hJJ, map_neg]
  · rw [hM, hM, hRR, map_neg]
  · rw [hM, hM, t.inner_map_map, t.inner_map_map, hRs]
  · rw [hM, hL, hL, hM, hJR]

/-- **Quaternionic flows.**  If two operators commute with two complex structures on a core, and
these complex structures anticommute, then the flow is a multiple of four. -/
theorem four_dvd_boundedFlow (hRJ : ∀ u, R (J u) = -J (R u)) (hDJ : ∀ u, D (J u) = J (D u))
    (hDR : ∀ u, D (R u) = R (D u)) (hDJ' : ∀ u, D' (J u) = J (D' u))
    (hDR' : ∀ u, D' (R u) = R (D' u)) : 4 ∣ boundedFlow j T K K' := by
  have hd := denseRange_of_hasCore hT hc ht
  obtain ⟨L, hL, hL'⟩ := exists_extension_of_hasCore hT hc ht hJJ hJs
  obtain ⟨M, hM, hM'⟩ := exists_extension_of_hasCore hT hc ht hRR hRs
  have key {A : 𝓗 →L[ℝ] 𝓗}
      (h : ∀ a, ∃ b, j b = A (j a) ∧ perturbed j T K b = A (perturbed j T K a))
      (h' : ∀ a, ∃ b, j b = A (j a) ∧ perturbed j T K' b = A (perturbed j T K' a)) (s μ : ℝ) :
      (SpectralFlow.eigenspace (toPMap j (perturbed j T (lineMap K K' s))) μ).map A.toLinearMap ≤
        SpectralFlow.eigenspace (toPMap j (perturbed j T (lineMap K K' s))) μ := by
    rw [eigenspace_toPMap hT.injective]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, hb, hb'⟩ := h a
    obtain ⟨b₁, hb₁, hb₁'⟩ := h' a
    obtain rfl := hT.injective (hb.trans hb₁.symm)
    refine ⟨b, ?_, hb⟩
    have e (x : X) : perturbed j T (lineMap K K' s) x =
        (1 - s) • perturbed j T K x + s • perturbed j T K' x := by
      simp only [perturbed_apply, lineMap_apply_module, _root_.add_apply, _root_.smul_apply]
      module
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, sub_eq_zero, e] at ha ⊢
    rw [hb', hb₁', hb, ← map_smul A μ, ← ha, map_add, map_smul, map_smul]
  refine SpectralFlow.IsSpectralFlow.four_dvd_of_map_le L.toLinearMap M.toLinearMap
    (LinearMap.ext fun v => hd.induction_on v (isClosed_eq (L ∘L L).continuous continuous_neg)
      fun u => ?_)
    (LinearMap.ext fun v => hd.induction_on v (isClosed_eq (M ∘L M).continuous continuous_neg)
      fun u => ?_)
    (LinearMap.ext fun v => hd.induction_on v (isClosed_eq (M ∘L L).continuous
      (L ∘L M).continuous.neg) fun u => ?_)
    (key (hL' hK hD hDJ) (hL' hK' hD' hDJ')) (key (hM' hK hD hDR) (hM' hK' hD' hDR'))
    (isSpectralFlow_segmentFlow (S := perturbed j T) convex_symmOps
      (continuous_perturbed j T).continuousOn (fun p hp => compactResolvent_perturbed hT hp) hK hK')
  · exact (congrArg L (hL u)).trans ((hL _).trans (by rw [hJJ, map_neg]; rfl))
  · exact (congrArg M (hM u)).trans ((hM _).trans (by rw [hRR, map_neg]; rfl))
  · exact (congrArg M (hL u)).trans ((hM _).trans (by
      rw [hRJ, map_neg, ← hL, ← hM]; rfl))

end Symmetry

section Pair

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓗']
  [InnerProductSpace ℝ 𝓗'] {K K' : 𝓗 →L[ℝ] 𝓗} {L L' : 𝓗' →L[ℝ] 𝓗'}

/-- A pair of symmetric operators is symmetric. -/
theorem pairBounded_mem_symmOps (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗') :
    pairBounded K L ∈ symmOps (WithLp 2 (𝓗 × 𝓗')) := fun v w =>
  congrArg₂ (· + ·) (hK v.fst w.fst) (hL v.snd w.snd)

/-- **The flow of a pair** is the sum of the flows. -/
theorem boundedFlow_pair [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗']
    {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} (hT : CompactResolvent j T)
    (hT' : CompactResolvent j' T') (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗)
    (hL : L ∈ symmOps 𝓗') (hL' : L' ∈ symmOps 𝓗') :
    boundedFlow (pairOp j j') (pairOp T T') (pairBounded K L) (pairBounded K' L') =
      boundedFlow j T K K' + boundedFlow j' T' L L' := by
  rw [← boundedFlow_add (compactResolvent_pairOp hT hT') (pairBounded_mem_symmOps hK hL)
    (pairBounded_mem_symmOps hK' hL) (pairBounded_mem_symmOps hK' hL')]
  congr 1
  · refine (segmentFlow_congr _ fun t => ?_).trans (segmentFlow_pairOp_left (S := perturbed j T)
      (T := perturbed j' T' L) convex_symmOps (continuous_perturbed j T).continuousOn
      (fun p hp => compactResolvent_perturbed hT hp) (compactResolvent_perturbed hT' hL) hK hK')
    refine ContinuousLinearMap.ext fun a => ?_
    simp [lineMap_apply_module', perturbed_apply, pairOp_apply, ← WithLp.toLp_add,
      ← WithLp.toLp_smul, ← WithLp.toLp_sub]
  · refine (segmentFlow_congr _ fun t => ?_).trans (segmentFlow_pairOp_right (S := perturbed j' T')
      (T := perturbed j T K') convex_symmOps (continuous_perturbed j' T').continuousOn
      (compactResolvent_perturbed hT hK') (fun p hp => compactResolvent_perturbed hT' hp) hL hL')
    refine ContinuousLinearMap.ext fun a => ?_
    simp [lineMap_apply_module', perturbed_apply, pairOp_apply, ← WithLp.toLp_add,
      ← WithLp.toLp_smul, ← WithLp.toLp_sub]

end Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

/-- **The spectral flow** from the operator `D` to the operator `D'` is `m`.  Up to operators of
order zero both have the symbol `β`. -/
def IsSliceFlow (β : Fin n → V →L[ℝ] V) (D D' : End ℝ (SmoothSection F)) (m : ℤ) : Prop :=
  ∃ K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume, IsExtension β K D ∧ IsExtension β K' D' ∧
    boundedFlow F.jetValue (F.diracOperator β 0) K K' = m

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {G : MetricBundle T W} {γ : Fin n → W →L[ℝ] W} {β : Fin n → V →L[ℝ] V}
  {D D' D'' : End ℝ (SmoothSection F)} {m m' : ℤ}

/-- The part of order zero is unique. -/
theorem IsExtension.unique {K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume} (h : IsExtension β K D)
    (h' : IsExtension β K' D) : K = K' :=
  DFunLike.coe_injective <| SmoothSection.denseRange_toLp.equalizer K.continuous K'.continuous <|
    funext fun v => by
      have h1 := (h.perturbed_jet v).trans (h'.perturbed_jet v).symm
      rwa [perturbed_apply, perturbed_apply, add_right_inj, SmoothSection.jetValue_jet] at h1

namespace IsSliceFlow

/-- Spectral flows add up. -/
theorem add (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (hD'' : D''.IsSymmetric) (h : IsSliceFlow β D D' m) (h' : IsSliceFlow β D' D'' m') :
    IsSliceFlow β D D'' (m + m') := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, K'', hL, hK'', rfl⟩ := h'
  obtain rfl := hK'.unique hL
  have hF := hβ.compactResolvent hβ' hβs (B := 0) fun f g => by simp
  exact ⟨K, K'', hK, hK'', (boundedFlow_add hF (hK.mem_symmOps hF hD) (hK'.mem_symmOps hF hD')
    (hK''.mem_symmOps hF hD'')).symm⟩

/-- The spectral flow is unique. -/
theorem unique (h : IsSliceFlow β D D' m) (h' : IsSliceFlow β D D' m') : m = m' := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, L', hL, hL', rfl⟩ := h'
  rw [hK.unique hL, hK'.unique hL']

/-- **Even sums of flows.**  Over a sum of two bundles each of two operators commutes with a complex
structure, and these complex structures commute. -/
theorem even_add (hβ : IsParallelSymbol F F β) (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hβ' : PropertyP.IsDiracSymbol β) (hγ : IsParallelSymbol G G γ)
    (hγs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫) (hγ' : PropertyP.IsDiracSymbol γ)
    (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) {C C' : End ℝ (SmoothSection G)}
    (hC : C.IsSymmetric) (hC' : C'.IsSymmetric) (h : IsSliceFlow β D D' m)
    (h' : IsSliceFlow γ C C' m') {J R : End ℝ (WithLp 2 (SmoothSection F × SmoothSection G))}
    (hJJ : ∀ z, J (J z) = -z) (hJs : ∀ z w, ⟪J z, w⟫ = -⟪z, J w⟫) (hRR : ∀ z, R (R z) = -z)
    (hRs : ∀ z w, ⟪R z, w⟫ = -⟪z, R w⟫) (hJR : ∀ z, J (R z) = R (J z))
    (hDJ : ∀ z, WithLp.toLp 2 (D (J z).fst, C (J z).snd) = J (WithLp.toLp 2 (D z.fst, C z.snd)))
    (hDR : ∀ z, WithLp.toLp 2 (D' (R z).fst, C' (R z).snd) =
      R (WithLp.toLp 2 (D' z.fst, C' z.snd))) : Even (m + m') := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  obtain ⟨L, L', hL, hL', rfl⟩ := h'
  have hF := hβ.compactResolvent hβ' hβs (B := 0) fun f g => by simp
  have hG := hγ.compactResolvent hγ' hγs (B := 0) fun f g => by simp
  have hK₀ := hK.mem_symmOps hF hD
  have hK₁ := hK'.mem_symmOps hF hD'
  have hL₀ := hL.mem_symmOps hG hC
  have hL₁ := hL'.mem_symmOps hG hC'
  have h0 : (0 : SmoothSection F).jet = 0 := hF.injective (by
    rw [SmoothSection.jetValue_jet, map_zero, map_zero])
  have h0' : (0 : SmoothSection G).jet = 0 := hG.injective (by
    rw [SmoothSection.jetValue_jet, map_zero, map_zero])
  let pair (A : End ℝ (SmoothSection F)) (B : End ℝ (SmoothSection G)) :
      End ℝ (WithLp 2 (SmoothSection F × SmoothSection G)) :=
    (WithLp.linearEquiv 2 ℝ (SmoothSection F × SmoothSection G)).symm.conj (A.prodMap B)
  let t : WithLp 2 (SmoothSection F × SmoothSection G) →ₗᵢ[ℝ]
      WithLp 2 (Lp V 2 T.volume × Lp W 2 T.volume) :=
    { toFun := fun z => WithLp.toLp 2 (SmoothSection.toLp F z.fst, SmoothSection.toLp G z.snd)
      map_add' := fun z w => by simp [← WithLp.toLp_add]
      map_smul' := fun c z => by simp [← WithLp.toLp_smul]
      norm_map' := fun z => by
        rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
        exact congrArg₂ (fun a b => √(a ^ 2 + b ^ 2)) (LinearIsometry.norm_map _ _)
          (LinearIsometry.norm_map _ _) }
  rw [← boundedFlow_pair hF hG hK₀ hK₁ hL₀ hL₁]
  refine even_boundedFlow (t := t) (c := fun z => (z.fst.jet, z.snd.jet))
    (D := pair D C) (D' := pair D' C') (compactResolvent_pairOp hF hG) (fun h k hw => ?_)
    (fun z => ?_) (pairBounded_mem_symmOps hK₀ hL₀) (pairBounded_mem_symmOps hK₁ hL₁) (fun z => ?_)
    (fun z => ?_) hJJ hJs hRR hRs hJR hDJ hDR
  · refine hasCore_pairOp (hasCore_jet hF) (hasCore_jet hG) h k fun i => ?_
    rcases i with u | u
    · exact (congrArg (fun a => ⟪h, pairOp _ _ (u.jet, a)⟫ = ⟪k, pairOp _ _ (u.jet, a)⟫) h0').mp
        (hw (WithLp.toLp 2 (u, 0)))
    · exact (congrArg (fun a => ⟪h, pairOp _ _ (a, u.jet)⟫ = ⟪k, pairOp _ _ (a, u.jet)⟫) h0).mp
        (hw (WithLp.toLp 2 (0, u)))
  · rw [pairOp_apply, SmoothSection.jetValue_jet, SmoothSection.jetValue_jet]
    rfl
  · exact congrArg₂ (fun a b => WithLp.toLp 2 (a, b)) (hK.perturbed_jet z.fst)
      (hL.perturbed_jet z.snd)
  · exact congrArg₂ (fun a b => WithLp.toLp 2 (a, b)) (hK'.perturbed_jet z.fst)
      (hL'.perturbed_jet z.snd)

/-- **Quaternionic flows.**  If two operators commute with two complex structures, and these
anticommute, then the flow is a multiple of four. -/
theorem four_dvd (hβ : IsParallelSymbol F F β) (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hβ' : PropertyP.IsDiracSymbol β) (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (h : IsSliceFlow β D D' m) {J R : End ℝ (SmoothSection F)} (hJJ : ∀ u, J (J u) = -u)
    (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hRR : ∀ u, R (R u) = -u)
    (hRs : ∀ u v, ⟪R u, v⟫ = -⟪u, R v⟫) (hRJ : ∀ u, R (J u) = -J (R u))
    (hDJ : ∀ u, D (J u) = J (D u)) (hDR : ∀ u, D (R u) = R (D u)) (hDJ' : ∀ u, D' (J u) = J (D' u))
    (hDR' : ∀ u, D' (R u) = R (D' u)) : 4 ∣ m := by
  obtain ⟨K, K', hK, hK', rfl⟩ := h
  have hF := hβ.compactResolvent hβ' hβs (B := 0) fun f g => by simp
  exact four_dvd_boundedFlow hF (hasCore_jet hF) SmoothSection.jetValue_jet (hK.mem_symmOps hF hD)
    (hK'.mem_symmOps hF hD') hK.perturbed_jet hK'.perturbed_jet hJJ hJs hRR hRs hRJ hDJ hDR hDJ'
    hDR'

end IsSliceFlow

end FurtherProofs.InstantonKnot

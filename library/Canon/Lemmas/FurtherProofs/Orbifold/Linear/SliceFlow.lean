/-
Spectral flows between operators on the smooth sections over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.OrderZero

/-!
# Spectral flows over a closed orbifold

Two symmetric operators on the smooth sections of a metric bundle over a closed orbifold, with the
same parallel symbol and bounded parts of order zero, have a spectral flow.

## Main definition

* `FurtherProofs.Orbifold.IsSliceFlow β D D' m`: the flow from `D` to `D'` is `m`.

## Main results

* `FurtherProofs.Orbifold.IsSliceFlow.add`: flows add up.
* `FurtherProofs.Orbifold.IsSliceFlow.unique`: the flow is unique.
* `FurtherProofs.Orbifold.IsSliceFlow.even_add`: even sums of flows.
* `FurtherProofs.Orbifold.IsSliceFlow.four_dvd`: quaternionic flows.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Manifold MeasureTheory Module
open FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (boundedFlow_pair even_boundedFlow four_dvd_boundedFlow
  pairBounded_mem_symmOps)
open SpectralFlow (CompactResolvent)
open SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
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

end FurtherProofs.Orbifold

/-
The part of order zero of an operator on the smooth sections over a closed manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Canon.Lemmas.SpectralFlow.CompactResolvent.WeakSolution

/-!
# Parts of order zero

Over a closed manifold an operator on the smooth sections of a metric bundle may be one of Dirac
type plus a bounded part, which need not be local.  The smooth sections are a core of its closure,
so an isometry which carries two such operators to each other keeps the spectral flow.

## Main definitions

* `FurtherProofs.InstantonKnot.SmoothSection.jet`: a smooth section as a section of class `L²_1`.
* `FurtherProofs.InstantonKnot.IsExtension β K D`: the part of order zero of `D` is `K`.

## Main results

* `FurtherProofs.InstantonKnot.boundedFlow_eq_of_hasCore`: isometries keep spectral flows.
* `FurtherProofs.InstantonKnot.hasCore_jet`: the smooth sections are a core.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_isExtension`: the part of order zero
  exists.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed
open SpectralFlow (CompactResolvent)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Core

variable {X X' 𝓗 𝓗' C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'}
  {c : C → X} {c' : C → X'}

/-- A core may be counted by another set. -/
theorem hasCore_comp (hc : HasCore j T c) {C' : Type*} {f : C' → C} (hf : Function.Surjective f) :
    HasCore j T fun i => c (f i) :=
  fun h k hw => hc h k fun i => by
    obtain ⟨i, rfl⟩ := hf i
    exact hw i

/-- A vector which is orthogonal to a core vanishes. -/
theorem eq_zero_of_hasCore (hT : CompactResolvent j T) (hc : HasCore j T c) {d : 𝓗}
    (hd : ∀ i, ⟪d, j (c i)⟫ = 0) : d = 0 := by
  obtain ⟨a, ha, rfl⟩ := hc 0 d fun i => by rw [inner_zero_left, hd]
  rw [hT.injective (ha.trans (map_zero j).symm), map_zero]

variable [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗']

/-- **An isometry which carries operators to each other on cores** carries their flows along. -/
theorem boundedFlow_eq_of_hasCore (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (U : 𝓗 ≃ₗᵢ[ℝ] 𝓗')
    (hU : ∀ i, U (j (c i)) = j' (c' i)) {Z Z' : 𝓗 →L[ℝ] 𝓗} {K K' : 𝓗' →L[ℝ] 𝓗'}
    (hZ' : Z' ∈ symmOps 𝓗) (hK : K ∈ symmOps 𝓗') (hK' : K' ∈ symmOps 𝓗')
    (h : ∀ i, U (perturbed j T Z (c i)) = perturbed j' T' K (c' i))
    (h' : ∀ i, U (perturbed j T Z' (c i)) = perturbed j' T' K' (c' i)) :
    boundedFlow j T Z Z' = boundedFlow j' T' K K' := by
  have h1 (i : C) : U (T (c i) + (Z - conjOp U K) (j (c i))) = T' (c' i) := by
    have h2 := h i
    rw [perturbed_apply, perturbed_apply, ← hU] at h2
    rw [_root_.sub_apply, conjOp_apply, ← add_sub_assoc, map_sub, h2, U.apply_symm_apply,
      add_sub_cancel_right]
  have hi : Intertwines j T j' T' U (Z - conjOp U K) :=
    intertwines_of_hasCore hT hT' hc hc' U _ (fun i => ⟨c i, hU i, h1 i⟩)
      fun i => ⟨c' i, (hU i).symm, (h1 i).symm⟩
  have h2 := hi.boundedFlow_map hT hT' hK hK'
  have hs := add_mem_symmOps (hi.mem_symmOps hT hT') (conjOp_mem_symmOps U hK')
  have h3 : Z - conjOp U K + conjOp U K' = Z' := ContinuousLinearMap.ext fun v =>
    sub_eq_zero.1 <| eq_zero_of_hasCore hT hc fun i => by
      have h4 := h' i
      rw [perturbed_apply, perturbed_apply, ← h1, ← hU, map_add, map_add, add_assoc,
        add_left_cancel_iff] at h4
      have h5 : (Z - conjOp U K + conjOp U K') (j (c i)) = Z' (j (c i)) := U.injective <| by
        rw [h4, _root_.add_apply, map_add, conjOp_apply, U.apply_symm_apply]
      rw [inner_sub_left, hs, hZ', ← inner_sub_right, h5, sub_self, inner_zero_right]
  rwa [sub_add_cancel, h3] at h2

end Core

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {S' : Type*} [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  {F : MetricBundle T.cylinder V} {F' : MetricBundle T.cylinder W} {G : MetricBundle T S}
  {G' : MetricBundle T S'} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S'}
  {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S'}

/-- **The symbol of an operator on a cylinder in the directions of the slices** is parallel. -/
theorem IsParallelSymbol.of_cylinder (h : IsParallelSymbol F F' γ)
    (hρ : IsParallel F G.cylinder ρ.toLinearEquiv.toLinearMap)
    (hσ : IsParallel F' G'.cylinder σ.toLinearEquiv.toLinearMap)
    (hβ : ∀ i p, σ (γ i.succ p) = β i (ρ p)) : IsParallelSymbol G G' β where
  turn {k y} hk i p := by
    obtain ⟨p, rfl⟩ := ρ.surjective p
    have h1 : G.turn k y (ρ p) = ρ (F.turn k (0, y) p) := hρ.turn (x := ((0 : ℝ), y)) hk p
    have h2 : G'.turn k y (σ (γ i.succ p)) = σ (F'.turn k (0, y) (γ i.succ p)) :=
      hσ.turn (x := ((0 : ℝ), y)) hk _
    rw [← hβ, h2, h.turn (x := ((0 : ℝ), y)) hk, Fin.sum_univ_succ, map_add, map_sum, h1]
    simp only [map_smul, hβ]
    exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
  form {k y} hk i j p := by
    obtain ⟨p, rfl⟩ := ρ.surjective p
    have h1 : G.form k i y (ρ p) = ρ (F.form k i.succ (0, y) p) :=
      hρ.form (x := ((0 : ℝ), y)) hk i.succ p
    have h2 : G'.form k i y (σ (γ j.succ p)) = σ (F'.form k i.succ (0, y) (γ j.succ p)) :=
      hσ.form (x := ((0 : ℝ), y)) hk i.succ _
    rw [← hβ, h2, h.form (x := ((0 : ℝ), y)) hk, Fin.sum_univ_succ, map_sub, map_add, map_sum, h1,
      T.cylinder_connection_left_zero (p := ((0 : ℝ), y)) hk, zero_smul, map_zero, zero_add, hβ]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [T.cylinder_connection_succ (p := ((0 : ℝ), y)) hk, map_smul, hβ]

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

namespace SmoothSection

/-- A smooth section over a closed manifold as a section of class `L²_1`. -/
def jet (v : SmoothSection F) : F.jets :=
  (v.isSmooth.exists_isJet (.of_compactSpace _)).choose

theorem isJet_jet (v : SmoothSection F) : F.IsJet v.jet.1 v :=
  (v.isSmooth.exists_isJet (.of_compactSpace _)).choose_spec

theorem jetValue_jet (v : SmoothSection F) : F.jetValue v.jet = toLp F v :=
  Lp.ext (v.isJet_jet.fst_ae_eq.trans v.coeFn_toLp.symm)

theorem denseRange_toLp : DenseRange (toLp F) := by
  refine (F.denseRange_jetValue.comp F.denseRange_smoothJet F.jetValue.continuous).mono ?_
  rintro _ ⟨w, rfl⟩
  have hw := MetricBundle.isJet_smoothJet w
  exact ⟨.mk F w.1 hw.isSmooth,
    Lp.ext ((mk F w.1 hw.isSmooth).coeFn_toLp.trans hw.fst_ae_eq.symm)⟩

/-- A pointwise bound for sections is one for their norms. -/
theorem norm_le_mul {v w : SmoothSection F} {C : ℝ} (h : ∀ x, ‖v x‖ ≤ C * ‖w x‖) :
    ‖v‖ ≤ C * ‖w‖ := by
  rw [← (toLp F).norm_map, ← (toLp F).norm_map w]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [v.coeFn_toLp, w.coeFn_toLp] with x h1 h2
  rw [h1, h2]
  exact h x

end SmoothSection

/-- **The smooth sections are a core.** -/
theorem hasCore_jet {L : F.jets →L[ℝ] Lp V 2 T.volume} (hL : CompactResolvent F.jetValue L) :
    HasCore F.jetValue L (SmoothSection.jet (F := F)) := fun f g h =>
  hL.exists_eq_of_forall_inner fun J => by
    refine MetricBundle.jets_induction (P := fun J => ⟪f, L J⟫ = ⟪g, F.jetValue J⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
    have h1 : J = (SmoothSection.mk F w hJ.isSmooth).jet :=
      Subtype.ext (hJ.eq (SmoothSection.mk F w hJ.isSmooth).isJet_jet)
    rw [h1]
    exact h _

variable {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D : End ℝ (SmoothSection F)}

/-- On the smooth sections the operator of Dirac type with the symbol `β` and the part `K` of order
zero is `D`. -/
def IsExtension (β : Fin n → V →L[ℝ] V) (K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume)
    (D : End ℝ (SmoothSection F)) : Prop :=
  ∀ (J : F.jets) (v : SmoothSection F), F.IsJet J.1 v → F.diracOperator β K J =ᵐ[T.volume] D v

/-- **The part of order zero exists** if the operator differs from one with a parallel symbol by a
bounded map. -/
theorem IsParallelSymbol.exists_isExtension (h : IsParallelSymbol F F β) {C : ℝ}
    (hD : ∀ v, ‖D v - h.operator v‖ ≤ C * ‖v‖) : ∃ K, IsExtension β K D := by
  let t := (SmoothSection.toLp F).toLinearMap
  obtain ⟨K, hK⟩ : ∃ K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume, ∀ v,
      K (SmoothSection.toLp F v) = SmoothSection.toLp F (D v - h.operator v) :=
    ⟨(t ∘ₗ (D - h.operator)).extendOfNorm t, LinearMap.extendOfNorm_eq SmoothSection.denseRange_toLp
      ⟨C, fun v => ((SmoothSection.toLp F).norm_map _).trans_le ((hD v).trans_eq
        (congrArg (C * ·) ((SmoothSection.toLp F).norm_map v).symm))⟩⟩
  refine ⟨K, fun J v hJ => ?_⟩
  have h1 : F.jetValue J = SmoothSection.toLp F v := Lp.ext (hJ.fst_ae_eq.trans v.coeFn_toLp.symm)
  rw [F.diracOperator_eq_add, h1, hK]
  filter_upwards [Lp.coeFn_add (F.diracOperator β 0 J) (SmoothSection.toLp F (D v - h.operator v)),
    hJ.coeFn_diracOperator β, SmoothSection.coeFn_toLp (D v - h.operator v)] with y h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, SmoothSection.coe_sub, Pi.sub_apply, h.operator_apply,
    add_sub_cancel]

namespace IsExtension

variable (h : IsExtension β K D)
include h

theorem perturbed_jet (v : SmoothSection F) :
    perturbed F.jetValue (F.diracOperator β 0) K v.jet = SmoothSection.toLp F (D v) := by
  refine Lp.ext (Filter.EventuallyEq.trans ?_ ((h v.jet v v.isJet_jet).trans
    (SmoothSection.coeFn_toLp _).symm))
  rw [F.diracOperator_eq_add]
  rfl

/-- The part of order zero of a symmetric operator is symmetric. -/
theorem mem_symmOps (hF : CompactResolvent F.jetValue (F.diracOperator β 0)) (hD : D.IsSymmetric) :
    K ∈ symmOps (Lp V 2 T.volume) := by
  refine (SmoothSection.denseRange_toLp (F := F)).induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v w => ?_
  have h1 := hF.symm v.jet w.jet
  have h2 := hD v w
  rw [← LinearIsometry.inner_map_map (SmoothSection.toLp F), ← h.perturbed_jet, perturbed_apply,
    ← LinearIsometry.inner_map_map (SmoothSection.toLp F), ← h.perturbed_jet, perturbed_apply,
    SmoothSection.jetValue_jet, SmoothSection.jetValue_jet, inner_add_left, inner_add_right] at h2
  rw [SmoothSection.jetValue_jet, SmoothSection.jetValue_jet] at h1
  exact add_left_cancel (h1 ▸ h2)

end IsExtension

end FurtherProofs.InstantonKnot

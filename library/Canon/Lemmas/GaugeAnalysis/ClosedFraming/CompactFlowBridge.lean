/-
The flow of the shifted Hessians as a flow of terms of order zero through a compact inverse.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.BracketTerm
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionInverse
import Canon.Lemmas.SpectralFlow.StretchedFamily

/-!
# Flows through a compact inverse

Let `D` invert the Hessian of `a` on the completion of the smooth pairs and let `K` extend the
difference of the Hessians of `b` and `a`. If no number in `[0, d]` is an eigenvalue at either end,
the flow of the Hessians shifted by `d` along any path from `a` to `b` is that of `1 + L D` along
the segment from `0` to `K`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.segmentFlow_eq_of_regular_path`: the flows of regular
  operators.
* `FarTopology.InstantonClosed.isSpectralFlow_shiftedHessian_segmentFlow`: the flows are equal.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (RegularOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {D K : Completion S →L[ℝ] Completion S}

/-- Where `T'` is injective, the sum through the compact inverse has no kernel. -/
theorem eigenCount_completion_eq_zero (hDs : (D : End ℝ (Completion S)).IsSymmetric)
    (hDi : Function.Injective D) (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
    {N : Completion S →L[ℝ] Completion S} (hNs : ∀ x y, ⟪N x, y⟫ = ⟪x, N y⟫) {T' : End ℝ S}
    (hT' : RegularOperator T') (hinj : Function.Injective T')
    (hN : ∀ u : S, N (u : Completion S) = (T' u : Completion S) - (T u : Completion S)) :
    SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap D
      (ContinuousLinearMap.id ℝ (Completion S) + N ∘L D)) {0} = 0 := by
  rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton,
    eigenspace_toPMap_completion hDs hDi hDT hNs hT' hN 0,
    show SpectralFlow.eigenspace (T'.toPMap ⊤) 0 = ⊥ from
      (Submodule.eq_bot_iff _).2 fun v hv => hinj (by
        rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul] at hv
        rw [map_zero]; exact hv), Submodule.map_bot, finrank_bot]

/-- **The flow of a path of regular operators** `T'` is that along the segment through the inverse,
from `T` to `Tb`, if the segments from `T` to `T' 0` and from `Tb` to `T' 1` stay regular and
injective. -/
theorem segmentFlow_eq_of_regular_path (hDc : IsCompactOperator D)
    (hDs : (D : End ℝ (Completion S)).IsSymmetric) (hDi : Function.Injective D)
    (hDT : ∀ u, D (T u : Completion S) = (u : Completion S)) (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    {L : ℝ → Completion S →L[ℝ] Completion S} (hLc : Continuous L)
    (hLs : ∀ t x y, ⟪L t x, y⟫ = ⟪x, L t y⟫) {T' : ℝ → End ℝ S}
    (hT' : ∀ t, RegularOperator (T' t))
    (hLT : ∀ t (u : S), L t (u : Completion S) = (T' t u : Completion S) - (T u : Completion S))
    {Tb : End ℝ S}
    (hK : ∀ u : S, K (u : Completion S) = (Tb u : Completion S) - (T u : Completion S))
    (ha : ∀ u ∈ Icc (0 : ℝ) 1, RegularOperator ((1 - u) • T + u • T' 0) ∧
      Function.Injective ((1 - u) • T + u • T' 0 : End ℝ S))
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, RegularOperator ((1 - u) • Tb + u • T' 1) ∧
      Function.Injective ((1 - u) • Tb + u • T' 1 : End ℝ S))
    {n : ℤ} (hn : SpectralFlow.IsSpectralFlow (fun t => (T' t).toPMap ⊤) 0 1 n) :
    SpectralFlow.segmentFlow D (fun N => ContinuousLinearMap.id ℝ (Completion S) + N ∘L D) 0 K =
      n := by
  set G : ℝ → ℝ → Completion S →L[ℝ] Completion S := fun u t =>
    ContinuousLinearMap.id ℝ (Completion S) + ((1 - u) • (t • K) + u • L t) ∘L D with hG
  have hreg : ∀ u t, SpectralFlow.CompactResolvent D (G u t) := fun u t =>
    compactResolvent_add_comp hDc hDs hDi fun x y => by
      simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hKs x y, hLs t x y]
  have hH : SpectralFlow.IsSpectralFlow
      (fun t => SpectralFlow.CompactResolvent.toPMap D (G 1 t)) 0 1 n :=
    hn.map_of_eigenspace_eq (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap
      (Completion.coe_injective _) fun t μ => by
      rw [← eigenspace_toPMap_completion hDs hDi hDT (hLs t) (hT' t) (hLT t) μ]
      simp [hG]
  have hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
      SpectralFlow.eigenCount (SpectralFlow.CompactResolvent.toPMap D (G u t)) {0} = 0 := by
    intro u hu t ht
    have hN : ∀ x y, ⟪((1 - u) • (t • K) + u • L t) x, y⟫ =
        ⟪x, ((1 - u) • (t • K) + u • L t) y⟫ := fun x y => by
      simp only [add_apply, smul_apply, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hKs x y, hLs t x y]
    rcases ht with rfl | rfl
    · refine eigenCount_completion_eq_zero hDs hDi hDT hN (ha u hu).1 (ha u hu).2 fun v => ?_
      simp only [add_apply, smul_apply, hLT, LinearMap.add_apply, LinearMap.smul_apply,
        Completion.coe_add, Completion.coe_smul]
      module
    · refine eigenCount_completion_eq_zero hDs hDi hDT hN (hb u hu).1 (hb u hu).2 fun v => ?_
      simp only [add_apply, smul_apply, hLT, hK, LinearMap.add_apply, LinearMap.smul_apply,
        Completion.coe_add, Completion.coe_smul]
      module
  have key := SpectralFlow.CompactResolvent.isSpectralFlow_of_homotopy (γ := 0) (ν := 1)
    zero_le_one LinearMap.id Function.injective_id
    (D := fun u t => SpectralFlow.CompactResolvent.toPMap D (G u t)) (G := G)
    (fun u _ t _ μ => (Submodule.map_id _).symm) (fun u _ t _ => hreg u t) (by fun_prop)
    (fun u hu t ht => (hends u hu t ht).trans (hends 0 (left_mem_Icc.2 zero_le_one) t ht).symm)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) hH
  exact SpectralFlow.segmentFlow_eq (by simpa [hG, AffineMap.lineMap_apply_module] using key)

end FarTopology.InstantonClosed.Cylinder

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- The extension of the difference of two Hessians moves continuously with the connection. -/
theorem continuous_extension_hessianEnd_sub {X : Type*} [TopologicalSpace X] {a : Form M}
    (ha : IsConnection a) {B : X → Form M} (hB : ∀ t, IsConnection (B t))
    (hc : ∀ i, Continuous fun p : X × M => B p.1 i p.2) :
    Continuous fun t => (isJetBounded_hessianEnd_sub ha P π (hB t)).extension := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hρ : 0 < ε / (2 * (C + 1)) := by positivity
  filter_upwards [eventually_forall_norm_sub_le hc t hρ] with s hs
  rw [Real.dist_eq, sub_zero, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_).trans_lt
    (half_lt_self hε)
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih u =>
    rw [sub_apply, IsJetBounded.extension_coe, IsJetBounded.extension_coe, ← Completion.coe_sub,
      Completion.norm_coe, Completion.norm_coe, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_sub_sub_cancel_right]
    refine (hC (hB t) (hB s) _ hρ hs u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

/-- The differences from the Hessian of `a` of the shifted Hessians along a path are terms of
order zero that move continuously. -/
theorem exists_shiftedTerms {a b : Form M} (ha : IsConnection a) {B : ℝ → Form M}
    (hB : IsPath a b B) (d : ℝ) :
    ∃ L : ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e), Continuous L ∧
      (∀ t x y, ⟪L t x, y⟫ = ⟪x, L t y⟫) ∧ ∀ t (u : PairFields e),
        L t (u : Completion (PairFields e)) =
          (shiftedEnd P π d (hB.2.2.1 t) u : Completion (PairFields e)) -
            (hessianEnd P π ha u : Completion (PairFields e)) := by
  refine ⟨fun t => (isJetBounded_hessianEnd_sub ha P π (hB.2.2.1 t)).extension -
      d • ContinuousLinearMap.id ℝ (Completion (PairFields e)),
    (continuous_extension_hessianEnd_sub P π ha hB.2.2.1 (continuous_of_isPath hB)).sub
      continuous_const, fun t x y => ?_, fun t u => ?_⟩
  · have hs : (hessianEnd P π (hB.2.2.1 t) - hessianEnd P π ha).IsSymmetric :=
      (solvableOperator_hessianEnd P π (hB.2.2.1 t)).isSymmetric.sub
        (solvableOperator_hessianEnd P π ha).isSymmetric
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_right,
      IsJetBounded.inner_extension _ hs x y, smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]
  · rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, IsJetBounded.extension_coe,
      shiftedEnd, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Completion.coe_sub, Completion.coe_sub, Completion.coe_smul]
    abel

/-- **The flow through a compact inverse** is the flow of the shifted Hessians. -/
theorem isSpectralFlow_shiftedHessian_segmentFlow {a b : Form M} (ha : IsConnection a)
    (hb : IsConnection b) {B : ℝ → Form M} (hB : IsPath a b B) {d : ℝ} (hd : 0 ≤ d)
    (hinja : ∀ c ∈ Icc 0 d,
      Function.Injective (hessianEnd P π ha - c • LinearMap.id : End ℝ (PairFields e)))
    (hinjb : ∀ c ∈ Icc 0 d,
      Function.Injective (hessianEnd P π hb - c • LinearMap.id : End ℝ (PairFields e)))
    {D K : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} (hDc : IsCompactOperator D)
    (hDs : (D : End ℝ (Completion (PairFields e))).IsSymmetric) (hDi : Function.Injective D)
    (hDT : ∀ u : PairFields e,
      D (hessianEnd P π ha u : Completion (PairFields e)) = (u : Completion (PairFields e)))
    (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫)
    (hK : ∀ u : PairFields e, K (u : Completion (PairFields e)) =
      (hessianEnd P π hb u : Completion (PairFields e)) -
        (hessianEnd P π ha u : Completion (PairFields e))) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π d (B t)) 0 1
      (SpectralFlow.segmentFlow D
        (fun L => ContinuousLinearMap.id ℝ (Completion (PairFields e)) + L ∘L D) 0 K) := by
  obtain ⟨L, hLc, hLs, hLT⟩ := exists_shiftedTerms P π ha hB d
  have hseg : ∀ {A A' : Form M} (hA : IsConnection A) (hA' : IsConnection A'), A' = A →
      (∀ c ∈ Icc 0 d,
        Function.Injective (hessianEnd P π hA - c • LinearMap.id : End ℝ (PairFields e))) →
      ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
        RegularOperator ((1 - u) • hessianEnd P π hA + u • shiftedEnd P π d hA') ∧
        Function.Injective ((1 - u) • hessianEnd P π hA + u • shiftedEnd P π d hA' :
          End ℝ (PairFields e)) := by
    rintro A A' hA hA' rfl hinj u hu
    rw [show (1 - u) • hessianEnd P π hA + u • shiftedEnd P π d hA' =
      hessianEnd P π hA - (u * d) • LinearMap.id by rw [shiftedEnd]; module]
    exact ⟨regularOperator_sub_smul_id (solvableOperator_hessianEnd P π hA).toRegularOperator _,
      hinj _ ⟨mul_nonneg hu.1 hd, mul_le_of_le_one_left hd hu.2⟩⟩
  obtain ⟨n, hn⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (S := PairFields e) (V := PairFields e) (T := fun t => shiftedEnd P π d (hB.2.2.1 t))
    (D := fun t => (shiftedEnd P π d (hB.2.2.1 t)).toPMap ⊤) zero_le_one LinearMap.id
    Function.injective_id (fun t _ μ => (Submodule.map_id _).symm)
    (fun t _ => regularOperator_shiftedEnd P π d (hB.2.2.1 t))
    fun t _ _ hε => (eventually_norm_shiftedEnd_sub_le P π d hB.2.2.1 (continuous_of_isPath hB)
      t hε).filter_mono nhdsWithin_le_nhds
  rw [segmentFlow_eq_of_regular_path (S := PairFields e) hDc hDs hDi hDT hKs hLc hLs
    (fun t => regularOperator_shiftedEnd P π d (hB.2.2.1 t)) hLT (Tb := hessianEnd P π hb) hK
    (fun u hu => hseg ha (hB.2.2.1 0) hB.1 hinja hu)
    (fun u hu => hseg hb (hB.2.2.1 1) hB.2.1 hinjb hu) hn]
  exact SpectralFlow.IsSpectralFlow.map_of_eigenspace_eq (S := PairFields e) (V := Pair M)
    (toPair (e := e)) (toPair_injective (e := e))
    (T := fun t => (shiftedEnd P π d (hB.2.2.1 t)).toPMap ⊤)
    (fun t μ => eigenspace_shiftedHessian P π d (hB.2.2.1 t) μ) hn

end FarTopology.InstantonClosed

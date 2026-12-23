/-
Unique continuation over orbifolds for equations which see slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Cokernel
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Equations which see slices over orbifolds

An equation of Dirac type on an orbifold may have terms on the slices of products, such as ends and
necks.  Its solutions are zero if they vanish on some slices in each component.  Elements of the
kernel of an operator are examples.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSolutionAlong.ae_eq_zero`: unique continuation.
* `FurtherProofs.Orbifold.MetricBundle.isSolutionAlong_of_map_eq_zero`: kernels.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot.MetricBundle (contMDiffOn_turn_comp)
open FurtherProofs.InstantonKnot.QuaternionBundle (sliceThrough)
open FurtherProofs.PropertyP (IsDiracSymbol coeFn_lpSmul lpSmul norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {κ : Type*}

include I in
/-- A property holds almost everywhere if it does so on each component. -/
private theorem ae_of_forall_connectedComponent [MeasurableSpace X] {μ : Measure X} {p : X → Prop}
    (h : ∀ x, ∀ᵐ y ∂μ, y ∈ connectedComponent x → p y) : ∀ᵐ y ∂μ, p y := by
  have := OrbifoldSpace.secondCountableTopology_quotient I X
  have := OrbifoldSpace.locallyConnectedSpace_quotient I X
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense X
  filter_upwards [(ae_ball_iff hs).2 fun x _ => h x] with y hy
  obtain ⟨x, hxs, hx⟩ := hsd.exists_mem_open (isOpen_connectedComponent (x := y))
    ⟨y, mem_connectedComponent⟩
  exact hy x hxs (connectedComponent_eq hx ▸ mem_connectedComponent)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}

namespace MetricBundle

/-- **Unique continuation for equations which see slices.**  It begins at some slices of a product
which meets `Ω`, in each component. -/
theorem IsSolutionAlong.ae_eq_zero [NeZero n] [I.Boundaryless] [T2Space X] {Ω : Set X}
    {t : κ → X → ℝ} {N : κ → Set X} {J : κ → Set ℝ} {f : X → V}
    {g : X → PiLp 2 fun _ : Fin n => V} (h : F.IsSolutionAlong F' γ (sliceThrough Ω t N) f g)
    (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hP : T.IsProductSystem Ω t N J)
    {U : Set X} (hU : ∀ C : Set X, IsClopen C → C.Nonempty → ∃ k, (C ∩ (Ω ∩ N k)).Nonempty ∧
      ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ U)
    (h0 : ∀ᵐ x ∂T.volume, x ∈ U → f x = 0) : ∀ᵐ x ∂T.volume, f x = 0 := by
  have := OrbifoldSpace.locallyConnectedSpace_quotient I X
  obtain ⟨Y, hY, h1⟩ := h.exists_field
  obtain ⟨c, hc⟩ := h.exists_integral_le
  have h2 (k) : ∀ K ⊆ J k, IsCompact K → ∃ C : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∫ x in N k, ‖χ (t k x) • ∑ i, γ i (g x i)‖ ^ 2 ∂T.volume ≤
        C * ∫ x in N k, ‖χ (t k x) • f x‖ ^ 2 ∂T.volume := by
    refine fun K hKJ hK => ⟨c, fun χ hχ hχK => ?_⟩
    have hk := hP.isProduct k
    obtain ⟨h2, h3, -⟩ := hk.contMDiff_indicator hχ
      (hK.of_isClosed_subset (isClosed_tsupport χ) hχK) (hχK.trans hKJ)
    have h4 := hc _ (isBoundedCutoff_of_hasCompactSupport T h2 h3) fun x y hy => by
      obtain ⟨-, l, hx, hy, hyt⟩ := hy
      by_cases hlk : l = k
      · subst hlk
        rw [indicator_of_mem hy, indicator_of_mem hx, hyt]
      · rw [indicator_of_notMem fun h0 => hlk (hP.eq_of_mem l k y hy h0),
          indicator_of_notMem fun h0 => hlk (hP.eq_of_mem l k x hx h0)]
    rwa [T.integral_norm_indicator hk.isOpen.measurableSet,
      T.integral_norm_indicator hk.isOpen.measurableSet] at h4
  refine ae_of_forall_connectedComponent (I := I) (p := fun x => f x = 0) fun x => ?_
  obtain ⟨k, hk, O, hO, hne, hOU⟩ := hU _ isClopen_connectedComponent ⟨x, mem_connectedComponent⟩
  refine h.isLocalJet.ae_eq_zero_of_isPreconnected hP hF hγ
    (fun k p => (hY k p).mono inter_subset_left)
    (h1 Ω hP.isOpen fun x => disjoint_left.2 fun y hy => hy.1) h2 (hP.isProduct k).isOpen
    (h.isLocalJet.ae_eq_zero_of_isProduct (hP.isProduct k) hF hγ (h2 k) hO hne ?_)
    isPreconnected_connectedComponent hk
  filter_upwards [h0] with y hy hyN hyO using hy (hOU ⟨hyN, hyO⟩)

variable {Y : X → V →L[ℝ] W} {S : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

omit [FiniteDimensional ℝ W] in
/-- **Kernels.**  The elements of the kernel of an operator of Dirac type solve its equation. -/
theorem isSolutionAlong_of_map_eq_zero [T2Space X] (hY : MemLp Y ∞ T.volume)
    (hY' : ∀ u, F.cover.IsSmooth u → F'.cover.IsSmooth fun y => Y (proj y) (u y))
    {Z : X → Set X} {K : F.jets} (hS : ∀ U, IsOpen U → (∀ x, Disjoint (Z x) U) →
      ∀ᵐ x ∂T.volume, x ∈ U → S (F.jetValue K) x = 0)
    (hS' : ∀ θ (hθ : T.IsBoundedCutoff θ), (∀ x, ∀ y ∈ Z x, θ y = θ x) →
      ∀ f, S (lpSmul V hθ f) = lpSmul W hθ (S f))
    (hK : F.diracOperator γ (fieldMulL T.volume Y hY + S) K = 0) :
    F.IsSolutionAlong F' γ Z (F.jetValue K) (F.jetGradient K) := by
  set B := fieldMulL T.volume Y hY + S
  have h1 : ∀ᵐ x ∂T.volume, ∑ i, γ i (F.jetGradient K x i) = -B (F.jetValue K) x := by
    rw [diracOperator_eq_add] at hK
    filter_upwards [coeFn_diracOperator_zero (γ := γ) K, Lp.coeFn_neg (B (F.jetValue K))]
      with x h2 h3
    rw [← h2, eq_neg_of_add_eq_zero_left hK, h3, Pi.neg_apply]
  refine ⟨isLocalJet_jet K, ⟨Y, contMDiffOn_turn_comp (Y := fun y => (Y (proj y) : V →ₗ[ℝ] W)) hY',
    fun U hU hZ => ?_⟩, ‖B‖ ^ 2, fun θ hθ hZ => ?_⟩
  · filter_upwards [h1, hS U hU hZ, Lp.coeFn_add (fieldMulL T.volume Y hY (F.jetValue K))
      (S (F.jetValue K)), coeFn_fieldMulL hY (F.jetValue K)] with x h2 h3 h4 h5 hx
    rw [h2, _root_.add_apply, h4, Pi.add_apply, h3 hx, h5, add_zero, neg_add_cancel]
  · have h2 : B (lpSmul V hθ (F.jetValue K)) = lpSmul W hθ (B (F.jetValue K)) := by
      rw [_root_.add_apply, _root_.add_apply, T.fieldMulL_lpSmul, hS' θ hθ hZ, map_add]
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (lpSmul V hθ (F.jetValue K))) 2
    rw [h2, mul_pow, norm_sq_eq_integral (coeFn_lpSmul hθ _),
      norm_sq_eq_integral (coeFn_lpSmul hθ _)] at h3
    refine (integral_congr_ae ?_).trans_le h3
    filter_upwards [h1] with x h4
    rw [h4, smul_neg, norm_neg]

end MetricBundle

end FurtherProofs.Orbifold

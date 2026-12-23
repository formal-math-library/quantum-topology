/-
The index of an operator on a manifold with ends changes by the spectral flow on the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative

/-!
# The index and the spectral flow on the slices of the ends

Let two operators of Dirac type over a manifold with ends have the same principal part, and let them
be `d/dt + D` and `d/dt + D'` on the ends, with symmetric operators on the slices which are bounded
below.  The difference of the indices is the sum of the spectral flows from `D` to `D'` over the
ends, with the signs of the ends.

The parts of order zero need not be local, but they commute far out with the functions of the time.
So they are known far out from the operators on the slices, up to a term which is compact on the
sections of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.IsPathBounded.mul_norm_le`: lower bounds on the slices.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.index_sub_index_eq_sum_boundedFlow`: the theorem.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FarTopology.InstantonClosed (boundedFlow perturbed smul_mem_symmOps symmOps)
open FurtherProofs.PropertyP (HalfLineL2 coeFn_halfLineToLp coeFn_lpSmul halfLineTests
  halfLineToLp lpSmul stepCutoff stepCutoff_eq_one stepCutoff_eq_zero)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- An operator is bounded below on vectors if it is on paths. -/
theorem IsPathBounded.mul_norm_le {D D' : End ℝ S} {c : ℝ} (h : IsPathBounded D D' c) (v : S) :
    c * ‖v‖ ≤ ‖D v‖ := by
  obtain ⟨φ⟩ : Nonempty (ContDiffBump (0 : ℝ)) := inferInstance
  have hφ (t : ℝ) : HasDerivAt φ (deriv φ t) t :=
    ((φ.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hφ' : Continuous (deriv φ) := (φ.contDiff (n := 1)).continuous_deriv le_rfl
  have hc : Continuous φ := φ.continuous
  have hs : HasCompactSupport φ := φ.hasCompactSupport
  have h1 (ε : ℝ) (hε : ε ≠ 0) : c ^ 2 * ∫ t, ‖φ t • v‖ ^ 2 ≤
      ∫ t in tsupport φ, ‖(ε * deriv φ t) • v + φ t • D v‖ ^ 2 := by
    have hd (t : ℝ) : HasDerivAt (fun t => φ (ε * t) • v) ((ε * deriv φ (ε * t)) • v) t := by
      refine HasDerivAt.smul_const ?_ v
      rw [mul_comm]
      exact (hφ _).comp t (hasDerivAt_const_mul ε)
    have hc' (w : S) : Continuous fun t => φ (ε * t) • w :=
      (hc.comp (continuous_const_mul ε)).smul continuous_const
    have h2 := h.mul_integral_norm_sq_le hd (by fun_prop) (by simpa only [map_smul] using hc' (D v))
      (by simpa only [map_smul] using hc' (D' v))
      (.smul_right (hs.comp_homeomorph (Homeomorph.mulLeft₀ ε hε)))
    simp only [map_smul] at h2
    rw [Measure.integral_comp_mul_left (fun t => ‖φ t • v‖ ^ 2) ε,
      Measure.integral_comp_mul_left (fun t => ‖(ε * deriv φ t) • v + φ t • D v‖ ^ 2) ε,
      smul_eq_mul, smul_eq_mul, mul_left_comm] at h2
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_]
    · exact le_of_mul_le_mul_left h2 (abs_pos.2 (inv_ne_zero hε))
    · have h3 : deriv φ t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h4 => ht (tsupport_deriv_subset h4)
      rw [h3, image_eq_zero_of_notMem_tsupport ht]
      simp
  have h2 : Continuous fun ε : ℝ =>
      ∫ t in tsupport φ, ‖(ε * deriv φ t) • v + φ t • D v‖ ^ 2 :=
    continuous_parametric_integral_of_continuous (by fun_prop) hs.isCompact
  have h3 := ge_of_tendsto ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    simp [image_eq_zero_of_notMem_tsupport ht]] at h3
  simp only [zero_mul, zero_smul, zero_add, norm_smul, mul_pow, integral_mul_const] at h3
  have h4 : 0 < ∫ t, ‖φ t‖ ^ 2 := (hc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hs.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp)) (fun t => by positivity) (x := 0) (by
      simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)])
  rw [mul_left_comm] at h3
  exact le_of_sq_le_sq ((mul_pow _ _ 2).trans_le (le_of_mul_le_mul_left h3 h4)) (norm_nonneg _)

/-- The flow of the operators with a sign. -/
private theorem boundedFlow_smul {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace X] [CompleteSpace 𝓗]
    {j A : X →L[ℝ] 𝓗} (hA : SpectralFlow.CompactResolvent j A) {K K' : 𝓗 →L[ℝ] 𝓗}
    (hK : K ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗) (hinj : Function.Injective (perturbed j A K))
    (hinj' : Function.Injective (perturbed j A K')) {s : ℝ} (hs : s * s = 1) :
    (boundedFlow j (s • A) (s • K) (s • K') : ℝ) = s * boundedFlow j A K K' := by
  obtain rfl | rfl := mul_self_eq_one_iff.1 hs
  · rw [one_smul, one_smul, one_smul, one_mul]
  · rw [neg_one_smul, neg_one_smul, neg_one_smul, MonopoleKnot.boundedFlow_neg hA hK hK' (by
      rw [SpectralFlow.CompactResolvent.eigenCount_singleton_zero hA.injective hinj,
        SpectralFlow.CompactResolvent.eigenCount_singleton_zero hA.injective hinj']), Int.cast_neg,
      neg_one_mul]

/-- Operators without kernel have none with a sign. -/
private theorem injective_smul {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j A : X →L[ℝ] 𝓗} {K : 𝓗 →L[ℝ] 𝓗}
    (h : Function.Injective (perturbed j A K)) {s : ℝ} (hs : s * s = 1) :
    Function.Injective (perturbed j (s • A) (s • K)) := by
  have h1 : perturbed j (s • A) (s • K) = s • perturbed j A K :=
    ContinuousLinearMap.ext fun a => (smul_add s (A a) (K (j a))).symm
  rw [h1]
  exact (smul_right_injective 𝓗 fun h0 => by simp [h0] at hs).comp h

end Abstract

section Extends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [I.Boundaryless] {n : ℕ}
  {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D : End ℝ (SmoothSection F)} (h : IsExtension β K D)
include h

/-- The operator is injective if it is bounded below on the smooth sections. -/
theorem IsExtension.injective {c : ℝ} (hc : 0 < c) (hD : ∀ v, c * ‖v‖ ≤ ‖D v‖) :
    Function.Injective (perturbed F.jetValue (F.diracOperator β 0) K) := by
  have h1 (a : F.jets) : c * ‖F.jetValue a‖ ≤ ‖F.diracOperator β K a‖ := by
    refine MetricBundle.jets_induction
      (P := fun a => c * ‖F.jetValue a‖ ≤ ‖F.diracOperator β K a‖)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun a u _ ha => ?_) a
    set v := SmoothSection.mk F u ha.isSmooth
    have h2 {f : Lp V 2 T.volume} {w : SmoothSection F} (hf : f =ᵐ[T.volume] w) : ‖f‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PropertyP.norm_sq_eq_integral hf,
        ← real_inner_self_eq_norm_sq, SmoothSection.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [h2 (h a v ha), h2 (f := F.jetValue a) (w := v) ha.fst_ae_eq]
    exact hD v
  refine (injective_iff_map_eq_zero _).2 fun a ha => F.injective_jetValue ?_
  have h2 := h1 a
  rw [(F.diracOperator_eq_add a).trans ha, norm_zero] at h2
  rw [map_zero, ← norm_le_zero_iff]
  exact nonpos_of_mul_nonpos_right h2 hc

end Extends

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : MetricBundle T V} {F' : MetricBundle T W} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {D D' : ∀ k, End ℝ (SmoothSection (F₁ k))} {R c : ℝ} {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S}
  {B B' : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

section Far

variable [BoundarylessManifold I M] [T2Space M] [Finite κ] (h : IsEndSystem τ Φ)
  (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
  (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
  (hL : IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B)) (hR : 0 < R)
  {K : ∀ k, Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
  (hK : ∀ k, IsExtension β (K k) (D k))
include h hF hσ hβ hσβ hL hR hK

/-- The part of order zero on products with support far out. -/
private theorem ae_eq_product (k : κ) {a : (F₁ k).jets} {v : SmoothSection (F₁ k)}
    (ha : (F₁ k).IsJet a.1 v) (f : halfLineTests) (hf : tsupport f.1 ⊆ Ioi R) :
    ∀ᵐ x ∂T.volume, R < τ x →
      B ((Φ k).product ρ ((F₁ k).jetValue a) (halfLineToLp f)) x =
        (Φ k).product ((Φ k).turn σ) (((Φ k).sign • K k) ((F₁ k).jetValue a))
          (halfLineToLp f) x := by
  obtain ⟨J, u, hJ, huc, hus, huU, hval⟩ := (hF k).exists_isJet_product ha f
  have hsu : tsupport u ⊆ {x | R < τ x} := fun x hx =>
    (hf (hus x hx).2).trans_eq ((Φ k).coord_fst (h.apply_map k) (hus x hx).1)
  have hL₀ : IsEndOperator τ Φ (fun k => (hβ k).operator) R ρ σ (F.diracOperator γ 0) := by
    refine isEndOperator_diracOperator h hR hF hσ (fun k _ _ => 0) (fun k v y => ?_)
      fun J u _ _ _ k _ => ?_
    · rw [add_zero, (hβ k).operator_apply]
      simp only [hσβ, ρ.apply_symm_apply]
    · filter_upwards [(Φ k).isIdentification.ae_comp (Lp.coeFn_zero W 2 T.volume)] with p h1 hp
      have hp' := ((Φ k).mem_source_map p).2 (hR.trans hp)
      rw [MetricFrame.End.pull_apply _ hp']
      exact (congrArg σ (h1 hp')).trans (map_zero σ)
  have h0 (l : κ) (p : ℝ × (Φ l).Slice) (hp : p ∈ (Φ l).map.source)
      (hpR : (Φ l).sign * p.1 ≤ R) : u ((Φ l).map p) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx => (hsu hx).not_ge ((h.apply_map l p hp).trans_le hpR)
  have hv (l : κ) := (hF l).isSmooth_pull hJ.isSmooth hR (h0 l)
  have hB : F.diracOperator γ B J =ᵐ[T.volume] fun x => F.diracOperator γ 0 J x +
      B ((Φ k).product ρ ((F₁ k).jetValue a) (halfLineToLp f)) x := by
    rw [F.diracOperator_eq_add, hval]
    exact Lp.coeFn_add _ _
  have hK' : ((Φ k).sign • K k) ((F₁ k).jetValue a) =ᵐ[(Φ k).frame.volume]
      fun y => (Φ k).sign • (D k v y - (hβ k).operator v y) := by
    filter_upwards [Lp.coeFn_smul (Φ k).sign (K k ((F₁ k).jetValue a)), hK k a v ha,
      ha.coeFn_diracOperator β, Lp.coeFn_add ((F₁ k).diracOperator β 0 a) (K k ((F₁ k).jetValue a))]
      with y h1 h2 h3 h4
    rw [(F₁ k).diracOperator_eq_add, h4, Pi.add_apply, h3, ← (hβ k).operator_apply] at h2
    rw [← h2, add_sub_cancel_left]
    exact h1
  have h1 (l : κ) : ∀ᵐ x ∂T.volume, x ∈ (Φ l).map.target → R < τ x →
      B ((Φ k).product ρ ((F₁ k).jetValue a) (halfLineToLp f)) x =
        (Φ k).product ((Φ k).turn σ) (((Φ k).sign • K k) ((F₁ k).jetValue a))
          (halfLineToLp f) x := by
    refine (Φ l).ae_of_comp ?_
    filter_upwards [hL J u hJ huc hsu l (hv l), hL₀ J u hJ huc hsu l (hv l),
      (Φ l).isIdentification.ae_comp hB, (Φ l).isIdentification.ae_comp
        ((Φ k).coeFn_product ((Φ k).turn σ) hK' (coeFn_halfLineToLp f))]
      with p h1 h2 h3 h4 hp hpR
    rw [h.apply_map l p hp] at hpR
    specialize h1 hpR
    specialize h2 hpR
    rw [MetricFrame.End.pull_apply _ hp] at h1 h2
    rw [h3 hp, map_add, h2, add_assoc, add_right_inj] at h1
    rw [h4 hp]
    refine σ.injective (add_left_cancel (h1.trans ?_))
    rcases eq_or_ne l k with rfl | hl
    · have h5 : (hv l).path p.1 = f.1 ((Φ l).sign * p.1) • v :=
        DFunLike.ext _ _ fun y => huU (p.1, y)
      have h6 (q : S) : σ (((Φ l).turn σ).symm ((Φ l).sign • q)) = q := by
        show σ (σ.symm ((Φ l).sign • (Φ l).sign • q)) = q
        rw [σ.apply_symm_apply, smul_smul, (Φ l).sign_mul_self, one_smul]
      rw [h5, indicator_of_mem ((Φ l).map.map_source hp), MetricFrame.End.coord,
        (Φ l).map.left_inv hp, map_smul, map_smul, map_smul, h6, SmoothSection.coe_smul,
        SmoothSection.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_sub, add_sub_cancel]
    · have h5 {x : M} (hx : x ∈ (Φ l).map.target) : x ∉ (Φ k).map.target :=
        disjoint_left.1 (h.disjoint hl) hx
      have h6 : (hv l).path p.1 = 0 := DFunLike.ext _ _ fun y => by
        refine (congrArg ρ ?_).trans (map_zero ρ)
        exact indicator_apply_eq_zero.2 fun hy => image_eq_zero_of_notMem_tsupport (f := u)
          fun hy' => h5 ((Φ l).map.map_source hy) (hus _ hy').1
      rw [h6, map_zero, map_zero, indicator_of_notMem (h5 ((Φ l).map.map_source hp)), map_zero,
        add_zero]
  filter_upwards [ae_all_iff.2 h1] with x hx hxR
  obtain ⟨l, hl⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hR.trans hxR : x ∈ ⋃ l, (Φ l).map.target)
  exact hx l hl hxR

variable [FiniteDimensional ℝ W]

variable {C : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} (hCK : ∀ k v f, C ((Φ k).product ρ v f) =
  (Φ k).product ((Φ k).turn σ) (((Φ k).sign • K k) v) f)
include hCK

/-- The part of order zero on products which are cut off. -/
private theorem lpSmul_sub_lpSmul_product {r : ℝ} (hr : R < r)
    (hψ : IsBoundedCutoff T.frame fun x => 1 - stepCutoff r (τ x)) (k : κ)
    (v : Lp S 2 (Φ k).frame.volume) (f : HalfLineL2) :
    lpSmul W hψ ((B - C) (lpSmul V hψ ((Φ k).product ρ v f))) = 0 := by
  have hψ0 (t : ℝ) (ht : t ≤ r) : 1 - stepCutoff r t = 0 :=
    sub_eq_zero.2 (stepCutoff_eq_one ht).symm
  have hb := (Φ k).isProductMap_product ρ (V := V)
  have hc : Continuous fun u => lpSmul W hψ ((B - C) (lpSmul V hψ u)) := by fun_prop
  refine PropertyP.denseRange_halfLineToLp.induction_on f
    (isClosed_eq (hc.comp (hb.continuous_right v)) continuous_const) fun f => ?_
  refine ((F₁ k).denseRange_jetValue.comp (F₁ k).denseRange_smoothJet
    (F₁ k).jetValue.continuous).induction_on v
    (isClosed_eq (hc.comp (hb.continuous_left _)) continuous_const) fun a => ?_
  have ha := MetricBundle.isJet_smoothJet a
  have hg : (fun t => (1 - stepCutoff r t) * f.1 t) ∈ halfLineTests :=
    ⟨(contDiff_const.sub (PropertyP.contDiff_stepCutoff r)).mul f.2.1, f.2.2.1.mul_left,
      tsupport_mul_subset_right.trans f.2.2.2⟩
  have hgs : tsupport (fun t => (1 - stepCutoff r t) * f.1 t) ⊆ Ioi R :=
    (closure_minimal (fun t (ht : (1 - stepCutoff r t) * f.1 t ≠ 0) => not_lt.1
      fun h0 => ht (by rw [hψ0 t h0.le, zero_mul])) isClosed_Ici : _ ⊆ Ici r).trans
        fun t => hr.trans_le
  have h1 := (Φ k).lpSmul_product (V := V) ρ (h.apply_map k) hψ (f := halfLineToLp f)
    (g := halfLineToLp ⟨_, hg⟩) (by
      filter_upwards [coeFn_halfLineToLp f, coeFn_halfLineToLp ⟨_, hg⟩] with t h1 h2 _
      rw [h1, h2]) ((F₁ k).jetValue ((F₁ k).smoothJet a))
  have h2 := ae_eq_product h hF hσ hβ hσβ hL hR hK k (v := .mk _ _ ha.isSmooth) ha ⟨_, hg⟩ hgs
  rw [← hCK] at h2
  refine (congrArg (fun z => lpSmul W hψ ((B - C) z)) h1).trans ?_
  generalize (Φ k).product ρ ((F₁ k).jetValue ((F₁ k).smoothJet a)) (halfLineToLp ⟨_, hg⟩) = p
    at h2 ⊢
  refine Lp.ext ?_
  filter_upwards [h2, Lp.coeFn_zero W 2 T.volume, coeFn_lpSmul hψ ((B - C) p),
    Lp.coeFn_sub (B p) (C p)] with x h1 h2 h3 h4
  rw [h2, h3]
  rcases le_or_gt (τ x) r with hx | hx
  · rw [hψ0 _ hx, zero_smul]
    rfl
  · exact (congrArg _ (h4.trans (sub_eq_zero.2 (h1 (hr.trans hx))))).trans (smul_zero _)

variable (hB : PropertyP.IsLayered τ B) (hC : PropertyP.IsLayered τ C)
include hB hC

/-- **The part of order zero is given far out by the operators on the slices.** -/
private theorem exists_forall_apply_eq :
    ∃ R', ∀ f : Lp V 2 T.volume, (∀ᵐ x ∂T.volume, τ x ≤ R' → f x = 0) → B f = C f := by
  obtain ⟨R₁, hR₁⟩ := hB
  obtain ⟨R₂, hR₂⟩ := hC
  set r := max (R + 1) (max R₁ R₂)
  have hr : R < r := (lt_add_one R).trans_le (le_max_left _ _)
  have hψ := h.isExhaustion.isBoundedCutoff_one_sub_step r
  have hψ0 (t : ℝ) (ht : t ≤ r) : 1 - stepCutoff r t = 0 :=
    sub_eq_zero.2 (stepCutoff_eq_one ht).symm
  have h1 := lpSmul_sub_lpSmul_product h hF hσ hβ hσβ hL hR hK hCK hr hψ
  set A := B - C
  have hA (f : Lp V 2 T.volume) : A (lpSmul V hψ f) = lpSmul W hψ (A f) := by
    refine Eq.trans ?_ (map_sub (lpSmul W hψ) (B f) (C f)).symm
    rw [← hR₁ _ hψ fun t ht => hψ0 t (ht.trans ((le_max_left _ _).trans (le_max_right _ _))),
      ← hR₂ _ hψ fun t ht => hψ0 t (ht.trans ((le_max_right _ _).trans (le_max_right _ _)))]
    rfl
  have h2 (z : Lp W 2 T.volume) :
      lpSmul V hψ (ContinuousLinearMap.adjoint A (lpSmul W hψ z)) = 0 := by
    have h3 (k : κ) := (Φ k).ae_eq_zero_of_inner_product ρ (z := lpSmul V hψ
      (ContinuousLinearMap.adjoint A (lpSmul W hψ z))) fun v f => by
        rw [← PropertyP.inner_lpSmul, ContinuousLinearMap.adjoint_inner_right,
          ← PropertyP.inner_lpSmul, h1, inner_zero_left]
    refine Lp.ext ?_
    filter_upwards [ae_all_iff.2 h3, Lp.coeFn_zero V 2 T.volume, coeFn_lpSmul hψ
      (ContinuousLinearMap.adjoint A (lpSmul W hψ z))] with x h3 h4 h5
    rw [h4]
    rcases le_or_gt (τ x) r with hx | hx
    · rw [h5, hψ0 _ hx, zero_smul]
      rfl
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ (hR.trans hr).trans hx :
        x ∈ ⋃ k, (Φ k).map.target)
      exact h3 k hk
  refine ⟨r + 1, fun f hf => sub_eq_zero.1
    (inner_self_eq_zero (𝕜 := ℝ).1 (?_ : ⟪A f, A f⟫ = 0))⟩
  have hf' : lpSmul V hψ f = f := Lp.ext <| by
    filter_upwards [coeFn_lpSmul hψ f, hf] with x h1 h2
    rw [h1]
    rcases le_total (τ x) (r + 1) with hx | hx
    · rw [h2 hx, smul_zero]
    · rw [stepCutoff_eq_zero hx, sub_zero, one_smul]
  have h3 : A f = lpSmul W hψ (A f) := (congrArg A hf').symm.trans (hA f)
  calc ⟪A f, A f⟫ = ⟪lpSmul W hψ (A f), A (lpSmul V hψ f)⟫ := by rw [← h3, hf']
    _ = ⟪lpSmul V hψ (ContinuousLinearMap.adjoint A (lpSmul W hψ (A f))), f⟫ :=
      ((PropertyP.inner_lpSmul hψ _ _).trans (ContinuousLinearMap.adjoint_inner_left A _ _)).symm
    _ = 0 := by rw [h2, inner_zero_left]

/-- **The index is determined by the operators on the slices.** -/
private theorem index_eq [SigmaCompactSpace M] (hfred : IsFredholm (F.diracOperator γ C)) :
    (F.diracOperator γ B).toLinearMap.index = (F.diracOperator γ C).toLinearMap.index := by
  obtain ⟨R', hR'⟩ := exists_forall_apply_eq h hF hσ hβ hσβ hL hR hK hCK hB hC
  have h1 : IsCompactOperator ((B - C) ∘L F.jetValue) :=
    F.isCompactOperator_comp_jetValue h.contMDiff h.isCompact_le fun ε hε => ⟨R', fun f hf => by
      rw [_root_.sub_apply, hR' f hf, sub_self, norm_zero]
      positivity⟩
  have h2 := F.diracOperator_add (γ := γ) C (B - C)
  rw [add_sub_cancel] at h2
  rw [h2]
  exact (FloerAnalysis.isFredholm_add_compact hfred h1).2

end Far

variable [FiniteDimensional ℝ W]

/-- The operators on the slices as operators on the manifold. -/
private theorem exists_index_eq [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    [Fintype κ] (hγ : IsParallelSymbol F F' γ) (hγ' : PropertyP.IsDiracSymbol γ)
    (h : IsEndSystem τ Φ) (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ)
    (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hB : PropertyP.IsLayered τ B) (hL : IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B))
    (hR : 0 < R) {K : ∀ k, Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
    (hK : ∀ k, IsExtension β (K k) (D k)) (hKs : ∀ k, K k ∈ symmOps (Lp S 2 (Φ k).frame.volume))
    (hi : ∀ k, Function.Injective (perturbed (F₁ k).jetValue ((F₁ k).diracOperator β 0) (K k))) :
    ∃ C : κ → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, (∀ k, PropertyP.IsSliceOperator
      ((Φ k).product ρ) ((Φ k).product ((Φ k).turn σ)) ((Φ k).sign • K k) (C k)) ∧
      (F.diracOperator γ B).toLinearMap.index =
        (F.diracOperator γ (∑ k, C k)).toLinearMap.index := by
  choose C hC using fun k => PropertyP.exists_isSliceOperator ((Φ k).isProductMap_product ρ)
    ((Φ k).isProductMap_product ((Φ k).turn σ)) (smul_mem_symmOps (hKs k) (Φ k).sign)
  exact ⟨C, hC, index_eq h hF hσ hβ hσβ hL hR hK (h.sum_apply_product hC) hB (h.isLayered_sum hC)
    (hγ.isFredholm_sum hγ' h hF hF' hσ hβ hσβ hC fun k =>
      injective_smul (hi k) (Φ k).sign_mul_self)⟩

/-- **The index and the spectral flow on the slices of the ends.** -/
theorem IsParallelSymbol.index_sub_index_eq_sum_boundedFlow [BoundarylessManifold I M]
    [SigmaCompactSpace M] [T2Space M] [Fintype κ] (hγ : IsParallelSymbol F F' γ)
    (hγ' : PropertyP.IsDiracSymbol γ) (h : IsEndSystem τ Φ)
    (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hF' : ∀ k, (Φ k).IsSliceBundle F' (F₁ k) σ)
    (hσ : ∀ p, σ (γ 0 p) = ρ p) (hβ : ∀ k, IsParallelSymbol (F₁ k) (F₁ k) β)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p))
    (hB : PropertyP.IsLayered τ B) (hB' : PropertyP.IsLayered τ B')
    (hL : IsEndOperator τ Φ D R ρ σ (F.diracOperator γ B))
    (hL' : IsEndOperator τ Φ D' R ρ σ (F.diracOperator γ B')) (hR : 0 < R)
    (hD : ∀ k, IsSliceOperator (D k) (D k) c) (hD' : ∀ k, IsSliceOperator (D' k) (D' k) c)
    (hc : 0 < c) {K K' : ∀ k, Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
    (hK : ∀ k, IsExtension β (K k) (D k)) (hK' : ∀ k, IsExtension β (K' k) (D' k)) :
    (((F.diracOperator γ B').toLinearMap.index - (F.diracOperator γ B).toLinearMap.index : ℤ) : ℝ) =
      ∑ k, (Φ k).sign *
        boundedFlow (F₁ k).jetValue ((F₁ k).diracOperator β 0) (K k) (K' k) := by
  have hs := inner_sliceSymbol hγ' hσ hσβ
  have hcr (k : κ) := (hβ k).compactResolvent (isDiracSymbol_of_skew hs
    (sliceSymbol_sliceSymbol hγ' hσ hσβ)) hs (B := 0) fun f g => by simp
  have hKs (k : κ) := (hK k).mem_symmOps (hcr k) (hD k).inner_eq
  have hKs' (k : κ) := (hK' k).mem_symmOps (hcr k) (hD' k).inner_eq
  have hi (k : κ) := (hK k).injective hc (hD k).toIsPathBounded.mul_norm_le
  have hi' (k : κ) := (hK' k).injective hc (hD' k).toIsPathBounded.mul_norm_le
  obtain ⟨C, hC, h1⟩ := exists_index_eq hγ hγ' h hF hF' hσ hβ hσβ hB hL hR hK hKs hi
  obtain ⟨C', hC', h1'⟩ := exists_index_eq hγ hγ' h hF hF' hσ hβ hσβ hB' hL' hR hK' hKs' hi'
  rw [h1, h1', hγ.index_sum_sub_index_sum hγ' h hF hF' hσ hβ hσβ hC hC'
    (fun k => injective_smul (hi k) (Φ k).sign_mul_self)
    (fun k => injective_smul (hi' k) (Φ k).sign_mul_self), Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ =>
    boundedFlow_smul (hcr k) (hKs k) (hKs' k) (hi k) (hi' k) (Φ k).sign_mul_self

end FurtherProofs.InstantonKnot

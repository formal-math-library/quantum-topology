/-
Operators of Dirac type on the ends of an orbifold in terms of products of functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndWeight
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndProduct
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Layered
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# Operators of Dirac type on products over the ends

An operator of Dirac type without part of order zero takes a section `f(t) v(y)` over an end to
`f'(t) v(y) + f(t) (D v)(y)`, up to the sign of the end, with an operator `D` on the slice.  In the
weak sense it is `d/dt + D`.  Operators `K` on the slices of all ends give an operator on the
sections over the orbifold, which can be added.  The sum is bounded below far out if the operators
`D + K` have no kernel.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.isEndOperator_product`: the operator on an end.
* `FurtherProofs.Orbifold.IsEndSystem.isEndOperator_add_sum`: terms given by operators on the
  slices.
* `FurtherProofs.Orbifold.IsEndSystem.exists_norm_le`: the lower bound far out.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (perturbed)
open FurtherProofs.PropertyP (HalfLineL2 halfLineDeriv halfLineTests halfLineToLp)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (inner_sliceSymbol isDiracSymbol_of_skew sliceSymbol_sliceSymbol)

/-- A term which is an operator on each slice is added. -/
private theorem isEndOperator_add {Z 𝓗 𝓔 𝓕 𝓖 : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]
    [NormedAddCommGroup 𝓕] [InnerProductSpace ℝ 𝓕] [NormedAddCommGroup 𝓖] [InnerProductSpace ℝ 𝓖]
    {b : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓕} {b' : 𝓗 →ₗ[ℝ] HalfLineL2 →ₗ[ℝ] 𝓖} {j A : Z →L[ℝ] 𝓗}
    {i : 𝓔 →L[ℝ] 𝓕} {D : 𝓔 →L[ℝ] 𝓖} {K : 𝓗 →L[ℝ] 𝓗} {B : 𝓕 →L[ℝ] 𝓖}
    (hD : PropertyP.IsEndOperator b b' j A i D)
    (hB : ∀ v f u, ⟪b' v f, B u⟫ = ⟪b (K v) f, u⟫) :
    PropertyP.IsEndOperator b b' j (perturbed j A K) i (D + B ∘L i) := fun a g u => by
  show ⟪_, D u + B (i u)⟫ = ⟪b (A a + K (j a)) _ - _, _⟫
  rw [inner_add_right, hD, hB, map_add, LinearMap.add_apply, ← inner_add_left]
  congr 1
  abel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless]
  {n : ℕ} {T : MetricFrame I X (n + 1)} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

section Single

variable [FiniteDimensional ℝ S] {e : T.End J} {F₁ : MetricBundle e.frame S} {ρ : V ≃ₗᵢ[ℝ] S}
  {σ : W ≃ₗᵢ[ℝ] S} {γ : Fin (n + 1) → V →L[ℝ] W} {β : Fin n → S →L[ℝ] S}

omit [I.Boundaryless] in
/-- The operator on the slice, with the sign of the end. -/
theorem compactResolvent_sign_smul (hγ : PropertyP.IsDiracSymbol γ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p)) (hβ : IsParallelSymbol F₁ F₁ β) :
    SpectralFlow.CompactResolvent F₁.jetValue (e.sign • F₁.diracOperator β 0) := by
  have hs := inner_sliceSymbol hγ hσ hσβ
  have h1 := hβ.compactResolvent (isDiracSymbol_of_skew hs (sliceSymbol_sliceSymbol hγ hσ hσβ)) hs
    (B := 0) fun f g => by simp
  obtain h2 | h2 := mul_self_eq_one_iff.1 e.sign_mul_self
  · rwa [h2, one_smul]
  · have h3 : (-1 : ℝ) • F₁.diracOperator β 0 = -F₁.diracOperator β 0 :=
      ContinuousLinearMap.ext fun a => neg_one_smul ℝ (F₁.diracOperator β 0 a)
    rw [h2, h3]
    exact PropertyP.compactResolvent_neg h1

variable [FiniteDimensional ℝ V] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {F : MetricBundle T V}

/-- The operator without terms of order zero on products. -/
theorem exists_diracOperator_product (hF : e.IsSliceBundle F F₁ ρ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p)) {a : F₁.jets} {v : e.Slice → S}
    (ha : F₁.IsJet a.1 v) (h : halfLineTests) :
    ∃ K : F.jets, F.jetValue K = e.product ρ (F₁.jetValue a) (halfLineToLp h) ∧
      F.diracOperator γ 0 K =
        e.product (e.turn σ) (F₁.jetValue a) (halfLineToLp (halfLineDeriv h)) +
          e.product (e.turn σ) ((e.sign • F₁.diracOperator β 0) a) (halfLineToLp h) := by
  obtain ⟨K, u, hK, huc, hus, huU, hval⟩ := hF.exists_isJet_product ha h
  refine ⟨K, hval, Lp.ext ?_⟩
  obtain ⟨δ, hδ, hδh⟩ := h.2.2.1.isCompact.exists_forall_le' continuousOn_id (a := 0) h.2.2.2
  have h0 (p : ℝ × e.Slice) (hp : p ∈ e.map.source) (hpδ : e.sign * p.1 ≤ δ / 2) :
      u (e.map p) = 0 := image_eq_zero_of_notMem_tsupport fun hp' => by
    have h1 := hδh _ (hus _ hp').2
    rw [MetricFrame.End.coord, e.map.left_inv hp, id] at h1
    linarith
  have hUe : (fun p => ρ (e.pull u p)) = fun p => h.1 (e.sign * p.1) • v p.2 := funext huU
  have hU : F₁.cylinder.IsSmooth fun p => h.1 (e.sign * p.1) • v p.2 :=
    hUe ▸ hF.isSmooth_pull hK.isSmooth (half_pos hδ) h0
  have hd (p : ℝ × e.Slice) (hp : p ∈ e.map.source) (i : Fin (n + 1)) :
      ρ (F.deriv i u (e.map p)) =
        F₁.cylinder.deriv i (fun p => h.1 (e.sign * p.1) • v p.2) p := by
    rw [← hUe, hF.deriv_pull hK.isSmooth (half_pos hδ) h0, MetricFrame.End.pull_apply _ hp]
  have hd0 (p : ℝ × e.Slice) : F₁.cylinder.deriv 0 (fun p => h.1 (e.sign * p.1) • v p.2) p =
      (deriv h.1 (e.sign * p.1) * e.sign) • v p.2 := by
    have h1 : HasDerivAt (fun t => h.1 (e.sign * t)) (deriv h.1 (e.sign * p.1) * e.sign) p.1 :=
      ((h.2.1.differentiable (by simp)) _).hasDerivAt.comp p.1 (hasDerivAt_const_mul e.sign)
    exact (MetricBundle.hasDerivAt_cylinder (hU.isDiffAt p)).unique (h1.smul_const (v p.2))
  have hd1 (p : ℝ × e.Slice) (i : Fin n) :
      F₁.cylinder.deriv i.succ (fun p => h.1 (e.sign * p.1) • v p.2) p =
        h.1 (e.sign * p.1) • F₁.deriv i v p.2 := by
    rw [MetricBundle.cylinder_deriv_succ (hU.isDiffAt p)]
    exact MetricBundle.deriv_const_smul (ha.isSmooth.isDiffAt p.2) (h.1 (e.sign * p.1))
  have h1 : (e.sign • F₁.diracOperator β 0) a =ᵐ[e.frame.volume]
      fun y => e.sign • ∑ i, β i (F₁.deriv i v y) := by
    filter_upwards [Lp.coeFn_smul e.sign (F₁.diracOperator β 0 a), ha.coeFn_diracOperator β]
      with y h1 h2
    exact h1.trans (congrArg (e.sign • ·) h2)
  filter_upwards [hK.coeFn_diracOperator γ,
    e.coeFn_product (e.turn σ) ha.fst_ae_eq (PropertyP.coeFn_halfLineToLp (halfLineDeriv h)),
    e.coeFn_product (e.turn σ) h1 (PropertyP.coeFn_halfLineToLp h),
    Lp.coeFn_add (e.product (e.turn σ) (F₁.jetValue a) (halfLineToLp (halfLineDeriv h)))
      (e.product (e.turn σ) ((e.sign • F₁.diracOperator β 0) a) (halfLineToLp h))]
    with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) h2 h3).symm
  by_cases hx : x ∈ e.map.target
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    have hx' := e.map.map_target hx
    have hd' (i : Fin (n + 1)) := hd (e.map.symm x) hx' i
    rw [e.map.right_inv hx] at hd'
    refine (e.turn σ).injective ?_
    rw [map_add, map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, MetricFrame.End.turn_apply, map_sum, Fin.sum_univ_succ,
      hσ, hd', hd0]
    simp only [hσβ, hd', hd1, map_smul, ← Finset.smul_sum]
    rw [smul_add, smul_smul, mul_comm _ e.sign, e.sign_mul_sign_mul, smul_comm]
    rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i fun hx' => hx (hus x hx').1, map_zero]

/-- **The operator without terms of order zero on an end**, and its formal adjoint. -/
theorem IsParallelSymbol.isEndOperator_product [FiniteDimensional ℝ W] {F' : MetricBundle T W}
    (hγ : IsParallelSymbol F F' γ) (hγ' : PropertyP.IsDiracSymbol γ)
    (hF : e.IsSliceBundle F F₁ ρ) (hF' : e.IsSliceBundle F' F₁ σ) (hσ : ∀ p, σ (γ 0 p) = ρ p)
    (hβ : IsParallelSymbol F₁ F₁ β) (hσβ : ∀ i p, σ (γ i.succ p) = β i (ρ p)) :
    PropertyP.IsEndOperator (e.product ρ) (e.product (e.turn σ)) F₁.jetValue
        (e.sign • F₁.diracOperator β 0) F.jetValue (F.diracOperator γ 0) ∧
      PropertyP.IsEndOperator (e.product (e.turn σ)) (e.product ρ) F₁.jetValue
        (-(e.sign • F₁.diracOperator β 0)) F'.jetValue (-F'.formalAdjoint γ 0) := by
  refine PropertyP.isEndOperator_of_products (compactResolvent_sign_smul hγ' hσ hσβ hβ)
    (e.isProductMap_product ρ) (e.isProductMap_product _) F₁.denseRange_smoothJet
    hγ.inner_diracOperator ?_ ?_
  · rintro _ ⟨a, rfl⟩ h
    exact exists_diracOperator_product hF hσ hσβ (MetricBundle.isJet_smoothJet a) h
  · rintro _ ⟨a, rfl⟩ h
    obtain ⟨K, u, hK, -, hus, -, hval⟩ :=
      hF'.turn.exists_isJet_product (MetricBundle.isJet_smoothJet a) h
    refine ⟨K, hval, fun z hz => ?_⟩
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    rw [MetricBundle.formalAdjoint, map_zero]
    filter_upwards [e.ae_eq_zero_of_inner_product ρ hz, hK.coeFn_diracOperator
      fun i => -ContinuousLinearMap.adjoint (γ i)] with x h1 h2
    by_cases hx : x ∈ e.map.target
    · rw [h1 hx, inner_zero_left]
      rfl
    · rw [h2, Finset.sum_eq_zero fun i _ => ?_, inner_zero_right]
      · rfl
      · rw [MetricBundle.deriv_eq_zero_of_notMem_tsupport i fun hx' => hx (hus x hx').1, map_zero]

end Single

namespace IsEndSystem

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] {κ : Type*}
  [Fintype κ] {τ : X → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {ρ : κ → V ≃ₗᵢ[ℝ] S}
  {σ : κ → W ≃ₗᵢ[ℝ] S} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]
  {i : 𝓔 →L[ℝ] Lp V 2 T.volume} {L : 𝓔 →L[ℝ] Lp W 2 T.volume}
include h

section Sum

variable {K : ∀ k, Lp S 2 (Φ k).frame.volume →L[ℝ] Lp S 2 (Φ k).frame.volume}
  {C : κ → Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}
  (hC : ∀ k, PropertyP.IsSliceOperator ((Φ k).product (ρ k)) ((Φ k).product (σ k)) (K k) (C k))
include hC

/-- Operators on the slices of all ends on products. -/
theorem sum_apply_product (k : κ) (v : Lp S 2 (Φ k).frame.volume) (f : HalfLineL2) :
    (∑ l, C l) ((Φ k).product (ρ k) v f) = (Φ k).product (σ k) (K k v) f := by
  rw [_root_.sum_apply, Finset.sum_eq_single k (fun l _ hl => ?_)
    fun h0 => absurd (Finset.mem_univ k) h0, (hC k).apply_eq ((Φ k).isProductMap_product _)
      ((Φ k).isProductMap_product _)]
  refine inner_self_eq_zero (𝕜 := ℝ).1 ((hC l).eq_zero _ _ fun w g => ?_)
  rw [(hC l).inner_eq]
  exact (Φ l).inner_product_of_disjoint (ρ l) (h.disjoint hl) (ρ k) _ _ _ _

/-- Operators on the slices of all ends commute with functions of the time. -/
theorem isLayered_sum [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    IsLayered τ (∑ k, C k) := ⟨0, fun ψ hψ _ f => by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => (Φ k).sliceOperator_lpSmul (h.apply_map k) hψ (hC k) f⟩

/-- **Operators on the slices of all ends are added.** -/
theorem isEndOperator_add_sum [FiniteDimensional ℝ S] {F₁ : ∀ k, MetricBundle (Φ k).frame S}
    {A : ∀ k, (F₁ k).jets →L[ℝ] Lp S 2 (Φ k).frame.volume}
    (hL : ∀ k, PropertyP.IsEndOperator ((Φ k).product (ρ k)) ((Φ k).product (σ k)) (F₁ k).jetValue
      (A k) i L) (k : κ) :
    PropertyP.IsEndOperator ((Φ k).product (ρ k)) ((Φ k).product (σ k)) (F₁ k).jetValue
      (perturbed (F₁ k).jetValue (A k) (K k)) i (L + (∑ l, C l) ∘L i) := by
  refine isEndOperator_add (hL k) fun v f u => ?_
  rw [_root_.sum_apply, inner_sum, Finset.sum_eq_single k (fun l _ hl => ?_)
    fun h0 => absurd (Finset.mem_univ k) h0, (hC k).inner_eq]
  exact (hC l).eq_zero _ _ fun w f =>
    (Φ l).inner_product_of_disjoint (σ l) (h.disjoint hl) (σ k) _ _ _ _

end Sum

omit [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [J.Boundaryless] in
/-- Sections over the ends as sums. -/
private theorem eq_sum_toLp {U : Type*} [NormedAddCommGroup U] {u : Lp U 2 T.volume}
    (hu : ∀ᵐ x ∂T.volume, τ x ≤ 0 → u x = 0) :
    u = ∑ k, ((Lp.memLp u).indicator (Φ k).map.open_target.measurableSet).toLp := by
  refine Lp.ext (.trans ?_ (Lp.coeFn_finsetSum _ _).symm)
  filter_upwards [hu, ae_all_iff.2 fun k =>
    ((Lp.memLp u).indicator (Φ k).map.open_target.measurableSet).coeFn_toLp] with x h1 h2
  rw [Finset.sum_apply]
  simp only [h2]
  rcases le_or_gt (τ x) 0 with h3 | h3
  · rw [h1 h3]
    exact (Finset.sum_eq_zero fun k _ => indicator_apply_eq_zero.2 fun _ => h1 h3).symm
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ h3 : x ∈ ⋃ k, (Φ k).map.target)
    rw [Finset.sum_eq_single k (fun l _ hl => indicator_of_notMem
      (disjoint_left.1 (h.disjoint hl.symm) hk) _) fun h0 => absurd (Finset.mem_univ k) h0,
      indicator_of_mem hk]

/-- **Operators on the ends of an orbifold are bounded below far out** if the operators on the
slices have no kernel. -/
theorem exists_norm_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ S]
    {F₁ : ∀ k, MetricBundle (Φ k).frame S}
    {A : ∀ k, (F₁ k).jets →L[ℝ] Lp S 2 (Φ k).frame.volume}
    (hA : ∀ k, SpectralFlow.CompactResolvent (F₁ k).jetValue (A k))
    (hinj : ∀ k, Function.Injective (A k))
    (hL : ∀ k, PropertyP.IsEndOperator ((Φ k).product (ρ k)) ((Φ k).product (σ k)) (F₁ k).jetValue
      (A k) i L) :
    ∃ C, ∀ u, (∀ᵐ x ∂T.volume, τ x ≤ 1 → i u x = 0) → ‖i u‖ ≤ C * ‖L u‖ := by
  choose C hC using fun k => PropertyP.exists_norm_le_of_injective (hA k) (hinj k)
    ((Φ k).isProductMap_product (ρ k)) ((Φ k).isProductMap_product (σ k)) one_pos
  refine ⟨∑ k, C k, fun u hu => ?_⟩
  have hm (k : κ) := (Lp.memLp (i u)).indicator (Φ k).map.open_target.measurableSet
  have h1 (k : κ) (v : Lp S 2 (Φ k).frame.volume) (f : HalfLineL2) :
      ⟪(Φ k).product (ρ k) v f, (hm k).toLp⟫ = ⟪(Φ k).product (ρ k) v f, i u⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hm k).coeFn_toLp, (Φ k).coeFn_product (ρ k) (ae_eq_refl v) (ae_eq_refl f)]
      with x h1 h2
    rw [h1, h2]
    by_cases hx : x ∈ (Φ k).map.target
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, inner_zero_left, inner_zero_left]
  have h2 (k : κ) : ‖(hm k).toLp‖ ≤ C k * ‖L u‖ := by
    refine hC k _ _ (fun w hw => ?_) (fun v f hf => ?_) fun a g => ?_
    · rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hm k).coeFn_toLp, (Φ k).ae_eq_zero_of_inner_product (ρ k) hw] with x h2 h3
      by_cases hx : x ∈ (Φ k).map.target
      · rw [h3 hx, inner_zero_right]
        rfl
      · rw [h2, indicator_of_notMem hx, inner_zero_left]
        rfl
    · rw [h1, L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu, (Φ k).coeFn_product (ρ k) (ae_eq_refl v) (ae_eq_refl f),
        (Φ k).isMeasureCoord.ae_comp (Measure.quasiMeasurePreserving_fst.ae hf)] with x h2 h3 h4
      by_cases hx : x ∈ (Φ k).map.target
      · rw [h3, indicator_of_mem hx]
        rcases le_or_gt (τ x) 1 with h5 | h5
        · rw [h2 h5, inner_zero_right]
          rfl
        · rw [h4 hx (by rwa [(Φ k).coord_fst (h.apply_map k) hx]), zero_smul, inner_zero_left]
          rfl
      · rw [h3, indicator_of_notMem hx, inner_zero_left]
        rfl
    · refine (hL k a g u).trans ((inner_sub_left _ _ _).trans (Eq.trans ?_
        (inner_sub_left _ _ _).symm))
      exact congrArg₂ (· - ·) (h1 k _ _).symm (h1 k _ _).symm
  rw [h.eq_sum_toLp (hu.mono fun x hx hx' => hx (hx'.trans zero_le_one)), Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h2 k)

end IsEndSystem

end FurtherProofs.Orbifold

/-
Sections of metric bundles which are smooth off a thin set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.BoundedJet
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.RoughProduct

/-!
# Sections which are smooth off a thin set

A closed set is thin for the sections of class `L²_1` if those with support off it are dense among
them. A section which is smooth off such a set and square integrable with its covariant derivative
solves an equation of Dirac type weakly over the whole orbifold, so that it is of class `L²_1`.

## Main results

* `Supplements.isWeakSolution_of_dense`: the equation.
* `Supplements.exists_jet_of_isSmoothAt`: the section is of class `L²_1`.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set MeasureTheory Filter
open FurtherProofs FurtherProofs.Orbifold FurtherProofs.Orbifold.MetricBundle OrbifoldSpace
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {γ : Fin n → V →L[ℝ] W}
  {F : MetricBundle T V} {F' : MetricBundle T W} {S : Set M} {u : M → V}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- A section which is smooth off a closed set agrees near each closed set off it with a smooth
one. -/
theorem exists_isSmooth_near (hS : IsClosed S) (hu : ∀ x ∉ S, F.IsSmoothAt u x) {K : Set M}
    (hK : IsClosed K) (hKS : K ⊆ Sᶜ) : ∃ θ : M → ℝ, IsSmoothFunction I θ ∧
      (∀ᶠ x in 𝓝ˢ K, θ x = 1) ∧ F.IsSmooth fun x => θ x • u x := by
  obtain ⟨θ, hθ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hS hK
    (disjoint_right.2 fun x hx hxS => hKS hx hxS)
  exact ⟨θ, hθ, h1, InstantonKnot.MetricBundle.isSmooth_smul_of_eventually hθ
    (continuous_proj.tendsto_nhdsSet (mapsTo_preimage _ _) |>.eventually h0)
      fun y hy => isSmoothAt_proj.1 (hu _ hy)⟩

/-- A section which is smooth off a thin set solves its equation weakly over the whole orbifold. -/
theorem isWeakSolution_of_dense (h : IsParallelSymbol F F' γ) (hS : IsClosed S)
    (hd : Dense {J : F'.jets | ∃ w, F'.IsJet J.1 w ∧ HasCompactSupport w ∧ tsupport w ⊆ Sᶜ})
    (hu : ∀ x ∉ S, F.IsSmoothAt u x) (h0 : MemLp u 2 T.volume)
    (h1 : MemLp (fun x => ∑ i, γ i (F.deriv i u x)) 2 T.volume) :
    F'.IsWeakSolution γ u fun x => ∑ i, γ i (F.deriv i u x) := by
  set A : V →L[ℝ] PiLp 2 fun _ : Fin n => W :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => W).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi γ
  have h2 : ∀ K : F'.jets, ⟪h1.toLp, F'.jetValue K⟫ = -⟪A.compLp h0.toLp, F'.jetGradient K⟫ := by
    have h3 : IsClosed {K : F'.jets |
        ⟪h1.toLp, F'.jetValue K⟫ = -⟪A.compLp h0.toLp, F'.jetGradient K⟫} := isClosed_eq
      (continuous_const.inner F'.jetValue.continuous)
      (continuous_const.inner F'.jetGradient.continuous).neg
    refine fun K => isClosed_property hd.denseRange_val h3 (fun ⟨K, w, hK, hc, hw⟩ => ?_) K
    obtain ⟨θ, hθ, hθ1, hθu⟩ := exists_isSmooth_near hS hu (isClosed_tsupport w) hw
    have h4 := h.isWeakSolution hθu w hK.isSmooth hc
    have h5 {x : M} (hx : x ∈ tsupport w) : (fun y => θ y • u y) =ᶠ[𝓝 x] u := by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hθ1 x hx] with y hy
      rw [hy, one_smul]
    rw [L2.inner_def, L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (h4.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [h1.coeFn_toLp, hK.fst_ae_eq] with x h6 h7
      rw [h6]
      refine (congrArg _ h7).trans ?_
      by_cases hx : x ∈ tsupport w
      · simp only [deriv_congr_of_eventuallyEq (h5 hx)]
      · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right, inner_zero_right]
    · filter_upwards [A.coeFn_compLp h0.toLp, h0.coeFn_toLp, hK.snd_ae_eq] with x h6 h7 h8
      rw [h6, h7]
      refine Eq.trans ?_ (congrArg _ h8).symm
      rw [PiLp.inner_apply]
      by_cases hx : x ∈ tsupport w
      · have h9 : θ x • u x = u x := (h5 hx).self_of_nhds
        simp only [h9]
        rfl
      · rw [gradient_eq_zero_of_notMem_tsupport hx]
        simp [deriv_eq_zero_of_notMem_tsupport _ hx]
  intro ψ hψ hc
  obtain ⟨K, hK⟩ := hψ.exists_isJet hc
  have h3 := h2 K
  rw [L2.inner_def, L2.inner_def] at h3
  refine Eq.trans (integral_congr_ae ?_) (h3.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [h1.coeFn_toLp, hK.fst_ae_eq] with x h6 h7
    rw [h6]
    exact (congrArg _ h7).symm
  · filter_upwards [A.coeFn_compLp h0.toLp, h0.coeFn_toLp, hK.snd_ae_eq] with x h6 h7 h8
    rw [h6, h7]
    refine (congrArg _ h8).trans ?_
    rw [PiLp.inner_apply]
    rfl

/-- The gradient of a local jet of a section which is smooth off a closed null set is the covariant
derivative. -/
theorem ae_eq_gradient_of_isLocalJet {g : M → PiLp 2 fun _ : Fin n => V} (h : F.IsLocalJet u g)
    (hS : IsClosed S) (h0 : T.volume S = 0) (hu : ∀ x ∉ S, F.IsSmoothAt u x) :
    g =ᵐ[T.volume] F.gradient u := by
  have := secondCountableTopology_quotient I M
  have h1 : T.volume ({x | g x ≠ F.gradient u x} \ S) = 0 :=
    measure_null_of_locally_null _ fun x hx => by
      obtain ⟨θ, hθ, h1, h2⟩ := exists_isSmooth_near hS hu isClosed_singleton
        (singleton_subset_iff.2 hx.2)
      have h3 := (h.smul hθ).ae_eq h2.isLocalJet
      have h4 := (eventually_nhdsSet_iff_forall.1 h1 x rfl).eventually_nhds
      refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h4),
        measure_mono_null (fun y hy => mt (fun h5 => PiLp.ext fun i => ?_) hy.1.1) (ae_iff.1 h3)⟩
      have h6 : θ =ᶠ[𝓝 y] fun _ => 1 := hy.2
      have h7 := congrArg (fun v => v i) h5
      have h8 : (fun z => θ z • u z) =ᶠ[𝓝 y] u := h6.mono fun z hz => by
        simp only [hz, one_smul]
      simpa [T.frameDeriv_congr i h6, MetricFrame.frameDeriv_fun_const, h6.self_of_nhds,
        deriv_congr_of_eventuallyEq h8] using h7
  exact measure_mono_null (fun x hx => (em (x ∈ S)).imp id fun h => ⟨hx, h⟩)
    (measure_union_null h0 h1)

/-- **Sections which are smooth off a thin set** and square integrable with their covariant
derivative are of class `L²_1`. -/
theorem exists_jet_of_isSmoothAt {N : ℝ} (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    {τ : M → ℝ} (hτ : T.IsExhaustion τ) (hN : F.IsCurvatureBound N) (hS : IsClosed S)
    (h0 : T.volume S = 0)
    (hd : Dense {J : F'.jets | ∃ w, F'.IsJet J.1 w ∧ HasCompactSupport w ∧ tsupport w ⊆ Sᶜ})
    (hu : ∀ x ∉ S, F.IsSmoothAt u x) (h1 : MemLp u 2 T.volume)
    (h2 : MemLp (F.gradient u) 2 T.volume) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] u ∧ F.jetGradient J =ᵐ[T.volume] F.gradient u := by
  have h3 : MemLp (fun x => ∑ i, γ i (F.deriv i u x)) 2 T.volume :=
    memLp_finsetSum _ fun i _ => (γ i).comp_memLp' (memLp_piLp_iff.1 h2 i)
  obtain ⟨J, hJ, -⟩ := (isWeakSolution_of_dense h hS hd hu h1 h3).exists_jet h hγ hτ hN h1 h3
  have h4 : F.jetValue J =ᵐ[T.volume] u := hJ ▸ h1.coeFn_toLp
  exact ⟨J, h4, ae_eq_gradient_of_isLocalJet ((isLocalJet_jet J).congr h4 .rfl) hS h0 hu⟩

end Supplements

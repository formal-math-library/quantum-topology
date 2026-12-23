/-
The cocycle of SL(n, ℂ) on developed chains.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopedSimplex

/-!
# Developed chains

Let `F` be an equivariant developing map of a connection `A` for `SL(n, ℂ)` on a manifold, and let
`z` be a smooth three-chain whose boundary lies in a set `U` over which `F` stays in one left coset
of `N` on every two-simplex.  The chain of `SL(n, ℂ)` developed from lifts of the simplices of `z`
has cocycle `-(1/6)` times the integral of the cubic trace form of `A` over `z`, modulo `4π²`.

The boundary term of the cocycle is left invariant, and two lifts of a simplex differ by a loop,
hence their developments by a left factor; so this term is a function of the boundary of `z`, and it
vanishes on simplices in `U`.

## Main results

* `UniversalCover.exists_loopTrans_eq`: two lifts of a map of a connected space differ by a loop.
* `Gauge.chainCocycle_developedChain`: the value of the cocycle on a developed chain.
-/

open SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace UniversalCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {x₀ : X}

/-- Two lifts of a map of a connected space to the universal cover differ by one loop. -/
theorem exists_loopTrans_eq (hX : SemilocallySimplyConnected X) {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] (y₀ : Y) (s s' : C(Y, UniversalCover X x₀))
    (h : ∀ y, (s y).proj = (s' y).proj) :
    ∃ g, ∀ y, s' y = loopTrans g (s y) := by
  let _ := mulAction x₀
  have hq := isQuotientCoveringMap_proj (x₀ := x₀) hX
  have := hq.toContinuousConstSMul
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (h y₀).symm
  refine ⟨g, congrFun ((isCoveringMap_proj hX).eq_of_comp_eq s'.continuous
    ((continuous_const_smul g).comp s.continuous) (funext fun y => ?_) y₀ hg.symm)⟩
  exact (h y).symm

end UniversalCover

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] {x₀ : M} {n : ℕ}

/-- A map whose coset of `N` is locally constant over `U` keeps every simplex over `U` in one
coset. -/
theorem exists_coset_of_isLocallyConstant {U : Set M}
    (F : C(UniversalCover M x₀, SpecialLinearGroup (Fin n) ℂ))
    (hF : IsLocallyConstant (fun w : UniversalCover.proj ⁻¹' U =>
      ((F w.1 : SpecialLinearGroup (Fin n) ℂ) : _ ⧸ Ptolemy.unipotentSubgroup n))) {k : ℕ}
    (τ : C(Splx k, UniversalCover M x₀)) (hτ : ∀ t, (τ t).proj ∈ U) :
    ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ t, a⁻¹ * F (τ t) ∈ Ptolemy.unipotentSubgroup n := by
  have : PreconnectedSpace (Splx k) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  exact ⟨F (τ (stdSimplex.vertex 0)), fun t => QuotientGroup.eq.1
    ((hF.comp_continuous (τ.continuous.subtype_mk hτ)).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ _) (Set.mem_univ t))⟩

variable [ChartedSpace H M] [IsManifold I ∞ M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] {A : Connection I M (specialLinearMker n)}

/-- **The cocycle of a developed chain.**  For an equivariant developing map `F` of `A`, keeping
two-simplices over `U` in left cosets of `N`, and a smooth three-chain `z` with boundary in `U`,
the cocycle of the chain developed from lifts of the simplices of `z` is `-(1/6)` times the
integral of the cubic trace form of `A` over `z`. -/
theorem chainCocycle_developedChain
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    (F : C(UniversalCover M x₀, SpecialLinearGroup (Fin n) ℂ))
    (hF : ∀ (p : FundamentalGroup M x₀) (w : UniversalCover M x₀),
      F ⟨w.1, (FundamentalGroup.toPath p⁻¹).trans w.2⟩ = ρ p * F w)
    (hprim : ∀ (W : Set M) (s : M → UniversalCover M x₀), IsOpen W → ContinuousOn s W →
      (∀ y ∈ W, (s y).proj = y) →
        IsUnitPrimitiveOn A W fun y => SpecialLinearGroup.toGL (F (s y)))
    {U : Set M}
    (hcoset : ∀ τ : C(Splx 2, UniversalCover M x₀), (∀ t, (τ t).proj ∈ U) →
      ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ t, a⁻¹ * F (τ t) ∈ Ptolemy.unipotentSubgroup n)
    (z : Manifold.SmoothSimplex I M 3 →₀ ℤ)
    (hz : ∀ τ ∈ (sbdry M 2 (Manifold.toSChain 3 z)).support, Set.range τ ⊆ U)
    (s : Manifold.SmoothSimplex I M 3 → C(Splx 3, UniversalCover M x₀))
    (hs : ∀ σ ∈ z.support, ∀ t, (s σ t).proj = σ.1 t) :
    chainCocycle n (z.sum fun σ k => single (F.comp (s σ)) k) =
      ((-(1 / 6) *
        ⟨Manifold.chainIntegral I (fun x =>
            Complex.reCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z,
          Manifold.chainIntegral I (fun x =>
            Complex.imCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z⟩ : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := by
  classical
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M
  obtain ⟨D, hDinv, hDcoset, hD⟩ := exists_chainCocycleBoundary n
  choose δ hδ hint using fun σ : z.support =>
    exists_developedSimplex F hprim (coe_mem_detSlit n) (unitDet n)
      (fun _ h => unitDet_apply_of_det_eq_one n h) σ.1 (s σ.1) (hs σ.1 σ.2)
  set B : SChain (SpecialLinearGroup (Fin n) ℂ) 3 := z.sum fun σ k => single (F.comp (s σ)) k
    with hB
  have hBsum : B = ∑ σ : z.support, single (F.comp (s σ.1)) (z σ.1) := by
    rw [hB, Finsupp.sum, ← Finset.sum_coe_sort]
  set d : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ :=
    ∑ σ : z.support, single (δ σ) (z σ.1) with hd
  have hdB : Manifold.toSChain 3 d = push (slInclusion n) 3 B := by
    rw [hBsum, hd, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [push_single, show Manifold.toSChain 3 (single (δ σ) (z σ.1)) =
      single (⟨(δ σ).1, (δ σ).continuous⟩ : C(Splx 3, detSlit n)) (z σ.1) from
        Finsupp.mapDomain_single]
    exact congrArg (fun c : C(Splx 3, detSlit n) => Finsupp.single c (z σ.1))
      (ContinuousMap.ext fun t => Subtype.ext (hδ σ t))
  have hperiod : ∀ L : ℂ →L[ℝ] ℝ,
      Manifold.chainIntegral 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (realCubicForm L (unitDet n)) d =
        Manifold.chainIntegral I (fun x =>
          L.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z := by
    intro L
    conv_rhs => rw [← z.sum_single, Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
    rw [hd, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Manifold.chainIntegral_single, Manifold.chainIntegral_single, hint]
  have hperiod' : cubicPeriod (unitDet n) d =
      ⟨Manifold.chainIntegral I (fun x =>
          Complex.reCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z,
        Manifold.chainIntegral I (fun x =>
          Complex.imCLM.compContinuousAlternatingMap (A.cubicFormOf (traceCLM n) x)) z⟩ :=
    Complex.ext (hperiod _) (hperiod _)
  -- the boundary term as a function of the boundary of the chain
  choose lift hlift using UniversalCover.exists_lift_stdSimplex (x₀ := x₀) (k := 2) hX
  let Φ : SChain M 2 →ₗ[ℤ] ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
    Finsupp.linearCombination ℤ fun τ => D (single (F.comp (lift τ)) 1)
  have hface : ∀ σ : z.support, ∀ i : Fin 4,
      D (single ((F.comp (s σ.1)).comp (face 2 i)) 1) =
        Φ (single ((⟨σ.1.1, σ.1.continuous⟩ : C(Splx 3, M)).comp (face 2 i)) 1) := by
    intro σ i
    set τ := (⟨σ.1.1, σ.1.continuous⟩ : C(Splx 3, M)).comp (face 2 i)
    have : PreconnectedSpace (Splx 2) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 3)).isPreconnected
    obtain ⟨g, hg⟩ := UniversalCover.exists_loopTrans_eq hX (stdSimplex.vertex 0) (lift τ)
      ((s σ.1).comp (face 2 i)) fun t => (hlift τ t).trans (hs σ.1 σ.2 _).symm
    rw [show Φ (single τ 1) = D (single (F.comp (lift τ)) 1) from
        (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _),
      ← hDinv (ρ g.unop⁻¹) (single (F.comp (lift τ)) 1), push_single]
    refine congrArg (fun c => D (single c 1)) (ContinuousMap.ext fun t => ?_)
    show F ((s σ.1).comp (face 2 i) t) = _ * F (lift τ t)
    rw [hg, ← hF, inv_inv]
    rfl
  have hbdry : D (sbdry _ 2 B) = Φ (sbdry M 2 (Manifold.toSChain 3 z)) := by
    conv_rhs => rw [← z.sum_single, Finsupp.sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort]
    rw [hBsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show Manifold.toSChain 3 (single σ.1 (z σ.1)) =
        single (⟨σ.1.1, σ.1.continuous⟩ : C(Splx 3, M)) (z σ.1) from Finsupp.mapDomain_single,
      ← Finsupp.smul_single_one (F.comp (s σ.1)), ← Finsupp.smul_single_one
      (⟨σ.1.1, σ.1.continuous⟩ : C(Splx 3, M))]
    simp only [map_smul, map_zsmul, sbdry_single, map_sum, hface]
  have hzero : D (sbdry _ 2 B) = 0 := by
    rw [hbdry, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun τ hτ => smul_eq_zero_of_right _ ?_
    obtain ⟨a, ha⟩ := hcoset (lift τ) fun t => hlift τ t ▸ hz τ hτ ⟨t, rfl⟩
    exact hDcoset _ a ha
  rw [hD B d hdB, hzero, add_zero, hperiod']

end Gauge

end

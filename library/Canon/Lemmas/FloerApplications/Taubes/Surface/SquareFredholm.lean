/-
Operators on a punctured surface in L²: closed range, and onto if they are on functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Index
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# Operators on a punctured surface between `L²_1` and `L²`

The values of `f ↦ df(X) + i df(iX)` are sections of a bundle of their own: with respect to it the
symbol is parallel and a Dirac symbol.  So the estimate for such operators applies, and with the
bound far out the operator `f ↦ df(X) + i df(iX) + T f` has a kernel of finite dimension and closed
range, if its limits at the punctures are nondegenerate.  It is onto if it is onto on functions.

## Main definition

* `FarFloer.Taubes.halfBundle`: the bundle of the values.

## Main results

* `FarFloer.Taubes.isParallelSymbol_surface`, `FarFloer.Taubes.isDiracSymbol_surface`: the symbol.
* `FarFloer.Taubes.IsSurfacePotential.isClosed_range_surfaceMap`: kernel and range.
* `FarFloer.Taubes.IsSurfacePotential.surjective_surfaceMap`: the operator is onto.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (IsDiracSymbol isLayered_fieldMulL)
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {f : v.Domain → ℂ}

variable (σ) in
/-- Test functions are among the functions on which the operators act. -/
theorem surfaceTests_le_surfaceSpace : surfaceTests v ≤ surfaceSpace v σ := fun f hf => by
  have h {p : v.Domain} (hp : p ∈ v.punctures) (g : v.Domain → ℝ) : f =O[𝓝[≠] p] g :=
    (isBigO_zero g _).congr' ((hf.2 p hp).filter_mono nhdsWithin_le_nhds).symm .rfl
  exact ⟨fun p hp => (hf.2 p hp).self_of_nhds, hf.1, fun p hp =>
    ⟨fun _ => ⟨1, one_pos, h hp _⟩, fun _ _ _ => h hp _⟩⟩

/-- The punctured surface is a countable union of compact sets. -/
instance [T1Space v.Domain] [CompactSpace v.Domain] : SigmaCompactSpace (surface v) := by
  have : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  have : LocallyCompactSpace (surface v) := ChartedSpace.locallyCompactSpace ℂ _
  infer_instance

section

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- The bundle of the values of `f ↦ df(X) + i df(iX)`. -/
def halfBundle : MetricBundle (surfaceMetric hX) ℂ where
  turn _ _ := .refl ℝ ℂ
  measurable_turn _ _ := @measurable_const _ _ (borel ℂ) (borel _) _
  contMDiffOn_turn _ _ _ := contMDiffOn_const
  form k i z := -(surfaceMetric hX).connection k i z 1 0 • (mulI : ℂ →L[ℝ] ℂ).toLinearMap
  contMDiffOn_form k i p := fun z hz => by
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z => -(surfaceMetric hX).leviCivita k i 1 0 z • (I * p)) z :=
      ((surfaceMetric hX).contMDiffAt_leviCivita hz i 1 0).neg.smul contMDiffAt_const
    refine (h.congr_of_eventuallyEq (.of_forall fun z => ?_)).contMDiffWithinAt
    change ∑ j, (surfaceMetric hX).turn k z i j • -(surfaceMetric hX).connection k j z 1 0 •
      (I * p) = -(surfaceMetric hX).leviCivita k i 1 0 z • (I * p)
    rw [← (surfaceMetric hX).sum_turn_mul_connection, ← Finset.sum_neg_distrib, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_neg, mul_smul]
  inner_form k i z p q := by
    change ⟪-(surfaceMetric hX).connection k i z 1 0 • (I * p), q⟫_ℝ +
      ⟪p, -(surfaceMetric hX).connection k i z 1 0 • (I * q)⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_add]
    simp [Complex.inner]
  turn_form k l i z p _ _ := by
    change -(surfaceMetric hX).connection l i z 1 0 • (I * p) = frameDeriv _ i (fun _ => p) z +
      -(surfaceMetric hX).connection k i z 1 0 • (I * p)
    rw [frameDeriv_fun_const, zero_add]
    rfl

/-- The symbol of the operators is parallel. -/
theorem isParallelSymbol_surface : IsParallelSymbol (MetricBundle.trivial (surfaceMetric hX) ℂ)
    (halfBundle hX) ![.id ℝ ℂ, mulI] where
  turn {k z} _ i p := by
    change (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) i p = ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) j i •
      (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) j p
    simp [Matrix.one_apply]
  form {k z} _ i j p := by
    have h (j : Fin 2) : (surfaceMetric hX).connection k i z j j = 0 := by
      linarith [(surfaceMetric hX).connection_swap k i j j z]
    have h1 := (surfaceMetric hX).connection_swap k i 0 1 z
    revert j
    rw [Fin.forall_fin_two]
    have h2 (p : ℂ) : mulI p = I * p := rfl
    constructor <;> simp [Fin.sum_univ_two, h, h1, h2, halfBundle, ← mul_assoc I]

end

/-- The symbol of the operators is a Dirac symbol. -/
theorem isDiracSymbol_surface : IsDiracSymbol (![.id ℝ ℂ, mulI] : Fin 2 → ℂ →L[ℝ] ℂ) where
  inner_add_inner i j p q := by
    have h (p : ℂ) : mulI p = I * p := rfl
    revert i j
    simp only [Fin.forall_fin_two]
    simp [h, Complex.inner, two_mul]
  surjective i := by
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨fun p => ⟨p, rfl⟩, fun p => ⟨-I * p, by
      change I * (-I * p) = p
      linear_combination -p * I_mul_I⟩⟩

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X) (hT : IsSurfacePotential v σ l T A)
  (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
include hA

/-- **The range is closed** and the kernel has finite dimension if the limits are nondegenerate. -/
theorem IsSurfacePotential.isClosed_range_surfaceMap :
    FiniteDimensional ℝ (surfaceMap hX (hT.memLp hX)).ker ∧
      IsClosed ((surfaceMap hX (hT.memLp hX)).range : Set (SquareField hX)) := by
  obtain ⟨N, hN⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  obtain ⟨C, R, h⟩ := hT.exists_norm_jetValue_le hX hA hN
  obtain ⟨θ, hθ, C', hc, h'⟩ := (isParallelSymbol_surface hX).exists_norm_le_of_farOut
    isDiracSymbol_surface (N := 0) ⟨le_rfl, fun u hu i j z => by
      rw [MetricBundle.extDeriv_gradient_trivial (MetricBundle.isSmooth_trivial.1 hu z)]
      simp⟩ (hN.isExhaustion hX) (isLayered_fieldMulL (hT.memLp hX) _) h
  exact FloerAnalysis.semiFredholm_of_norm_le _ _
    (MetricBundle.isCompactOperator_jetValue_jetSmul _ hθ hc) h'

/-- A test function that is the image of an official function is in the range. -/
theorem IsSurfacePotential.exists_surfaceMap_eq (hf : f ∈ surfaceFields v σ)
    (hg : surfaceOperator v X T f ∈ surfaceTests v) {G : SquareField hX}
    (hG : G =ᵐ[(surfaceMetric hX).volume] fun z => surfaceOperator v X T f z) :
    ∃ K, surfaceMap hX (hT.memLp hX) K = G := by
  obtain ⟨K, hK⟩ := hT.exists_isJet hX hA hf fun p hp => ⟨1, one_pos,
    (isBigO_zero _ _).congr' ((hg.2 p hp).filter_mono nhdsWithin_le_nhds).symm .rfl⟩
  exact ⟨K, Lp.ext ((surfaceMap_ae_eq hX (hT.memLp hX) hK).trans hG.symm)⟩

/-- **The operator on `L²_1` is onto** if it is on functions. -/
theorem IsSurfacePotential.surjective_surfaceMap
    (h : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, surfaceOperator v X T f = g) :
    Function.Surjective (surfaceMap hX (hT.memLp hX)) := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have hc := (hT.isClosed_range_surfaceMap hX hA).2
  have h1 (J : SobolevField hX) : F.jetValue J ∈ (surfaceMap hX (hT.memLp hX)).range := by
    refine MetricBundle.jets_induction (hc.preimage F.jetValue.continuous) (fun J u hu hJ => ?_) J
    obtain ⟨g, hg, hgu⟩ := exists_mem_surfaceTests (MetricBundle.isSmooth_trivial.1 hJ.isSmooth) hu
    obtain ⟨f, hf, rfl⟩ := h g (surfaceTests_le_surfaceSpace σ hg)
    exact hT.exists_surfaceMap_eq hX hA hf hg (hJ.fst_ae_eq.trans (.of_eq (funext hgu).symm))
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_iff'.2 fun G => ?_)
  exact closure_minimal (range_subset_iff.2 h1) hc (F.denseRange_jetValue G)

end FarFloer.Taubes

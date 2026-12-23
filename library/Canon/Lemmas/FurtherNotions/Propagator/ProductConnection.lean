/-
The product connection over a three-manifold is not acyclic.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.MaurerCartanFlat
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# The product connection

The trivial bundle of a Lie group over a three-manifold has the product connection, whose parallel
sections are locally constant.  A vector of the Lie algebra gives a constant section of the adjoint
bundle, so the cohomology of degree zero is not zero.

## Main definitions

* `FurtherNotions.Propagator.productConnection`: the product connection.

## Main results

* `FurtherNotions.Propagator.not_isAcyclic_productConnection`: it is not acyclic.
-/

open MulOpposite Set Filter Gauge
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Propagator

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Type) [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [ContinuousMul G]

/-- The product connection of the trivial bundle. -/
def productConnection : (PrincipalBundle.trivial M G).flatConnections I ((𝓡 3).prod I)
    (PrincipalBundle.isSmooth_trivial (𝓡 3) I M G) :=
  ⟨PrincipalBundle.trivializationForm I ((𝓡 3).prod I) (Q := PrincipalBundle.trivial M G)
      (Prod.snd : M × G → G),
    PrincipalBundle.isConnection_trivializationForm _ contMDiff_snd fun _ _ => rfl,
    fun _ => LieGroup.curvatureForm_logDeriv (Eventually.of_forall contMDiff_snd)⟩

variable {M I G}

/-- The constant sections of the trivial bundle are parallel. -/
theorem isParallelSection_const (a : G) :
    IsParallelSection (productConnection M I G) univ fun x : M => ((x, a) : M × G) := by
  have hs : ContMDiff (𝓡 3) ((𝓡 3).prod I) ∞ fun x : M => ((x, a) : M × G) :=
    contMDiff_id.prodMk contMDiff_const
  exact ⟨isOpen_univ, hs.contMDiffOn, fun x _ => ⟨rfl, fun v =>
    PrincipalBundle.trivializationForm_mfderiv_eq_zero (I := I) (IQ := (𝓡 3).prod I)
      (Q := PrincipalBundle.trivial M G) (τ := (Prod.snd : M × G → G)) (c := a)
      (s := fun x : M => ((x, a) : M × G)) contMDiff_snd (fun _ => rfl)
      (hs.mdifferentiableAt (by simp)) v⟩⟩

/-- **Parallel sections of the trivial bundle are locally constant.** -/
theorem eventually_snd_eq {U : Set M} {s : M → (PrincipalBundle.trivial M G).E}
    (hs : IsParallelSection (productConnection M I G) U s) {x : M} (hx : x ∈ U) :
    ∃ a : G, ∀ᶠ y in 𝓝 x, s y = ((y, a) : M × G) := by
  obtain ⟨a, ha⟩ := (isParallelSection_const (I := I) (M := M) (1 : G)).eventually_eq_smul hs
    (mem_univ x) hx
  refine ⟨a, ha.mono fun y hy => hy.2.2.trans (Prod.ext rfl (one_mul a))⟩

/-- The section of the adjoint bundle that is constant with value `ξ` at the points `(x, 1)`. -/
def constantSection (ξ : E) (p : (PrincipalBundle.trivial M G).E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 0)
    (LieGroup.adjoint I G ((p : M × G).2)⁻¹ ξ)

/-- Along a parallel section it is locally constant. -/
theorem eventually_sectionForm_constantSection (ξ : E) {U : Set M}
    {s : M → (PrincipalBundle.trivial M G).E}
    (hs : IsParallelSection (productConnection M I G) U s) {x : M} (hx : x ∈ U) :
    ∃ η : E, ∀ᶠ y in 𝓝 x, sectionForm (constantSection (M := M) (I := I) (G := G) ξ) s y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) y) (Fin 0) η := by
  obtain ⟨a, ha⟩ := eventually_snd_eq hs hx
  exact ⟨LieGroup.adjoint I G a⁻¹ ξ, ha.mono fun y hy => by
    rw [sectionForm, hy]
    rfl⟩

/-- It is a smooth section of the adjoint bundle. -/
theorem isAdjointForm_constantSection (ξ : E) :
    IsAdjointForm (productConnection M I G) (constantSection (M := M) (I := I) (G := G) ξ) := by
  refine ⟨fun a p v => ?_, fun U s hs x₀ => ?_⟩
  · show LieGroup.adjoint I G ((p : M × G).2 * a)⁻¹ ξ =
      LieGroup.adjoint I G a⁻¹ (LieGroup.adjoint I G ((p : M × G).2)⁻¹ ξ)
    rw [mul_inv_rev]
    exact LieGroup.adjoint_mul_apply I _ _ _
  · refine fun z hz => ContDiffAt.contDiffWithinAt ?_
    obtain ⟨η, hη⟩ := eventually_sectionForm_constantSection ξ hs hz.2
    refine (contDiffAt_const (c := ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin 3)) (Fin 0) η)).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_extChartAt_symm'' hz.1).eventually hη] with w hw
    rw [Manifold.formInChartB, hw]
    exact ContinuousAlternatingMap.ext fun v => rfl

/-- It is closed. -/
theorem isTwistedDeriv_constantSection (ξ : E) :
    IsTwistedDeriv (productConnection M I G) (constantSection (M := M) (I := I) (G := G) ξ) 0 := by
  intro U s hs x hx
  obtain ⟨η, hη⟩ := eventually_sectionForm_constantSection ξ hs hx
  rw [Manifold.extDeriv_congr_of_eventuallyEq hη]
  exact (congrFun (Manifold.extDeriv_constOfIsEmpty_const η) x).symm

/-- **The product connection is not acyclic**, as soon as the Lie algebra is not zero. -/
theorem not_isAcyclic_productConnection [Nonempty M] [Nontrivial E] :
    ¬ IsAcyclic (productConnection M I G) := fun h => by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  obtain ⟨x⟩ := ‹Nonempty M›
  have h0 := h.1 _ (isAdjointForm_constantSection ξ) (isTwistedDeriv_constantSection ξ)
  have h1 : LieGroup.adjoint I G (1 : G)⁻¹ ξ = 0 :=
    congrArg (fun η : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E => η ![]) (congrFun h0 (x, 1))
  rw [inv_one] at h1
  exact hξ ((AxelrodSinger.adjointMap_one_apply I ξ).symm.trans h1)

end FurtherNotions.Propagator

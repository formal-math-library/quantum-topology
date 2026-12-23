/-
Without perturbation the operators of the singular Floer complex are closable on the weighted
Sobolev spaces.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Sections
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderSpaces
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings
import Canon.Lemmas.InstantonFloer.SobolevSections.PathOperators

/-!
# The unperturbed operators of the singular Floer complex

The unperturbed operators are linear on the smooth sections with compact support and have adjoints
there, so their closures are linear operators for every weight.

## Main results

* `SingularInstanton.isClosable_transitionOperator`: the operators `d/dt + K^s_B` are closable.
* `SingularInstanton.isClosable_endOperator`: so are the operators that orient the critical points.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- A smooth section with compact support is smooth at each time. -/
theorem isSmoothPairOn_of_mem_testPairs {V : Set ℍ[ℝ]} (hV : V ⊆ sphere 0 1) {φ : PairPath}
    (hφ : φ ∈ testPairs V) (t : ℝ) : GaugeAnalysis.InstantonChain.IsSmoothPairOn V (φ t) :=
  ⟨(smoothOn_of_mem_testFunctions hφ.1 t).mono fun _ h => hV h,
    fun a => (smoothOn_of_mem_testFunctions (hφ.2 a) t).mono fun _ h => hV h⟩

variable {U V : Set ℍ[ℝ]} {G : Gram} (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
  (hG : ∀ a d, SmoothOn (fun y => G y a d) V) (hpos : ∀ x ∈ V, (G x).PosDef)
include hU hV hG hpos

/-- Operators that are linear on the smooth sections with compact support and have an adjoint there
are closable. -/
theorem HasPairAdjoint.isClosable {D : PairPath → PairPath} (hD : HasPairAdjoint V D)
    (hlin : ∀ φ ∈ testPairs V, ∀ ψ ∈ testPairs V, ∀ c : ℝ, D (φ + c • ψ) = D φ + c • D ψ) :
    (cylinderData V G).IsClosable D := by
  have hN := isQuadratic_cylinderData hU hV hG hpos
  have ht := testSections_cylinderData V G
  have hT : (cylinderData V G).IsTestOperator D :=
    { map_add_smul := by rwa [ht]
      measurable := fun φ hφ => SobolevData.aestronglyMeasurable_of_test
        (S := cylinderData V G) (ht ▸ hD.mapsTo (ht ▸ hφ))
      supported := fun φ hφ p hp => SobolevData.valueAt_eq_zero_of_test
        (S := cylinderData V G) (ht ▸ hD.mapsTo (ht ▸ hφ)) hp }
  refine ⟨hT, fun ε w hw => SobolevData.eq_zero_of_isImage_zero hN hN
    (isOpenPart_cylinderData hU hV) hT (fun η hη => ?_) hw⟩
  rw [ht] at hη ⊢
  exact hD.exists_adjoint hη

variable {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) V) {B : Form}
  (hB : ∀ a, SmoothOn (B a) V)
include hv hB

/-- Without perturbation the operator `d/dt + K^s_B` of a smooth connection is closable. -/
theorem isClosable_transitionOperator {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    (cylinderData V G).IsClosable (transitionOperator V G (fun _ => 0) v (fun _ => B) s) := by
  have hdet : ∀ x ∈ V, 0 < (G x).det := fun x hx => (hpos x hx).det_pos
  have hd : ∀ {φ : PairPath}, φ ∈ testPairs V → ∀ t, ∀ x ∈ V,
      DifferentiableAt ℝ (fun s => (φ s).1 x) t ∧ ∀ a, DifferentiableAt ℝ (fun s => (φ s).2 a x) t :=
    fun hφ t x hx => by
      have hx1 := GaugeAnalysis.InstantonChain.norm_eq_one hV hx
      exact ⟨(contDiff_line hφ.1 hx1).1.differentiable (by simp) t,
        fun a => (contDiff_line (hφ.2 a) hx1).1.differentiable (by simp) t⟩
  have hs' := fun {φ} => isSmoothPairOn_of_mem_testPairs (φ := φ) (hV ▸ Set.inter_subset_right)
  exact (hasPairAdjoint_transitionOperator hU hV hG hdet hv hB hs).isClosable hU hV hG hpos
    fun φ hφ ψ hψ c => GaugeAnalysis.InstantonChain.transitionOperator_add_smul hU hV hG hdet hv _ _
      (hs' hφ) (hs' hψ) (hd hφ) (hd hψ) c

/-- Without perturbation the operator that orients a smooth connection is closable. -/
theorem isClosable_endOperator :
    (cylinderData V G).IsClosable (endOperator V G (fun _ => 0) v B) :=
  isClosable_transitionOperator hU hV hG hpos hv hB
    (Real.smoothTransition.contDiff.comp contDiff_neg)

omit hU hV hG hpos hv hB

/-- The pointwise norm of the sections over the cylinder of auxiliary data is a positive quadratic
form. -/
theorem AuxData.isQuadratic_cylinderData {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (a : AuxData Γ A₀) :
    (cylinderData Γ.complement a.metric).IsQuadratic (cylinderData Γ.complement a.metric).norm :=
  SingularInstanton.isQuadratic_cylinderData Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter (GaugeAnalysis.InstantonChain.smoothOn_metric a)
    fun _ => GaugeAnalysis.InstantonChain.posDef_metric a

/-- The connections of auxiliary data are smooth on the complement of the link and the arc. -/
theorem AuxData.smoothOn_of_mem {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (a : AuxData Γ A₀)
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) (c : Fin 3) :
    SmoothOn (B c) Γ.complement := by
  have h1 : SmoothOn (fun y => B c y - A₀ c y) Γ.complement := hB.2.1 c
  exact (ContDiffOn.add h1 (a.isSingularModel.1 c)).congr fun y _ => by simp

/-- Without perturbation the operators that orient the connections of auxiliary data are closable. -/
theorem AuxData.isClosable_endOperator {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (a : AuxData Γ A₀)
    (J : TangentField Γ.link) (h0 : a.perturbation = fun _ => 0)
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) :
    (cylinderData Γ.complement a.metric).IsClosable
      (endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) B) := by
  rw [h0]
  exact SingularInstanton.isClosable_endOperator Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter (GaugeAnalysis.InstantonChain.smoothOn_metric a)
    (fun _ => GaugeAnalysis.InstantonChain.posDef_metric a)
    (GaugeAnalysis.InstantonChain.smoothOn_unitField a J) (a.smoothOn_of_mem hB)

/-- These operators carry smooth sections with compact support to such sections. -/
theorem AuxData.endOperator_mem_testSections {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (a : AuxData Γ A₀)
    (J : TangentField Γ.link) (h0 : a.perturbation = fun _ => 0)
    (hB : B ∈ configurationSpace Γ.complement a.metric A₀) :
    ∀ φ ∈ (cylinderData Γ.complement a.metric).testSections,
      endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) B φ ∈
        (cylinderData Γ.complement a.metric).testSections := by
  rw [h0, testSections_cylinderData]
  exact fun φ hφ => (hasPairAdjoint_transitionOperator Γ.isClosed_singularSet.isOpen_compl
    Γ.complement_eq_inter (GaugeAnalysis.InstantonChain.smoothOn_metric a)
    (fun _ hx => (GaugeAnalysis.InstantonChain.posDef_metric a hx).det_pos)
    (GaugeAnalysis.InstantonChain.smoothOn_unitField a J) (a.smoothOn_of_mem hB)
    (Real.smoothTransition.contDiff.comp contDiff_neg)).mapsTo hφ

end SingularInstanton

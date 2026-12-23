/-
The complex structures of the moduli space of flat connections and their variations are smooth.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Divergence
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# Smooth complex structures

The complex structure of a point of Teichmüller space takes smooth vector fields on the moduli space
to smooth vector fields, and so does its derivative along a path.

## Main results

* `FurtherProofs.HitchinFlatness.contMDiff_field_of_functions`: a vector field is smooth when it
  takes smooth functions to smooth functions.
* `FurtherProofs.HitchinFlatness.contMDiff_complexStructure`
* `FurtherProofs.HitchinFlatness.contMDiff_complexStructureVariation`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherProofs.HitchinFlatness

/-- **A vector field is smooth** when the derivatives of smooth functions along it are smooth. -/
theorem contMDiff_field_of_functions {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {V : Π m : M, TangentSpace I m}
    (hV : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ContMDiff I 𝓘(ℝ) ∞ fun m => (mfderiv I 𝓘(ℝ) f m (V m) : ℝ)) :
    ContMDiff I I.tangent ∞ fun m => (⟨m, V m⟩ : TangentBundle I M) := by
  intro m₀
  let b := Module.finBasis ℝ E
  have h1 : ∀ i, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      f =ᶠ[𝓝 m₀] fun m => b.coord i (extChartAt I m₀ m) := fun i =>
    Disproofs.exists_contMDiff_eventuallyEq_of_eventually (by
      filter_upwards [(isOpen_extChartAt_source (I := I) m₀).mem_nhds (mem_extChartAt_source m₀)]
        with m hm
      exact (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.contMDiffAt.comp m
        (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hm)))
  choose f hf hfe using h1
  refine contMDiffAt_field_of_forms (α := fun i m => mfderiv I 𝓘(ℝ) (f i) m)
    (fun i Z hZ => contMDiff_mfderiv_apply (hf i) hZ) (fun i => hV (f i) (hf i) m₀) fun v hv => ?_
  have h2 := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) m₀)
  have h3 : ∀ i, b.coord i (mfderiv I 𝓘(ℝ, E) (extChartAt I m₀) m₀ v) = 0 := fun i => by
    have h4 := (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.hasMFDerivAt.comp m₀
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H m₀)).hasMFDerivAt
    have h5 := (h4.congr_of_eventuallyEq (hfe i)).mfderiv
    exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h5).symm.trans (hv i)
  refine h2.injective ((b.ext_elem fun i => ?_).trans (map_zero _).symm)
  exact (h3 i).trans (map_zero (b.coord i)).symm

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- The irreducible locus is Hausdorff. -/
theorem t2Space_irreducibleModuli (Q : QuantumModuli g n d) : T2Space (irreducibleModuli g n d) :=
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  inferInstance

/-- The derivative of the complex structure along a path, composed with a linear form. -/
theorem hasDerivAt_complexStructure {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X)
      (Q.complexStructureVariation c hc t m X) t :=
  ((contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m
    X).differentiable (by simp) t).hasDerivAt

variable {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hX : letI := Q.charted; letI := Q.isManifold;
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))

include hX

/-- **The complex structure takes smooth vector fields to smooth vector fields.** -/
theorem contMDiff_complexStructure {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Q.complexStructure h hh m (X m)⟩ :
        TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  let := Q.isManifold
  have := t2Space_irreducibleModuli Q
  refine contMDiff_field_of_functions fun f hf => ?_
  exact (contMDiff_dFunction_complexStructure (T := ℝ)
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) (c := fun _ => h) (fun _ => hh)
      (fun _ _ _ => contDiff_const) hf hX).comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

/-- **The derivative of the complex structure along a path takes smooth vector fields to smooth
vector fields.** -/
theorem contMDiff_complexStructureVariation {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
      fun m => (⟨m, Q.complexStructureVariation c hc t m (X m)⟩ :
        TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  let := Q.isManifold
  have := t2Space_irreducibleModuli Q
  refine contMDiff_field_of_functions fun f hf => ?_
  have h1 := contMDiff_lineDeriv_family (contMDiff_dFunction_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 hf hX) (1 : ℝ)
  refine (h1.comp (contMDiff_const (c := t).prodMk contMDiff_id)).congr fun m => ?_
  have h2 : HasDerivAt (fun τ : ℝ => t + τ • (1 : ℝ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have h3 := (hasDerivAt_complexStructure (Q := Q) hc t m (X m)).scomp_of_eq (0 : ℝ) h2 (by simp)
  rw [one_smul] at h3
  exact ((Disproofs.rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ) f m).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h3).deriv.symm

end FurtherProofs.HitchinFlatness

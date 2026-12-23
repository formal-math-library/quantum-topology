/-
The Hodge star and the codifferential of forms with values in an adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.StarSmooth

/-!
# The twisted codifferential

The Hodge star of a smooth form with values in the adjoint bundle is such a form, and reads in a
parallel section as the star of the reading.  With the twisted derivative this gives the twisted
codifferential of a smooth form as a smooth form.

## Main definitions

* `Gauge.AxelrodSinger.twistedCodiff`: the codifferential.

## Main results

* `Gauge.AxelrodSinger.isAdjointForm_starAdjoint`: the star of a smooth form.
* `Gauge.AxelrodSinger.isTwistedCodiff_twistedCodiff`, `Gauge.AxelrodSinger.eq_twistedCodiff`.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) {k : ℕ} {U : Set M} {s : M → P.E}

/-- In a section the star reads as the star of the reading. -/
theorem sectionForm_starAdjoint (l : ℕ)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) {y : M} (hy : P.proj (s y) = y) :
    sectionForm (starAdjoint g o l η) s y = Manifold.hodgeStar g o l (sectionForm η s) y := by
  show Manifold.hodgeStar g o l (fun _ : M => η (s y)) (P.proj (s y)) =
    Manifold.hodgeStar g o l (fun x => η (s x)) y
  rw [hy]
  rfl

/-- The star of an equivariant family changes by the adjoint action. -/
theorem isEquivariantFamily_starAdjoint {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) (l : ℕ) :
    IsEquivariantFamily I (starAdjoint g o l η) := fun a p v => by
  have h : η (op a • p) = (adjointMap I a⁻¹).compContinuousAlternatingMap (η p) :=
    ContinuousAlternatingMap.ext fun w => he a p w
  show Manifold.hodgeStar g o l (fun _ : M => η (op a • p)) (P.proj (op a • p)) v =
    LieGroup.adjoint I G a⁻¹ (Manifold.hodgeStar g o l (fun _ : M => η p) (P.proj p) v)
  rw [P.proj_smul]
  rw [h]
  let f : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E := fun _ => η p
  have h2 := Manifold.hodgeStar_comp_apply (g := g) (o := o) (adjointMap I a⁻¹) f l (P.proj p)
  exact DFunLike.congr_fun h2 v

/-- **The star of a smooth form is a smooth form.** -/
theorem isAdjointForm_starAdjoint [FiniteDimensional ℝ E]
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) (l : ℕ) :
    IsAdjointForm Θ (starAdjoint g o l η) := by
  refine isAdjointForm_of_cover (isEquivariantFamily_starAdjoint g o hη.1 l)
    fun W t ht x hx => ⟨W, t, ht, hx, ?_⟩
  have h := Manifold.contDiffWithinAt_formInChartB_hodgeStar (g := g) (o := o) x
    (mem_extChartAt_target x)
    ((isSmoothFormOn_sectionForm hη ht x hx).mono (extChartAt_target_subset_range x)) l
  have hev := Manifold.formInChart_eventuallyEq_of_eventuallyEq
    (η := sectionForm (starAdjoint g o l η) t)
    (η' := Manifold.hodgeStar g o l (sectionForm η t)) x (mem_extChartAt_target x)
    (by rw [extChartAt_to_inv]
        exact eventually_of_mem (ht.1.mem_nhds hx)
          fun y hy => sectionForm_starAdjoint g o l η (ht.2.2 y hy).1)
  exact (h.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)).congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin (mem_range_self _))

/-- The twisted codifferential of a family of degree `k + 1`. -/
def twistedCodiff (Θ : P.flatConnections I I' hP)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) :
    P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E :=
  (-1 : ℝ) ^ (k + 1) • starAdjoint g o k (twistedDeriv Θ (starAdjoint g o (2 - k) η))

/-- The twisted codifferential of a smooth form is a codifferential of it. -/
theorem isTwistedCodiff_twistedCodiff [FiniteDimensional ℝ E]
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsTwistedCodiff Θ g o η (twistedCodiff g o Θ η) :=
  ⟨_, isTwistedDeriv_twistedDeriv (isAdjointForm_starAdjoint g o hη _), fun _ => rfl⟩

/-- The twisted codifferential of a smooth form is a smooth form. -/
theorem isAdjointForm_twistedCodiff [FiniteDimensional ℝ E]
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    IsAdjointForm Θ (twistedCodiff g o Θ η) :=
  isAdjointForm_smul _
    (isAdjointForm_starAdjoint g o
      (isAdjointForm_twistedDeriv (isAdjointForm_starAdjoint g o hη _)) _)

end

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M) {k : ℕ}

/-- Any codifferential of a smooth form is the twisted codifferential. -/
theorem eq_twistedCodiff {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {ξ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    (h : IsTwistedCodiff Θ g o η ξ) : ξ = twistedCodiff g o Θ η := by
  obtain ⟨ζ, hζ, hξ⟩ := h
  funext p
  rw [hξ p, eq_twistedDeriv (isAdjointForm_starAdjoint g o hη _) hζ]
  rfl

/-- Any codifferential of a smooth form is a smooth form. -/
theorem isAdjointForm_of_isTwistedCodiff
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    {ξ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η)
    (h : IsTwistedCodiff Θ g o η ξ) : IsAdjointForm Θ ξ :=
  eq_twistedCodiff g o hη h ▸ isAdjointForm_twistedCodiff g o hη

end

end Gauge.AxelrodSinger

end

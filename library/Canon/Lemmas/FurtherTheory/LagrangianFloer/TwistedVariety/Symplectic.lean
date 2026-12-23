/-
The classes of twisted representations are a symplectic manifold in trace coordinates.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Slice
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TraceForm

/-!
# The symplectic manifold of the traces of twisted representations

The traces of the slices parametrise the set of the traces of twisted representations.

## Main definitions

* `FurtherTheory.LagrangianFloer.twistedTraces g`: the set of the traces.

## Main results

* `FurtherTheory.LagrangianFloer.isSymplecticAt_twistedTraces`
-/

open Matrix FarTopology.SkeinFloer Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The traces of the twisted representations. -/
def twistedTraces (g : ℕ) : Set (TraceSpace g) := tupleTraces '' twistedRepresentations g

/-- The derivative of the traces along a family. -/
theorem fderiv_tupleTraces_comp {g : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ψ : E → SurfaceTuple g} {x : E} (hψ : AnalyticAt ℂ ψ x) (v : E) :
    fderiv ℂ (fun u => tupleTraces (ψ u)) x v = fderiv ℂ tupleTraces (ψ x) (fderiv ℂ ψ x v) := by
  have h : HasFDerivAt (fun u => tupleTraces (ψ u)) _ x :=
    (analyticAt_tupleTraces (ψ x)).differentiableAt.hasFDerivAt.comp x
      hψ.differentiableAt.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The symplectic form has no radical on a slice. -/
theorem eq_zero_of_twistedSurfaceForm_eq_zero {g : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ψ : E → SurfaceTuple g} {x : E} (hψ : AnalyticAt ℂ ψ x)
    (hT : ∀ᶠ u in 𝓝 x, ψ u ∈ twistedRepresentations g)
    (hinj : ∀ u X, X.trace = 0 → fderiv ℂ ψ x u = conjVector (ψ x) X → u = 0)
    (hspan : ∀ v ∈ twistedTangent (ψ x), ∃ u X, v = fderiv ℂ ψ x u + conjVector (ψ x) X) {u : E}
    (hu : ∀ v, twistedSurfaceForm ψ x u v = 0) : u = 0 := by
  have hy := hT.self_of_nhds
  have hmem := fderiv_mem_twistedTangent hψ hT u
  obtain ⟨X, hX, h⟩ := exists_eq_conjVector hy hmem fun w hw => by
    obtain ⟨v, X, rfl⟩ := hspan w hw
    have h' := twistedCharacterForm_conjVector hy X (mem_twistedTangent.1 hmem).1
    rw [(mem_twistedTangent.1 hmem).2, map_zero, LinearMap.zero_apply,
      ← (twistedCharacterForm_isAlt _).neg_eq, neg_eq_zero] at h'
    rw [map_add, h', add_zero]
    exact hu v
  exact hinj u X hX h

/-- **The traces of twisted representations are a complex symplectic manifold.** -/
theorem isSymplecticAt_twistedTraces {n : ℕ}
    {β : TraceSpace (n + 1) → LinearMap.BilinForm ℂ (TraceSpace (n + 1))}
    (hβ : ∀ y ∈ twistedRepresentations (n + 1), ∀ v ∈ twistedTangent y, ∀ w ∈ twistedTangent y,
      β (tupleTraces y) (fderiv ℂ tupleTraces y v) (fderiv ℂ tupleTraces y w) =
        twistedCharacterForm (n + 1) y v w)
    {t : TraceSpace (n + 1)} (ht : t ∈ twistedTraces (n + 1)) :
    IsSymplecticAt (n * 3) (twistedTraces (n + 1)) β t := by
  obtain ⟨y, hy, rfl⟩ := ht
  obtain ⟨ψ, hψ, rfl, hT, hinj, hspan, hloc⟩ := exists_slice hy
  have hmem := fun v => fderiv_mem_twistedTangent hψ hT v
  have hform : ∀ v w, pullbackCoeff β (fun u => tupleTraces (ψ u)) v w =ᶠ[𝓝 0]
      fun u => twistedSurfaceForm ψ u v w := fun v w => by
    filter_upwards [hψ.eventually_analyticAt, hT.eventually_nhds] with u hu huT
    rw [pullbackCoeff, fderiv_tupleTraces_comp hu, fderiv_tupleTraces_comp hu]
    exact hβ _ huT.self_of_nhds _ (fderiv_mem_twistedTangent hu huT v) _
      (fderiv_mem_twistedTangent hu huT w)
  refine ⟨fun u => tupleTraces (ψ u), ⟨(analyticAt_tupleTraces _).comp hψ, rfl, ?_,
    hT.mono fun u hu => ⟨_, hu, rfl⟩, fun s hs => ?_⟩, fun v w =>
      (analyticAt_twistedSurfaceForm hψ v w).congr (hform v w).symm, fun u v w => ?_,
    fun u hu => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    rw [fderiv_tupleTraces_comp hψ] at hu
    obtain ⟨X, hX, h⟩ := exists_eq_conjVector_of_fderiv_tupleTraces hy
      (mem_twistedTangent.1 (hmem u)).1 hu
    exact hinj u X hX h
  · obtain ⟨O, hO, h⟩ := exists_conjugation_mem hy (hloc _ hs)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨O, hO, ?_⟩
    rintro _ ⟨hzO, z, hz, rfl⟩
    obtain ⟨A, hA⟩ := h z hz.1 hzO
    obtain ⟨B, u, hu, h⟩ := hA (conjugation_mem_twistedRepresentations A hz)
    have hu : tupleTraces (ψ u) ∈ s := hu
    rwa [← h, tupleTraces_conjugation, tupleTraces_conjugation] at hu
  · rw [(hform v w).fderiv_eq, (hform w u).fderiv_eq, (hform u v).fderiv_eq]
    exact fderiv_twistedSurfaceForm_cyclic hψ hT u v w
  · exact eq_zero_of_twistedSurfaceForm_eq_zero hψ hT hinj hspan fun v =>
      (hform u v).self_of_nhds.symm.trans (hu v)

end FurtherTheory.LagrangianFloer

end

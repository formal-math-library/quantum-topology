/-
Operators which are comparable with operators with given limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FarOperators

/-!
# Comparable operators have the same limits

An operator which differs from an operator with given limits at the ends by a limit of operators of
finite rank has the same limits.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.hull_endClass`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (approximable mem_approximable_comp)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators which are comparable have the same limits if the limits of small operators are zero.
-/
private theorem hull_endClass_of {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
    [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
    [Fintype κ] {l : Filter ι} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
    {K : ∀ k, E₀ k →L[ℝ] F₀ k} {D : E →L[ℝ] F} (h : ∀ C ∈ approximable E F, ∀ k,
      IsSplitting l (P k) (fun _ => C) (C.prodMap 0)) :
    hull (endClass l P D K) = endClass l P D K := by
  refine Subset.antisymm (fun T ⟨T₀, hT₀, hC⟩ => ⟨hT₀.1.mono fun a ha => ?_, fun k => ?_⟩)
    (subset_hull _)
  · have h1 := add_mem ha (mem_approximable_comp hC (core P a))
    rwa [← ContinuousLinearMap.add_comp, add_comm, sub_add_sub_cancel] at h1
  · have h1 := (hT₀.2 k).add (h _ hC k)
    have h2 : T₀.prodMap (K k) + (T - T₀).prodMap 0 = T.prodMap (K k) :=
      ContinuousLinearMap.ext fun v => Prod.ext (add_sub_cancel _ _) (add_zero _)
    rw [h2] at h1
    simpa using h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {κ : Type*} [Fintype κ] {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V}
  {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hF : ∀ k, (F' k).IsIdentification F (Φ k).map) {D : F.jets →L[ℝ] Lp W 2 T.volume}
  {K : ∀ k, (F' k).jets →L[ℝ] Lp W 2 (Φ k).frame.cylinder.volume}

/-- **Operators which are comparable** with operators with given limits have these limits. -/
theorem IsEndSystem.hull_endClass :
    hull (endClass atTop (fun k => h.pieces k W (hF' k) (hF k)) D K) =
      endClass atTop (fun k => h.pieces k W (hF' k) (hF k)) D K :=
  hull_endClass_of fun _ hC k => h.isSplitting_of_isSmallFarOut (hF' k) (hF k)
    (isSmallFarOut_of_mem_approximable _ hC)

end FurtherProofs.InstantonKnot

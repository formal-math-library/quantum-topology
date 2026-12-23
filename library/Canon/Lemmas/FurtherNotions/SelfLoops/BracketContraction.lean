/-
The contraction with the bracket of an edge from a vertex to itself.
-/
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.SmoothPart

/-!
# The contraction with the bracket of an edge from a vertex to itself

The contraction `(x, y, z) ↦ B x [y, z]` of a vertex makes of an edge from this vertex to itself a
two-form on the manifold with values in the dual of the Lie algebra.  It is the limit of the
contraction of the kernel at two points that come together, and for a kernel with a smooth part on
the diagonal it is the contraction of the smooth part.

## Main definitions

* `FurtherNotions.SelfLoops.pairContraction`: the contraction at two points.
* `FurtherNotions.SelfLoops.IsBracketContraction`: its limit.

## Main results

* `FurtherNotions.SelfLoops.isBracketContraction_congr`: the values over the diagonal play no part.
* `FurtherNotions.SelfLoops.isBracketContraction_iff`: the contraction of the smooth part.

This file contains lemmas and auxiliary definitions only.
-/

open Module Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SelfLoops

section Definitions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}

/-- The contraction with the bracket of the two indices of `L`, read at the points `q` of the
fibres, at the pair of points `(x, y)` on the vectors `v` and `w` of the chart at `x`, put at both
points: `∑ B b_a [b_c, b_d] L_cd(x, y)`. -/
def pairContraction (B : LinearMap.BilinForm ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) (a : Fin (finrank ℝ E)) (x y : M) (v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
    kernelComponent L q (b c) (b d) (x, y)
      ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)]

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]

/-- The family `J` is the limit at the diagonal of the contraction of the kernel `L` with the
bracket, the indices at nearby points being compared along parallel sections. -/
def IsBracketContraction {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] ℝ)) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
    ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U, ∀ (a : Fin (finrank ℝ E))
      (v w : EuclideanSpace ℝ (Fin 3)),
      Tendsto (fun y => pairContraction I B b L s a x y v w) (𝓝[≠] x) (𝓝 (J (s x) ![v, w] (b a)))

end Definitions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {J : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] ℝ)}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The contraction depends on the kernel at distinct points only. -/
theorem isBracketContraction_congr (hJ : IsBracketContraction Θ B L J)
    (hL : ∀ p q, P.proj p ≠ P.proj q → L' p q = L p q) : IsBracketContraction Θ B L' J := by
  refine fun b hb U s hs x hx a v w => (hJ b hb U s hs x hx a v w).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hs.1.mem_nhds hx), self_mem_nhdsWithin] with y hy hne
  have h : L (s x) (s y) = L' (s x) (s y) :=
    (hL _ _ (by rw [(hs.2.2 x hx).1, (hs.2.2 y hy).1]; exact Ne.symm hne)).symm
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    congrArg (structureConstant I (G := G) B b a c d * ·) ?_
  show L (s x) (s y) _ (b c) (b d) = L' (s x) (s y) _ (b c) (b d)
  rw [h]

omit [T2Space G] [CompactSpace G] in
/-- The contraction of a kernel with the bracket tends to that of its smooth part. -/
theorem tendsto_pairContraction (h : Gauge.HasDiagonalValue Θ L)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s)
    {x : M} (hx : x ∈ U) (a : Fin (finrank ℝ E)) (v w : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun y => pairContraction I (G := G) B b L s a x y v w) (𝓝[≠] x)
      (𝓝 (∑ c, ∑ d, structureConstant I (G := G) B b a c d *
        L (s x) (s x) ![(v, v), (w, w)] (b c) (b d))) := by
  have hanti : ∀ c d, structureConstant I (G := G) B b a c d =
      -structureConstant I (G := G) B b a d c := fun c d => by
    rw [structureConstant_eq, structureConstant_eq,
      (modelBracket_linear I G (b c) (b c) (b d) 1).2.2.2.2, map_neg]
  refine (tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ =>
    (h U s hs x hx v w (b c) (b d)).const_mul _).congr fun y => ?_
  have hsum : ∀ f : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ,
      ∑ c, ∑ d, structureConstant I (G := G) B b a c d * ((f c d - f d c) / 2) =
        ∑ c, ∑ d, structureConstant I (G := G) B b a c d * f c d := by
    intro f
    have h1 : ∑ c, ∑ d, structureConstant I (G := G) B b a c d * f d c =
        -∑ c, ∑ d, structureConstant I (G := G) B b a c d * f c d := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by rw [hanti d c, neg_mul]
    have h2 : ∀ c d, structureConstant I (G := G) B b a c d * ((f c d - f d c) / 2) =
        (structureConstant I (G := G) B b a c d * f c d) / 2 -
          (structureConstant I (G := G) B b a c d * f d c) / 2 := fun c d => by ring
    simp only [h2, Finset.sum_sub_distrib, ← Finset.sum_div, h1]
    ring
  exact hsum _

/-- **The contraction of an edge from a vertex to itself is the contraction of the smooth part** of
the kernel with the bracket. -/
theorem isBracketContraction_iff (h : Gauge.HasDiagonalValue Θ L) :
    IsBracketContraction Θ B L J ↔
      ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
        ∀ (p : P.E) (a : Fin (finrank ℝ E)) (v w : EuclideanSpace ℝ (Fin 3)), J p ![v, w] (b a) =
          ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
            L p p ![(v, v), (w, w)] (b c) (b d) := by
  refine ⟨fun hJ b hb p a v w => ?_, fun hJ b hb U s hs x hx a v w => ?_⟩
  · obtain ⟨U, s, -, hpU, hs, hsp⟩ := exists_isParallelSection Θ p isOpen_univ trivial
    have := neBot_punctured_nhds (P.proj p)
    have h1 := hJ b hb U s hs _ hpU a v w
    have h2 := tendsto_pairContraction h (B := B) b hs hpU a v w
    rw [hsp] at h1 h2
    exact tendsto_nhds_unique h1 h2
  · rw [hJ b hb]
    exact tendsto_pairContraction h b hs hx a v w

end FurtherNotions.SelfLoops

end

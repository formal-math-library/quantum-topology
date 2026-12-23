/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcElement

/-!
# The cluster variables of a surface without punctures

All marked points lie on the boundary, and the seed has the signed adjacency matrix of an ideal
triangulation. Then the arcs name the cluster variables: different arcs have different variables,
the clusters belong to the ideal triangulations, and the variable of an arc that is crossed is the
sum over the perfect matchings of the snake graph of any crossing sequence of it.

## Main results

* `MarkedSurface.arcWeight_eq`, `MarkedSurface.arcCoefficient_eq`: no arc encloses another one.
* `MarkedSurface.IsClusterArcCorrespondence.bijective_arc`, `apply_arc`: the correspondence is one
  with the arcs.
* `FurtherTheory.MarkedSurface.exists_arcVariable`: the names, with their properties.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

/-- Without punctures no arc cuts out a once-punctured monogon. -/
theorem not_cutsOutOncePuncturedMonogon (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (R : Realisation o T) (γ : Arc (𝓡∂ 2) M) : ¬ γ.CutsOutOncePuncturedMonogon := fun h => by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -⟩ := R.exists_isPositiveLift
  have := L.isFareyAction
  obtain ⟨a, q, hq⟩ := (cutsOutOncePuncturedMonogon_iff L).1 h
  have h := (isPuncture_markedPoint_iff L q).2 hq.ends_eq.1
  exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 h.2 (hbd _ h.1)

/-- Without punctures no arc of a triangulation encloses another one. -/
theorem enclosedLabels_eq_empty (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (R : Realisation o T)
    (i : Fin n) : enclosedLabels T i = ∅ :=
  Finset.filter_eq_empty_iff.2 fun r _ ⟨q, _, C, C', hC, _, e, he, hcirc, _, hb⟩ =>
    not_cutsOutOncePuncturedMonogon hbd R _ ⟨C, hC, e, he, hcirc, by rw [hb, ncard_singleton]⟩

/-- Without punctures every arc weighs its variable. -/
theorem arcWeight_eq (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (R : Realisation o T) {K : Type*}
    [CommMonoid K] (x : Fin n → K) : arcWeight T x = x := funext fun i => by
  simp [arcWeight, enclosedLabels_eq_empty hbd R]

/-- Without punctures every arc has its own coefficient. -/
theorem arcCoefficient_eq (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (R : Realisation o T) {K : Type*}
    [CommGroup K] (y : Fin n → K) : arcCoefficient T y = y := funext fun i => by
  simp [arcCoefficient, enclosedLabels_eq_empty hbd R]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- Without punctures every tagged arc is plain. -/
theorem TaggedArc.notched_eq_empty_of_boundary (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (α : TaggedArc (𝓡∂ 2) M) : α.notched = ∅ := eq_empty_iff_forall_notMem.2 fun q hq => by
  have h := (α.notched_subset hq).2
  exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 h.2 (hbd q h.1)

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P F : Type*}
  [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)} {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}

/-- **Without punctures the cluster variables are in bijection with the arcs.** -/
theorem IsClusterArcCorrespondence.bijective_arc (h : IsClusterArcCorrespondence T S₀ φ)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) : Bijective fun z => (φ z).arc := by
  obtain ⟨o, -, -, R, -⟩ := h.isBordered
  have hn := TaggedArc.notched_eq_empty_of_boundary hbd
  refine ⟨fun z w e => h.injective (TaggedArc.ext e ((hn _).trans (hn _).symm)), fun γ => ?_⟩
  obtain ⟨z, -, hz⟩ := h.bijOn.surjOn (show (⟨γ, ∅, empty_subset _,
    not_cutsOutOncePuncturedMonogon hbd R γ⟩ : TaggedArc (𝓡∂ 2) M) ∈ _ from fun _ _ => rfl)
  exact ⟨z, congrArg TaggedArc.arc hz⟩

/-- Without punctures the arcs of the triangulation name the initial variables. -/
theorem IsClusterArcCorrespondence.apply_arc (h : IsClusterArcCorrespondence T S₀ φ)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {a : Arc (𝓡∂ 2) M → F} (ha : ∀ z, a (φ z).arc = z.1)
    (i : Fin n) : a (T i) = S₀.x i := by
  rcases h.isTaggedVersion i ⟨_, mem_biUnion Relation.ReflTransGen.refl ⟨i, rfl⟩⟩ rfl with
    ⟨r, q, -, -, hn⟩ | ⟨-, e, -⟩
  · exact (singleton_ne_empty q (hn.symm.trans (TaggedArc.notched_eq_empty_of_boundary hbd _))).elim
  · rw [← e, ha]

end MarkedSurface

namespace FurtherTheory.MarkedSurface

open _root_.MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The variables of the arcs.** Without punctures there is one cluster variable for each arc.
The clusters are those of ideal triangulations, the initial one that of `T`, and the variable of an
arc outside `T` satisfies the equation of the perfect matchings of every crossing sequence. -/
theorem exists_arcVariable (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (R : Realisation o T) (hB₀ : S₀.B = R.matrix) :
    ∃ var : Arc (𝓡∂ 2) M → F, Injective var ∧ S₀.clusterVariables = range var ∧
      (∀ i, var (T i) = S₀.x i) ∧
      (∀ U, S₀.Reachable U → ∃ T' : Fin n → Arc (𝓡∂ 2) M, IsIdealTriangulation (range T') ∧
        U.x = var ∘ T') ∧
      ∀ γ ∉ range T, ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d),
        c.IsCrossingSequence γ → ∀ (Pmin : Finset c.SnakeEdge)
          (J : Finset c.SnakeEdge → Finset (Fin d)), c.IsMinimalMatching Pmin →
        (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
        ∃ s : P,
          (s : WithZero P) =
            ∑ Q ∈ c.perfectMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * var γ =
            ∑ Q ∈ c.perfectMatchings,
              SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.matchingWeight S₀.x Q := by
  obtain ⟨φ, hφ⟩ := exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩
  obtain ⟨var, hvar, hT, hsum⟩ := exists_arcElement hS R hB₀
  simp only [arcWeight_eq hbd R, arcCoefficient_eq hbd R] at hT hsum
  have hn := TaggedArc.notched_eq_empty_of_boundary hbd
  have hb := hφ.bijective_arc hbd
  have hval : ∀ z, z.1 = var (φ z).arc := fun z => (hvar φ hφ).1 z (hn _)
  refine ⟨var, fun γ δ e => ?_, Set.ext fun z => ⟨fun hz => ⟨_, (hval ⟨z, hz⟩).symm⟩, ?_⟩, hT,
    fun U hU => ?_, fun γ hγ d c hc Pmin J hmin hJ => ?_⟩
  · obtain ⟨z, rfl⟩ := hb.2 γ
    obtain ⟨w, rfl⟩ := hb.2 δ
    exact congrArg (fun z => (φ z).arc) (Subtype.ext ((hval z).trans (e.trans (hval w).symm)))
  · rintro ⟨γ, rfl⟩
    obtain ⟨z, rfl⟩ := hb.2 γ
    exact hval z ▸ z.2
  · obtain ⟨hpair, hmax⟩ := hφ.isTaggedTriangulation hU
    refine ⟨fun i => (φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩).arc, ⟨?_, fun γ hγ => ?_⟩,
      funext fun i => hval ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact (hpair ⟨i, rfl⟩ ⟨j, rfl⟩ fun e => hij (congrArg TaggedArc.arc e)).1
    · obtain ⟨z, rfl⟩ := hb.2 γ
      obtain ⟨i, hi⟩ := hmax (φ z) (by
        rintro _ ⟨i, rfl⟩
        refine ⟨hγ _ ⟨i, rfl⟩, fun _ _ _ _ => by rw [hn, hn], fun _ => ?_⟩
        exact Quot.inductionOn (φ z).arc fun C => C.2.1.elim fun g hg =>
          ⟨g 0, ⟨hg.2.1 ▸ mem_range_self 0, hg.2.2.1⟩, by rw [hn, hn]⟩)
      exact ⟨i, congrArg TaggedArc.arc hi⟩
  · obtain ⟨s, hs, -, e⟩ := hsum γ hγ d c hc Pmin hmin J hJ
    exact ⟨s, hs, e⟩

end FurtherTheory.MarkedSurface

end

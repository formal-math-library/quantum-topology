/-
Analytic data with another open set and other marked points.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.EN.Density
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance

/-!
# Analytic data with other marked points

The paths of given analytic data of a diagram are often the complex structure on more tuples than
asked.  Then the tuples with a point in some open set of the surface may be added to the open set of
the data, any finite set of points in it may be marked, and a closed set of tuples without repeated
and marked points may be taken out.

## Main results

* `FurtherTheory.FloerNaturality.isNearlySymmetricPathFor_union`: a path for a larger open set.
* `FurtherTheory.FloerNaturality.isNearlySymmetricPathFor_sdiff`: a path for a smaller open set.
* `FurtherTheory.FloerNaturality.exists_analyticData`: the data.
-/

open Set SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

namespace FurtherTheory.FloerNaturality

open FloerAnalysis

/-- A nearly symmetric path is nearly symmetric for a larger open set if it is the complex structure
there. -/
theorem isNearlySymmetricPathFor_union {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {V V' : Set X}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor q V g J)
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V', ∀ v : Fin d → ℂ, J s x v = Complex.I • v) :
    IsNearlySymmetricPathFor q (V ∪ V') g J :=
  ⟨hJ.1, fun s hs x hx => hx.elim (hJ.2.1 s hs x) (hI s hs x),
    fun s hs p hp => hJ.2.2 s hs p fun h => hp (Or.inl h)⟩

/-- A nearly symmetric path is nearly symmetric for a smaller open set if the tuples taken out have
no repeated points. -/
theorem isNearlySymmetricPathFor_sdiff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {V K : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hK : ∀ y ∈ K, (points y).Nodup) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (V \ K) g J := by
  refine ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x hx.1, fun s hs p hp v w hv hw => ?_⟩
  by_cases hV : SymmetricProductSpace.mk p ∈ V
  · have hinj : Function.Injective p :=
      nodup_points_mk.1 (hK _ (not_not.1 fun h => hp ⟨hV, h⟩))
    have hw' : mkDeriv p w = mkDeriv p (Complex.I • v) := by
      rw [mkDeriv_smul_I]
      exact hw.trans (hJ.2.1 s hs _ hV _)
    obtain rfl := (bijective_mkDeriv hinj).1 hw'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
    refine Finset.sum_pos' (fun j _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hg]
      by_cases h0 : v j = 0
      · rw [h0]
        exact (map_zero (g.inner (p j) (0 : ℂ))).ge
      · exact (g.pos (p j) (v j) h0).le
    · rw [Pi.smul_apply, smul_eq_mul, hg]
      exact g.pos (p k) (v k) hk
  · exact hJ.2.2 s hs p hV v w hv hw

/-- The tuples with a point in a set form an open set if it is open and a closed one if it is
closed. -/
theorem isOpen_and_isClosed_setOf_exists_mem {S : Type*} [TopologicalSpace S] {d : ℕ} {U : Set S} :
    (IsOpen U → IsOpen {y : SymmetricProductSpace S d | ∃ a ∈ points y, a ∈ U}) ∧
      (IsClosed U → IsClosed {y : SymmetricProductSpace S d | ∃ a ∈ points y, a ∈ U}) := by
  have h : (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) ⁻¹'
      {y | ∃ a ∈ points y, a ∈ U} = ⋃ k, (fun p : Fin d → S => p k) ⁻¹' U := by
    ext p
    simp [mem_points_mk]
  exact ⟨fun hU => isQuotientMap_mk.isOpen_preimage.1
      (h ▸ isOpen_iUnion fun k => hU.preimage (continuous_apply k)),
    fun hU => isQuotientMap_mk.isClosed_preimage.1
      (h ▸ isClosed_iUnion_of_finite fun k => hU.preimage (continuous_apply k))⟩

/-- **Analytic data with other marked points.**  The tuples with a point in the open set `U`, whose
closure is off the circles, are added to the open set of the data, the points of `B`, each of them
in `U` or marked before, are marked, and a closed set `K` of tuples without repeated and marked
points is taken out. -/
theorem exists_analyticData_of_subset_union {D : PointedDiagram} (A : AnalyticData D)
    {U F B : Set D.Surface} (hU : IsOpen U) (hF : IsClosed F) (hUF : U ⊆ F)
    (hFc : Disjoint F (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)) (hB : B.Finite)
    (hBU : B ⊆ U ∪ A.marked) (hw : ∀ m, D.w m ∈ B)
    (hmeet : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) B)
    {K : Set (SymmetricProductSpace D.Surface D.d)} (hK : IsClosed K)
    (hnd : ∀ y ∈ K, (points y).Nodup) (hKB : ∀ y ∈ K, ∀ a ∈ points y, a ∉ B) :
    ∃ A' : AnalyticData D, A'.metric = A.metric ∧
      A'.nearDiagonal = (A.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ U}) \ K := by
  obtain ⟨-, hBc, hV, hdiag, hVB, -, hg⟩ := A.isData
  have hcl : Disjoint (closure (A.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ U}))
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [closure_union, disjoint_union_left]
    have hsub : {y : SymmetricProductSpace D.Surface D.d | ∃ a ∈ points y, a ∈ U} ⊆
        {y | ∃ a ∈ points y, a ∈ F} := fun y ⟨a, ha, haU⟩ => ⟨a, ha, hUF haU⟩
    refine ⟨A.disjoint_closure, Disjoint.mono_left
      (closure_minimal hsub (isOpen_and_isClosed_setOf_exists_mem.2 hF)) (disjoint_left.2 ?_)⟩
    rintro y ⟨a, ha, haF⟩ hy
    have hoff : ∀ k, a ∉ (range ∘ D.lower) k ∧ a ∉ (range ∘ D.upper) k := fun k =>
      ⟨fun h => disjoint_left.1 hFc haF (mem_iUnion.2 ⟨k, Or.inl h⟩),
        fun h => disjoint_left.1 hFc haF (mem_iUnion.2 ⟨k, Or.inr h⟩)⟩
    exact hy.elim (fun hy => Stab.notMem_points_of_mem_torus (fun k => (hoff k).1) hy ha)
      fun hy => Stab.notMem_points_of_mem_torus (fun k => (hoff k).2) hy ha
  have hcl' := hcl.mono_left (closure_mono sdiff_subset : closure
    ((A.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ U}) \ K) ⊆ _)
  exact ⟨{ marked := B
           nearDiagonal := (A.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ U}) \ K
           metric := A.metric
           isData := by
            refine ⟨hB, (disjoint_union_left.2 ⟨hFc.mono_left hUF, hBc⟩).mono_left hBU,
              (hV.union (isOpen_and_isClosed_setOf_exists_mem.1 hU)).sdiff hK, ?_, ?_,
              hcl'.mono_left subset_closure, hg⟩
            · rintro _ ⟨p, hp, rfl⟩
              exact ⟨Or.inl (hdiag ⟨p, hp, rfl⟩), fun h => hp (nodup_points_mk.1 (hnd _ h))⟩
            · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
              exact ⟨(hBU hk).symm.imp (fun h => hVB ⟨p, ⟨k, h⟩, rfl⟩)
                fun h => ⟨p k, mem_points_mk.2 ⟨k, rfl⟩, h⟩,
                fun h => hKB _ h _ (mem_points_mk.2 ⟨k, rfl⟩) hk⟩
           meetsEveryRegion := hmeet
           disjoint_closure := hcl'
           w_mem := hw }, rfl, rfl⟩

/-- **Analytic data with other marked points**, all in the open set that is added. -/
theorem exists_analyticData {D : PointedDiagram} (A : AnalyticData D) {U F B : Set D.Surface}
    (hU : IsOpen U) (hF : IsClosed F) (hUF : U ⊆ F)
    (hFc : Disjoint F (⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k)) (hB : B.Finite)
    (hBU : B ⊆ U) (hw : ∀ m, D.w m ∈ B)
    (hmeet : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) B)
    {K : Set (SymmetricProductSpace D.Surface D.d)} (hK : IsClosed K)
    (hnd : ∀ y ∈ K, (points y).Nodup) (hKB : ∀ y ∈ K, ∀ a ∈ points y, a ∉ B) :
    ∃ A' : AnalyticData D, A'.metric = A.metric ∧
      A'.nearDiagonal = (A.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ U}) \ K :=
  exists_analyticData_of_subset_union A hU hF hUF hFc hB (hBU.trans subset_union_left) hw hmeet hK
    hnd hKB

end FurtherTheory.FloerNaturality

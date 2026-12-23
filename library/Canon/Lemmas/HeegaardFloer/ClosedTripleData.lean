/-
The closure of the open set in data for nearly symmetric almost complex structures.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram
import Canon.HeegaardFloer.CobordismMap
import Canon.Sutured.Floer

/-!
# The open set of nearly symmetric structures and the tori

In the source the closure of the open set `V` of a triple `(j, η, V)` misses the two tori.
`HeegaardFloer.IsNearlySymmetricData` asks this of `V` alone.  Here the condition of the source is
`HeegaardFloer.IsClosedNearlySymmetricData`, and the data from which Floer homology is computed in
this library all have it.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The *data `(j, η, V)` of the source* for nearly symmetric almost complex structures: `V` is open,
contains the diagonal and every unordered tuple with a point of `B`, and its closure does not meet
`T`, the union of the two tori; and `g` is the Hermitian metric of a Kähler form.

See more: ozsvath-szabo-holomorphic-disks p.19 -/
def IsClosedNearlySymmetricData [IsManifold 𝓘(ℝ, ℂ) ∞ S] (q : (Fin d → S) → X) (B : Set S)
    (T : Set X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop :=
  IsOpen V ∧ q '' {p | ¬ Function.Injective p} ⊆ V ∧ q '' {p | ∃ k, p k ∈ B} ⊆ V ∧
    Disjoint (closure V) T ∧
      ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w

/-- The data of the source are those of the library for which the closure of `V` misses the tori. -/
theorem isClosedNearlySymmetricData_iff [IsManifold 𝓘(ℝ, ℂ) ∞ S] {q : (Fin d → S) → X}
    {B : Set S} {T V : Set X}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p} :
    IsClosedNearlySymmetricData q B T V g ↔
      IsNearlySymmetricData q B T V g ∧ Disjoint (closure V) T :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₃, h₄.mono_left subset_closure, h₅⟩, h₄⟩,
    fun ⟨⟨h₁, h₂, h₃, _, h₅⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- Where a nearly symmetric structure exists and the closure of `V` misses the tori, as the
statements on hat, grid and knot Floer homology ask, the data are those of the source. -/
theorem isClosedNearlySymmetricData_of_exists (h : ∃ J, IsNearlySymmetric a b B V g J)
    (hV : Disjoint (closure V) (torus a ∪ torus b)) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk B (torus a ∪ torus b) V g :=
  let ⟨_, hJ⟩ := h
  isClosedNearlySymmetricData_iff.2 ⟨hJ.1.2.2, hV⟩

/-- The data of a **Heegaard diagram** of a three-manifold are those of the source. -/
theorem AnalyticDiagram.isClosedNearlySymmetricData {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk D.marked
      (torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper)) D.nearDiagonal D.metric :=
  isClosedNearlySymmetricData_of_exists D.exists_isNearlySymmetric D.disjoint_closure

end HeegaardFloer

open HeegaardFloer

/-- The data of a **pointed diagram** are those of the source. -/
theorem FloerAnalysis.AnalyticData.isClosedNearlySymmetricData {D : FloerAnalysis.PointedDiagram}
    (A : FloerAnalysis.AnalyticData D) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk A.marked
      (torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper)) A.nearDiagonal A.metric :=
  isClosedNearlySymmetricData_of_exists A.exists_isNearlySymmetric A.disjoint_closure

/-- The data of a **diagram with several families** of circles are those of the source for any two
of them. -/
theorem FloerAnalysis.MultiAnalyticData.isClosedNearlySymmetricData {n : ℕ}
    {D : FloerAnalysis.MultiDiagram n} (A : FloerAnalysis.MultiAnalyticData D) (i j : Fin n) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk A.marked
      (torus (Set.range ∘ D.curve i) ∪ torus (Set.range ∘ D.curve j)) A.nearDiagonal A.metric :=
  isClosedNearlySymmetricData_of_exists (A.exists_isNearlySymmetric.imp fun _ h => h i j)
    (Set.disjoint_union_right.2 ⟨A.disjoint_closure i, A.disjoint_closure j⟩)

/-- The data of a **Heegaard triple** are those of the source for each two of the families. -/
theorem FloerAnalysis.TripleData.isClosedNearlySymmetricData {X : FloerAnalysis.BasedThreeManifold}
    {D : AnalyticDiagram X.orientation} (T : FloerAnalysis.TripleData D) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk T.marked
        (torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper)) T.nearDiagonal T.metric ∧
      IsClosedNearlySymmetricData SymmetricProductSpace.mk T.marked
        (torus (Set.range ∘ D.upper) ∪ torus (Set.range ∘ T.third)) T.nearDiagonal T.metric ∧
      IsClosedNearlySymmetricData SymmetricProductSpace.mk T.marked
        (torus (Set.range ∘ T.third) ∪ torus (Set.range ∘ D.lower)) T.nearDiagonal T.metric := by
  obtain ⟨J, h₁, h₂, h₃⟩ := T.exists_isNearlySymmetric
  have h := T.disjoint_closure
  rw [Set.disjoint_union_right, Set.disjoint_union_right] at h
  exact ⟨isClosedNearlySymmetricData_of_exists ⟨J, h₁⟩ (Set.disjoint_union_right.2 h.1),
    isClosedNearlySymmetricData_of_exists ⟨J, h₂⟩ (Set.disjoint_union_right.2 ⟨h.1.2, h.2⟩),
    isClosedNearlySymmetricData_of_exists ⟨J, h₃⟩ (Set.disjoint_union_right.2 ⟨h.2, h.1.1⟩)⟩

/-- The data of the **triangles of a cobordism map** are those of the source. -/
theorem FloerAnalysis.IsCobordismMap.AreTriangleData.isClosedNearlySymmetricData {S : Type*}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {a b c : Fin d → Circle → S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : FloerAnalysis.IsCobordismMap.AreTriangleData a b c z B V)
    (hJ : ∃ J, IsNearlySymmetric (Set.range ∘ b) (Set.range ∘ c) B V g J) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk B
      (torus (Set.range ∘ b) ∪ torus (Set.range ∘ c)) V g :=
  isClosedNearlySymmetricData_of_exists hJ (h.2.2.2.mono_right
    (Set.union_subset_union_left _ Set.subset_union_right))

/-- The data of a **surface with sutures** are those of the source. -/
theorem Sutured.SurfaceFloerData.isClosedNearlySymmetricData {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S}
    (T : Sutured.SurfaceFloerData a b) :
    IsClosedNearlySymmetricData SymmetricProductSpace.mk T.marked (torus a ∪ torus b)
      T.nearDiagonal T.metric :=
  isClosedNearlySymmetricData_of_exists T.exists_isNearlySymmetric T.disjoint_closure

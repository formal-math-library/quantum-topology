/-
The signed ends at the four vertices of the rectangles of a moved family.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Proofs.Core
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedVertices
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVertexAssembly

/-!
# The signed ends at the four vertices

A rectangle of index `-1` that is regular in each turn of height at least a fifth and a regular
disc of index one at one of its vertices form a signed end of the rectangles of the spliced class:
its sign directs the configuration in the frame where the vertex is at an infinite end, up to the
signs by which the turns to that frame carry the coordinates (Ozsváth and Szabó, proof of Theorem
8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_first`, `FloerTheory.RectangleSigns.isSignedEnd_second`,
  `FloerTheory.RectangleSigns.isSignedEnd_third`, `FloerTheory.RectangleSigns.isSignedEnd_last`: the
  four ends.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal
open Duality (halfTurn classMap)
open FloerTheory.SignedRectangles

noncomputable section

namespace FloerTheory.RectangleSigns

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : Topology.IsEmbedding e)

private theorem sign_mul {m n : ℤ} (hm : m = 1 ∨ m = -1) (hn : n = 1 ∨ n = -1) :
    m * n = 1 ∨ m * n = -1 :=
  Int.isUnit_iff.1 ((Int.isUnit_iff.2 hm).mul (Int.isUnit_iff.2 hn))

/-- Charts pass to the turned space. -/
theorem exists_chart_turned {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X]
    {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {Ta Tb Tc Td : Set X} {x y z v : X} {k : RectangleClass Ta Tb Tc Td x y z v}
    (hchart : ∀ m : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, m ∈ e.source)
    (m : rectangleModuli (turnedFamily J) (turnClass k)) :
    ∃ e : OpenPartialHomeomorph ↥(rectangleModuli (turnedFamily J) (turnClass k)) ℝ,
      m ∈ e.source := by
  obtain ⟨e, he⟩ := hchart ((turnHomeomorph k).symm m)
  exact ⟨(turnHomeomorph k).symm.toOpenPartialHomeomorph.trans e, ⟨trivial, he⟩⟩

section Frame

variable {a b c g : Fin N} (hab : a ≠ b) (hbc : b ≠ c) (hcg : c ≠ g) (hga : g ≠ a) (hac : a ≠ c)
  {P : Fin 4 → D.PathOn} {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hp : 2 < p) (hp' : p ≠ ⊤)
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v w : SymmetricProductSpace D.Surface D.d}
  {R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hq : q ∈ rectangleModuli J R)
  (hqreg : IsRegularRectangle (D.curve a) (D.curve b) (D.curve c) (D.curve g) p J q)
  (hR : Polygon.IsRectangleClassIndex (D.curve a) (D.curve b) (D.curve c) (D.curve g) R (-1))
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {τ : ℤ}
include hab hbc hcg hga hac hp hp' hP hJ hq hqreg hR

/-- **The end at `i`** of the rectangles of the class of the splice. -/
theorem isSignedEnd_frameEndSet_last
    {φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve g)) v w}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve g)) v w φ)
    (hureg : TR.IsRegularDisc p (P 3) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve g))
      v w u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve g) φ 1)
    {κ : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z w}
    (hκ : κ = spliceRectangleLast R φ) (hτ : τ = 1 ∨ τ = -1)
    {𝒞 : Set (Set ↥(rectangleModuli J κ) × (↥(rectangleModuli J κ) → ℝ))}
    (hchart : ∀ m : rectangleModuli J κ,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J κ) ℝ, m ∈ e.source)
    (hdir : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      IsDirectedVertex false x y z v w q u J (P 3) p 𝒞 τ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd 𝒞 (frameEndSet (fun m : ↥(rectangleModuli J κ) => m.1.2) (fun m => m.1.1) false
      q.1 q.2 u) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four a b c g
  obtain ⟨hh, hW, -, hWq⟩ := id hq
  obtain ⟨-, hWw, huq, -⟩ := id hu
  refine isSignedEnd_frameEndSet_of_class Δ hemb hp hp' hab hbc hcg hga hac hP hJ hq hqreg hR
    false hu hureg hφ hτ hchart hdir ?_
  rw [hκ, ← hWq, ← huq]
  exact exists_rectangleClass_eq_spliceRectangleLast hNc hNo hNd hh hW hWw

/-- **The end at `-i`** of the rectangles of the class of the splice. -/
theorem isSignedEnd_frameEndSet_first
    {φ : WhitneyClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) w x}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) w x φ)
    (hureg : TR.IsRegularDisc p (P 0) (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      w x u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ 1)
    {κ : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) w y z v}
    (hκ : κ = spliceRectangleFirst φ R) (hτ : τ = 1 ∨ τ = -1)
    {𝒞 : Set (Set ↥(rectangleModuli J κ) × (↥(rectangleModuli J κ) → ℝ))}
    (hchart : ∀ m : rectangleModuli J κ,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J κ) ℝ, m ∈ e.source)
    (hdir : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      IsDirectedVertex true x y z v w q u J (P 0) p 𝒞 τ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd 𝒞 (frameEndSet (fun m : ↥(rectangleModuli J κ) => m.1.2) (fun m => m.1.1) true
      q.1 q.2 u) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps_four a b c g
  obtain ⟨hh, hW, -, hWq⟩ := id hq
  obtain ⟨-, hWw, huq, -⟩ := id hu
  refine isSignedEnd_frameEndSet_of_class Δ hemb hp hp' hab hbc hcg hga hac hP hJ hq hqreg hR
    true hu hureg hφ hτ hchart hdir ?_
  rw [hκ, ← hWq, ← huq]
  exact exists_rectangleClass_eq_spliceRectangleFirst hNc hNo hNd hh hW hWw

end Frame

variable {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → D.PathOn} {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v x' y' z' v' : SymmetricProductSpace D.Surface D.d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hil : i ≠ l) (hjo : j ≠ o)
  (hreg : IsRegularInFrames (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J q)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {τ ε₁ ε₂ ε₃ : ℤ}

include hp hp' hij hjl hlo hio hil hjo hP hJ hreg

/-- **The signed end at the first vertex.** -/
theorem isSignedEnd_first
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x' y z v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x x'}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) x x' φ)
    (hureg : TR.IsRegularDisc p (P 0) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      x x' u)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : k = spliceRectangleFirst φ R) (hτ : τ = 1 ∨ τ = -1)
    {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
    (hchart : ∀ m : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, m ∈ e.source)
    {C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))}
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    (hlow : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      1 / 5 < q.1 → IsDirectedVertex true x' y z v x q u J (P 0) p C τ)
    (hhigh : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      q.1 ≤ 1 / 5 → IsDirectedVertex false y z v x' x (turnPair q) (halfTurn u)
        (turnedFamily J) (turnedPaths P 3) p C₁ (ε₁ * τ)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd C (vertexEndSet (fun m : ↥(rectangleModuli J k) => m.1.2) (fun m => m.1.1) 0
      q.1 q.2 (halfTurn u)) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  obtain ⟨hh, hb, -⟩ := id hq
  refine isSignedEnd_vertexEndSet_first hh ?_ hC₁ hε₁
    (fun h => isSignedEnd_frameEndSet_first Δ hemb hij hjl hlo hio.symm hil hp hp' hP hJ hq
      (hreg.1 h.le).1 hR hu hureg hφ hk hτ hchart (hlow h))
    fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 0).symm
  · exact isSignedEnd_frameEndSet_last Δ hemb hjl hlo hio.symm hij hjo hp hp'
      (isNearlySymmetricPathFor_turnedPaths hP) hJ.turned
      (turnPair_mem hq) (hreg.2 (fifth_lt_dualHeight hh h).le).1
      (hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve o)
        (D.pair i j hij).crosses (D.pair i o hio).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (MultiAnalyticData.isMaslovIndex_classMap hij hφ)
      (hk ▸ turnClass_spliceRectangleFirst hNc hNo hNd φ R)
      (sign_mul hε₁ hτ)
      (exists_chart_turned hchart) (hhigh h)

/-- **The signed end at the second vertex.** -/
theorem isSignedEnd_second
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y' z v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) y y'}
    (hφ : IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) y y' φ)
    (hureg : TR.IsRegularDisc p (P 1) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      y y' u)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : k = spliceRectangleSecond φ R) (hτ : τ = 1 ∨ τ = -1)
    {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
    (hchart : ∀ m : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, m ∈ e.source)
    {C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))}
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    {C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) ×
      (↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) → ℝ))}
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hlow : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      1 / 5 < q.1 → IsDirectedVertex false z v x y' y (turnPair (turnPair q)) (halfTurn u)
        (turnedFamily (turnedFamily J)) (turnedPaths (turnedPaths P) 3) p C₂ (ε₂ * (ε₁ * τ)))
    (hhigh : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      q.1 ≤ 1 / 5 → IsDirectedVertex true y' z v x y (turnPair q) u (turnedFamily J)
        (turnedPaths P 0) p C₁ (ε₁ * τ)) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd C (vertexEndSet (fun m : ↥(rectangleModuli J k) => m.1.2) (fun m => m.1.1) 1
      q.1 q.2 (halfTurn u)) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isSignedEnd_vertexEndSet_second hh ?_ hC₁ hε₁ hC₂ hε₂ (fun h => ?_) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 1).symm
  · exact isSignedEnd_frameEndSet_last Δ hemb hlo hio.symm hij hjl hil.symm hp hp'
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned (turnPair_mem (turnPair_mem hq)) (hreg.1 h.le).2
      (hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve i)
        (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (MultiAnalyticData.isMaslovIndex_classMap hjl hφ)
      (hk ▸ turnClass_turnClass_spliceRectangleSecond hNc hNo hNd φ R)
      (sign_mul hε₂ (sign_mul hε₁ hτ))
      (exists_chart_turned (exists_chart_turned hchart)) (hlow h)
  · exact isSignedEnd_frameEndSet_first Δ hemb hjl hlo hio.symm hij hjo hp hp'
      (isNearlySymmetricPathFor_turnedPaths hP) hJ.turned
      (turnPair_mem hq)
      (hreg.2 (fifth_lt_dualHeight hh h).le).1
      hR₁ hu hureg hφ
      (hk ▸ turnClass_spliceRectangleSecond hNc hNo hNd φ R)
      (sign_mul hε₁ hτ)
      (exists_chart_turned hchart) (hhigh h)

/-- **The signed end at the third vertex.** -/
theorem isSignedEnd_third
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z' v}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) z z'}
    (hφ : IsMaslovIndex (range ∘ D.curve l) (range ∘ D.curve o) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 2) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) z z' φ)
    (hureg : TR.IsRegularDisc p (P 2) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      z z' u)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : k = spliceRectangleThird φ R) (hτ : τ = 1 ∨ τ = -1)
    {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
    (hchart : ∀ m : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, m ∈ e.source)
    {C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))}
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    {C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) ×
      (↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) → ℝ))}
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {C₃ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass k)))) × (↥(rectangleModuli (turnedFamily (turnedFamily
      (turnedFamily J))) (turnClass (turnClass (turnClass k)))) → ℝ))}
    (hC₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hlow : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      1 / 5 < q.1 → IsDirectedVertex true z' v x y z (turnPair (turnPair q)) u
        (turnedFamily (turnedFamily J)) (turnedPaths (turnedPaths P) 0) p C₂ (ε₂ * (ε₁ * τ)))
    (hhigh : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      q.1 ≤ 1 / 5 → IsDirectedVertex false v x y z' z (turnPair (turnPair (turnPair q)))
        (halfTurn u) (turnedFamily (turnedFamily (turnedFamily J)))
        (turnedPaths (turnedPaths (turnedPaths P)) 3) p C₃ (ε₃ * (ε₂ * (ε₁ * τ)))) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd C (vertexEndSet (fun m : ↥(rectangleModuli J k) => m.1.2) (fun m => m.1.1) 2
      q.1 q.2 (halfTurn u)) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  have hR₂ := hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.isCurveFamily_curve i) (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isSignedEnd_vertexEndSet_third hh ?_ hC₁ hε₁ hC₂ hε₂ hC₃ hε₃ (fun h => ?_) fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.2.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 2).symm
  · exact isSignedEnd_frameEndSet_first Δ hemb hlo hio.symm hij hjl hil.symm hp hp'
      (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP))
      hJ.turned.turned (turnPair_mem (turnPair_mem hq)) (hreg.1 h.le).2 hR₂ hu hureg hφ
      (hk ▸ (congrArg turnClass (turnClass_spliceRectangleThird hNc hNo hNd φ R)).trans
        (turnClass_spliceRectangleSecond (joinsCloseMaps_turn hNc) hNo hNd φ (turnClass R)))
      (sign_mul hε₂ (sign_mul hε₁ hτ))
      (exists_chart_turned (exists_chart_turned hchart)) (hlow h)
  · exact isSignedEnd_frameEndSet_last Δ hemb hio.symm hij hjl hlo hjo.symm hp hp'
      (isNearlySymmetricPathFor_turnedPaths
        (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)))
      hJ.turned.turned.turned (turnPair_mem (turnPair_mem (turnPair_mem hq)))
      (hreg.2 (fifth_lt_dualHeight hh h).le).2
      (hR₂.turnClass (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.isCurveFamily_curve j)
        (D.pair l o hlo).crosses (D.pair l j hjl.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (MultiAnalyticData.isMaslovIndex_classMap hlo hφ)
      (hk ▸ turnClass_turnClass_turnClass_spliceRectangleThird hNc hNo hNd φ R)
      (sign_mul hε₃ (sign_mul hε₂ (sign_mul hε₁ hτ)))
      (exists_chart_turned (exists_chart_turned (exists_chart_turned hchart))) (hhigh h)

/-- **The signed end at the last vertex.** -/
theorem isSignedEnd_last
    {R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v'}
    (hR : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1))
    (hq : q ∈ rectangleModuli J R)
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o)) v' v}
    (hφ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ 1)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P 3) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve o)) v' v φ)
    (hureg : TR.IsRegularDisc p (P 3) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve o))
      v' v u)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x y z v}
    (hk : k = spliceRectangleLast R φ) (hτ : τ = 1 ∨ τ = -1)
    {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}
    (hchart : ∀ m : rectangleModuli J k,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J k) ℝ, m ∈ e.source)
    {C₁ : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))}
    (hC₁ : CarriesCoordinates (turnHomeomorph k) C C₁ ε₁) (hε₁ : ε₁ = 1 ∨ ε₁ = -1)
    {C₂ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) ×
      (↥(rectangleModuli (turnedFamily (turnedFamily J)) (turnClass (turnClass k))) → ℝ))}
    (hC₂ : CarriesCoordinates (turnHomeomorph (turnClass k)) C₁ C₂ ε₂) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {C₃ : Set (Set ↥(rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass k)))) × (↥(rectangleModuli (turnedFamily (turnedFamily
      (turnedFamily J))) (turnClass (turnClass (turnClass k)))) → ℝ))}
    (hC₃ : CarriesCoordinates (turnHomeomorph (turnClass (turnClass k))) C₂ C₃ ε₃)
    (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hlow : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      1 / 5 < q.1 → IsDirectedVertex false x y z v' v q u J (P 3) p C τ)
    (hhigh : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      q.1 ≤ 1 / 5 → IsDirectedVertex true v' x y z v (turnPair (turnPair (turnPair q)))
        (halfTurn u) (turnedFamily (turnedFamily (turnedFamily J)))
        (turnedPaths (turnedPaths (turnedPaths P)) 0) p C₃ (ε₃ * (ε₂ * (ε₁ * τ)))) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd C (vertexEndSet (fun m : ↥(rectangleModuli J k) => m.1.2) (fun m => m.1.1) 3
      q.1 q.2 u) τ := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseRectangles i j l o
  have hR₁ := hR.turnClass (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve o) (D.pair i j hij).crosses (D.pair i o hio).crosses
  have hR₂ := hR₁.turnClass (D.isCurveFamily_curve j) (D.isCurveFamily_curve l)
    (D.isCurveFamily_curve i) (D.pair j l hjl).crosses (D.pair j i hij.symm).crosses
  obtain ⟨hh, hb, -⟩ := id hq
  refine isSignedEnd_vertexEndSet_last hh ?_ hC₁ hε₁ hC₂ hε₂ hC₃ hε₃
    (fun h => isSignedEnd_frameEndSet_last Δ hemb hij hjl hlo hio.symm hil hp hp' hP hJ hq
      (hreg.1 h.le).1 hR hu hureg hφ hk hτ hchart (hlow h))
    fun h => ?_
  · obtain ⟨-, hW, -, -⟩ := hu
    exact (hW.1 _ (by simp [vertexPoint])).trans (apply_rectangleVertex hb 3).symm
  · exact isSignedEnd_frameEndSet_first Δ hemb hio.symm hij hjl hlo hjo.symm hp hp'
      (isNearlySymmetricPathFor_turnedPaths
        (isNearlySymmetricPathFor_turnedPaths (isNearlySymmetricPathFor_turnedPaths hP)))
      hJ.turned.turned.turned (turnPair_mem (turnPair_mem (turnPair_mem hq)))
      (hreg.2 (fifth_lt_dualHeight hh h).le).2
      (hR₂.turnClass (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) (D.isCurveFamily_curve j)
        (D.pair l o hlo).crosses (D.pair l j hjl.symm).crosses)
      (Duality.halfTurn_mem_moduliSpace _ hu) (StripTurn.isRegularDisc_halfTurn hureg)
      (MultiAnalyticData.isMaslovIndex_classMap hio hφ)
      (hk ▸ (congrArg turnClass (congrArg turnClass
        (turnClass_spliceRectangleLast hNc hNo hNd R φ))).trans
        ((congrArg turnClass (turnClass_spliceRectangleThird (joinsCloseMaps_turn hNc) hNo hNd
          (classMap φ) (turnClass R))).trans
          (turnClass_spliceRectangleSecond (joinsCloseMaps_turn (joinsCloseMaps_turn hNc)) hNo hNd
            (classMap φ) (turnClass (turnClass R)))))
      (sign_mul hε₃ (sign_mul hε₂ (sign_mul hε₁ hτ)))
      (exists_chart_turned (exists_chart_turned (exists_chart_turned hchart))) (hhigh h)

end FloerTheory.RectangleSigns

end

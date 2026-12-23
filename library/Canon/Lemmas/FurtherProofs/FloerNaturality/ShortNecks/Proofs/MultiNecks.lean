/-
Short necks on triples of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NecksOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TorusMarking

/-!
# Short necks on triples

A disc off the circles of a triple of families is one for each two of them.  A short neck there has
one surface and three circles of the torus; for each two of the families it is a short neck over a
marked surface, read with a diffeomorphism of the torus that carries the coordinate circles to the
two circles.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDiscTranslation`: diffeomorphisms that move a smaller disc.
* `FurtherProofs.FloerNaturality.IsTorusMotion`: isotopies of the torus.
* `FurtherProofs.FloerNaturality.IsThinSystem`: circles like those of a thin triple.
* `FurtherProofs.FloerNaturality.MultiPlace`: discs off all circles.
* `FurtherProofs.FloerNaturality.IsMultiNeck`: short necks for two of the families.
* `FurtherProofs.FloerNaturality.HasLowerSquare`,
  `FurtherProofs.FloerNaturality.HasUpperSquare`: changes of circles commute with the inclusions.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A diffeomorphism supported in the disc that is a translation on a smaller disc. -/
structure IsDiscTranslation {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (c : BoundaryCoordinates S 1) (p : ℂ) (φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) : Prop where
  isOrientationPreservingOn : IsOrientationPreservingOn φ univ
  eq_self : ∀ x, x ∉ (c.coord 0).source ∨ 3 ≤ ‖c.coord 0 x‖ → φ x = x
  coord_eq : ∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ < 2 →
    φ x ∈ (c.coord 0).source ∧ c.coord 0 (φ x) = c.coord 0 x + p

/-- The diffeomorphism of the torus is isotopic to the identity, with the disc at rest. -/
def IsTorusMotion (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus) : Prop :=
  ∃ Φ : ℝ → AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × AngleTorus => Φ p.1 p.2) ∧
    (∀ y, Φ 0 y = y) ∧ (∀ y, Φ 1 y = σ y) ∧ ∀ t, ∀ y ∈ (torusCoordinates.coord 0).source, Φ t y = y

/-- The circles, in another order, are carried to those of a thin triple, with the disc at rest. -/
def IsThinSystem (δ : Fin 3 → Circle → AngleTorus) (e : Fin 3 → Fin 3) : Prop :=
  ∃ (T : MarkedCircles) (ρ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus), T.IsThinTriple ∧
    (∀ y ∈ (torusCoordinates.coord 0).source, ρ y = y) ∧
      ∀ i, ρ '' range (δ (e i)) = range (T.circle i)

/-- A coordinate disc off the circles and the basepoints of a multi-diagram. -/
structure MultiPlace {n : ℕ} (D : MultiDiagram n) where
  /-- The coordinate. -/
  coord : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (coord.coord 0).target = ball 0 4
  /-- The disc misses the circles and the basepoints. -/
  disjoint : Disjoint (coord.coord 0).source (circleUnion D ∪ range D.w)

namespace MultiPlace

variable {n : ℕ} {D : MultiDiagram n} (N : MultiPlace D)

/-- The disc for two of the families. -/
def pair {i j : Fin n} (hij : i ≠ j) : NeckPlace (D.pair i j hij) where
  coord := N.coord
  target := N.target
  disjoint := N.disjoint.mono_right (by
    refine union_subset_union_left _ (union_subset ?_ ?_) <;>
      exact subset_iUnion (fun a => familySet D.curve a) _)

variable {c : BoundaryCoordinates D.Surface 1} {l : ℝ} (hc : IsShrunkCoordinate c N.coord l)

/-- The stabilised multi-diagram. -/
abbrev model {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) : MultiDiagram n :=
  modelMultiDiagram D c hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ

end MultiPlace

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} (N : MultiPlace D)
  {c : BoundaryCoordinates D.Surface 1} (hc : IsShrunkCoordinate c N.coord (1 / 2))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- The short neck `(X, Q)` over the path `P` of the families `i` and `j`, where the circles of the
torus are the images of the coordinate circles under `σ`. -/
def IsMultiNeck {i j : Fin 3} (hij : i ≠ j) (Δ : MultiAnalyticData D) {Z : MarkedSurface D.Surface}
    (P : MarkedPath (M := D) Z) (U : Set AngleTorus) (K : ℝ≥0) (r : ℝ)
    (S : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) (b : ℝ)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus}
    (hσ : ∀ y ∈ (torusCoordinates.coord 0).source, σ y = y)
    (X : MarkedSurface (N.model hc hδ).Surface) (Q : MarkedPath (M := N.model hc hδ) X) : Prop :=
  IsNeckOver (N.pair hij) hc (Δ.pairData i j hij) P U K r S b
    (markedThrough (torusMarking (D := D.pair i j hij) hc.target hσ) X) Q

variable {m : Fin D.k} {f : Flavour} {V : ∀ i j, Set (D.Generator i j)}

/-- Changes of the lower circles commute with the inclusions `x ↦ x × {q}` and `x ↦ x × {r}` for all
regular paths near `P'` and `Q'`. -/
def HasLowerSquare (m : Fin D.k) (f : Flavour) (V : ∀ i j, Set (D.Generator i j))
    (Δ : MultiAnalyticData D) {Z : MarkedSurface D.Surface} (P Q : MarkedPath (M := D) Z)
    (Δ' : MultiAnalyticData (N.model hc hδ)) {X : MarkedSurface (N.model hc hδ).Surface}
    (P' Q' : MarkedPath (M := N.model hc hδ) X) : Prop :=
  ∀ (V' : ∀ i j, Set ((N.model hc hδ).Generator i j))
    (h₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 1 2) (V' 1 2))
    (h₀ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 2) (V' 0 2))
    {q r : AngleTorus} (hq : q ∈ range (δ 1) ∩ range (δ 2)) (hr : r ∈ range (δ 0) ∩ range (δ 2)),
    (∀ Y, IsProductSetting (markedMulti (N.model hc hδ) Y) m .minus f f
      (torsionGenerators (markedMulti (N.model hc hδ) Y) m 0 1)
      (markedPoint (N.model hc hδ) Y 1 2 '' V' 1 2)
      (markedPoint (N.model hc hδ) Y 0 2 '' V' 0 2)) →
    ∃ O₁ ∈ 𝓝 P', ∃ O₀ ∈ 𝓝 Q', ∀ R₁ ∈ O₁, ∀ R₀ ∈ O₀,
      (markedMultiData X Δ').IsRegularPath 3 1 2 (by decide) R₁ →
      (markedMultiData X Δ').IsRegularPath 3 0 2 (by decide) R₀ →
      ∀ φ φ', IsLowerRule (M := D) (l := 2) (show (0 : Fin 3) ≠ 1 by decide) m f V Z Δ P Q φ →
        IsLowerRule (M := N.model hc hδ) (l := 2) (show (0 : Fin 3) ≠ 1 by decide) m f V' X Δ' R₁ R₀
          φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 1 2) f.levels)
          (levelDifferential (markedCount (D := D.pair 1 2 (by decide)) m (V 1 2) Z P) f.levels)
          (lowerLevel (ZMod 2) (V' 0 2) f.levels)
          (levelDifferential (markedCount (D := (N.model hc hδ).pair 0 2 (by decide)) m (V' 0 2) X
            R₀) f.levels)
          (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq))
          (chainsOn (ZMod 2) f.levels (h₀.lift hr) ∘ₗ φ)

/-- Changes of the upper circles commute with the inclusions `x ↦ x × {q}` and `x ↦ x × {r}` for all
regular paths near `P'` and `Q'`. -/
def HasUpperSquare (m : Fin D.k) (f : Flavour) (V : ∀ i j, Set (D.Generator i j))
    (Δ : MultiAnalyticData D) {Z : MarkedSurface D.Surface} (P Q : MarkedPath (M := D) Z)
    (Δ' : MultiAnalyticData (N.model hc hδ)) {X : MarkedSurface (N.model hc hδ).Surface}
    (P' Q' : MarkedPath (M := N.model hc hδ) X) : Prop :=
  ∀ (V' : ∀ i j, Set ((N.model hc hδ).Generator i j))
    (h₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 1) (V' 0 1))
    (h₀ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 2) (V' 0 2))
    {q r : AngleTorus} (hq : q ∈ range (δ 0) ∩ range (δ 1)) (hr : r ∈ range (δ 0) ∩ range (δ 2)),
    (∀ Y, IsProductSetting (markedMulti (N.model hc hδ) Y) m f .minus f
      (markedPoint (N.model hc hδ) Y 0 1 '' V' 0 1)
      (torsionGenerators (markedMulti (N.model hc hδ) Y) m 1 2)
      (markedPoint (N.model hc hδ) Y 0 2 '' V' 0 2)) →
    ∃ O₁ ∈ 𝓝 P', ∃ O₀ ∈ 𝓝 Q', ∀ R₁ ∈ O₁, ∀ R₀ ∈ O₀,
      (markedMultiData X Δ').IsRegularPath 3 0 1 (by decide) R₁ →
      (markedMultiData X Δ').IsRegularPath 3 0 2 (by decide) R₀ →
      ∀ φ φ', IsUpperRule (M := D) (i := 0) (show (1 : Fin 3) ≠ 2 by decide) m f V Z Δ P Q φ →
        IsUpperRule (M := N.model hc hδ) (i := 0) (show (1 : Fin 3) ≠ 2 by decide) m f V' X Δ' R₁ R₀
          φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 0 1) f.levels)
          (levelDifferential (markedCount (D := D.pair 0 1 (by decide)) m (V 0 1) Z P) f.levels)
          (lowerLevel (ZMod 2) (V' 0 2) f.levels)
          (levelDifferential (markedCount (D := (N.model hc hδ).pair 0 2 (by decide)) m (V' 0 2) X
            R₀) f.levels)
          (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq))
          (chainsOn (ZMod 2) f.levels (h₀.lift hr) ∘ₗ φ)

end FurtherProofs.FloerNaturality

end

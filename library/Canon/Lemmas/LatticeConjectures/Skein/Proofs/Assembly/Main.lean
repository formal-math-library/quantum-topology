/-
The skein module of a manifold with a cell system.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Disc
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.States
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateGraphs

/-!
# The skein module of a manifold with a cell system

A manifold with a cell system of a thickened graph has the quotient of the configurations by the
ground relations as its skein module, given the spanning of the core by the graphs of
configurations, the value of a loop of the tube beside such a graph, the moves of all graphs
into the core and the invariant with the classes of the configurations as values.

## Main definitions

* `LatticeConjectures.Skein.spaceState`: the graph of a configuration in space.

## Main results

* `LatticeConjectures.Skein.IsCellSystem.nonempty_groundQuotient_equiv_skeinModule`
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonSkein
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {G : ThickGraph Γ} {P : Type*}
  {b : {dir : E → D // Γ.IsBranching dir}}

variable (G b) in
/-- The graph of a configuration in space. -/
def spaceState (L : PlaquetteCurves Γ P) (σ : Splittings B θ S)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) : InManifold C spaceManifoldOrientation :=
  G.stateOf b.2 L.trivalent σ isSpaceChart_id (subset_univ _) c

omit [DecidableEq E] in
/-- The graph of a configuration in space lies in the core. -/
theorem support_spaceState_subset (L : PlaquetteCurves Γ P) (σ : Splittings B θ S)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) : (spaceState G b L σ c).support ⊆ G.core :=
  (G.support_stateOf_subset b.2 L.trivalent σ _ _ c).trans (image_id G.core).subset

variable {L : PlaquetteCurves Γ P}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {o : Manifold.Orientation I Y} {ι : Type*} {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → Y} {slab : P → ℝ × ℝ × ℝ → Y}
  {ball : ι → ℝ × ℝ × ℝ → Y}

/-- **The skein module of a manifold with a cell system** is the quotient of the configurations
by the ground relations. -/
theorem IsCellSystem.nonempty_groundQuotient_equiv_skeinModule
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (htube : ∀ p, IsSpaceChart spaceManifoldOrientation (tube p)
      {q ∈ slabDom | 1 < planarNorm q})
    (hθ : TensorCat.IsRibbon θ) (σ : Splittings B θ S)
    (hdim : ∀ a, TensorCat.ribbonDim θ (S a) = (T.qdim a : ℂ) • 𝟙 (𝟙_ C))
    (hspan : ∀ K : InManifold C spaceManifoldOrientation, K.support ⊆ G.core →
      ∃ coef : ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ,
        ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ G.core f →
          f K = ∑ c, coef c • stateValue T b (spaceState G b L σ) f c)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p s (R : InManifold C spaceManifoldOrientation),
        R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing (S s) true 2 0)) →
        f (unionGraph (spaceState G b L σ c) R) =
          ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' •
            stateValue T b (spaceState G b L σ) f c')
    (hreach : ∀ K : InManifold C o, ∃ T₀ : InManifold C o,
      T₀.support ⊆ chart '' G.core ∧ IsLooseIsotopic univ K T₀)
    (hinv : ∃ f : InManifold C o →
        EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b,
      IsRegionInvariant ℂ θ univ f ∧ ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
        f (pushGraph chart (spaceState G b L σ c)) =
          Submodule.Quotient.mk (EuclideanSpace.single c 1)) :
    Nonempty ((EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b)
      ≃ₗ[ℂ] skeinModule ℂ θ o) := by
  classical
  choose R hR hRΩ hRfig using fun p (s : M) => hs.exists_tubeRing htube p (S s)
  obtain ⟨f, hf, hfst⟩ := hinv
  exact Skein.nonempty_groundQuotient_equiv_skeinModule T b L B (G := G)
    (st := spaceState G b L σ) (loop := R)
    (coef := fun K => if h : K.support ⊆ G.core then (hspan K h).choose else 0)
    hs.chart_isSpaceChart hs.core_subset
    (fun g hg K hK => by rw [dif_pos hK]; exact (hspan K hK).choose_spec g hg)
    (fun g hg c hc p s => hloop g hg c hc p s _ (hR p s))
    (fun c _ p s => hs.mk_pushGraph_unionGraph_tubeRing hθ (hdim s)
      (support_spaceState_subset L σ c) (hRΩ p s) (hRfig p s))
    (fun K => by
      obtain ⟨T₀, hT₀, hiso⟩ := hreach K
      obtain ⟨K₀, hK₀, rfl⟩ := hs.exists_pushGraph_eq hT₀
      exact ⟨K₀, hK₀, hiso⟩) hf hfst

end LatticeConjectures.Skein

/-
The superposition of loops round a slab beside a state, evaluated.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.LoopValue

/-!
# The superposition of loops beside a state evaluated

The plaquette operator of the Walker–Wang model is defined by `6j`-symbols and braidings.  In the
graphical calculus of the category it lays a loop round the two-cell, with the superposition of all
labels which has the quantum dimensions as coefficients and is divided by the sum of their squares.

## Main results

* `LatticeConjectures.Skein.map_unionGraph_slabRing_eq_plaquetteColumn`: the value of the loops.
-/

open CategoryTheory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein
open scoped Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **The superposition of loops beside a state is the column of the plaquette operator**: a loop
round the two-cell, with each label weighted by its quantum dimension and all divided by the sum of
the squares of the quantum dimensions, has on the state of a configuration the value of the image of
this configuration under the plaquette operator. -/
theorem map_unionGraph_slabRing_eq_plaquetteColumn (hC : TensorCat.IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) (L : PlaquetteCurves Γ P) {p : P} {G : ThickGraph Γ}
    (σ : Splittings B θ S) (htail : G.tail = b.1)
    (hbase : ∀ v, G.base v = ThickGraph.rootDart b.2 L.trivalent v)
    {f : InManifold C spaceManifoldOrientation → ℂ}
    (hf : IsRegionInvariant ℂ θ G.collarBody f)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {R : M → InManifold C spaceManifoldOrientation}
    (hR : ∀ s, (R s).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (G.slabTube L p)
      (shapeFigure (slabRing (S s) true 2 0))) :
    ((∑ s : M, T.qdim s * T.qdim s : ℝ) : ℂ)⁻¹ *
        ∑ s : M, T.qdim s * f (unionGraph (spaceState G b L σ c) (R s)) =
      ∑ c', L.plaquetteOp T B b p (EuclideanSpace.single c 1) c' •
        stateValue T b (spaceState G b L σ) f c' := by
  simp_rw [map_unionGraph_slabRing_eq_loopColumn hC hS L σ htail hbase hf hc (hR _),
    PlaquetteCurves.plaquetteOp, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]

end LatticeConjectures.Skein

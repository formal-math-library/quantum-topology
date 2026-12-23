/-
Solutions on long necks, and the pairs of which they are strips.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearRegular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckMean
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PushedPair

/-!
# Solutions on long necks

Near a point of the edges of the bigon the discs run along a neck, on which the fibres are pushed by
a flow.  In the coordinates of the neck they solve Floer's equation with a term.  Carried back by
the flow, they are strips between a submanifold and its push.

## Main definitions

* `SymplecticKhovanov.IsNeckSolution V K e Y F χ c σ R S T p v`: the map `v` of a neck is a solution
  off the point `p`.
* `SymplecticKhovanov.IsRegularPush hs hι j c V F σ deg K`: the submanifold `V`, its push and a
  regular path of structures for them.
-/

open Set HeegaardFloer EmbeddedKahler FloerAnalysis FurtherProofs.SeidelSmith SeidelSmith
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

section Solution

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The map `v` of a neck, up to the time `T`, solves Floer's equation off the point `p`, with the
term of the vector field `Y` for a function that changes by at most `c σ`, and its edges lie in `V`.
From the time `S` on this function is `σ χ`, and the flow `F` carries `v` back to a solution for the
path `K`.  The distance to `p` bounds the norm of `v`. -/
structure IsNeckSolution (V : Set X) (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W)
    (Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (F : ℝ → X → X) (χ : ℝ → ℝ)
    (c σ R S T : ℝ) (p : ℝ × ℝ) (v : ℝ × ℝ → X) : Prop where
  exists_isTermSolution : ∃ (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (κ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)),
    IsTermSolution V V J Y κ U v ∧ timeRect 0 T \ {p} ⊆ U ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici S, κ z = σ * χ z.1) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 T, z ≠ p →
        |fderiv ℝ κ z (1, 0)| ≤ c * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c * σ ∧
        ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v z),
          ‖derivAt e (v z) (J z (v z) a)‖ ≤ c * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
            c * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))
  isStripSolution : IsStripSolution V (F (-σ) '' V) (fun z => K z.1) (univ ×ˢ Ioo S T \ {p})
    fun z => F (-(σ * χ z.1)) (v z)
  norm_le : ∀ z ∈ timeRect 0 T, min 1 (dist z p) * ‖e (v z)‖ ≤ R

end Solution

variable {n N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M] {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n} {s : ℝ}

/-- The submanifold `V` and its image under the member `-σ` of the flow `F` are transverse and
exact, and have phases which give their common points the degrees `deg`.  The path `K` of structures
on the product of the target with the planes is regular for them, and complex up to the time
`2 / 3`. -/
structure IsRegularPush (hs : 0 < s) (hι : IsKahlerEmbedding (d := 2 * n) ι) (j : M → X) (c : ℝ)
    (V : Set (M × (Fin N → ℂ))) (F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)) (σ : ℝ)
    (deg : M × (Fin N → ℂ) → ℤ)
    (K : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (X × (Fin N → ℂ))) : Prop where
  isStraightPair : IsStraightPair (d := 2 * n + N) (F (-σ) '' V) V
  exists_hasDegrees : ∃ gα gβ, StripIndex.IsPhasedPair (pullbackVolume
    (isKahlerEmbedding_planesEmbedding (N := N) hs hι) (planeVolume N (fibreVolume n)))
      (F (-σ) '' V) V gα gβ ∧ HasDegrees (d := 2 * n + N) (F (-σ) '' V) V gα gβ deg
  exists_isNeckPath : ∃ C, IsNeckPath (d := 2 * n + N) 4 c (Ioo (2 / 3) 1) C (F (-σ) '' V) V
    (Prod.map j id) (planesEmbedding s N ι) K
  exists_isConfinedPair : ∃ ϑ gα gβ B, IsConfinedPair (F (-σ) '' V) V
    (restrictPath (Prod.map j id) K) (planesEmbedding s N ι) ϑ gα gβ B ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M × (Fin N → ℂ))
        (a : TangentSpace 𝓘(ℝ, Fin (2 * n + N) → ℂ) x), a ≠ 0 →
          0 < taming (planesEmbedding s N ι) ϑ (restrictPath (Prod.map j id) K t x) a

end SymplecticKhovanov

/-
A link in a closed manifold, cut out of another closed manifold along tori.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.MappingTorus
import Canon.Surface.Torus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cutting along tori

The complement of a link in the manifold `N` may be a part of another closed manifold `Y`, cut along
disjoint tori.  Then `N` comes back if solid tori are glued to this part.

## Main definitions

* `FurtherProofs.TightWeb.hopfLink`: two great circles of the three-sphere.
* `FurtherProofs.TightWeb.hopfCollar`: the tori round the two circles.
* `FurtherProofs.TightWeb.IsTorusCut oN oY V j U m`: the part of `Y`.
* `FurtherProofs.TightWeb.IsHopfCut L oN V m h`: two of the solid tori are those of a Hopf link.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- Two great circles of the three-sphere. -/
def hopfLink : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 = 0 ∧ x.1 1 = 0 ∨ x.1 2 = 0 ∧ x.1 3 = 0}

/-- The tori round the two great circles.  The first angle belongs to the circle at the height
infinity. -/
def hopfCollar (p : (Circle × Circle) × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨(√(Real.exp p.2 ^ 2 + 1))⁻¹ • !₂[Real.exp p.2 * (p.1.1 : ℂ).re, Real.exp p.2 * (p.1.1 : ℂ).im,
    (p.1.2 : ℂ).re, (p.1.2 : ℂ).im], by
    have h (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Circle.normSq_coe]
    have h1 : 0 < Real.exp p.2 ^ 2 + 1 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_smul, EuclideanSpace.norm_eq, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_eq_one₀ (Real.sqrt_pos.2 h1).ne']
    congr 1
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination -Real.exp p.2 ^ 2 * h p.1.1 - h p.1.2⟩

/-- The three-sphere without a small ball off the two great circles. -/
def hopfCap : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | -(7 / 5) < x.1 0 + x.1 2}

variable {N Y ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The outside of the solid tori of radius one in the tubes `V`, a part of the manifold `N`, is
mapped by `j` to a part of the manifold `Y`, which is cut along the middles of the collars `U` of
tori.  The boundary of the solid torus `k` is one of the two sides of the torus `(m k).1`. -/
structure IsTorusCut (oN : Manifold.Orientation (𝓡 3) N) (oY : Manifold.Orientation (𝓡 3) Y)
    (V : μ → Circle × ℂ → N) (j : N → Y) (U : ι → (Circle × Circle) × ℝ → Y) (m : μ → ι × Bool) :
    Prop where
  isOpenEmbedding_tube : ∀ k, IsOpenEmbedding (V k)
  isLocalDiffeomorph_tube : ∀ k, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V k)
  disjoint_tube : Pairwise fun k l => Disjoint (range (V k)) (range (V l))
  isOpenEmbedding : ∀ i, IsOpenEmbedding (U i)
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i)
  preserves : ∀ i, (Surface.torusOrientation.prod Manifold3.realLine).Preserves oY (U i)
  disjoint : Pairwise fun i l => Disjoint (range (U i)) (range (U l))
  injOn : InjOn j (⋃ k, V k '' {p | ‖p.2‖ ≤ 1})ᶜ
  isLocalDiffeomorphAt : ∀ y ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j y
  preservesAt : ∀ y ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}, oN.PreservesAt oY j y
  injective : Injective m
  apply_tube : ∀ k (a b : Circle) (r : ℝ), 1 < r → r < 2 → j (V k (a, r * b)) = U (m k).1
    (if (m k).2 then ((b, a), Real.log r) else ((a, b), -Real.log r))
  frontier_subset : frontier (j '' (⋃ k, V k '' {p | ‖p.2‖ ≤ 1})ᶜ) ⊆ ⋃ i, range fun z => U i (z, 0)

/-- Two of the solid tori `V` are those of a Hopf link in a ball off the link `L`.  The three-sphere
without a small ball is mapped to this ball by `h`, and the angles of the two tubes are those of the
three-sphere. -/
structure IsHopfCut (L : Set N) (oN : Manifold.Orientation (𝓡 3) N)
    (V : ι ⊕ Bool → Circle × ℂ → N) (m : ι ⊕ Bool → μ × Bool)
    (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) : Prop where
  injOn : InjOn h hopfCap
  isLocalDiffeomorphAt : ∀ x ∈ hopfCap, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x
  preservesAt : ∀ x ∈ hopfCap, (Manifold.sphereOrientation 3).PreservesAt oN h x
  disjoint : ∀ x ∈ hopfCap, h x ∉ L ∧ ∀ i, h x ∉ range (V (.inl i))
  range_core : ⋃ k, range (fun a => V k (a, 0)) = L ∪ h '' hopfLink
  apply_tube : ∀ s (a b : Circle) (r : ℝ), 0 < r → ∃ x ∈ hopfCap, V (.inr s) (a, r * b) = h x ∧
    x ∈ hopfCollar '' ({if (m (.inr s)).2 then (b, a) else (a, b)} ×ˢ univ)

end FurtherProofs.TightWeb

end

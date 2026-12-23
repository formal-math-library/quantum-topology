/-
Collars of surfaces in 3-manifolds, stretched along the line.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Stretched collars

A collar of a surface is followed by a diffeomorphism of the surface and by an increasing function
of the line.

## Main results

* `InstantonKnot.exists_short`: an increasing smooth function with small values.
* `InstantonKnot.isLocalDiffeomorph_stretch`, `InstantonKnot.preserves_stretch`: stretches are local
  diffeomorphisms and keep the orientation.
* `InstantonKnot.isLocalDiffeomorph_comp_stretch`: stretched collars are local diffeomorphisms.
* `InstantonKnot.isLocalDiffeomorphAt_and_preservesAt`: a map is a local diffeomorphism that keeps
  the orientation if it is one in coordinates.
-/

open scoped Manifold ContDiff
open Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- There is an increasing smooth function with small values. -/
theorem exists_short : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧ (∀ t, 0 < deriv a t) ∧ a 0 = 0 ∧
    ∀ t, |a t| < 1 / 4 := by
  refine ⟨fun t => Real.arctan t / 8, Real.contDiff_arctan.div_const 8, fun t => ?_, by simp,
    fun t => abs_lt.2 ?_⟩
  · rw [deriv_div_const, Real.deriv_arctan]
    positivity
  · constructor <;>
      linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t, Real.pi_le_four]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {a : ℝ → ℝ}

/-- A diffeomorphism of the surface and an increasing function of the line make up a local
diffeomorphism of the product. -/
theorem isLocalDiffeomorph_stretch (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) (ha : ContDiff ℝ ∞ a)
    (hd : ∀ t, 0 < deriv a t) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f a) := by
  refine f.isLocalDiffeomorph.prodMap fun t =>
    Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => ha.contDiffAt)
      (ha.differentiable (by simp) t).hasDerivAt.hasFDerivAt ?_
  exact ⟨fun x y h => mul_right_cancel₀ (hd t).ne' (by simpa using h),
    fun y => ⟨y / deriv a t, by simp [(hd t).ne']⟩⟩

/-- It keeps the orientation if the diffeomorphism of the surface does so. -/
theorem preserves_stretch [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S}
    (hf : o.Preserves o f) (ha : ContDiff ℝ ∞ a) (hd : ∀ t, 0 < deriv a t) :
    (o.prod Manifold3.realLine).Preserves (o.prod Manifold3.realLine) (Prod.map f a) := fun p =>
  have h := (ha.differentiable (by simp) p.2).hasDerivAt
  (hf p.1).prodMap (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos h (hd p.2) _)
    (f.mdifferentiable (by simp) p.1) h.differentiableAt.mdifferentiableAt

variable {Y Z : Type}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- A stretched collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_comp_stretch {u : S × ℝ → Y}
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)
    (ha : ContDiff ℝ ∞ a) (hd : ∀ t, 0 < deriv a t) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u ∘ Prod.map f a) := fun p =>
  (isLocalDiffeomorph_stretch f ha hd p).comp _ _ (hu _)

/-- A map is a local diffeomorphism that keeps the orientation if it is one in the coordinates given
by the collars `j` and `j'`. -/
theorem isLocalDiffeomorphAt_and_preservesAt [IsManifold (𝓡 2) 1 S] [IsManifold (𝓡 3) 1 Y]
    [IsManifold (𝓡 3) 1 Z] {oS : Manifold.Orientation (𝓡 2) S} {oY : Manifold.Orientation (𝓡 3) Y}
    {oZ : Manifold.Orientation (𝓡 3) Z} {j : S × ℝ → Y} {j' : S × ℝ → Z} {p : S × ℝ} {ψ : Y → Z}
    (hj : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hj' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j')
    (ho : (oS.prod Manifold3.realLine).PreservesAt oY j p)
    (ho' : (oS.prod Manifold3.realLine).PreservesAt oZ j' p) (h : ∀ᶠ w in 𝓝 p, ψ (j w) = j' w) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (j p) ∧ oY.PreservesAt oZ ψ (j p) := by
  have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hj p) (hj' p) h
  exact ⟨h1, .of_comp_right ho (ho'.congr_of_eventuallyEq (h.mono fun _ => Eq.symm))
    (h1.mdifferentiableAt (by simp)) ((hj p).mdifferentiableAt (by simp))⟩

end FurtherProofs.InstantonKnot

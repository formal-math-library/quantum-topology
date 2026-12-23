/-
Manifolds that are blown up along a submanifold of codimension two.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Blow-downs

Near the exceptional set a blow-up of a complex vector space along a subspace of codimension two has
the coordinates of the vector space, which are not injective there, and one more function, the slope
`β / α` of the two coordinates that define the subspace.  The slope has its poles on a hypersurface.

## Main definitions

* `SeidelSmith.BlowDown J O f e F`: the coordinates near a point `e` of the exceptional set at which
  the slope is finite, for a function `f` that near the poles is the inverse of the slope.
-/

open Set HeegaardFloer SymplecticKhovanov
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Coordinates `toFun` of an open part `source` of the manifold `X`, which blow down the points
where `fst` and `snd` vanish and have an inverse off these values.  The poles of `snd / fst` are the
zeros of `f` on `O`; near the point `e`, where `fst` and `snd` vanish, this quotient is the smooth
function `slope`, which replaces `snd` in coordinates of `X`.  The coordinates are holomorphic for
the members of the path `J` with the parameters in `times`. -/
structure BlowDown (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set X) (f : X → ℂ) (e : X)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  /-- The part of the manifold. -/
  source : Set X
  /-- The values of the coordinates. -/
  target : Set F
  /-- The coordinates. -/
  toFun : X → F
  /-- The inverse. -/
  inverse : F → X
  /-- The first of the two coordinates that vanish on the centre. -/
  fst : F →L[ℂ] ℂ
  /-- The second of the two coordinates that vanish on the centre. -/
  snd : F →L[ℂ] ℂ
  /-- A vector along which only the second coordinate changes. -/
  vector : F
  /-- The points at which the slope is finite. -/
  finite : Set X
  /-- The slope. -/
  slope : X → ℂ
  /-- The parameters for which the coordinates are holomorphic. -/
  times : Set ℝ
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  mapsTo : MapsTo toFun source target
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) ∞ toFun source
  holomorphic : ∀ s ∈ times, ∀ x ∈ source, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
    derivAt toFun x (J s x v) = Complex.I • derivAt toFun x v
  fst_vector : fst vector = 0
  snd_vector : snd vector = 1
  contMDiffOn_inverse : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, Fin d → ℂ) ∞ inverse
    {y ∈ target | fst y ≠ 0 ∨ snd y ≠ 0}
  inverse_mem : ∀ y ∈ target, fst y ≠ 0 ∨ snd y ≠ 0 → inverse y ∈ source ∧ toFun (inverse y) = y
  inverse_toFun : ∀ x ∈ source, fst (toFun x) ≠ 0 ∨ snd (toFun x) ≠ 0 → inverse (toFun x) = x
  mem_of_snd_ne_zero : ∀ x ∈ source, snd (toFun x) ≠ 0 → x ∈ O
  mul_snd : ∀ x ∈ source ∩ O, f x * snd (toFun x) = fst (toFun x)
  isOpen_finite : IsOpen finite
  mem_finite : e ∈ finite
  finite_subset : finite ⊆ source
  contMDiffOn_slope : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ slope finite
  snd_eq : ∀ x ∈ finite, snd (toFun x) = fst (toFun x) * slope x
  fst_eq_zero : fst (toFun e) = 0
  bijective : Function.Bijective
    (derivAt (E := Fin d → ℂ) (fun x => toFun x + (slope x - snd (toFun x)) • vector) e)

end SeidelSmith

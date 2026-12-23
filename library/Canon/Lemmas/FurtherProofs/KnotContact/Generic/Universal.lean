/-
The equation of holomorphic maps near a given map for all structures of a family.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Variation
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Nearby

/-!
# The universal equation

Let the almost complex structures `vary J (W + ∑ t i μ i)` depend on an absolutely summable sequence
`t`.  In the bent charts along a map `u`, which stay those of one structure, the maps near `u` that
are holomorphic for one of these structures are the zeros of one map between Banach spaces.  It is
smooth, because the equation is affine in `t`.

## Main definitions

* `KnotContact.rescale c W`: a field of endomorphisms seen after scaling the covectors.
* `KnotContact.IsVariedFamily J W μ`: the families of structures.
* `KnotContact.variedEquation N J' J W x X Y τ v V V'`: the equation at a point.
* `KnotContact.IsUniversalMap N J' J W μ X w F u m ρ Φ`: the map between Banach spaces.
* `KnotContact.variationVector J' J W ν u`: its derivative at `u` in the direction of a field.
-/

open MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (fibreScaling)
open Gluing (Motion slope)
open ScaledHalfPlane (area scale sections)

/-- The field `W` seen after the multiplication of the covectors by `c`. -/
def rescale (c : ℝ) (W : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  (fibreScaling c⁻¹).comp ((W (scaleFibre c x)).comp (fibreScaling c))

/-- For `‖t‖ < 1` the fields `W + ∑ t i μ i` are antilinear maps of norm less than one for the
cylindrical structure `J`.  The fields have the same bounds at all scales. -/
structure IsVariedFamily (J W : Phase → Phase →L[ℝ] Phase)
    (μ : ℕ → Phase → Phase →L[ℝ] Phase) : Prop where
  isCylindrical : IsCylindrical J
  bound : FloerAnalysis.HasUniformDerivBounds ⊤
    (fun a : Option ℕ × Ioi (0 : ℝ) => rescale a.2 (a.1.elim W μ)) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}
  isContraction : ∀ t : Parameters, ‖t‖ < 1 → ∀ x : Phase, x.2 ≠ 0 →
    IsContraction (J x) (W x + combine μ t x)

variable (N : Phase → Phase) (J' J W : Phase → Phase →L[ℝ] Phase)

/-- The velocity of the map `nearby N J' (u y) (v y)` at a point where `u` and `v` have the values
`x` and `v` and the velocities `X` and `V`. -/
def nearbyVelocity (x X : Phase) (v V : Vec) : Phase :=
  fderiv ℝ (fun y => nearby N J' y v) x X + fderiv ℝ (nearby N J' x) v V

/-- The equation of the map `nearby N J' (u y) (v y)` for the structure `vary J W` and the complex
structure `τ` of the domain, multiplied by `1 - W`, at a point where `u` and `v` have the values `x`
and `v` and the partial derivatives `X`, `Y` and `V`, `V'`. -/
def variedEquation (x X Y : Phase) (τ : ℂ) (v V V' : Vec) : Vec :=
  let A := nearbyVelocity N J' x X v V + τ.re • nearbyVelocity N J' x Y v V'
  let B := τ.im • nearbyVelocity N J' x Y v V'
  let y := nearby N J' x v
  (fderiv ℝ (nearby N J' x) v).inverse (A + J y B - W y (A - J y B))

/-- At a map that is holomorphic for `J' = vary J W`, the change of its equation with the field
`ν`. -/
def variationVector (ν : Phase → Phase →L[ℝ] Phase) (u : ℂ → Phase) (z : ℂ) : Vec :=
  (complexFrame J' (u z)).inverse ((ContinuousLinearMap.id ℝ Phase - W (u z)).inverse (ν (u z)
    (fderivWithin ℝ u upperHalf z 1 - J (u z) (fderivWithin ℝ u upperHalf z Complex.I))))

variable {U : Type*} [Fintype U] (μ : ℕ → Phase → Phase →L[ℝ] Phase) (X : Finset ℂ) (w : ℂ → ℝ)
  (F : ℝ → Submodule ℝ Vec) (u : ℂ → Phase) (m : Motion U)

/-- On the pairs of norm less than `ρ` of a section along `u` and of the parameters of a motion, `Φ`
is the equation for the structures `vary J (W + ∑ t i μ i)`, and it is smooth. -/
structure IsUniversalMap (ρ : ℝ)
    (Φ : (sections X w F × (U → ℝ)) × Parameters → Lp Vec 4 (area X w)) : Prop where
  pos : 0 < ρ
  contDiffOn : ContDiffOn ℝ ∞ Φ (ball 0 ρ ×ˢ univ)
  ae_eq : ∀ (ξ : sections X w F) (q : U → ℝ) (t : Parameters), ‖(ξ, q)‖ < ρ →
    Φ ((ξ, q), t) =ᵐ[area X w] fun z => variedEquation N J' J (W + combine μ t) (u z)
      (scale X z • fderivWithin ℝ u upperHalf z 1)
      (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (slope (m.map q) z) (ξ.1 z).1 (ξ.1 z).2.1
      (ξ.1 z).2.2

end KnotContact

end

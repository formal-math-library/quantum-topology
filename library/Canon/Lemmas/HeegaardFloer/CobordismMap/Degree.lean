/-
The number of a cobordism with a Spin^c structure, and homogeneous maps of plus homology.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.HeegaardFloer.CobordismMap
import Canon.Manifold.Signature

/-!
# The number of a cobordism

A cobordism `W` with a `Spin^c` structure `s` has the number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`.  It is
the degree of the map that `W` and `s` induce on `HF⁺`.

## Main definitions

* `FloerAnalysis.IsCobordismMap.HasNumber W s r`: the number of `W` and `s` is `r`.
* `FloerAnalysis.IsCobordismMap.ShiftsDegree deg F r`: the map `F` is homogeneous of degree `r`.
-/

open scoped Manifold ContDiff Polynomial

open AlgebraicTopology HeegaardFloer Manifold

noncomputable section

namespace FloerAnalysis.IsCobordismMap

/-- The number `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4` of `W` and `s` is `r`. -/
def HasNumber {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N)
    (s : SpinCStructure W.orientation) (r : ℚ) : Prop :=
  ∃ (q : ℚ) (σ : ℤ), IsChernSquare W.orientation s q ∧ IsSignature 1 W.orientation σ ∧
    r = (q - 2 * eulerCharacteristic W.carrier - 3 * σ) / 4

variable {X X' P : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass} {u : P.SpinClass}
  {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'} {p : FloerVertex P .plus u}

/-- The map `F` of `HF⁺` is homogeneous of degree `r` for the degrees `deg` of the generators. -/
def ShiftsDegree (deg : DegreeFamily) (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) (r : ℚ) :
    Prop :=
  ∀ q a, HasPlusDegree deg n.diagram t n.path q a → F a ≠ 0 →
    HasPlusDegree deg n'.diagram t' n'.path (q + r) (F a)

/-- The degrees of homogeneous maps add up. -/
theorem ShiftsDegree.comp {deg : DegreeFamily} {r₁ r₂ : ℚ}
    {F₁ : n.floerGroup →ₗ[(ZMod 2)[X]] p.floerGroup}
    {F₂ : p.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h₁ : ShiftsDegree deg F₁ r₁) (h₂ : ShiftsDegree deg F₂ r₂) :
    ShiftsDegree deg (F₂ ∘ₗ F₁) (r₁ + r₂) := fun q a hq h0 => by
  rw [← add_assoc]
  exact h₂ _ _ (h₁ q a hq fun e => h0 (by rw [LinearMap.comp_apply, e, map_zero])) h0

end FloerAnalysis.IsCobordismMap

end

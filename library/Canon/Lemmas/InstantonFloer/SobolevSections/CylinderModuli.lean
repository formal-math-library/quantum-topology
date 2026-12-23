/-
Moduli spaces of trajectories of class `L²_k` of the perturbed Chern-Simons functional.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CriticalPoints

/-!
# Moduli spaces over the cylinder in Sobolev spaces of connections

Kronheimer and Mrowka form the moduli spaces `M_z(β₁, β₀)` over the cylinder on a 3-orbifold from
the solutions `A` of the perturbed equation of anti-self-duality for which `A - A₀` is of class
`L²_k`.  Here `A₀` is a smooth connection that agrees with representatives of the critical points
`β₁` and `β₀` for large negative and large positive times; its path between them has the homotopy
class `z`.  A solution is regular if the linearised operator `D_A`, with gauge fixing, is onto from
`L²_k` to `L²_{k-1}`.  The operator is continuous in the connection and the section, so it is given
by its values at smooth ones.

## Main definitions

* `SingularInstanton.cylinderForms`: the smooth sections with compact support.
* `SingularInstanton.cylinderSolutions`: **the solutions of class `L²_k`.**
* `SingularInstanton.IsSobolevRegular`: **the regular ones.**
-/

open scoped Quaternion ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

variable (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (f : Form → ℝ) (B₁ B₀ : Form) (k : ℕ)

/-- The smooth sections with compact support of the orbifold `ℝ × V`, pairs `(γ, b)` of a function
and a 1-form on the slices.  A pair stands for the 1-form `γ dt + b` and also for the pair of the
function `γ` and the self-dual 2-form with the electric part `b`. -/
def cylinderForms : Set PairPath := {u ∈ sections V G A₀ | ∃ T, ∀ t, T < |t| → u t = 0}

/-- The smooth connection over the cylinder that joins `B₁` to `B₀`: it is `B₁` for `t ≤ -1` and
`B₀` for `t ≥ 2`. -/
def joiningConnection : PairPath := reference (fun _ => (0, A₀)) A₀ A₀ B₁ B₀

/-- The section `u` is of class `L²_k` over the cylinder, for the product metric `dt² + G` and the
connection that joins `B₁` to `B₀`. -/
def cylinderSpace : Set PairPath :=
  sobolevForms (cylinderForms V G A₀) (fun _ => V) (fun _ x => productGram (G x))
    (joiningConnection A₀ B₁ B₀) k

/-- **The solutions of class `L²_k`** of the perturbed equation of anti-self-duality over the
cylinder, from the critical point `B₁` to the critical point `B₀`.  Their classes modulo gauge
transformations are the moduli space `M_z(β₁, β₀)`, where `z` is the class of the path from `B₁` to
`B₀`.

See more: kronheimer-mrowka-unknot-detector p.32
See more: kronheimer-mrowka-unknot-detector p.33 -/
def cylinderSolutions : Set PairPath :=
  sobolevSolutions (cylinderForms V G A₀) (fun _ => V) (fun _ x => productGram (G x))
    (fun _ B => starTwo G (variation V f B)) (joiningConnection A₀ B₁ B₀) k

/-- The section `w` is the value at the section `u` of class `L²_k` of the linearised operator `D_A`
with gauge fixing, for a connection `A` of class `L²_k`: it is the limit in `L²` of the values at
smooth sections that tend to `u` of the operators of smooth connections that tend to `A`. -/
def IsSobolevValue (A u w : PairPath) : Prop :=
  ∀ ψ φ : ℕ → PairPath, (∀ n, ψ n ∈ cylinderForms V G A₀ ∧ φ n ∈ cylinderForms V G A₀) →
    IsSobolevLimit (fun _ => V) (fun _ x => productGram (G x)) (joiningConnection A₀ B₁ B₀) k ψ
      (A - joiningConnection A₀ B₁ B₀) →
    IsSobolevLimit (fun _ => V) (fun _ x => productGram (G x)) (joiningConnection A₀ B₁ B₀) k φ u →
    Tendsto (fun n => sobolevNormSq (fun _ x => productGram (G x)) (joiningConnection A₀ B₁ B₀)
      (fun _ => V) 0 (cobordismOperator (fun _ => V) (fun _ x => productGram (G x))
        (fun _ B => starTwo G (variation V f B)) (joiningConnection A₀ B₁ B₀ + ψ n) (φ n) - w))
          atTop (𝓝 0)

/-- **The solution `A` of class `L²_k` is regular**: the linearised operator `D_A` with gauge fixing
is onto from `L²_k` to `L²_{k-1}`.

See more: kronheimer-mrowka-unknot-detector p.33 -/
def IsSobolevRegular (A : PairPath) : Prop :=
  ∀ w ∈ cylinderSpace V G A₀ B₁ B₀ (k - 1), ∃ u ∈ cylinderSpace V G A₀ B₁ B₀ k,
    IsSobolevValue V G A₀ f B₁ B₀ k A u w

end SingularInstanton

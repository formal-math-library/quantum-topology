/-
Systems on the cylinder that are attached to several ends of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.Signs

/-!
# Systems attached to several ends

Linear equations on the cylinder are attached to ends of a punctured surface, one after the other.
Their further unknowns and equations are written in this order, which gives a sign.

## Main definitions

* `FarFloer.Taubes.SurfaceSystem.attachAll σ l x S L`: the systems `L` are attached to `S`.
* `FarFloer.Taubes.attachSign σ r d A n L`: the sign of the order of the unknowns and equations.
* `FarFloer.Taubes.SurfaceSystem.IsNear hY ε S S'`: systems that are close to each other.
-/

universe u

open Complex EmbeddedContact Function Manifold Set
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ)

/-- The functions on the cylinder, at the distance `x` in the end at `p`. -/
def ValueBorder.carry (p : v.Domain) (x : ℝ) (b : ValueBorder (ℝ × ℝ)) : ValueBorder v.Domain :=
  let q (z : v.Domain) : ℝ × ℝ :=
    let ζ := endCoordinate v p (σ p) z
    (ζ.re - (σ p : ℤ) * x, ζ.im)
  ⟨b.m, b.n, fun i => indicator (chartAt ℂ p).source fun z =>
      conj (endTurn v p (σ p) (l p) z) * b.unknown i (q z),
    fun i => indicator (chartAt ℂ p).source fun z => b.equation i (q z)⟩

theorem SurfaceSystem.border_attach (S : SurfaceSystem v) (p : v.Domain) (x : ℝ)
    (ℓ : CylinderSystem) :
    (S.attach σ l p x ℓ).border = S.border.append (ℓ.border.carry σ l p x) := rfl

/-- The systems in the list are attached to the ends, at the distances `x`. -/
def SurfaceSystem.attachAll (x : v.Domain → ℝ) (S : SurfaceSystem v)
    (L : List (v.Domain × CylinderSystem)) : SurfaceSystem v :=
  L.foldl (fun S q => S.attach σ l q.1 (x q.1) q.2) S

open Classical in
/-- The sign that comes from the order of the unknowns and equations if the systems in the list are
attached to a system with the limits `A` and with `n` equations. -/
def attachSign {R : Type*} [LinearOrder R] (r : v.Domain → R) (d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2) :
    (v.Domain → ℝ → ℂ →L[ℝ] ℂ) → ℕ → List (v.Domain × CylinderSystem) → ℤ
  | _, _, [] => 1
  | A, n, q :: L => (-1) ^ (q.2.border.n * ((∑ j ∈ v.punctures with σ j = σ q.1 ∧ r j < r q.1,
      d (A j)).val + if σ q.1 = 1 then n else 0)) *
        attachSign r d (update A q.1 (q.2.limit (σ q.1))) (n + q.2.border.n) L

variable {σ l} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  (hY : IsSurfaceField v σ l Y)

/-- The functions of `b'` are as many as those of `b`, and `ε`-close to them. -/
def ValueBorder.IsNear (ε : ℝ) (b b' : ValueBorder v.Domain) : Prop :=
  ∃ (hm : b.m = b'.m) (hn : b.n = b'.n),
    (∀ i, ‖squareVector hY (b'.unknown (Fin.cast hm i)) - squareVector hY (b.unknown i)‖ ≤ ε) ∧
    ∀ i, ‖squareVector hY (b'.equation (Fin.cast hn i)) - squareVector hY (b.equation i)‖ ≤ ε

/-- The system `S'` is `ε`-close to `S` and has the same limits. -/
structure SurfaceSystem.IsNear (ε : ℝ) (S S' : SurfaceSystem v) : Prop where
  isBoundedTerm : IsBoundedTerm v S'.term
  norm_le (z : v.Domain) (P : ℂ × ℂ) : z ∈ v.interior → ‖S'.term z (0, P)‖ ≤ 1 / 4 * ‖P‖
  hasEndLoops : HasEndLoops σ l S'.limit S'.term
  limit_eq (p : v.Domain) : p ∈ v.punctures → S'.limit p = S.limit p
  norm_sub_le (z : v.Domain) : z ∈ v.interior → ‖S'.term z - S.term z‖ ≤ ε
  border : S.border.IsNear hY ε S'.border

end FarFloer.Taubes

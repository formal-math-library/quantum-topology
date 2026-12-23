/-
The generators of the winding diagram and their label classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingCrossings

/-!
# The label classes of the winding diagram

The family `β` has the meridian `β μ` as the core of a band, and `γ` has a longitude in its place
and curves with the same crossings with `α` elsewhere.  Winding the longitude `a + b + 1` times
gives the surgered diagram.  A generator with its crossing on the winding curve in the band is a
generator of `(α, β)` with a number of full turns `k ≤ a + b`; the others are generators of
`(α, γ)` and have labels that do not depend on `a` and `b`.  So for `t` small against `a` and `b`
the class of the residue `C - a - t` has exactly one generator over each generator of `(α, β)`,
the one with `k - a` the turns of the latter plus `t`.

## Main definitions

* `FloerAnalysis.Surgery.IsWindingData`: the diagrams and the lifts.
* `FloerAnalysis.Surgery.windingFamily`: the family with the winding curve.
-/

open scoped Manifold ContDiff Real
open FloerAnalysis.Isotopy (IsBand)
open Set Function Filter HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The family with the longitude `γ μ` replaced by the winding curve. -/
def windingFamily (G : ℝ × ℝ → S) (γ : Fin d → Circle → S) (μ : Fin d) (δ ε : ℝ) (a b : ℕ) :
    Fin d → Circle → S :=
  update γ μ (windingCurve G (γ μ) δ ε a b)

/-- The turns of the lifts at a tuple of the meridian family, read on the core in the period left
of `s₀`. -/
def baseTurns (s₀ : ℝ) (μ : Fin d) (Hb : Fin d → ℝ → ℝ) (σ : Fin d → Circle) : ℤ :=
  turns (Hb μ) (coreLevel s₀ (σ μ)) +
    ∑ j ∈ Finset.univ.erase μ, turns (Hb j) (Complex.arg (σ j))

/-- The data of a winding diagram before the winding: the family `α` meets the band in radii, the
core is the meridian `β μ`, the longitude `γ μ` crosses the band in another radius, the other
curves of `β` and `γ` meet `α` in corresponding points with equal turns of the lifts of `f`, and
all lifts along `γ` have degree `0`. -/
structure IsWindingData (G : ℝ × ℝ → S) (α β γ : Fin d → Circle → S) (L : Fin d → Set ℝ)
    (μ : Fin d) (s₀ : ℝ) (e : Fin d → Circle → Circle) (f : C(S, Circle))
    (Hb H : Fin d → ℝ → ℝ) : Prop where
  isBand : IsBand G
  isRadial : IsRadialFamily G α L
  disjoint : Pairwise (Disjoint on (range ∘ α))
  isRadius : IsBandRadius G (γ μ) s₀
  notMem_level : ∀ i, s₀ ∉ L i
  meridian : ∀ s, β μ (Circle.exp s) = G (s, 0)
  apply_one : ∀ i u, f (α i u) = 1
  isLift_meridian : IsCircleLift f (β μ) (Hb μ)
  degree_meridian : ∀ s, Hb μ (s + 2 * π) = Hb μ s + 2 * π
  isLift : ∀ j, IsCircleLift f (γ j) (H j)
  degree_zero : ∀ j θ, H j (θ + 2 * π) = H j θ
  bijOn : ∀ j, j ≠ μ → ∀ i,
    BijOn (e j) {u | β j u ∈ range (α i)} {u | γ j u ∈ range (α i)}
  turns_eq : ∀ j, j ≠ μ → ∀ i u, β j u ∈ range (α i) →
    turns (H j) (Complex.arg (e j u)) = turns (Hb j) (Complex.arg u)

namespace IsWindingData

variable {G : ℝ × ℝ → S} {α β γ : Fin d → Circle → S} {L : Fin d → Set ℝ} {μ : Fin d} {s₀ : ℝ}
  {e : Fin d → Circle → Circle} {f : C(S, Circle)} {Hb H : Fin d → ℝ → ℝ}
  (hW : IsWindingData G α β γ L μ s₀ e f Hb H) {δ ε : ℝ} {a b : ℕ}

include hW

/-- The crossings of the meridian are the levels. -/
theorem meridian_mem_iff (i : Fin d) (u : Circle) :
    β μ u ∈ range (α i) ↔ coreLevel s₀ u ∈ L i := by
  conv_lhs => rw [← exp_coreLevel s₀ u, hW.meridian]
  exact hW.isRadial.mem_iff i (_, 0) (by simp)

end IsWindingData

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

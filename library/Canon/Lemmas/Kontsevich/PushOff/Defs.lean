/-
The Kontsevich integral of a framed string link by means of its push-off along the framing.
-/
import Canon.Kontsevich.StringLink
import Canon.Tangle.Framed

/-!
# The Kontsevich integral of a string link and its push-off

Let `K` and `K'` be two families of `m` curves over one interval of parameters, `K'` being a copy
of `K` that is moved a little. The Kontsevich integral of the pair joins, at every level, a point
of `K` to a point of `K'`; the foot on `K'` is then put back at the point of `K` with the same
parameter. If it falls on the other foot of its chord, the chord becomes a small isolated chord.
For a framed string link and its push-off along the framing this is the integral whose limit, for
small push-offs, is the framed Kontsevich integral in the construction of Le and Murakami.

## Main definitions

* `Kontsevich.PushOff.pushed`: the push-off of a framed string link along its framing.
* `Kontsevich.PushOff.pairTerm`: the integral of a pair of families of curves, degree by degree.
* `Kontsevich.PushOff.pushedTerm`: the integral of a framed string link and its push-off.
-/

noncomputable section

namespace Kontsevich.PushOff

open Jacobi MeasureTheory Set
open stringLinkIntegral (foot ofFeet)

variable {m : ℕ}

/-- The push-off of a framed string link: every point is moved by `ε` times its framing vector. -/
def pushed (F : FramedTangleB m 0) (ε : ℝ) (i : Fin m) (s : ℝ) : ℝ × ℝ × ℝ :=
  F.arc i s + ε • F.arcFrame i s

/-- The height along the `i`-th curve of a family. -/
def height (K : Fin m → ℝ → ℝ × ℝ × ℝ) (i : Fin m) (s : ℝ) : ℝ :=
  (K i s).2.2

/-- The complex coordinate `x + i y` along the `i`-th curve of a family. -/
def planar (K : Fin m → ℝ → ℝ × ℝ × ℝ) (i : Fin m) (s : ℝ) : ℂ :=
  ⟨(K i s).1, (K i s).2.1⟩

/-- The sign of a point of a family of curves: `-1` where the height decreases along the curve, and
`1` elsewhere. -/
def sign (K : Fin m → ℝ → ℝ × ℝ × ℝ) (p : Fin m × ℝ) : ℂ :=
  if deriv (height K p.1) p.2 < 0 then -1 else 1

/-- The derivative of the complex coordinate with respect to the height at a point of a family of
curves. -/
def slope (K : Fin m → ℝ → ℝ × ℝ × ℝ) (p : Fin m × ℝ) : ℂ :=
  deriv (planar K p.1) p.2 / deriv (height K p.1) p.2

/-- The coefficient of `dt` in `(dz - dz') / (z - z')` for a point `z` of `K` and a point `z'` of
`K'` at one height `t`. -/
def pairForm (K K' : Fin m → ℝ → ℝ × ℝ × ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) : ℂ :=
  (slope K q.1 - slope K' q.2) / (planar K q.1.1 q.1.2 - planar K' q.2.1 q.2.2)

/-- A level strictly between `0` and `h` without critical points of the height on `K` or `K'`. -/
def IsPairLevel (h : ℝ) (K K' : Fin m → ℝ → ℝ × ℝ × ℝ) (τ : ℝ) : Prop :=
  0 < τ ∧ τ < h ∧ ∀ (i : Fin m), ∀ s ∈ Icc (0 : ℝ) 1,
    (height K i s = τ → deriv (height K i) s ≠ 0) ∧ (height K' i s = τ → deriv (height K' i) s ≠ 0)

/-- A horizontal chord at the height `τ` from a point of `K` to a point of `K'`. -/
def IsPairChord (K K' : Fin m → ℝ → ℝ × ℝ × ℝ) (τ : ℝ) (q : (Fin m × ℝ) × (Fin m × ℝ)) : Prop :=
  q.1.2 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧ height K q.1.1 q.1.2 = τ ∧
    height K' q.2.1 q.2.2 = τ

/-- The lists `W` record the diagram of the pairing `P` on the strands: the feet on `K'` are put
back at the points of `K` with the same parameters, and `W i` lists the feet on the `i`-th strand in
their order along it. If the second foot of a chord falls on the first one, it is put right behind
it, and the chord becomes a small isolated chord. -/
def IsPairFeetOf {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ))
    (W : Fin m → List (Fin d × Bool)) : Prop :=
  ∀ i, (W i).Pairwise (fun f g => toLex ((foot P f).2, f.2) < toLex ((foot P g).2, g.2)) ∧
    ∀ f, f ∈ W i ↔ (foot P f).1 = i

/-- The coefficient of the chord diagram with the feet `W` in the part of degree `d` of the integral
of the pair `K`, `K'` in a box of height `h`: the factor `(4πi)^(-d)` times the integral, over the
levels `t₁ > … > t_d`, of the sum over the pairings with this diagram of
`(-1)^↓ ∏ (dz_j - dz_j') / (z_j - z_j')`. -/
def pairCoefficient (h : ℝ) (K K' : Fin m → ℝ → ℝ × ℝ × ℝ) (d : ℕ)
    (W : Fin m → List (Fin d × Bool)) : ℂ :=
  ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsPairLevel h K K' (τ j)},
      ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsPairChord K K' (τ j) (P j)) ∧ IsPairFeetOf P W},
        ∏ j, (sign K (P j).1 * sign K' (P j).2 * pairForm K K' (P j))

/-- The part of degree `d` of the integral `Z(K, K')` of a pair of families of curves in a box of
height `h`, as a combination of chord diagrams on the strands. -/
def pairTerm (h : ℝ) (K K' : Fin m → ℝ → ℝ × ℝ × ℝ) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ᶠ W : Fin m → List (Fin d × Bool), pairCoefficient h K K' d W • ofFeet W

/-- The part of degree `d` of the integral `Z(K, K_ε)` of a framed string link `K` and its push-off
`K_ε` by `ε` along the framing. -/
def pushedTerm (F : FramedTangleB m 0) (ε : ℝ) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  pairTerm F.height F.arc (pushed F ε) d

end Kontsevich.PushOff

end

/-
Holes along the fibre of a product of two maps to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# Taking holes apart

In a collar of the fibre of a map `A` let a map `G` turn once more than a map `B`.  Its fibre has
one more sheet there, parallel to the fibre of `A`.  The hole along the fibre of `G` can be replaced
by two holes, one along that of `A` and one along that of `B`, at different times.

## Main definitions

* `FurtherProofs.PropertyP.IsStack.IsReplaceable`: one list of holes can be replaced by another.
* `FurtherProofs.PropertyP.HasMoreSheet`: the fibre of `G` has one more sheet than that of `B`.
* `FurtherProofs.PropertyP.SplitsHoles n`: the law for holes with one more sheet.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b A B G : N → ℂ} {L L' L'' : List (ℝ × (N → ℂ))}

/-- **The holes of the first stack can be replaced by those of the second**: for every twisted space
which contains the cylinder with the first holes there is one which contains the cylinder with the
second holes, so that the numbers with insertions before the holes are proportional. -/
def IsStack.IsReplaceable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] (n : Counting)
    (H : IsStack a b L) (H' : IsStack a b L') : Prop :=
  ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {v : N → ℍ[ℝ]},
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
    ∀ {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
      {l : List (Place X.toPiece)}, X.IsConnected → IsSeparated l →
      (∀ p ∈ l, Disjoint p.zeros (range j)) →
      ∃ (X' : TwistedSpace) (j' : (H'.cylinder hf).piece → X'.toPiece)
        (hj' : (H'.cylinder hf).IsIn v X' j') (l' : List (Place X'.toPiece)) (c : ℚ),
        X'.IsConnected ∧ IsSeparated l' ∧ (∀ p ∈ l', Disjoint p.zeros (range j')) ∧ c ≠ 0 ∧
          ∀ w, (H'.number hf n hj' l' w : ℚ) = c * H.number hf n hj l w

/-- In the collar `J` of the fibre of `A` the map `G` turns once more than the map `B`, and both are
multiples of the crossing map `g`.  Elsewhere they are equal.  The fibre of `A` is in the middle
between two sheets of that of `B`. -/
structure HasMoreSheet {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (b A B G : N → ℂ) (J : S × ℝ → N) (ρ : ℝ) (g : S → ℂ) (μ ν : ℝ → ℝ) : Prop where
  isCollar : IsCollar A J ρ
  lt_pi : ρ < Real.pi
  isCrossing : IsCrossing g fun s => b (J (s, 0))
  contDiff : ContDiff ℝ ∞ μ
  contDiff_more : ContDiff ℝ ∞ ν
  deriv_pos (t : ℝ) : 0 < deriv μ t
  deriv_more_pos (t : ℝ) : 0 < deriv ν t
  apply_zero : Complex.exp (μ 0 * Complex.I) = -1
  more_zero : ν 0 = μ 0 + Real.pi
  eq_of_le {t : ℝ} : t ≤ -(ρ / 2) → ν t = μ t
  eq_of_ge {t : ℝ} : ρ / 2 ≤ t → ν t = μ t + 2 * Real.pi
  lt_left : μ (-ρ) + 4 * Real.pi < μ 0
  lt_right : μ 0 + 4 * Real.pi < μ ρ
  apply_collar (s : S) {t : ℝ} : t ∈ Ioo (-ρ) ρ → B (J (s, t)) = g s * Complex.exp (μ t * Complex.I)
  more_collar (s : S) {t : ℝ} :
    t ∈ Ioo (-ρ) ρ → G (J (s, t)) = g s * Complex.exp (ν t * Complex.I)
  eq_off (x : N) : ρ / 2 ≤ |Complex.arg (A x)| → G x = B x

/-- **The law for holes with one more sheet**: the hole along the fibre of `G` can be replaced by
holes along those of `A` and `B`, in any order.  There may be other holes before and after it. -/
def SplitsHoles (n : Counting) : Prop :=
  ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (_ : Manifold.Orientation (𝓡 3) N) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {a b A B G : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {g : S → ℂ} {μ ν : ℝ → ℝ},
    HasMoreSheet b A B G J ρ g μ ν → ∀ {L L' : List (ℝ × (N → ℂ))} {t t₁ t₂ : ℝ} {E₁ E₂ : N → ℂ},
    (E₁ = A ∧ E₂ = B ∨ E₁ = B ∧ E₂ = A) →
    (L ++ (t, G) :: L').Pairwise (fun h h' => h.1 < h'.1) →
    (L ++ (t₁, E₁) :: (t₂, E₂) :: L').Pairwise (fun h h' => h.1 < h'.1) →
    ∀ (H : IsStack a b (L ++ (t, G) :: L')) (H' : IsStack a b (L ++ (t₁, E₁) :: (t₂, E₂) :: L')),
      H.IsReplaceable n H'

end FurtherProofs.PropertyP

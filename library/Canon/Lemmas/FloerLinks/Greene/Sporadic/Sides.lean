/-
One side of a knot of a sporadic family from the words of its loops.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Groups
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Words

/-!
# One side of the knots

On either side of the splitting a knot with a word conjugate to `line * twist ^ j`, and three loops
of the surface off it reading `twist ^ i * line * twist ^ j` and the two further words of the data
after one automorphism, is primitive and leaves a part of the surface which carries the group of
the side.

## Main results

* `FloerLinks.Greene.Sporadic.SporadicData.IsGood.side`: the two conclusions.
-/

open Set Metric Manifold3 Surface Surface.PointPush
open scoped Manifold

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- **One side.** -/
theorem SporadicData.IsGood.side {S : SporadicData} (hS : S.IsGood)
    {H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hH : IsSmoothHandlebody 2 H)
    (φ : C(↥H, ↥twicePuncturedPlane))
    {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hk : ∀ t, k 0 t ∈ H)
    {j : ℤ} (θ : MulAut (FreeGroup (Fin 2)))
    (hword : reading ((curveLoop H k hk).map φ.continuous) = θ (S.knotWord j))
    (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)) (i : ℤ)
    (ψ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g ∈ ({S.twist ^ i * S.knotWord j, S.loop₁, S.loop₂} : Set (FreeGroup (Fin 2))),
      ∃ γ : Path x x, reading ((γ.map (continuous_inclusion hsub)).map φ.continuous) = ψ g) :
    IsPrimitiveCurve H k ∧
      ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
        Function.Surjective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H))
            x) :=
  ⟨isPrimitiveCurve_of_reading φ hH hk (x := Set.inclusion hsub x) (hS.generates i j) ψ
    (fun g hg => (h g hg).elim fun γ hγ => ⟨γ.map (continuous_inclusion hsub), hγ⟩)
    (hS.primitive j) θ hword,
    surjective_of_reading φ hH hsub x (hS.generates i j) ψ h⟩

end FloerLinks.Greene.Sporadic

end

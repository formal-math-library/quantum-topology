/-
The Goldman pairing of a fundamental chain is symplectic on first cohomology.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.CupSum
import Canon.Lemmas.Goldman.Symplectic.QuotientForm

/-!
# The pairing on the first cohomology

For an invariant symmetric nondegenerate form and a cycle that evaluates two-cocycles as a
non-zero multiple of the relator chain of a surface group, the pairing is alternating on cocycles
and its radical consists of the coboundaries, at every representation.

## Main results

* `Goldman.isSymplecticPairingAt_of_handleSum`: the pairing is symplectic at every representation.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)} {Bc : E →L[ℝ] E →L[ℝ] ℝ}
  (hBc : ∀ X Y, Bc X Y = B X Y)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hnd : ∀ a, (∀ b, Bc a b = 0) → a = 0)
  {c : π × π →₀ ℤ}
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)
  {r : ℝ} (hr : r ≠ 0)
  (hval : ∀ f : π → π → ℝ, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : ℝ) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hBc hB hsym hnd hcyc hr hval in
/-- **The pairing is symplectic** on the first cohomology at every representation. -/
theorem isSymplecticPairingAt_of_handleSum (φ : π →* G) :
    IsSymplecticPairingAt 𝓘(ℝ, E) B c φ := by
  intro u
  have hu := cocycleValues_mul u
  refine ⟨?_, fun h => ?_, ?_⟩
  · rw [cupPairing_eq_cupSum B Bc hBc]
    have h1 := cupSum_swap hB hsym hu hu hcyc
    linarith
  · exact (exists_coboundary_of_forall_cupSum_eq_zero hB hsym hu e hr hval hnd fun w hw => by
      obtain ⟨v, rfl⟩ := exists_cocycleValues_eq hw
      rw [← cupPairing_eq_cupSum B Bc hBc]
      exact h v).imp fun X hX γ => (hX γ).trans
        (congrArg (fun z : E => z - @id E X) (adRepresentation_apply (φ γ) X).symm)
  · rintro ⟨X, hX⟩ v
    rw [cupPairing_eq_cupSum B Bc hBc, show cocycleValues φ u =
        fun γ => chartAd 𝓘(ℝ, E) (φ γ) (@id E X) - @id E X from funext fun γ => (hX γ).trans
          (congrArg (fun z : E => z - @id E X) (adRepresentation_apply (φ γ) X))]
    exact cupSum_coboundary_left hB (cocycleValues_mul v) hcyc _

end Goldman

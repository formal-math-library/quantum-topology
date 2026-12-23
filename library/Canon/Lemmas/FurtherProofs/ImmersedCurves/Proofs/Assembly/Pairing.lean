/-
The hat homology of two glued manifolds as morphisms of their structures.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.Representation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Proofs.Hpair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.Diagonal
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Assembly.NiceStructure
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Glued.HatHomology

/-!
# The pairing of glued manifolds with morphisms

Every type D invariant of an oriented parametrised manifold has a nice representation, the
diagonal piece of one is a diagram of the same manifold, and representations glue to a nice
diagram of the glued space.  So the hat homology of two glued manifolds is the homology of
morphisms from the reflected words, given the properties of the invariant of the second manifold.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.Pairing`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.isHatHomology_morphismDiff_of_orientation`: the pairing.
-/

open scoped Manifold ContDiff
open Set Topology BorderedFloer BorderedFloer.CurvePairing
open BorderedFloer.CurveUniqueness (wordTypeD)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanHalfSpace 3) M₁] [IsManifold (𝓡∂ 3) ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]

/-- **The hat homology of two glued oriented manifolds is that of morphisms from reflected
words**, given existence, uniqueness, extendability and twists of the invariant of the second. -/
theorem isHatHomology_morphismDiff_of_orientation
    (ho₁ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₁))
    (ho₂ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₂)) {φ₁ : ℝ × ℝ → M₁} {φ₂ : ℝ × ℝ → M₂}
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hex : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N)
    (huniq : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n n' : ℕ) (N : TypeD (Fin n))
      (N' : TypeD (Fin n')), IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N →
        IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N' → N.IsHomotopyEquivalent N')
    (hext : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
      IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N → N.IsExtendable)
    (htwist : ∀ (φ : ℝ × ℝ → M₂) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
          IsCFD ((𝓡∂ 3).boundary M₂) φ N → IsCFD ((𝓡∂ 3).boundary M₂) (φ ∘ T.symm) N' →
            N'.IsHomotopyEquivalent (CurveTwist.twist N))
    (i₁ : M₁ → Y) (i₂ : M₂ → Y) (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hY : range i₁ ∪ range i₂ = univ) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ w, x = φ₁ (H w.swap) ∧ y = φ₂ w) :
    ∀ T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange T → (∀ x, H (-x).swap = (-T.symm x).swap) →
      ∀ (n₁ n₂ : ℕ) (N₁ : TypeD (Fin n₁)) (N₂ : TypeD (Fin n₂)),
        IsCFD ((𝓡∂ 3).boundary M₁) φ₁ N₁ → IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ T) N₂ →
          ∀ (r : ℕ) (k rk : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
            (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)),
            N₂.IsHomotopyEquivalent (wordTypeD w hw Φ) →
              HeegaardFloer.IsHatHomology Y (homology (morphismDiff
                (wordTypeD (fun c i => 3 - w c i) (fun c => isReducedWord_three_sub (hw c))
                  fun c => transposeUnit (Φ c)⁻¹) N₁)) :=
  isHatHomology_morphismDiff
    (fun _ _ _ h => exists_niceRepresentation (exists_niceStructure ho₁ h))
    (fun _ _ _ h => exists_niceRepresentation (exists_niceStructure ho₂ h))
    (fun _ _ _ _ _ _ _ _ _ hψ h _ hδ hi =>
      have := hψ.compactSpace
      isCFD_diagonal hψ h hδ hi)
    (fun _ _ hψ₁ hψ₂ _ _ hj₁ hj₂ hcover hglue' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ hn₁ ha₁ h₂ hn₂
        ha₂ _ _ hX₁ hX₁i hX₂ hX₂i V =>
      isHatHomology_of_representations hψ₁ hψ₂ hj₁ hj₂ hcover hglue' h₁ hn₁ ha₁ h₂ hn₂
        (fun n hn _ => ha₂ n hn) hX₁ hX₁i hX₂ hX₂i V)
    hex huniq hext htwist i₁ i₂ hi₁ hi₂ hY hglue

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves

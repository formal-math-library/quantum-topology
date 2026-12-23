import Canon.Lemmas.GeometricCanonicalBasis.FlagSorted
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.FurtherNotions.GeometricCanonicalBasis.GrothendieckGroup

/-!
# The complexes `L_ν` for flags with one quotient at each vertex

If the quotients of the flags of type `ν` have one vertex each and every vertex belongs to one
quotient only, then `L_ν` is the constant sheaf on the space of representations if the arrows go to
later quotients, and the constant sheaf at the zero representation if they go to earlier ones.
-/

universe u

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {d : I → ℕ} {m : ℕ} {ν : Fin m → I × ℕ} (hd : ∑ r, flagType ν r = d)
  (hν : ∀ i r s, flagType ν r i ≠ 0 → flagType ν s i ≠ 0 → r = s)
include hd hν

/-- If the arrows go to later quotients, `L_ν` is the constant sheaf. -/
theorem nonempty_flagDirectImage_iso_of_le
    (h : ∀ a r s, flagType ν r (out a) ≠ 0 → flagType ν s (inn a) ≠ 0 → r ≤ s) :
    Nonempty (flagDirectImage out inn k ℓ d ν ≅ AdicComplex.constant ℓ _) := by
  have := isIso_flagMap_of_le out inn k (fun i => by rw [← hd, Finset.sum_apply]) hν h (d := d)
  exact ⟨AdicComplex.pushforwardConstantIso _⟩

/-- If the arrows go to earlier quotients, `L_ν` is the constant sheaf at the origin. -/
theorem nonempty_flagDirectImage_iso_of_lt
    (h : ∀ a r s, flagType ν r (out a) ≠ 0 → flagType ν s (inn a) ≠ 0 → s < r) :
    Nonempty (flagDirectImage out inn k ℓ d ν ≅
      (AdicComplex.pushforward ℓ (zeroSection out inn k)).obj (AdicComplex.constant ℓ _)) := by
  obtain ⟨e, he⟩ := exists_iso_of_lt (k := k) (d := d) (fun i => by rw [← hd, Finset.sum_apply])
    hν h
  rw [flagDirectImage, ← he]
  exact ⟨(AdicComplex.pushforward ℓ _).mapIso (AdicComplex.pushforwardConstantIso e.hom).symm ≪≫
    (AdicComplex.pushforwardComp ℓ e.hom _).app _⟩

end ComparisonTheorems.GeometricCanonicalBasis

/-
Signed bands and their twists: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Published2.DehnTwist.SignedBand

/-!
# Signed bands

A signed band of the proofs, `Canon.SignedBand`, is an open band, a map of the plane with period one
in the first variable, with a sign. An official one, `Published2.DehnTwist.SignedBand`, is an
embedding of the closed annulus with a sign. The closed part of the first is the second, and the
open annulus inside the second is the first. Both passages keep the sign, the core, the inverse and
the twist; the twist of the proofs has a fixed angle function.

## Main statements

* `Published2.Links.DehnTwist.exists_signedBand_iff`: which maps with signs are signed bands.
* `Published2.Links.DehnTwist.core_closedSigned`, `Published2.Links.DehnTwist.core_openSigned`.
* `Published2.Links.DehnTwist.closedSigned_inverse`,
  `Published2.Links.DehnTwist.openSigned_inverse`.
* `Published2.Links.DehnTwist.twist_closedSigned`, `Published2.Links.DehnTwist.twist_openSigned`.
* `Published2.Links.DehnTwist.exists_signedBand_twist_eq_iff`: the same maps are twists.
-/

noncomputable section

open Set Published2.DehnTwist
open scoped Manifold ContDiff

namespace Published2.Links.DehnTwist

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- The closed part of a signed open band. -/
def closedSigned (b : Canon.SignedBand F) : SignedBand (𝓡 2) F where
  toAnnularBand := middleBand b.isAnnularBand
  sign := b.sign

/-- The open band inside an official signed band. -/
def openSigned (b : SignedBand (𝓡 2) F) : Canon.SignedBand F where
  band := openBand b.toAnnularBand
  isAnnularBand := isAnnularBand_openBand b.toAnnularBand
  sign := b.sign

/-- **Signed bands agree.** A map `e` of the plane with a sign is a signed band of the proofs
exactly when, for all `a < b`, the map `(exp (2πi x), t) ↦ e (x, a + t (b - a))` with this sign is
well defined and an official signed band. -/
theorem exists_signedBand_iff (e : ℝ × ℝ → F) (ε : ℤˣ) :
    (∃ b : Canon.SignedBand F, b.band = e ∧ b.sign = ε) ↔ ∀ a b : ℝ, a < b →
      ∃ B : SignedBand (𝓡 2) F, B.sign = ε ∧ ∀ (x : ℝ) (t : Icc (0 : ℝ) 1),
        B.toAnnularBand (Circle.exp (2 * Real.pi * x), t) = e (x, a + t * (b - a)) := by
  constructor
  · rintro ⟨b, rfl, rfl⟩ a c hac
    exact ⟨⟨closedBand b.isAnnularBand hac, b.sign⟩, rfl, closedBand_apply b.isAnnularBand hac⟩
  · intro h
    exact ⟨⟨e, isAnnularBand_iff.2 fun a b hab => (h a b hab).imp' _ fun _ hB => hB.2, ε⟩, rfl, rfl⟩

/-- The core of a signed open band is the core of its closed part. -/
theorem core_closedSigned (b : Canon.SignedBand F) (x : ℝ) :
    (closedSigned b).core (Circle.exp (2 * Real.pi * x)) = b.core.toFun x :=
  (middleBand_apply b.isAnnularBand x ⟨1 / 2, by norm_num, by norm_num⟩).trans
    (congrArg b.band (Prod.ext rfl (by norm_num)))

/-- The core of an official signed band is the core of the open band inside it. -/
theorem core_openSigned (b : SignedBand (𝓡 2) F) (x : ℝ) :
    (openSigned b).core.toFun x = b.core (Circle.exp (2 * Real.pi * x)) :=
  openBand_zero b.toAnnularBand x

/-- The closed part of the inverse is the inverse of the closed part. -/
theorem closedSigned_inverse (b : Canon.SignedBand F) :
    closedSigned b.inverse = (closedSigned b).inverse :=
  rfl

/-- The open band inside the inverse is the inverse of the open band inside. -/
theorem openSigned_inverse (b : SignedBand (𝓡 2) F) :
    openSigned b.inverse = (openSigned b).inverse :=
  rfl

/-- The twist of a signed open band is the official twist of its closed part. -/
theorem twist_closedSigned (b : Canon.SignedBand F) :
    b.twist.toHomeomorph = (closedSigned b).twist stepProfile :=
  Homeomorph.ext (congrFun (twist_eq b.isAnnularBand b.sign))

/-- The official twist of a signed band is the twist of the open band inside it. -/
theorem twist_openSigned (b : SignedBand (𝓡 2) F) :
    (openSigned b).twist.toHomeomorph = b.twist stepProfile :=
  Homeomorph.ext (congrFun (twist_openBand b.toAnnularBand b.sign))

/-- **The twists of signed bands agree.**  A map of the surface is the twist of a signed band in the
sense of the proofs exactly when it is the official twist of a signed band, with the angle function
of the proofs. -/
theorem exists_signedBand_twist_eq_iff (f : F ≃ₜ F) :
    (∃ b : Canon.SignedBand F, b.twist.toHomeomorph = f) ↔
      ∃ b : SignedBand (𝓡 2) F, b.twist stepProfile = f :=
  ⟨fun ⟨b, h⟩ => ⟨closedSigned b, (twist_closedSigned b).symm.trans h⟩,
    fun ⟨b, h⟩ => ⟨openSigned b, (twist_openSigned b).trans h⟩⟩

end Published2.Links.DehnTwist

/-
An open book of the three-sphere with one more twist along the boundary of the page.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroPaths
import Canon.Lemmas.Manifold3.SphereOpenBook
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.Books
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SpaceChart
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.OneClass
import Canon.Lemmas.StatementNotions.ContactElement.DiscBook
import Canon.Lemmas.StatementNotions.StepMap.PointDiagram

/-!
# A twisted open book of the sphere

The open book of the three-sphere with disc pages supports a contact structure whose class is not
zero.  This structure is also supported by an open book with connected binding and pages of genus
two at least, which with one more twist along the boundary of the page becomes an open book of an
integral homology sphere.

## Main results

* `FurtherProofs.ContactClass.exists_twistedSphere`
-/

open Set Function FloerAnalysis HeegaardFloer Knot.Tube Manifold3 StatementNotions
open Manifold3.ContactSanity (S3 pageAngle)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The great circle with disc pages is an open book. -/
theorem isOpenBook_greatCircle : IsSupportingOpenBook.IsOpenBook (Manifold.sphereOrientation 3)
    Knot.SphereTube.greatCircle pageAngle := by
  have h : SphereBook.direction (SphereBook.discFun (.refl ℝ _)) = pageAngle := by
    funext x
    show (‖Knot.OpenBook.z₂ x‖⁻¹ : ℝ) • Knot.OpenBook.z₂ x = _
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    apply Complex.ext <;> simp [pageAngle, mul_comm]
  exact h ▸ SphereBook.isOpenBook_disc (.refl ℝ _) (by simp)

/-- The class of a contact structure that the open book with disc pages supports is not zero. -/
theorem hasNonzeroClass_of_disc {β : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsSupportingOpenBook discSphere.orientation β Knot.SphereTube.greatCircle pageAngle) :
    HasNonzeroClass discSphere.orientation β := by
  let D := carriedDiagram discDiffeomorphism StabilisationExample.base
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero D rfl
  let x : D.Generator := ⟨SymmetricProductSpace.mk fun i => i.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩, ⟨fun i => i.elim0, fun i => i.elim0, rfl⟩⟩
  refine (hasOneClass _ _).hasNonzeroClass (isContactDiagram_disc h x) hJ ?_
  rintro ⟨-, v, hv⟩
  have h1 : levelDifferential (fun x y : D.Generator => levelCount SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) y.1)
      Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p r => by
    simp [levelDifferential, levelCount_eq_zero_of_genus_eq_zero (D := D)
      (X := reversedBased discSphere.orientation discSphere.basepoint) rfl J]
  exact one_ne_zero (Finsupp.single_eq_zero.1 (hv.symm.trans (LinearMap.congr_fun h1 v)))

/-- **One more twist for an open book of the sphere.**  The class of the structure of the old open
book is not zero, and the new one is on an integral homology sphere. -/
theorem exists_twistedSphere :
    ∃ (N X X₀ : BasedThreeManifold) (β : (x : N.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (K : Knot.Link (𝓡 3) N.carrier 1) (π : N.carrier → ℂ) (g : ℕ) (T : Knot.Tube K)
      (B : DualTube N X (backTurn T)) (_ : DualTube X X₀ B.tube)
      (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ p, ∃ φ, IsSpaceChart N p φ) ∧ IsContactForm N.orientation β ∧
        HasNonzeroClass N.orientation β ∧ IsSupportingOpenBook N.orientation β K π ∧ 2 ≤ g ∧
        Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧
        T.PreservesOrientation N.orientation ∧ IsPageFramed K π T ∧ N.basepoint ∉ T.closedTube ∧
        firstHomologyOrder X.carrier = 1 ∧ IsContactForm X.orientation α ∧
        IsSupportingOpenBook X.orientation α B.knot (π ∘ B.toBase) ∧
        Surface.IsOfType ↥({q | (π ∘ B.toBase) q = 1} \ range (B.knot 0)) g 0 1 ∧
        X.basepoint ∉ range (B.knot 0) := by
  have : ConnectedSpace S3 := discSphere.connectedSpace
  obtain ⟨β, hβ, hβ'⟩ := _root_.ContactClass.exists_isContactForm_isAdapted isOpenBook_greatCircle
    one_pos
  have hd : IsSupportingOpenBook _ β _ _ := ⟨one_pos, isOpenBook_greatCircle, β,
    ⟨inferInstance, inferInstance, fun _ => β, fun x =>
      (hβ.1 x).comp contDiffOn_snd fun _ hp => hp.2, fun _ => hβ, rfl, rfl⟩, hβ'⟩
  obtain ⟨K, π, g, hK, hg, hP, hw⟩ := exists_supportingOpenBook_off hβ 2 discSphere.basepoint
  obtain ⟨T, X, X₀, B, E, α, hT, hπ, hwT, hX, hα, hB, hPB, hwB⟩ :=
    exists_twistedBook (N := discSphere) hK.2.1 hP hw
  have h1 : firstHomologyOrder S3 = 1 := by
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := S3)
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
    exact Nat.card_unique
  exact ⟨discSphere, X, X₀, β, K, π, g, T, B, E, α, exists_isSpaceChart (Diffeomorph.refl _ _ _),
    hβ, hasNonzeroClass_of_disc hd, hK, hg, hP, hT, hπ, hwT, hX.trans h1, hα, hB, hPB, hwB⟩

end FurtherProofs.ContactClass

end

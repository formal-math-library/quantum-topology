/-
Two open books of one contact structure with different classes, made from the three-sphere.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedSphere
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameClass
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.BookModulus
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HomogeneousBook

/-!
# Two open books with different classes

An open book of the three-sphere with one more twist along the boundary of its page is an open book
of an integral homology sphere.  The modulus of its class divides twice the genus of the page less
two, because the surgery on the old binding has a triple with a nonzero product.  But the same
contact structure has supporting open books of any large genus.  This seems to contradict the
printed claim that two open books have one class up to sign, and an expert has yet to check it.

## Main results

* `FurtherProofs.OpenBook.not_openBookClass_eq`
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Function FloerAnalysis HeegaardFloer StatementNotions
open FarFloer.ContactIndependence FurtherProofs.ContactClass

noncomputable section

namespace FurtherProofs.OpenBook

/-- Two open books of one contact structure need not have one class up to sign.  This seems to
contradict the printed claim, and an expert has yet to check it. -/
theorem not_openBookClass_eq : ¬ ∀ (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (_hα : Manifold3.IsContactForm X.orientation α),
    ∃ (s : X.SpinClass) (c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s),
      ∀ (K : Knot.Link (𝓡 3) X.carrier 1) (π : X.carrier → ℂ) (g : ℕ),
        Manifold3.IsSupportingOpenBook X.orientation α K π → 2 ≤ g →
        Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 →
        X.basepoint ∉ range (K 0) →
        Nonempty (BindingSurgery X K π) ∧
        ∀ S : BindingSurgery X K π,
          Surface.IsOfType ↥{q | S.fibration q = 1} g 0 0 ∧
          (∀ (n₀ : FloerVertex (reversedBased S.result.orientation S.result.basepoint)
                ⟨{0}, .inl rfl⟩ S.canonicalClass)
              (o₀ : n₀.diagram.Orientations),
            n₀.diagram.IsCanonicalOrientation o₀ S.canonicalClass →
            Nonempty (n₀.diagram.integralHomology o₀ n₀.path ⟨Ici 0, .inr (.inl rfl)⟩
                (n₀.diagram.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
              ∃ a : n₀.diagram.integralHomology o₀ n₀.path ⟨{0}, .inl rfl⟩
                  (n₀.diagram.spinGenerators S.canonicalClass),
                ∀ b, b = a ∨ b = -a ↔ n₀.diagram.IsHomogeneousGenerator o₀ n₀.path
                  (n₀.diagram.spinGenerators S.canonicalClass) b) ∧
          IsOpenBookClass α S c := by
  intro H
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨N, X, X₀, β, K, π, g, T, B, E, α, hN, hβ, hβ0, hK, hg, hP, hT, hπ, hw, hX, hα, hB, hPB,
    hwB⟩ := exists_twistedSphere
  obtain ⟨u⟩ := nonempty_crossField E (isOpenBook_backTurn B hπ hK.2.1) (isPageFramed_backTurn B hπ)
  have h1 := (hβ0.hasNonzeroTriple hK (untwistedSurgery B E hK.2.1 hπ hw u hT)
    ⟨g, hg, isOfType_fibration hK.2.1 hP _⟩).2
  obtain ⟨s, c, H⟩ := H X α hα
  obtain ⟨K', π', g', hK', hg', hP', hw'⟩ := exists_supportingOpenBook_off hα (g + 1) X.basepoint
  obtain ⟨hfib, hplus, -, -, -, ⟨⟨m, o₀⟩, ⟨n, o⟩, a, b, h₀, h₁⟩, hc⟩ :=
    (H _ _ g hB hg hPB hwB).2 (twistedSurgery B E hK.2.1 hπ hw u)
  obtain ⟨⟨S'⟩, H'⟩ := H K' π' g' hK' (by omega) hP' hw'
  obtain ⟨hfib', -, -, -, -, ⟨⟨m', o₀'⟩, ⟨n', o'⟩, a', b', h₀', h₁'⟩, hc'⟩ := H' S'
  obtain ⟨h, hh, e⟩ := hc _ _ _ _ h₀ h₁
  obtain ⟨h', hh', e'⟩ := hc' _ _ _ _ h₀' h₁'
  obtain ⟨ho, x, hx, ha⟩ := h₀
  obtain ⟨-, x', hx', ha'⟩ := h₀'
  obtain ⟨ho₁, σ, f, hf, rfl⟩ := h₁
  obtain ⟨ho₁', σ', f', hf', rfl⟩ := h₁'
  have := Nat.le_of_dvd (by omega) (dvd_of_twistedSurgery hN h1 hX rfl hg hfib σ
    (hasHomogeneousTriple_of_eq hX (by omega) hfib' σ σ' ho₁ ho₁' (hplus m o₀ ho).1 hf hf' hx hx'
      ha ha' hh hh' (e.trans e'.symm)))
  omega

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.PartMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.DescentMaps

/-!
# Sections with supports that are constant on a closed part

A quotient stack over another one can carry two closed parts, for restrictions and for supports. The
sections that these parts give for a constant sheaf are sometimes a constant sheaf on a closed part
again, up to a twist. We lift an isomorphism between both from a smooth map to the stack itself.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_iso_sections`: such an isomorphism is an inverse image.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Limits
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S X : QuotientStack k}
  {Q : ClosedOver S} {f : Map X Q.source} {U V V₁ : OpenPart X} {V₀ : OpenPart Q.source}
  (h : Q.IsOver f U V)
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
    f.onPoints x ∈ Q.support.1 A → x ∈ U.1 A)
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
    x ∈ V.1 A → f.onPoints x ∈ Q.closed.1 A)
  (h₁ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : X.Points A),
    x ∈ V₁.1 A ↔ f.onPoints x ∈ V₀.1 A)
  (hf : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (f.onPoints (A := A)))
  (hQ : Q.source.fromSpace.IsConnectedCover F) (hX : X.fromSpace.IsConnectedCover F)
  {Z : Set (SemiInvariant Q.source.spaceStack)} (hZ : Q.source.fromSpace.IsComplement V₀ Z)
  {b b' : ℤ}

include hU hV hf hQ hX hZ in
/-- An isomorphism between a constant sheaf on a closed part and sections comes from one, if there
is an isomorphism. -/
theorem exists_iso_sections (w : Nonempty ((closedPart F ℤ_[ℓ] V₀ false).obj
      (constantTwist F ℓ Q.source b') ≅ (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b)))
    (e : (closedPart F ℤ_[ℓ] V₁ false).obj (constantTwist F ℓ X b') ≅
      (sectionsOn F ℓ U V).obj (constantTwist F ℓ X b)) :
    ∃ e' : (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ Q.source b') ≅
        (Q.sections F ℓ).obj (constantTwist F ℓ Q.source b),
      h.Lifts (fun A _ _ x ↦ (h₁ A x).2) e'.hom e.hom := by
  obtain ⟨w⟩ := w
  obtain ⟨θ, hθ, hfθ⟩ := f.exists_comp_eq_fromSpace hX hf
  have h₂ := isIso_mapClosed @h.isSmooth h₁ (twistIso (constantIso F @h.isSmooth ℓ) b').hom
  have h₃ := isIso_mapClosed @h.isSmooth (fun A _ _ x ↦ ⟨hV A x, h.mem_closed A x⟩)
    (twistIso (constantIso F @h.isSmooth ℓ) b).hom
  have h₄ := isIso_mapSupport @h.isSmooth (fun A _ _ x ↦ ⟨h.mem_support A x, hU A x⟩)
    (mapClosed @h.isSmooth h.mem_closed (twistIso (constantIso F @h.isSmooth ℓ) b).hom)
  obtain ⟨e', he'⟩ := exists_iso_map_eq
    (bijective_map_closedPart_constantTwist hQ @h.isSmooth hθ hfθ hZ b') w
      (@asIso _ _ _ _ _ h₂ ≪≫ e ≪≫ (@asIso _ _ _ _ _ h₄).symm)
  exact ⟨e', (Iso.eq_comp_inv (@asIso _ _ _ _ _ h₄)).1 (he'.trans (Category.assoc _ _ _).symm)⟩

end FurtherNotions.WebsterWilliamson

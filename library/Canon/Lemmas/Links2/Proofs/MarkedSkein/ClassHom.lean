/-
The classes of links in the two skein algebras of a marked surface.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MarkedSkeinAlgebra
import Canon.Published2.MarkedSkein.ClassHom

/-!
# The classes of links in the two skein algebras of a marked surface

A marked surface has a skein algebra of links made of bands and one of framed curves. The proofs
compare them along an isomorphism `e` of the monoids of isotopy classes, and use two homomorphisms
to the skein algebras: `Skein.MarkedBridge.linkSkein` from the classes of framed curves to the
algebra of links, and `Skein.MarkedBridge.tangleSkein` from the classes of links to the algebra of
framed curves. Both are the official class of a link in its skein algebra,
`Published2.MarkedSkein.linkClass`, up to the isomorphisms of the monoids and of the algebras.

## Main results

* `Published2.Links.MarkedSkein.linkSkein_eq_linkClass`: the first homomorphism, for every `e`.
* `Published2.Links.MarkedSkein.exists_tangleSkein_eq_linkClass`: the second one, for every `e`.
-/

noncomputable section

open Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSkein

variable {S : Canon.MarkedSurface} {B : Set S.carrier} (o : Manifold.Orientation (𝓡∂ 2) S.carrier)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class in the skein algebra of links of a class of framed curves is the official class of the
link that corresponds to the framed curves, for every isomorphism `e` of the two monoids of
classes. -/
theorem linkSkein_eq_linkClass (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ) :
    linkSkein o R A e = (Published2.MarkedSkein.linkClass o B R A).comp e.symm.toMonoidHom :=
  rfl

/-- Let each boundary edge of a circle with marked points hold one point of `B`. Then there is an
isomorphism `φ` from the official skein algebra of links onto the skein algebra of framed curves,
such that for every isomorphism `e` of the two monoids of classes the class in the second algebra of
a class `c` of links is the image under `φ` of the official class of a link: of `c` itself when `e`
is the natural isomorphism, and in general of the class that the natural isomorphism takes to
`e c`. -/
theorem exists_tangleSkein_eq_linkClass (hB : IsDual S B) (ho : S.orientation = o.toOther) :
    ∃ φ : MarkedSkeinModule o B R A ≃ₐ[R] S.MarkedSkeinAlgebra R A,
      (∀ c, tangleSkein R A (classEquiv hB) c = φ (Published2.MarkedSkein.linkClass o B R A c)) ∧
      ∀ (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ) (c : MarkedLinkClass (𝓡∂ 2) B),
        tangleSkein R A e c =
          φ (Published2.MarkedSkein.linkClass o B R A ((classEquiv hB).symm (e c))) := by
  obtain ⟨φ, hφ⟩ := MarkedSurface.exists_markedSkeinAlgEquiv hB o ho R A
  have h : ∀ c, tangleSkein R A (classEquiv hB) c =
      φ (Published2.MarkedSkein.linkClass o B R A c) := fun c => by
    obtain ⟨L, rfl⟩ := MarkedLinkClass.mk_surjective c
    exact (hφ L).symm
  refine ⟨φ, h, fun e c => ?_⟩
  rw [← h]
  show _ = RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ (classEquiv hB ((classEquiv hB).symm (e c))))
  rw [MulEquiv.apply_symm_apply]
  rfl

end Published2.Links.MarkedSkein

end

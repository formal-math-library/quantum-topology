import Canon.Lemmas.Links2.Proofs.Sector.Monoidal
import Canon.Lemmas.Sector.Algebra
import Canon.Published2.Sector.Inclusion

/-!
# The bimodules of sectors and of amplified endomorphisms

A sector of an algebra, which is an amplified endomorphism, has a bimodule of columns. It is the
official one, and so are the maps of bimodules that the morphisms of sectors give and the
isomorphism with the bimodule of an algebra `M` over a subalgebra `N` that a finite basis gives.

## Main results

* `Published2.Links.Sector.bimodule_equiv`: the bimodule of a sector.
* `Published2.Links.Sector.functor_comp_bimoduleFunctor`: the functor from sectors to bimodules.
* `Published2.Links.Sector.bimIsoInclusion_eq`: the isomorphism given by a basis.
-/

open CategoryTheory Subfactor

namespace Published2.Links.Sector

universe w u

variable {k : Type w} [CommRing k]

/-- **The bimodule of a sector** is the official bimodule of its amplified endomorphism. -/
theorem bimodule_equiv {N : Type u} [Ring N] [Algebra k N] (X : Sect k N) :
    (equiv k N X).bimodule = X.bimObj :=
  rfl

/-- **The functor from the sectors of an algebra to its bimodules** is the official functor, for the
equivalence of sectors with amplified endomorphisms. -/
theorem functor_comp_bimoduleFunctor (N : Type u) [Ring N] [Algebra k N] :
    functor k N ⋙ AmplifiedEnd.bimoduleFunctor k N = Sect.bim :=
  rfl

variable {M : Type u} [Ring M] [Algebra k M] {N : Subalgebra k M} {X : Sect k N} {q : X.J → M}
  {φ : X.J → M →+ N}

/-- **The isomorphism given by a basis.** Let `M` have a finite family `q` with coordinates `φ` over
the subalgebra `N`, whose relations are those of a sector `X` of `N`. Then `q` is a basis in the
sense of the official isomorphism from the bimodule of `X` to `M`, and this is the isomorphism of
the proofs. -/
theorem bimIsoInclusion_eq (hφ : ∀ (j : X.J) (r : M) (n : N), φ j (r * n) = φ j r * n)
    (hexp : ∀ r : M, r = ∑ j, q j * (φ j r : M)) (hgram : ∀ j l, φ j (q l) = X.toFun 1 j l)
    (hleft : ∀ (n : N) (l : X.J), (n : M) * q l = ∑ j, q j * (X.toFun n j l : M)) :
    ∃ basis, Sect.bimIsoInclusion hφ hexp hgram hleft =
      AmplifiedEnd.inclusionIso N (equiv k N X) q basis hleft := by
  refine ⟨fun m => ⟨(Sect.coord hφ hexp hgram m).1, ⟨(Sect.coord hφ hexp hgram m).2,
    (hexp m).symm⟩, ?_⟩, Iso.ext rfl⟩
  rintro x ⟨hx, rfl⟩
  exact (congrArg Subtype.val (Sect.coord_combine hφ hexp hgram ⟨x, hx⟩)).symm

end Published2.Links.Sector

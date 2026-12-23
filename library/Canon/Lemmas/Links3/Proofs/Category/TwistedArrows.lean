import Canon.AlgebraicGeometry.RanSpace.Sheaf
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Opposite

/-!
# Twisted arrows

The category of twisted arrows `Canon.TwistedArrow C` of a small category `C` is the official one,
`CategoryTheory.TwArr C`.  Its projections to the source and to the target are the two components of
the official projection to `C × Cᵒᵖ`.

## Main results

* `Published3.Links.TwistedArrows.equivalence`
* `Published3.Links.TwistedArrows.functor_proj_snd`, `Published3.Links.TwistedArrows.functor_proj`
-/

open CategoryTheory

namespace Published3.Links.TwistedArrows

variable (C : Type) [SmallCategory C]

/-- **Twisted arrows.**  The two categories of twisted arrows are isomorphic: an arrow goes to the
same arrow, and a morphism to the same two arrows of `C`. -/
def equivalence : Canon.TwistedArrow C ≌ TwArr C where
  functor :=
    { obj f := ⟨Arrow.mk f.hom⟩
      map p := ⟨p.1.1, p.1.2, p.2.symm⟩ }
  inverse :=
    { obj g := ⟨g.arr.hom⟩
      map a := ⟨(a.src, a.tgt), a.w.symm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The functors of the equivalence are inverse to each other. -/
theorem functor_inverse : (equivalence C).functor ⋙ (equivalence C).inverse = 𝟭 _ ∧
    (equivalence C).inverse ⋙ (equivalence C).functor = 𝟭 _ :=
  ⟨rfl, rfl⟩

/-- **The projection to the target** is the second component of the official projection. -/
theorem functor_proj_snd : (equivalence C).functor ⋙ TwArr.proj ⋙ CategoryTheory.Prod.snd C Cᵒᵖ =
    Canon.TwistedArrow.target :=
  rfl

/-- The official projection has the source and the target as its components. -/
theorem functor_proj : (equivalence C).functor ⋙ TwArr.proj =
    Functor.prod' Canon.TwistedArrow.source Canon.TwistedArrow.target :=
  rfl

end Published3.Links.TwistedArrows

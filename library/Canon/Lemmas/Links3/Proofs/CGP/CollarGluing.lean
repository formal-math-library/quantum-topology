import Canon.Bridge.Proofs.CGP.State.Gluing.Composite
import Canon.CGP.CobordismComposition
import Canon.Lemmas.CGP.GluingExists.Join
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Existence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique

/-!
# Decorated cobordisms glued along their collars

`Canon.DecoratedCobordism.IsCollarGluing N₁ N₂ N φ` says that `N` is glued from `N₁` and `N₂` along
the given collars of their common surface, and that it keeps their outer collars. Compositions of
decorated cobordisms may be glued along any collars. So the two notions agree up to diffeomorphisms
that fix the boundary and carry the decorations.

## Main results

* `Published3.Links.CollarGluing.exists_isCollarGluing_iff`: a decorated cobordism is diffeomorphic
  to one glued along collars exactly when it is diffeomorphic to a composition.
* `Published3.Links.CollarGluing.isDiffeomorphic_toOther`: a cobordism glued along collars is
  diffeomorphic to every composition.
-/

open CGP Canon.DecoratedCobordism

namespace Published3.Links.CollarGluing

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' S'' : DecoratedSurface r}
  {M₁ : DecoratedCobordism S S'} {M₂ : DecoratedCobordism S' S''}

/-- A cobordism glued from copies of `M₁` and `M₂` along their collars is the copy of every
composition of `M₁` and `M₂`, up to diffeomorphism. -/
theorem isDiffeomorphic_toOther {N₁ : Canon.DecoratedCobordism S.toOther S'.toOther}
    {N₂ : Canon.DecoratedCobordism S'.toOther S''.toOther}
    {N : Canon.DecoratedCobordism S.toOther S''.toOther} {φ} (h : IsCollarGluing N₁ N₂ N φ)
    (h₁ : M₁.toOther.IsDiffeomorphic N₁) (h₂ : M₂.toOther.IsDiffeomorphic N₂)
    {X : DecoratedCobordism S S''} (hX : M₁.IsComposition M₂ X) : N.IsDiffeomorphic X.toOther :=
  IsComposite.isDiffeomorphic ⟨N₁, N₂, N, h₁, h₂, isDiffeomorphic_refl N, h.isGluing⟩
    (DecoratedCobordism.IsGluing.isComposite_toOther hX)

/-- **Gluing along collars is composition.** A decorated cobordism is diffeomorphic to one that is
glued along collars from copies of `M₁` and `M₂` exactly when it is diffeomorphic to the copy of a
composition of `M₁` and `M₂`. -/
theorem exists_isCollarGluing_iff (C : Canon.DecoratedCobordism S.toOther S''.toOther) :
    (∃ N₁ N₂ N φ, M₁.toOther.IsDiffeomorphic N₁ ∧ M₂.toOther.IsDiffeomorphic N₂ ∧
      C.IsDiffeomorphic N ∧ IsCollarGluing N₁ N₂ N φ) ↔
    ∃ X, M₁.IsComposition M₂ X ∧ C.IsDiffeomorphic X.toOther := by
  constructor
  · rintro ⟨N₁, N₂, N, φ, h₁, h₂, hC, h⟩
    obtain ⟨X, hX⟩ := M₁.exists_isGluing M₂
    exact ⟨X, hX, hC.trans (isDiffeomorphic_toOther h h₁ h₂ hX)⟩
  · rintro ⟨X, hX, hC⟩
    obtain ⟨N₁, h₁, hN₁, -⟩ := exists_adaptedCollars M₁.toOther
    obtain ⟨N₂, h₂, -, hN₂⟩ := exists_adaptedCollars M₂.toOther
    obtain ⟨N, φ, h⟩ := exists_isCollarGluing N₁ N₂ hN₁ hN₂
    exact ⟨N₁, N₂, N, φ, h₁, h₂, hC.trans (isDiffeomorphic_toOther h h₁ h₂ hX).symm, h⟩

end Published3.Links.CollarGluing

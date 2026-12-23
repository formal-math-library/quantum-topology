/-
The part of the moduli spaces of surfaces that is given by surfaces with annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Cover

/-!
# Surfaces with annuli in the moduli spaces

## Main definitions

* `FurtherNotions.CircleCapping.cappedSurfaces`: the thick surfaces that have annuli at given
  boundaries, if these are alone on their boundary circles.
-/

open Set Function Manifold StatementNotions.OpenModuli CategoryTheory Simplicial

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {κ : Type} {m n : ℕ}

section Families

variable {α β : OpenClosedBoundary L} {X : SurfaceFamily α β n}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen}

theorem IsCapped.isThick (h : IsCapped X s) : X.IsThick := by
  obtain ⟨R, ρ, o, e, g, hR, -, he, h, -⟩ := h
  exact ⟨R, o, e, hR, he, h⟩

theorem IsCapped.comap (h : IsCapped X s) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsCapped (X.comap θ) s := by
  obtain ⟨R, ρ, o, e, g, hR, hρ, he, h, hg, h'⟩ := h
  exact ⟨R, ρ, o, e, g, hR, hρ, he, fun b => h _, hg, fun b => h' _⟩

end Families

variable (T : OrientationTheory L) {α β : OpenBoundary L}
  (s : κ → Fin α.1.numOpen ⊕ Fin β.1.numOpen)

/-- The classes of the families of thick surfaces that have annuli at the boundaries `s k`, if these
are alone on their boundary circles. -/
abbrev cappedPart : ((orientedSystem T).hom α β).simplices.Subcomplex :=
  (orientedSystem T).part
    (P := fun _ x => x.1.IsThick ∧ ((∀ k, x.1.next (s k) = s k) → IsCapped x.1 s))
    fun θ x h => ⟨h.1.comap θ.toOrderHom, fun h' => (h.2 fun k =>
      (Equiv.congr_fun (x.1.next_comap θ.toOrderHom) (s k)).symm.trans (h' k)).comap θ.toOrderHom⟩

/-- The oriented families of thick surfaces that have annuli at the boundaries `s k`, if these are
alone on their boundary circles. -/
abbrev cappedSurfaces : OrientedSimplicialSet.{u} :=
  ((orientedSystem T).hom α β).restrict (cappedPart T s) (by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨(orientedSystem T).reverse x, hx, ((orientedSystem T).reverse_cls x).symm⟩)

end FurtherNotions.CircleCapping

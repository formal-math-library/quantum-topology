import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.Sum
import Canon.Lemmas.Links2.Proofs.HigherCat.SpecialGamma
import Canon.Published2.GammaSpace.VerySpecial

/-!
# Very special Γ-spaces

The proofs on invertible field theories call a Γ-space grouplike special
(`CobordismProgram.Segal.IsGrouplikeSpecial`) when its Segal maps are weak equivalences and every
point of its value at `⟨1⟩` has an inverse up to a path.  This is the official condition that the
Γ-space is very special, that is, special with a group of components, for all Γ-spaces.

## Main result

* `Published2.Links.GammaSpace.isGrouplikeSpecial_iff`.
-/

open CategoryTheory CobordismGeneral CobordismProgram HigherCat Published2.GammaSpace

namespace Published2.Links.GammaSpace

/-- The zero of the monoid of components is the image of every component of the value at `⟨0⟩`. -/
theorem mapπ₀_unitMorphism {A : SegalGamma ⥤ SSet.{0}} (hA : IsSpecialGamma A)
    (e : SSet.π₀ (A.obj (0 : ℕ))) : letI := componentMonoid hA
    SSet.mapπ₀ (A.map TensorCat.unitMorphism) e = 0 :=
  congrArg (SSet.mapπ₀ (A.map TensorCat.unitMorphism))
    ((bijective_components hA 0).1 (funext fun i => i.elim0))

/-- **Very special Γ-spaces.** A Γ-space is grouplike special in the sense of the proofs exactly
when it is very special. -/
theorem isGrouplikeSpecial_iff (A : SegalGamma ⥤ SSet.{0}) :
    Segal.IsGrouplikeSpecial A ↔ IsVerySpecial A := by
  constructor
  · intro h
    have hA := HigherCat.isSpecialGamma_iff.2 h.segal
    refine ⟨hA, fun a => ?_⟩
    let _ := componentMonoid hA
    obtain ⟨x, rfl⟩ := a.mk_surjective
    obtain ⟨q, e, hq, he⟩ := h.inverse x
    have key := GammaSetMonoid.map_fold (bijective_components hA) (SSet.π₀.mk q)
    exact isAddUnit_iff_exists_neg.2 ⟨_, (congrArg (· + _) hq.symm).trans
      (key.symm.trans (he.trans (mapπ₀_unitMorphism hA (SSet.π₀.mk e))))⟩
  · rintro ⟨hA, h⟩
    let _ := componentMonoid hA
    refine ⟨HigherCat.isSpecialGamma_iff.1 hA, fun x => ?_⟩
    obtain ⟨b, hb⟩ := isAddUnit_iff_exists_neg.1 (h (SSet.π₀.mk x))
    obtain ⟨c, hc⟩ := (bijective_components hA 2).2 ![SSet.π₀.mk x, b]
    obtain ⟨d, -⟩ := (bijective_components hA 0).2 Fin.elim0
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective d
    have key := GammaSetMonoid.map_fold (bijective_components hA) (SSet.π₀.mk q)
    rw [hc] at key
    exact ⟨q, e, congrFun hc 0, key.trans (hb.trans (mapπ₀_unitMorphism hA (SSet.π₀.mk e)).symm)⟩

end Published2.Links.GammaSpace

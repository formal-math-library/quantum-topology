/-
The universal property of the wedge of spectra.
-/
import Canon.Published2.SpectrumWedge
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The wedge of spectra

The wedge of a family of spectra is its coproduct in the category of spectra.

## Main results

* `Published2.SpectrumWedge.eq_or_exists`: the points of the levels of the wedge.
* `Published2.SpectrumWedge.existsUnique_desc`, `Published2.SpectrumWedge.nonempty_isColimit`: the
  universal property.
* `Published2.SpectrumWedge.exists_projection`: the projections to the members.
-/

universe u

open CategoryTheory Limits

namespace Published2.SpectrumWedge

variable {J : Type u} (E : J → SequentialSpectrum.{u})

/-- A point of a level of the wedge is the base point or comes from a member of the family. -/
theorem eq_or_exists (n : ℕ) (p : (wedge E).space n) :
    p = (wedge E).base n ∨ ∃ j y, (inclusion E j).app n y = p := by
  obtain ⟨_ | ⟨j, y⟩⟩ := p
  exacts [.inl rfl, .inr ⟨j, y, rfl⟩]

/-- Maps out of the members of the family extend uniquely to the wedge. -/
theorem existsUnique_desc (Z : SequentialSpectrum.{u}) (f : ∀ j, E j ⟶ Z) :
    ∃! g : wedge E ⟶ Z, ∀ j, inclusion E j ≫ g = f j := by
  refine ⟨⟨fun n => ⟨Quot.lift (Sum.elim (fun _ => Z.base n) fun x => (f x.1).app n x.2) ?_,
    continuous_quot_lift _ (continuous_const.sumElim
      (continuous_sigma fun j => ((f j).app n).continuous))⟩, fun _ => rfl, fun n t x => ?_⟩,
    fun _ => rfl, fun g hg => SequentialSpectrum.hom_ext fun n x => ?_⟩
  · rintro _ _ ⟨j, rfl, rfl⟩
    exact ((f j).app_base n).symm
  · obtain ⟨_ | ⟨j, y⟩⟩ := x
    exacts [(Z.structMap_base n t).symm, (f j).app_structMap n t y]
  · obtain rfl | ⟨j, y, rfl⟩ := eq_or_exists E n x
    exacts [g.app_base n, congrArg (fun f : E j ⟶ Z => f.app n y) (hg j)]

/-- The wedge is the coproduct in the category of spectra. -/
theorem nonempty_isColimit : Nonempty (IsColimit (Cofan.mk (wedge E) (inclusion E))) := by
  choose g hg hg' using fun s : Cofan E => existsUnique_desc E s.pt s.inj
  exact ⟨Cofan.IsColimit.mk _ g hg hg'⟩

/-- The projection to a member of the family: it splits the inclusion of this member and sends the
others to the base points. -/
theorem exists_projection (j : J) : ∃ p : wedge E ⟶ E j, inclusion E j ≫ p = 𝟙 (E j) ∧
    ∀ i ≠ j, ∀ n y, p.app n ((inclusion E i).app n y) = (E j).base n := by
  classical
  obtain ⟨p, hp, -⟩ := existsUnique_desc E (E j) fun i =>
    if h : i = j then eqToHom (congrArg E h) else
      ⟨fun n => .const _ ((E j).base n), fun _ => rfl, fun n t _ => ((E j).structMap_base n t).symm⟩
  refine ⟨p, (hp j).trans (by simp), fun i hi n y => ?_⟩
  have h := hp i
  rw [dif_neg hi] at h
  exact congrArg (fun f : E i ⟶ E j => f.app n y) h

end Published2.SpectrumWedge

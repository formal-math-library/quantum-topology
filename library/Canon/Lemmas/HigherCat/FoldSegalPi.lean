import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Mathlib.Data.Fintype.Option

/-!
# Finite products of fold Segal spaces

## Main results

* `HigherCat.isNFoldSegal_pi`: a finite product of fold Segal spaces is a fold Segal space.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- **A finite product of fold Segal spaces is a fold Segal space.** -/
theorem isNFoldSegal_pi {n : ℕ} {ι : Type} [Finite ι] (Y : ι → NUpleSimplicialSpace.{u} n)
    (hY : ∀ i, IsNFoldSegal (Y i)) : IsNFoldSegal (∏ᶜ Y) := by
  refine Finite.induction_empty_option (P := fun ι => ∀ Y : ι → NUpleSimplicialSpace.{u} n,
    (∀ i, IsNFoldSegal (Y i)) → IsNFoldSegal (∏ᶜ Y)) (fun {α β} e h Y hY => ?_) (fun Y _ => ?_)
      (fun {α} _ h Y hY => ?_) ι Y hY
  · exact (h (fun a => Y (e a)) fun a => hY _).of_iso (Pi.whiskerEquiv e fun _ => Iso.refl _)
  · exact isNFoldSegal_of_forall_isTerminal _ fun K => ⟨IsTerminal.isTerminalObj
      ((evaluation _ _).obj K) _ (IsTerminal.ofUniqueHom (fun _ => Pi.lift fun i => i.elim)
        fun _ _ => Pi.hom_ext _ _ fun i => i.elim)⟩
  · refine (isNFoldSegal_tensor (hY none) (h (fun a => Y (some a)) fun a => hY _)).of_iso
      ⟨Pi.lift fun o => o.rec (fst _ _) fun a => snd _ _ ≫ Pi.π _ a,
        lift (Pi.π Y none) (Pi.lift fun a => Pi.π Y (some a)), ?_, ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact Pi.hom_ext _ _ fun a => by simp
    · refine Pi.hom_ext _ _ fun o => ?_
      cases o <;> simp

end HigherCat

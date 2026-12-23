/-
Representations of a surface group which factor through a free group of half the rank.
-/
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.PresentedGroup

/-!
# Surface groups whose generators die in a free group

## Main results

* `FurtherNotions.exists_rep_iff_of_dies`
-/

open Set

noncomputable section

namespace FurtherNotions

/-- Let half of the standard generators die in a free group of rank `g` onto which the group of the
surface maps.  Then the representations of this group have all values with `1` at these generators.
-/
theorem exists_rep_iff_of_dies {g : ℕ} {π G : Type*} [Group π] [Group G]
    (ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π)
    (hι : Function.Surjective ι) (hπ : Nonempty (FreeGroupBasis (Fin g) π))
    {a b : Fin g → Fin g ⊕ Fin g} (hab : ∀ s, s ∈ range a ∪ range b)
    (ha : ∀ i, ι (.of (a i)) = 1) (x : Fin g ⊕ Fin g → G) :
    (∃ σ : π →* G, ∀ s, x s = σ (ι (.of s))) ↔ ∀ i, x (a i) = 1 := by
  obtain ⟨B⟩ := hπ
  let f := FreeGroup.lift fun i => ι (PresentedGroup.of (b i))
  have hf : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← MonoidHom.range_eq_top.2 hι,
      MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hab s
    · exact (ha i).symm ▸ one_mem _
    · exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  have hi : Function.Injective f := .of_comp (f := B.repr)
    (FreeGroup.injective_of_surjective_endomorphism (f := B.repr.toMonoidHom.comp f)
      (B.repr.surjective.comp hf))
  let e := MulEquiv.ofBijective f ⟨hi, hf⟩
  refine ⟨fun ⟨σ, hσ⟩ i => by rw [hσ, ha, map_one], fun h1 =>
    ⟨(FreeGroup.lift fun i => x (b i)).comp e.symm.toMonoidHom, fun s => ?_⟩⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hab s
  · rw [ha, map_one, h1]
  · rw [MonoidHom.comp_apply, show e.symm.toMonoidHom (ι (PresentedGroup.of (b i))) =
      FreeGroup.of i from e.symm_apply_eq.2 FreeGroup.lift_apply_of.symm, FreeGroup.lift_apply_of]

end FurtherNotions

end

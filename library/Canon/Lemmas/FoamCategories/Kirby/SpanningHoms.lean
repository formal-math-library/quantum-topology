/-
Morphisms of shifted smoothings in degrees near the top.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.Reaching
import Canon.Lemmas.FoamCategories.Kirby.PlanarSmoothing

/-!
# Morphisms spanned by one

Degrees of dotted disks drop by two for each dot, so in a degree at most one below that of the
bare disks every morphism of shifted smoothings is a multiple of one.

## Main results

* `FoamCat.exists_spanning_of_deg_le`: one morphism spans.
-/

open CategoryTheory BarNatan Finset

namespace FoamCat

variable {k : ℕ}

variable {R : Type} [CommRing R]

/-- **One morphism spans**: in a degree at least that of the bare disks less one, every morphism
is a multiple of one. -/
theorem exists_spanning_of_deg_le (X Y : ShiftedDotted R k)
    (h : (bareDisks X.smoothing Y.smoothing).deg ≤ X.shift - Y.shift + 1) :
    ∃ D : X ⟶ Y, ∀ f : X ⟶ Y, ∃ c : R, f = c • D := by
  by_cases he : X.shift - Y.shift = (bareDisks X.smoothing Y.smoothing).deg
  · exact (exists_free_generator X Y he).imp fun _ => And.left
  refine ⟨0, fun f => ⟨0, ?_⟩⟩
  rw [zero_smul]
  set O := X.smoothing
  set O' := Y.smoothing
  let P : (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] _ :=
    Cob3Dotl.degPart R (X.shift - Y.shift)
  have hf : P f.hom = f.hom := by
    refine Cob3Dotl.degPart_of_mem R ?_
    have h1 := f.property
    change f.hom ∈ Cob3Dotl.shiftedHom R X.obj Y.obj at h1
    unfold Cob3Dotl.shiftedHom at h1
    rw [Cob3Dotl.homogeneous_eq_homDeg] at h1
    exact h1
  refine WideSubcategory.hom_ext _ (hf.symm.trans ?_)
  refine Submodule.span_induction (p := fun g _ => P g = 0) ?_ (map_zero P) ?_ ?_
    (Cob3Dotl.mem_span_isDisks R f.hom)
  · rintro _ ⟨C, hC, rfl⟩
    refine Cob3Dotl.degPart_of_mem_of_ne R (Cob3Dotl.homMk_mem_homDeg R C) fun hdeg => ?_
    obtain ⟨δ, hδ, -, rfl⟩ := (DottedCobordism.isDisks_iff C).1 hC
    replace hdeg := ((DottedCobordism.deg_eq_degree _).trans hdeg : _ = _)
    replace hdeg := (deg_disks O O' δ hδ).symm.trans hdeg
    rw [deg_bareDisks] at he h
    omega
  · rintro g g' _ _ hg hg'
    rw [map_add, hg, hg', add_zero]
  · rintro r g _ hg
    rw [map_smul, hg, smul_zero]

end FoamCat

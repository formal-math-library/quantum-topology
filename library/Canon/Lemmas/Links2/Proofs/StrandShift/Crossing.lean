import Canon.Lemmas.Links2.Proofs.StrandShift.Projection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandCrossing
import Canon.Skein.Braid.Representation

/-!
# Crossings in an algebra with a strand shift

The proofs resolve a crossing of two neighbouring strands in an algebra with a strand shift
(`Canon.StrandShift.crossing`).  Officially a braid is resolved in the Temperley–Lieb algebra on its
strands (`TemperleyLieb.braidRep`).  This algebra maps to every algebra with a strand shift of the
same loop value, and the elementary braids go to the crossings of the proofs.

## Main statements

* `Published2.Links.StrandShift.existsUnique_presentedHom`: the map of the Temperley–Lieb algebra.
* `Published2.Links.StrandShift.map_braidRep_sigma`, `map_braidRep_sigma_inv`: the images of the
  elementary braids and of their inverses.
-/

noncomputable section

namespace Published2.Links.StrandShift

universe u v

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]

/-- The Temperley–Lieb algebra on `n` strands has exactly one homomorphism to an algebra with a
strand shift of the same loop value that sends each generator to the cap and the cup at its
place. -/
theorem existsUnique_presentedHom {δ : K} (S : Canon.StrandShift δ A) (n : ℕ) :
    ∃! f : TemperleyLieb K δ n →ₐ[K] A, ∀ i, f (TemperleyLieb.e K δ n i) = gen S i := by
  have h : ∃ f : TemperleyLieb K δ n →ₐ[K] A, ∀ i, f (TemperleyLieb.e K δ n i) = gen S i := by
    refine ⟨RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun i : Fin (n - 1) => gen S i, ?_⟩,
      fun i => (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)⟩
    rintro _ _ (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩) <;>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
    · exact gen_mul_self S i
    · exact gen_mul_gen_mul_gen S (h.symm.imp Eq.symm Eq.symm)
    · exact gen_mul_gen_comm S (by omega)
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, fun g hg => RingQuot.ringQuot_ext' _ _ _
    (FreeAlgebra.hom_ext (funext fun i => (hg i).trans (hf i).symm))⟩

variable {a : Kˣ} (S : Canon.StrandShift (-(a : K) ^ 2 - ((a⁻¹ : Kˣ) : K) ^ 2) A) {n : ℕ}
  {f : TemperleyLieb K (-(a : K) ^ 2 - ((a⁻¹ : Kˣ) : K) ^ 2) n →ₐ[K] A}

/-- The map of the Temperley–Lieb algebra sends the official resolution of an elementary braid to
the crossing of the proofs at the same place. -/
theorem map_braidRep_sigma (hf : ∀ i, f (TemperleyLieb.e K _ n i) = gen S i) (i : Fin (n - 1)) :
    f (TemperleyLieb.braidRep n a (BraidGroup.sigma i)) = S.crossing a i := by
  have h : TemperleyLieb.braidRep n a (BraidGroup.sigma i) = TemperleyLieb.braidGenerator n a i :=
    PresentedGroup.toGroup.of _
  rw [h]
  simp only [TemperleyLieb.braidGenerator, map_add, map_smul, map_one, hf]
  rfl

/-- The inverse of an elementary braid goes to the crossing with the inverse parameter. -/
theorem map_braidRep_sigma_inv (hf : ∀ i, f (TemperleyLieb.e K _ n i) = gen S i)
    (i : Fin (n - 1)) :
    f (TemperleyLieb.braidRep n a (BraidGroup.sigma i)⁻¹ : _ˣ) = S.crossing a⁻¹ i := by
  have h : TemperleyLieb.braidRep n a (BraidGroup.sigma i) = TemperleyLieb.braidGenerator n a i :=
    PresentedGroup.toGroup.of _
  rw [map_inv, h]
  change f (_ + _) = _
  simp only [map_add, map_smul, map_one, hf, Canon.StrandShift.crossing, inv_inv]
  rfl

end Published2.Links.StrandShift

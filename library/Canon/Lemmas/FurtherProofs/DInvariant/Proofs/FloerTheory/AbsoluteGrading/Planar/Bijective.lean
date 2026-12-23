import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Criterion
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Framing

/-!
# Endomorphisms that carry circles to circles

An endomorphism of the free group of a surface with one hole that fixes the surface word, sends
sides to words in the sides and circles to conjugates of circles in either direction acts on the
sides by a braid that respects the pairs of sides.  The braid extends to an endomorphism with an
inverse up to shears, so the endomorphism is bijective.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.bijective_of_classes`: the theorem.
-/

open FreeGroup hiding map_mul map_inv map_one

open Braid Function

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (cl)

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {g : ℕ}

/-- **An endomorphism that carries circles to circles and fixes the surface word is bijective.** -/
theorem bijective_of_classes {h : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    (hrel : h (Surface.surfaceRelator g) = Surface.surfaceRelator g)
    (hP : ∀ k, h (sideWord k) ∈ (sideHom g).range)
    (hA : ∀ i, ∃ (w : FreeGroup (Fin g ⊕ Fin g)) (j : Fin g) (n : ℤ), (n = 1 ∨ n = -1) ∧
      h (genA i) = w * genA j ^ n * w⁻¹) :
    Bijective h := by
  obtain ⟨β, hβ⟩ := exists_braid_of_classes hrel hP hA
  set π := BraidGroup.toPerm (g * 2) β
  have hcl : ∀ k, cl (h (sideWord k)) = cl (sideWord (π k)) := fun k => by
    obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_artinRepresentation_of β k)
    rw [← sideHom_of, hβ, ← hu]
    simp [π]
  have hflipA : ∀ i, π (sideB i) = sideFlip g (π (sideA i)) := fun i =>
    eq_sideFlip_of_cl_eq_neg (by rw [← hcl, ← hcl, sideWord_sideA, sideWord_sideB]; simp)
  have hflip : Commute π (sideFlip g) := by
    refine Equiv.ext fun k => ?_
    show π (sideFlip g k) = sideFlip g (π k)
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · rw [sideFlip_sideA, hflipA]
    · rw [sideFlip_sideB, hflipA, sideFlip_sideFlip]
  obtain ⟨e, he⟩ := exists_lift_endomorphism β hflip
  obtain ⟨e', he'⟩ := exists_lift_endomorphism β⁻¹ (by rw [map_inv]; exact hflip.inv_left)
  have hee : ∀ k, e (e' (sideWord k)) = sideWord k := fun k => by
    rw [← sideHom_of, he', he, map_inv, MulAut.apply_inv_self]
  have heh : ∀ k, e' (h (sideWord k)) = sideWord k := fun k => by
    rw [← sideHom_of, hβ, he', map_inv, MulAut.inv_apply_self]
  have he'e : ∀ k, e' (e (sideWord k)) = sideWord k := fun k => by
    rw [← sideHom_of, he, he', map_inv, MulAut.inv_apply_self]
  have h₁ := bijective_of_fixes_sides (e.comp e') hee
  have h₂ := bijective_of_fixes_sides (e'.comp e) he'e
  have hb : Bijective e' := ⟨Injective.of_comp (f := e) h₁.1, Surjective.of_comp (g := e) h₂.2⟩
  exact (hb.of_comp_iff' h).1 (bijective_of_fixes_sides (e'.comp h) heh)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

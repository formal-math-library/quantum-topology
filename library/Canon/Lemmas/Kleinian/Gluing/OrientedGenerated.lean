/-
The groups of the oriented data are finitely generated.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Kleinian.Gluing.Oriented
import Mathlib.GroupTheory.Finiteness

/-!
# Finitely generated oriented data

Conjugation by an isometry of hyperbolic space lifts to an automorphism of `SL(2, ℂ)`, conjugation
by a matrix after complex conjugation of the entries if the isometry reverses the orientation.
So the matrices over a group of the oriented data are images of those over the original group.

## Main results

* `Kleinian.Gluing.exists_automorphism_conj`: conjugation lifted to matrices.
* `Kleinian.Gluing.GluingData.IsValid.fg_oriented`: finite generation of the oriented groups.
-/

noncomputable section

open Hyperbolic
open scoped MatrixGroups

namespace Kleinian.Gluing

/-- **Conjugation by an isometry on matrices.** -/
theorem exists_automorphism_conj (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ α : SL(2, ℂ) →* SL(2, ℂ), Function.Surjective α ∧
      ∀ A, moebius (α A) = m * moebius A * m⁻¹ := by
  obtain ⟨B, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection m
  · exact ⟨(MulAut.conj B).toMonoidHom, (MulAut.conj B).surjective,
      fun A => by simp [MulAut.conj_apply]⟩
  · refine ⟨(MulAut.conj B).toMonoidHom.comp (Matrix.SpecialLinearGroup.map (starRingEnd ℂ)),
      (MulAut.conj B).surjective.comp fun A =>
        ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A, by ext i j; simp⟩, fun A => ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_mul,
      map_inv, ← reflection_mul_moebius_mul_reflection, mul_inv_rev,
      inv_eq_of_mul_eq_one_right reflection_mul_reflection]
    simp only [mul_assoc]

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- **The oriented groups are finitely generated** if the groups are. -/
theorem IsValid.fg_oriented (hv : 𝒢.IsValid)
    (hfg : ∀ i, ((𝒢.G i).comap moebius).FG) (x : 𝒢.OrientedPieces) :
    (((𝒢.oriented hv).G x).comap moebius).FG := by
  obtain ⟨α, hα, hαm⟩ := exists_automorphism_conj (𝒢.pieceMove x)
  suffices h : ((𝒢.oriented hv).G x).comap moebius =
      ((𝒢.G (𝒢.pieceBase x)).comap moebius).map α by
    classical
    obtain ⟨S, hS⟩ := hfg (𝒢.pieceBase x)
    exact ⟨S.image α, by rw [Finset.coe_image, ← MonoidHom.map_closure, hS, h]⟩
  ext C
  obtain ⟨A, rfl⟩ := hα C
  rw [Subgroup.mem_comap, mem_oriented_G hv, Subgroup.mem_map]
  refine ⟨fun h => ⟨A, ?_, rfl⟩, ?_⟩
  · simpa [hαm, mul_assoc] using h.1
  · rintro ⟨A', hA', e⟩
    rw [← e]
    exact ⟨by simpa [hαm, mul_assoc] using hA', ⟨α A', rfl⟩⟩

end GluingData

end Kleinian.Gluing

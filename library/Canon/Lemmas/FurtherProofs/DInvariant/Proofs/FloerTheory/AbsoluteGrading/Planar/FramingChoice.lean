import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.LinkingExponents
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Framing

/-!
# Framings with given words at the first sides

When a planar element fixes every side, words in the sides that conjugate the first generators to
their images frame it together with suitable words at the second sides, and the exponents of the
letters of a word are not changed by the element.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isFraming_sideA`: the framing.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.letterExp_planarBraid`: pure elements keep
  the exponents. -/

open FreeGroup hiding map_mul map_inv map_one

open Braid FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ} {x : planarStabilizer g}

/-- A pure element keeps the exponents of the letters. -/
theorem letterExp_planarBraid (hx : planarPerm g x = 1) (u : FreeGroup (Fin (g * 2)))
    (q : Fin (g * 2)) :
    letterExp (artinRepresentation (g * 2) (planarBraid g x) u) q = letterExp u q := by
  have h := letterExp_artin (planarBraid g x) u q
  rwa [show BraidGroup.toPerm (g * 2) (planarBraid g x) = 1 from hx, Equiv.Perm.one_apply] at h

/-- **A framing with given words at the first sides.** -/
theorem exists_isFraming_sideA (hx : planarPerm g x = 1) {u : Fin g → FreeGroup (Fin (g * 2))}
    (hu : ∀ i, ((x : wordStabilizer g) : Aut g) (genA i) =
      sideHom g (u i) * genA i * (sideHom g (u i))⁻¹) :
    ∃ U, IsFraming x U ∧ ∀ i, U (sideA i) = u i := by
  obtain ⟨U', hU'⟩ := exists_isFraming x
  have hm : ∀ i, ∃ m : ℤ, u i = U' (sideA i) * of (sideA i) ^ m := fun i => by
    have e : u i * of (sideA i) * (u i)⁻¹ = U' (sideA i) * of (sideA i) * (U' (sideA i))⁻¹ := by
      have h := hU'.artin_eq (sideA i)
      rw [hx, Equiv.Perm.one_apply] at h
      refine sideHom_injective ?_
      rw [← h, ← planarBraid_spec, sideHom_of, sideWord_sideA, hu i]
      simp
    have hc : Commute ((U' (sideA i))⁻¹ * u i) (of (sideA i)) := by
      show _ * _ = _ * _
      calc (U' (sideA i))⁻¹ * u i * of (sideA i)
          = (U' (sideA i))⁻¹ * (u i * of (sideA i) * (u i)⁻¹) * u i := by group
        _ = of (sideA i) * ((U' (sideA i))⁻¹ * u i) := by rw [e]; group
    obtain ⟨m, hm⟩ := exists_eq_zpow_of_commute_of hc
    exact ⟨m, by rw [← hm, mul_inv_cancel_left]⟩
  choose m hm using hm
  let e : Fin (g * 2) → ℤ := fun k =>
    if (finProdFinEquiv.symm k).2 = 0 then m (finProdFinEquiv.symm k).1
    else -m (finProdFinEquiv.symm k).1
  have hA : ∀ i, e (sideA i) = m i := fun i => by simp only [e, symm_sideA, if_true]
  have hB : ∀ i, e (sideB i) = -m i := fun i => by simp only [e, symm_sideB, one_ne_zero, if_false]
  have hflip : ∀ k, e (sideFlip g k) = -e k := fun k => by
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
      simp [sideFlip_sideA, sideFlip_sideB, hA, hB]
  refine ⟨fun k => U' k * of k ^ e k, ⟨fun k => ?_, fun k => ?_⟩, fun i => by
    show U' (sideA i) * _ = _
    rw [hA, hm i]⟩
  · rw [hU'.artin_eq k, hx, Equiv.Perm.one_apply]
    group
  · rw [hU'.conn_eq k]
    show _ = sideHom g (U' k * of k ^ e k) * _ *
      (sideHom g (U' (sideFlip g k) * of (sideFlip g k) ^ e (sideFlip g k)))⁻¹
    rw [hx, Equiv.Perm.one_apply, hflip, map_mul, map_mul, map_zpow, map_zpow, sideHom_of,
      sideHom_of]
    conv_rhs => rw [sideWord_eq_conn k, conj_zpow]
    group

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

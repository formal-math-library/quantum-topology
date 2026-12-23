/-
Systems of integral equations that are solvable modulo every integer are solvable over the reals.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Integral equations modulo all integers

A system of equations for a homomorphism `U → ℝ` that prescribes its values at some elements, all
in a finitely generated subgroup of the reals, has a solution as soon as all its reductions have
one.

## Main results

* `UniversalPairing.exists_zmod_ne_zero`: finitely generated subgroups of the reals have enough
  maps to the groups `ZMod m`.
* `UniversalPairing.exists_real_solution`: solutions over the reals.
-/

open Function

namespace UniversalPairing

/-- Finitely generated subgroups of the reals have enough maps to finite cyclic groups. -/
theorem exists_zmod_ne_zero (H : AddSubgroup ℝ) (hH : H.FG) {r : H} (hr : r ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m) (φ : H →+ ZMod m), φ r ≠ 0 := by
  have : AddGroup.FG H := (AddGroup.fg_iff_addSubgroup_fg H).2 hH
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.2 this
  let b := Module.Free.chooseBasis ℤ H
  obtain ⟨i, hi⟩ : ∃ i, b.repr r i ≠ 0 := by
    by_contra! h
    exact hr (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  refine ⟨(b.repr r i).natAbs + 1, inferInstance,
    (Int.castAddHom (ZMod _)).comp (b.coord i).toAddMonoidHom, fun h => ?_⟩
  have h' := Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd (b.repr r i)
    ((b.repr r i).natAbs + 1)).1 h)
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 hi) h').not_gt (Nat.lt_succ_self _)

/-- **Solutions over the reals.**  Prescribed values of a homomorphism to the reals, in a finitely
generated group, are taken as soon as they are modulo all integers. -/
theorem exists_real_solution {U E : Type*} [AddCommGroup U] (r : E → U) (H : AddSubgroup ℝ)
    (hH : H.FG) (b : E → H)
    (h : ∀ (m : ℕ) [NeZero m] (φ : H →+ ZMod m), ∃ ψ : U →+ ZMod m, ∀ e, ψ (r e) = φ (b e)) :
    ∃ ψ : U →+ ℝ, ∀ e, ψ (r e) = b e := by
  let f : (E →₀ ℤ) →+ U := (Finsupp.linearCombination ℤ r).toAddMonoidHom
  let g : (E →₀ ℤ) →+ H := (Finsupp.linearCombination ℤ b).toAddMonoidHom
  have hker : f.ker ≤ (H.subtype.comp g).ker := by
    intro c hc
    by_contra hne
    obtain ⟨m, _, φ, hφ⟩ := exists_zmod_ne_zero H hH (r := g c) fun h => hne (by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, h, map_zero])
    obtain ⟨ψ, hψ⟩ := h m φ
    have key : ψ.comp f = φ.comp g := Finsupp.addHom_ext' fun e => AddMonoidHom.ext_int <| by
      simp [f, g, hψ]
    exact hφ (by
      rw [← AddMonoidHom.comp_apply, ← key, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.1 hc,
        map_zero])
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift f) (QuotientAddGroup.kerLift_injective f)
    (QuotientAddGroup.lift f.ker (H.subtype.comp g) hker)
  refine ⟨ψ, fun e => ?_⟩
  have := DFunLike.congr_fun hψ (QuotientAddGroup.mk (Finsupp.single e 1))
  simpa [f, g] using this

end UniversalPairing

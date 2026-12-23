/-
An HNN extension with its associated subgroup killed.
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Killing the associated subgroup of an HNN extension

Killing one of the associated subgroups of an HNN extension kills the other one too and leaves
the free product of the base, with both of them killed, and an infinite cyclic group.  For the
group of a surface cut along a non-separating circle this is the free product of the group of
the surgered surface and the integers.

## Main results

* `HNNExtension.exists_killEdge`: the surjection onto the free product and its kernel.
* `HNNExtension.of_mem_normalClosure_iff`: an element of the base is killed only if it is in
  the normal closure of the two subgroups there.
-/

open Subgroup

namespace HNNExtension

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- **Killing an associated subgroup** of an HNN extension leaves the free product of the base
modulo both associated subgroups and an infinite cyclic group. -/
theorem exists_killEdge :
    ∃ π : HNNExtension G A B φ →*
        Monoid.Coprod (G ⧸ normalClosure ((A : Set G) ∪ B)) (Multiplicative ℤ),
      (∀ g, π (of g) = Monoid.Coprod.inl (QuotientGroup.mk' _ g)) ∧
      π t = Monoid.Coprod.inr (Multiplicative.ofAdd 1) ∧
      Function.Surjective π ∧ π.ker = normalClosure (of '' (A : Set G)) := by
  set N := normalClosure ((A : Set G) ∪ B)
  set K := normalClosure (of (φ := φ) '' (A : Set G))
  set f : G →* Monoid.Coprod (G ⧸ N) (Multiplicative ℤ) :=
    Monoid.Coprod.inl.comp (QuotientGroup.mk' N)
  have hA : ∀ g ∈ (A : Set G) ∪ B, f g = 1 := fun g hg => by
    show Monoid.Coprod.inl (QuotientGroup.mk' N g) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).2 (subset_normalClosure hg), map_one]
  have hcomm : ∀ a : A, Monoid.Coprod.inr (Multiplicative.ofAdd 1) * f a =
      f (φ a : G) * Monoid.Coprod.inr (Multiplicative.ofAdd 1) := fun a => by
    rw [hA _ (.inl a.2), hA _ (.inr (φ a).2), one_mul, mul_one]
  let π := lift f (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) hcomm
  have hK : ∀ a ∈ A, QuotientGroup.mk' K (of a) = 1 := fun a ha =>
    (QuotientGroup.eq_one_iff _).2 (subset_normalClosure ⟨a, ha, rfl⟩)
  have hN : N ≤ ((QuotientGroup.mk' K).comp (of (φ := φ))).ker := by
    refine normalClosure_le_normal fun g hg => MonoidHom.mem_ker.2 ?_
    rcases hg with hg | hg
    · exact hK g hg
    · have := congrArg (QuotientGroup.mk' K) (equiv_eq_conj (φ := φ) (φ.symm ⟨g, hg⟩))
      rw [MulEquiv.apply_symm_apply] at this
      rw [MonoidHom.comp_apply, this, map_mul, map_mul, map_inv, hK _ (φ.symm ⟨g, hg⟩).2, mul_one,
        mul_inv_cancel]
  let ψ : Monoid.Coprod (G ⧸ N) (Multiplicative ℤ) →* HNNExtension G A B φ ⧸ K :=
    Monoid.Coprod.lift (QuotientGroup.lift N _ hN) (zpowersHom _ (QuotientGroup.mk' K t))
  have hψ : ψ.comp π = QuotientGroup.mk' K := by
    refine hom_ext (MonoidHom.ext fun g => ?_) ?_
    · simp [π, ψ, f]
    · simp [π, ψ]
  refine ⟨π, fun g => lift_of .., lift_t .., ?_, le_antisymm (fun x hx => ?_) ?_⟩
  · rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro x -
    induction x using Monoid.Coprod.induction_on with
    | inl q =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨of g, lift_of ..⟩
    | inr z =>
      refine ⟨t ^ Multiplicative.toAdd z, ?_⟩
      rw [map_zpow, show π t = _ from lift_t .., ← map_zpow]
      exact congrArg _ (Multiplicative.toAdd.injective (by simp))
    | mul x y hx hy => exact mul_mem hx hy
  · exact (QuotientGroup.eq_one_iff x).1 (by
      rw [← QuotientGroup.mk'_apply, ← hψ, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one])
  · refine normalClosure_le_normal ?_
    rintro _ ⟨a, ha, rfl⟩
    exact MonoidHom.mem_ker.2 ((lift_of ..).trans (hA a (.inl ha)))

/-- An element of the base is in the normal closure of an associated subgroup in the extension
exactly when it is in that of both subgroups in the base. -/
theorem of_mem_normalClosure_iff (g : G) :
    of g ∈ normalClosure (of (φ := φ) '' (A : Set G)) ↔ g ∈ normalClosure ((A : Set G) ∪ B) := by
  obtain ⟨π, hof, -, -, hker⟩ := exists_killEdge φ
  rw [← hker, MonoidHom.mem_ker, hof, ← map_one Monoid.Coprod.inl,
    Monoid.Coprod.inl_injective.eq_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

end HNNExtension

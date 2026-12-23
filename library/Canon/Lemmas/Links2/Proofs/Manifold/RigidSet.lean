/-
A set that no homeomorphism preserves.
-/
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# A set that no homeomorphism preserves

In a second-countable Hausdorff space whose nonempty open sets are not smaller than the continuum
there is a set `A` such that the identity is the only homeomorphism that carries `A` onto itself.
There are not more homeomorphisms than real numbers, and each one other than the identity moves as
many points. So one can choose for each of them in turn a point that it moves out of the set of all
chosen points.

## Main results

* `Published2.Links.RigidSet.exists_forall_exists_notMem`: for a family of injective maps.
* `Published2.Links.RigidSet.exists_eq_refl`: for the homeomorphisms of a space.
-/

open Cardinal Set TopologicalSpace

universe u

namespace Published2.Links.RigidSet

/-- Let each map of a family of injective maps move at least as many points as there are maps in the
family, and infinitely many. Then some set is not carried into itself by any of the maps. -/
theorem exists_forall_exists_notMem {X J : Type u} (φ : J → X → X)
    (hφ : ∀ i, Function.Injective (φ i)) (h0 : ∀ i, ℵ₀ ≤ mk {x | φ i x ≠ x})
    (hJ : ∀ i, mk J ≤ mk {x | φ i x ≠ x}) : ∃ A : Set X, ∀ i, ∃ x ∈ A, φ i x ∉ A := by
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq J
  -- a point that avoids the points chosen before
  have hex : ∀ i (g : ∀ j, r j i → X), ∃ x, φ i x ≠ x ∧
      ∀ j hj, x ≠ g j hj ∧ x ≠ φ j (g j hj) ∧ φ i x ≠ g j hj := by
    intro i g
    by_contra! hcon
    have hne : Nonempty X :=
      (Cardinal.mk_ne_zero_iff.1 (Cardinal.aleph0_pos.trans_le (h0 i)).ne').map Subtype.val
    let h : {j // r j i} × Fin 3 → X := fun p => ![g p.1 p.1.2, φ p.1 (g p.1 p.1.2),
      Function.invFun (φ i) (g p.1 p.1.2)] p.2
    have hsub : {x | φ i x ≠ x} ⊆ range h := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := hcon x hx
      by_cases h1 : x = g j hj
      · exact ⟨(⟨j, hj⟩, 0), h1.symm⟩
      by_cases h2 : x = φ j (g j hj)
      · exact ⟨(⟨j, hj⟩, 1), h2.symm⟩
      · refine ⟨(⟨j, hj⟩, 2), ?_⟩
        show Function.invFun (φ i) (g j hj) = x
        rw [← hxj h1 h2, Function.leftInverse_invFun (hφ i)]
    have hlt : mk ({j // r j i} × Fin 3) < mk {x | φ i x ≠ x} := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
      exact Cardinal.mul_lt_of_lt (h0 i) ((Cardinal.card_typein_lt i hord).trans_le (hJ i))
        (Cardinal.natCast_lt_aleph0.trans_le (h0 i))
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le).not_gt hlt
  choose F hF using hex
  set f : J → X := hr.wf.fix F with hf
  have hfix : ∀ i, f i = F i fun j _ => f j := fun i => hr.wf.fix_eq F i
  refine ⟨range f, fun i => ⟨f i, mem_range_self i, ?_⟩⟩
  rintro ⟨j, hj⟩
  rcases trichotomous_of r j i with h | rfl | h
  · have := ((hF i fun j _ => f j).2 j h).2.2
    rw [← hfix i] at this
    exact this hj.symm
  · have := (hF j fun j _ => f j).1
    rw [← hfix j] at this
    exact this hj.symm
  · have := ((hF j fun j _ => f j).2 i h).2.1
    rw [← hfix j] at this
    exact this hj

/-- A second-countable Hausdorff space has at most as many points as there are real numbers. -/
theorem mk_le_continuum (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] :
    mk X ≤ 𝔠 := by
  have hinj : Function.Injective fun x : X => {U : countableBasis X | x ∈ U.1} := fun x y hxy => by
    by_contra hne
    obtain ⟨U, hU, hxU, hy⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
      (show x ∈ ({y}ᶜ : Set X) from hne) isOpen_compl_singleton
    exact hy ((Set.ext_iff.1 hxy ⟨U, hU⟩).1 hxU) rfl
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_set, ← Cardinal.two_power_aleph0]
  exact Cardinal.power_le_power_left two_ne_zero ((countable_countableBasis X).le_aleph0)

/-- In a second-countable Hausdorff space whose nonempty open sets are not smaller than the
continuum there is a set such that the identity is the only homeomorphism that carries it onto
itself. -/
theorem exists_eq_refl {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (hX : ∀ U : Set X, IsOpen U → U.Nonempty → 𝔠 ≤ mk U) :
    ∃ A : Set X, ∀ φ : X ≃ₜ X, φ '' A = A → φ = Homeomorph.refl X := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨∅, fun φ _ => Homeomorph.ext fun x => isEmptyElim x⟩
  have hmoved : ∀ φ : {φ : X ≃ₜ X // φ ≠ Homeomorph.refl X}, 𝔠 ≤ mk {x | φ.1 x ≠ x} := fun φ =>
    hX _ (isOpen_ne_fun φ.1.continuous continuous_id) (by
      by_contra hne
      exact φ.2 (Homeomorph.ext fun x => by_contra fun hx => hne ⟨x, hx⟩))
  have hcard : mk {φ : X ≃ₜ X // φ ≠ Homeomorph.refl X} ≤ 𝔠 := by
    have hinj : Function.Injective fun (φ : {φ : X ≃ₜ X // φ ≠ Homeomorph.refl X}) (n : ℕ) =>
        φ.1 (denseSeq X n) := fun φ ψ hφψ => by
      exact Subtype.ext (Homeomorph.ext (congrFun (Continuous.ext_on (denseRange_denseSeq X)
        φ.1.continuous ψ.1.continuous (forall_mem_range.2 (congrFun hφψ)))))
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (Cardinal.power_le_power_right (mk_le_continuum X)).trans
      Cardinal.continuum_power_aleph0.le
  obtain ⟨A, hA⟩ := exists_forall_exists_notMem
    (fun (φ : {φ : X ≃ₜ X // φ ≠ Homeomorph.refl X}) x => φ.1 x) (fun φ => φ.1.injective)
    (fun φ => Cardinal.aleph0_le_continuum.trans (hmoved φ)) fun φ => hcard.trans (hmoved φ)
  refine ⟨A, fun φ hφ => by_contra fun hne => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hA ⟨φ, hne⟩
  exact hx' (hφ ▸ mem_image_of_mem φ hx)

end Published2.Links.RigidSet

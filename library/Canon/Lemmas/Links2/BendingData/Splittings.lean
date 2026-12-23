import Canon.GroupTheory.Splitting
import Canon.Lemmas.GroupTheory.Splitting
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Splittings of the free group on two generators and of the integers

## Main results

* `Published2.bijective_amalgamHom_freeGroup`: the free group on two generators is the free product
  of the cyclic subgroups that they generate.
* `Published2.bijective_lift_int`: the group of the integers is an HNN extension of its trivial
  subgroup.
-/

open Monoid

namespace Published2

/-- The free group on two generators is the free product of the two cyclic subgroups. -/
theorem bijective_amalgamHom_freeGroup : Function.Bijective
    (Group.amalgamHom fun i : Bool => Subgroup.zpowers (FreeGroup.of i)) := by
  let K : Bool → Subgroup (FreeGroup Bool) := fun i => Subgroup.zpowers (FreeGroup.of i)
  have hof (i : Bool) (x : K i) : Group.amalgamHom K (PushoutI.of i x) = x :=
    PushoutI.lift_subtype_of K i x
  let f := FreeGroup.lift fun i => PushoutI.of (φ := fun i => Subgroup.inclusion (iInf_le K i)) i
    ⟨FreeGroup.of i, Subgroup.mem_zpowers _⟩
  have h₁ : f.comp (Group.amalgamHom K) = .id _ := PushoutI.hom_ext_nonempty fun i =>
    MonoidHom.ext fun ⟨x, n, hn⟩ => by
      subst hn
      refine (congrArg f (hof i _)).trans ?_
      dsimp only
      rw [map_zpow, FreeGroup.lift_apply_of, ← map_zpow]
      rfl
  have h₂ : (Group.amalgamHom K).comp f = .id _ := FreeGroup.ext_hom _ _ fun i => by
    have hf : f (.of i) = PushoutI.of i ⟨.of i, Subgroup.mem_zpowers _⟩ := FreeGroup.lift_apply_of
    exact (congrArg (Group.amalgamHom K) hf).trans (hof i _)
  exact ⟨Function.LeftInverse.injective (DFunLike.congr_fun h₁),
    Function.RightInverse.surjective (DFunLike.congr_fun h₂)⟩

/-- An element of a cyclic subgroup of the free group that a generator generates has the exponent
sum `0` in the other generator. -/
theorem lift_eq_one_of_mem_zpowers {i : Bool} {g : FreeGroup Bool}
    (hg : g ∈ Subgroup.zpowers (FreeGroup.of i)) :
    FreeGroup.lift (fun j => if j = i then 1 else Multiplicative.ofAdd (1 : ℤ)) g = 1 := by
  obtain ⟨n, rfl⟩ := hg
  simp

/-- One of two free generators does not generate the free group. -/
theorem zpowers_of_ne_top (i : Bool) : Subgroup.zpowers (FreeGroup.of i) ≠ ⊤ := fun h => by
  have h₁ := lift_eq_one_of_mem_zpowers (h ▸ Subgroup.mem_top (FreeGroup.of !i))
  rw [FreeGroup.lift_apply_of, if_neg (by simp)] at h₁
  exact absurd h₁ (by decide)

/-- The cyclic subgroups of two free generators meet trivially. -/
theorem iInf_zpowers_of : ⨅ i : Bool, Subgroup.zpowers (FreeGroup.of i) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  obtain ⟨n, rfl⟩ := iInf_le (fun i : Bool => Subgroup.zpowers (FreeGroup.of i)) false hg
  have h := lift_eq_one_of_mem_zpowers
    (iInf_le (fun i : Bool => Subgroup.zpowers (FreeGroup.of i)) true hg)
  have h₀ : n = 0 := by simpa [← ofAdd_zsmul] using h
  rw [h₀]
  exact zpow_zero _

/-- The generators of the free group in its description as a free product. -/
theorem symm_amalgamHom_of (i : Bool) :
    (MulEquiv.ofBijective _ bijective_amalgamHom_freeGroup).symm (.of i) =
      PushoutI.of i ⟨.of i, Subgroup.mem_zpowers _⟩ :=
  (MulEquiv.symm_apply_eq _).2 (PushoutI.lift_subtype_of
    (fun i : Bool => Subgroup.zpowers (FreeGroup.of i)) i ⟨.of i, Subgroup.mem_zpowers _⟩).symm

/-- The group of the integers is an HNN extension of its trivial subgroup, with the generator as the
stable letter. -/
theorem bijective_lift_int : Function.Bijective (HNNExtension.lift (B := ⊥)
    (φ := .refl (⊥ : Subgroup (⊥ : Subgroup (Multiplicative ℤ))))
      (⊥ : Subgroup (Multiplicative ℤ)).subtype (.ofAdd 1) fun _ => mul_comm _ _) :=
  HNNExtension.bijective_lift_of_subsingleton _ _ _ (fun k hk => by
    simpa [← ofAdd_zsmul] using hk) fun g => ⟨g.toAdd, by rw [← ofAdd_zsmul]; simp⟩

end Published2

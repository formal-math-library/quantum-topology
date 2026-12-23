/-
Presented groups: change of free generators, and elimination of a generator.
-/
import Mathlib.GroupTheory.PresentedGroup

/-!
# Presented groups: automorphisms of the free group and elimination of a generator

Two elementary moves on presentations of groups.

* `PresentedGroup.nonempty_mulEquiv_image`: an isomorphism of free groups carries a presentation
  to a presentation of an isomorphic group, the relators being replaced by their images.
* `PresentedGroup.nonempty_mulEquiv_freeGroup_of_mem_range`: a one-relator group whose relator
  `u * b * v` contains a generator `b` exactly once, `u` and `v` being words in the other
  generators, is free on the other generators.
-/

namespace PresentedGroup

/-- An isomorphism `θ` of free groups induces an isomorphism from the group presented by the
relators `rels` to the group presented by their images under `θ`. -/
theorem nonempty_mulEquiv_image {α β : Type*} (θ : FreeGroup α ≃* FreeGroup β)
    (rels : Set (FreeGroup α)) :
    Nonempty (PresentedGroup rels ≃* PresentedGroup (θ '' rels)) :=
  ⟨QuotientGroup.congr (Subgroup.normalClosure rels) (Subgroup.normalClosure (θ '' rels)) θ
    (Subgroup.map_normalClosure rels θ.toMonoidHom θ.surjective)⟩

/-- The homomorphism of free groups that eliminates the generator `b`: it sends `b` to `w` and
every other generator to itself, as a generator of the free group on the generators other than
`b`. -/
noncomputable def eliminate {α : Type*} [DecidableEq α] (b : α)
    (w : FreeGroup {a : α // a ≠ b}) : FreeGroup α →* FreeGroup {a : α // a ≠ b} :=
  FreeGroup.lift fun a => if h : a ≠ b then FreeGroup.of ⟨a, h⟩ else w

/-- The elimination of `b` sends `b` to the chosen word. -/
theorem eliminate_of_self {α : Type*} [DecidableEq α] (b : α) (w : FreeGroup {a : α // a ≠ b}) :
    eliminate b w (FreeGroup.of b) = w := by
  simp [eliminate]

/-- The elimination of `b` is a retraction of the inclusion of the free group on the other
generators. -/
theorem eliminate_map_val {α : Type*} [DecidableEq α] (b : α) (w : FreeGroup {a : α // a ≠ b})
    (x : FreeGroup {a : α // a ≠ b}) :
    eliminate b w (FreeGroup.map (fun a : {a : α // a ≠ b} => (a : α)) x) = x := by
  have h : (eliminate b w).comp (FreeGroup.map fun a : {a : α // a ≠ b} => (a : α)) =
      MonoidHom.id _ := by
    ext a
    simp [eliminate, a.2]
  exact DFunLike.congr_fun h x

/-- **Elimination of a generator.**  If `u` and `v` are words in the generators other than `b`,
the group with the single relator `u * b * v` is free on the generators other than `b`. -/
theorem nonempty_mulEquiv_freeGroup_of_mem_range {α : Type*} (b : α) (u v : FreeGroup α)
    (hu : u ∈ (FreeGroup.map fun a : {a : α // a ≠ b} => (a : α)).range)
    (hv : v ∈ (FreeGroup.map fun a : {a : α // a ≠ b} => (a : α)).range) :
    Nonempty (PresentedGroup {u * FreeGroup.of b * v} ≃* FreeGroup {a : α // a ≠ b}) := by
  classical
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  set ι : FreeGroup {a : α // a ≠ b} →* FreeGroup α :=
    FreeGroup.map fun a : {a : α // a ≠ b} => (a : α) with hι
  set r : FreeGroup α := ι u' * FreeGroup.of b * ι v' with hr
  -- the relator dies under the elimination of `b` by `u'⁻¹ * v'⁻¹`
  have hrel : ∀ s ∈ ({r} : Set (FreeGroup α)),
      FreeGroup.lift (fun a => eliminate b (u'⁻¹ * v'⁻¹) (FreeGroup.of a)) s = 1 := by
    intro s hs
    have hlift : FreeGroup.lift (fun a => eliminate b (u'⁻¹ * v'⁻¹) (FreeGroup.of a)) =
        eliminate b (u'⁻¹ * v'⁻¹) := by
      ext a
      simp
    rw [Set.mem_singleton_iff.1 hs, hlift, hr, map_mul, map_mul, eliminate_map_val,
      eliminate_map_val, eliminate_of_self, mul_inv_cancel_left, inv_mul_cancel]
  set f : PresentedGroup {r} →* FreeGroup {a : α // a ≠ b} := PresentedGroup.toGroup hrel with hf
  set g : FreeGroup {a : α // a ≠ b} →* PresentedGroup {r} := (PresentedGroup.mk {r}).comp ι
    with hg
  have hfmk : ∀ x : FreeGroup α, f (PresentedGroup.mk {r} x) = eliminate b (u'⁻¹ * v'⁻¹) x := by
    intro x
    have h : f.comp (PresentedGroup.mk {r}) = eliminate b (u'⁻¹ * v'⁻¹) := by
      ext a
      exact PresentedGroup.toGroup.of hrel
    exact DFunLike.congr_fun h x
  -- in the presented group, `b` is the product of the inverses of `u` and `v`
  have hb : (PresentedGroup.mk {r} (FreeGroup.of b)) =
      (PresentedGroup.mk {r} (ι u'))⁻¹ * (PresentedGroup.mk {r} (ι v'))⁻¹ := by
    have h1 : PresentedGroup.mk {r} (ι u') * PresentedGroup.mk {r} (FreeGroup.of b) *
        PresentedGroup.mk {r} (ι v') = 1 := by
      rw [← map_mul, ← map_mul]
      exact PresentedGroup.one_of_mem (Set.mem_singleton r)
    exact eq_inv_mul_iff_mul_eq.2 (mul_eq_one_iff_eq_inv.1 h1)
  have hfg : ∀ x, f (g x) = x := fun x => by
    rw [hg, MonoidHom.comp_apply, hfmk, hι, eliminate_map_val]
  have hgf : ∀ y, g (f y) = y := by
    have h : g.comp f = MonoidHom.id _ := by
      refine PresentedGroup.ext fun a => ?_
      change g (f (PresentedGroup.mk {r} (FreeGroup.of a))) = PresentedGroup.mk {r} (FreeGroup.of a)
      rw [hfmk]
      by_cases ha : a = b
      · subst ha
        rw [eliminate_of_self, map_mul, map_inv, map_inv, hb]
        rfl
      · have : eliminate b (u'⁻¹ * v'⁻¹) (FreeGroup.of a) = FreeGroup.of ⟨a, ha⟩ := by
          simp [eliminate, ha]
        rw [this, hg, MonoidHom.comp_apply, hι, FreeGroup.map.of]
    exact DFunLike.congr_fun h
  exact ⟨MulEquiv.ofBijective f
    ⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩⟩

end PresentedGroup

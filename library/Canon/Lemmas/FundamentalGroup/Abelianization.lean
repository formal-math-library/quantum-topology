/-
Triviality of the abelianised fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.Convex.Contractible

/-!
# Spaces whose abelianised fundamental group is trivial

The first integral homology group of a path-connected space is the abelianisation of its
fundamental group. This file collects what is needed to decide whether that abelianisation is
trivial.

## Main results

* `Abelianization.subsingleton_iff_commutator_eq_top`: the abelianisation of a group is trivial
  exactly when the group is perfect.
* `Abelianization.subsingleton_of_surjective`, `Abelianization.subsingleton_congr`: quotients and
  isomorphic copies of a group with trivial abelianisation have trivial abelianisation.
* `Abelianization.not_subsingleton_of_surjective`: a group that maps onto a nontrivial commutative
  group has a nontrivial abelianisation.
* `FundamentalGroup.subsingleton_abelianization_iff_of_path`,
  `FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph`: the triviality of the
  abelianised fundamental group does not depend on the base point of a path component and is
  preserved by homeomorphisms.
* `FundamentalGroup.not_subsingleton_abelianization_circle_prod`: a product of the circle with any
  space has a nontrivial abelianised fundamental group.
-/

namespace Abelianization

variable {G H : Type*} [Group G] [Group H]

/-- The abelianisation of a trivial group is trivial. -/
theorem subsingleton_of_subsingleton [Subsingleton G] : Subsingleton (Abelianization G) :=
  (QuotientGroup.mk_surjective (s := commutator G)).subsingleton

/-- The abelianisation of a group is trivial exactly when the group is perfect, that is, equal
to its commutator subgroup. -/
theorem subsingleton_iff_commutator_eq_top :
    Subsingleton (Abelianization G) ↔ commutator G = ⊤ := by
  constructor
  · intro h
    rw [← ker_of, MonoidHom.ker_eq_top_iff]
    ext x
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    refine QuotientGroup.eq.mpr ?_
    rw [h]
    exact Subgroup.mem_top _

/-- If the abelianisation of `G` is trivial, so is the abelianisation of every quotient of
`G`. -/
theorem subsingleton_of_surjective (f : G →* H) (hf : Function.Surjective f)
    [Subsingleton (Abelianization G)] : Subsingleton (Abelianization H) := by
  have hsurj : Function.Surjective (map f) := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨of x, map_of f x⟩
  exact hsurj.subsingleton

/-- Isomorphic groups have trivial abelianisations together. -/
theorem subsingleton_congr (e : G ≃* H) :
    Subsingleton (Abelianization G) ↔ Subsingleton (Abelianization H) :=
  ⟨fun _ => subsingleton_of_surjective e.toMonoidHom e.surjective,
    fun _ => subsingleton_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- A group with trivial abelianisation has no nontrivial homomorphism to a commutative
group. -/
theorem eq_one_of_subsingleton [Subsingleton (Abelianization G)] {A : Type*} [CommGroup A]
    (f : G →* A) : f = 1 := by
  ext x
  have h : lift f (of x) = lift f 1 := congrArg _ (Subsingleton.elim _ _)
  simpa using h

/-- A group that maps onto a nontrivial commutative group has a nontrivial abelianisation. -/
theorem not_subsingleton_of_surjective {A : Type*} [CommGroup A] [Nontrivial A] (f : G →* A)
    (hf : Function.Surjective f) : ¬ Subsingleton (Abelianization G) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨x, rfl⟩ := hf a
  exact ha (by rw [eq_one_of_subsingleton f]; rfl)

/-- The opposite group has trivial abelianisation exactly when the group has. -/
theorem subsingleton_mulOpposite_iff :
    Subsingleton (Abelianization Gᵐᵒᵖ) ↔ Subsingleton (Abelianization G) :=
  (subsingleton_congr (MulEquiv.inv' G)).symm

/-- A commutative group is its own abelianisation: its abelianisation is trivial only if the
group is. -/
theorem subsingleton_iff_of_commGroup {A : Type*} [CommGroup A] :
    Subsingleton (Abelianization A) ↔ Subsingleton A := by
  refine ⟨fun h => ?_, fun _ => subsingleton_of_subsingleton⟩
  by_contra hA
  rw [not_subsingleton_iff_nontrivial] at hA
  exact not_subsingleton_of_surjective (MonoidHom.id A) Function.surjective_id h

end Abelianization

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The triviality of the abelianised fundamental group is the same at the two ends of a
path. -/
theorem subsingleton_abelianization_iff_of_path {x y : X} (p : Path x y) :
    Subsingleton (Abelianization (FundamentalGroup X x)) ↔
      Subsingleton (Abelianization (FundamentalGroup X y)) :=
  Abelianization.subsingleton_congr (fundamentalGroupMulEquivOfPath p)

/-- In a path-connected space, if the abelianised fundamental group is trivial at one base
point then it is trivial at every base point. -/
theorem subsingleton_abelianization_of_pathConnectedSpace [PathConnectedSpace X] {x : X}
    (h : Subsingleton (Abelianization (FundamentalGroup X x))) (y : X) :
    Subsingleton (Abelianization (FundamentalGroup X y)) :=
  (subsingleton_abelianization_iff_of_path (PathConnectedSpace.somePath x y)).mp h

/-- A homeomorphism preserves the triviality of the abelianised fundamental group. -/
theorem subsingleton_abelianization_iff_of_homeomorph (e : X ≃ₜ Y) (x : X) :
    Subsingleton (Abelianization (FundamentalGroup X x)) ↔
      Subsingleton (Abelianization (FundamentalGroup Y (e x))) :=
  Abelianization.subsingleton_congr
    (MulEquiv.ofBijective (map (e : C(X, Y)) x) (map_homeomorph_bijective e x))

/-- The fundamental group of a simply connected space has trivial abelianisation. -/
theorem subsingleton_abelianization_of_simplyConnectedSpace [SimplyConnectedSpace X] (x : X) :
    Subsingleton (Abelianization (FundamentalGroup X x)) :=
  Abelianization.subsingleton_of_subsingleton

/-- The fundamental group of a product of two spaces with trivial fundamental groups is
trivial. -/
theorem subsingleton_prod (x : X) (y : Y) [Subsingleton (FundamentalGroup X x)]
    [Subsingleton (FundamentalGroup Y y)] : Subsingleton (FundamentalGroup (X × Y) (x, y)) :=
  (prodMulEquiv x y).injective.subsingleton

/-- The first projection of a product induces a surjection of fundamental groups. -/
theorem map_fst_surjective (x : X) (y : Y) :
    Function.Surjective (map (ContinuousMap.fst : C(X × Y, X)) (x, y)) := by
  intro α
  refine ⟨(prodMulEquiv x y).symm (α, 1), ?_⟩
  rw [← prodMulEquiv_fst, MulEquiv.apply_symm_apply]

/-- The product of the circle with any space has a nontrivial abelianised fundamental group:
the winding number of the circle coordinate maps the fundamental group onto the integers. -/
theorem not_subsingleton_abelianization_circle_prod (z : Circle) (y : Y) :
    ¬ Subsingleton (Abelianization (FundamentalGroup (Circle × Y) (z, y))) :=
  Abelianization.not_subsingleton_of_surjective
    ((Circle.fundamentalGroupEquiv z).toMonoidHom.comp
      (map (ContinuousMap.fst : C(Circle × Y, Circle)) (z, y)))
    ((Circle.fundamentalGroupEquiv z).surjective.comp (map_fst_surjective z y))

end FundamentalGroup

/-
Automorphisms fixing one conjugacy class and permuting others.
-/
import Canon.Lemmas.GroupTheory.FiniteExtension
import Canon.Lemmas.GroupTheory.FreeGroup.ClassStabilizer
import Mathlib.GroupTheory.Index

/-!
# Automorphisms that permute finitely many conjugacy classes

The automorphisms that fix the class of one element and permute finitely many classes up to
inverse contain the stabiliser of all the classes with finite index.

## Main definitions

* `FreeGroup.classPermuter`: these automorphisms.

## Main results

* `FreeGroup.fg_classPermuter`: they form a finitely generated group when the stabiliser does.
-/

namespace FreeGroup

variable {α ι : Type*}

/-- The classes of the given elements and of their inverses. -/
def classesUpToInverse (c : ι → FreeGroup α) : Set (ConjClasses (FreeGroup α)) :=
  Set.range fun q : ι × Bool => ConjClasses.mk (bif q.2 then c q.1 else (c q.1)⁻¹)

/-- The automorphisms that carry `R` to a conjugate of itself and map the set of the classes of
the `c i` and their inverses onto itself. -/
def classPermuter (R : FreeGroup α) (c : ι → FreeGroup α) : Subgroup (MulAut (FreeGroup α)) where
  carrier := {φ | IsConj (φ R) R ∧
    ConjClasses.map φ.toMonoidHom '' classesUpToInverse c = classesUpToInverse c}
  one_mem' := ⟨IsConj.refl _, by
    have h : ConjClasses.map (1 : MulAut (FreeGroup α)).toMonoidHom = id :=
      funext (ConjClasses.forall_isConj.2 fun _ => rfl)
    rw [h, Set.image_id]⟩
  mul_mem' {φ ψ} hφ hψ := ⟨(φ.toMonoidHom.map_isConj hψ.1).trans hφ.1, by
    have h : ConjClasses.map (φ * ψ).toMonoidHom =
        ConjClasses.map φ.toMonoidHom ∘ ConjClasses.map ψ.toMonoidHom :=
      funext (ConjClasses.forall_isConj.2 fun _ => rfl)
    rw [h, Set.image_comp, hψ.2, hφ.2]⟩
  inv_mem' {φ} hφ := ⟨by
      simpa using ((φ⁻¹ : MulAut (FreeGroup α)).toMonoidHom.map_isConj hφ.1).symm, by
    have h : ConjClasses.map φ⁻¹.toMonoidHom ∘ ConjClasses.map φ.toMonoidHom = id :=
      funext (ConjClasses.forall_isConj.2 fun a => congrArg ConjClasses.mk (φ.symm_apply_apply a))
    conv_lhs => rw [← hφ.2, ← Set.image_comp, h, Set.image_id]⟩

/-- The classes of each `c i` are among the classes up to inverse. -/
theorem mk_mem_classesUpToInverse (c : ι → FreeGroup α) (i : ι) :
    ConjClasses.mk (c i) ∈ classesUpToInverse c :=
  ⟨(i, true), rfl⟩

/-- An automorphism that fixes the class of `R` and carries each `c i` to a conjugate of some
`c j` or of its inverse, injectively on the classes, is a member. -/
theorem mem_classPermuter_of_forall_isConj [Finite ι] {R : FreeGroup α} {c : ι → FreeGroup α}
    {φ : MulAut (FreeGroup α)} (hR : IsConj (φ R) R)
    (h : ∀ i, ∃ j, IsConj (φ (c i)) (c j) ∨ IsConj (φ (c i)) (c j)⁻¹) :
    φ ∈ classPermuter R c := by
  have hinj : Function.Injective (ConjClasses.map φ.toMonoidHom) :=
    Function.LeftInverse.injective (g := ConjClasses.map φ.symm.toMonoidHom)
      (ConjClasses.forall_isConj.2 fun a => congrArg ConjClasses.mk (φ.symm_apply_apply a))
  have hsub : ConjClasses.map φ.toMonoidHom '' classesUpToInverse c ⊆ classesUpToInverse c := by
    rintro _ ⟨_, ⟨⟨i, b⟩, rfl⟩, rfl⟩
    obtain ⟨j, hj | hj⟩ := h i <;> cases b
    · refine ⟨(j, false), ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
      obtain ⟨d, hd⟩ := isConj_iff.1 hj.symm
      refine isConj_iff.2 ⟨d, ?_⟩
      simp [← hd, mul_assoc]
    · exact ⟨(j, true), ConjClasses.mk_eq_mk_iff_isConj.2 hj.symm⟩
    · refine ⟨(j, true), ConjClasses.mk_eq_mk_iff_isConj.2 ?_⟩
      obtain ⟨d, hd⟩ := isConj_iff.1 hj
      refine IsConj.symm (isConj_iff.2 ⟨d, ?_⟩)
      change d * φ (c i)⁻¹ * d⁻¹ = c j
      rw [_root_.map_inv, ← inv_inj, ← hd]
      simp [mul_assoc]
    · exact ⟨(j, false), ConjClasses.mk_eq_mk_iff_isConj.2 hj.symm⟩
  exact ⟨hR, Set.eq_of_subset_of_ncard_le hsub
    (Set.ncard_image_of_injective _ hinj).ge (Set.finite_range _)⟩

/-- A member carries each `c i` to a conjugate of some `c j` or of its inverse. -/
theorem exists_isConj_of_mem_classPermuter {R : FreeGroup α} {c : ι → FreeGroup α}
    {φ : MulAut (FreeGroup α)} (h : φ ∈ classPermuter R c) (i : ι) :
    ∃ j, IsConj (φ (c i)) (c j) ∨ IsConj (φ (c i)) (c j)⁻¹ := by
  obtain ⟨⟨j, b⟩, hj⟩ := h.2.subset ⟨_, mk_mem_classesUpToInverse c i, rfl⟩
  cases b
  · exact ⟨j, .inr (ConjClasses.mk_eq_mk_iff_isConj.1 hj).symm⟩
  · exact ⟨j, .inl (ConjClasses.mk_eq_mk_iff_isConj.1 hj).symm⟩

/-- The group of permuting automorphisms is finitely generated when the stabiliser of all the
classes is. -/
theorem fg_classPermuter [Finite ι] (R : FreeGroup α) (c : ι → FreeGroup α)
    (h : Group.FG (classStabilizer (fun o : Option ι => o.elim R c))) :
    Group.FG (classPermuter R c) := by
  set A := classPermuter R c
  set K := classStabilizer fun o : Option ι => o.elim R c with hK
  have hKA : K ≤ A := fun φ hφ =>
    mem_classPermuter_of_forall_isConj (hφ none) fun i => ⟨i, .inl (hφ (some i))⟩
  have hfin : (classesUpToInverse c).Finite := Set.finite_range _
  have : Finite (classesUpToInverse c) := hfin
  -- the action on the finitely many classes
  let f : A → classesUpToInverse c → classesUpToInverse c := fun φ a =>
    ⟨ConjClasses.map φ.1.toMonoidHom a.1, φ.2.2.subset ⟨a.1, a.2, rfl⟩⟩
  have hcomp : ∀ (φ ψ : A) a, f (φ * ψ) a = f φ (f ψ a) := fun φ ψ a => Subtype.ext <| by
    obtain ⟨b, hb⟩ := ConjClasses.exists_rep a.1
    show ConjClasses.map _ a.1 = ConjClasses.map _ (ConjClasses.map _ a.1)
    rw [← hb]
    rfl
  have hone : ∀ a, f 1 a = a := fun a => Subtype.ext <| by
    obtain ⟨b, hb⟩ := ConjClasses.exists_rep a.1
    show ConjClasses.map _ a.1 = a.1
    rw [← hb]
    rfl
  let act : MulAction A (classesUpToInverse c) :=
    { smul := f, one_smul := hone, mul_smul := hcomp }
  let π : A →* Equiv.Perm (classesUpToInverse c) := MulAction.toPermHom A (classesUpToInverse c)
  have hker : π.ker ≤ K.subgroupOf A := by
    intro φ hφ
    rw [Subgroup.mem_subgroupOf, hK]
    rintro (_ | i)
    · exact φ.2.1
    · have h1 := congrArg Subtype.val
        (Equiv.ext_iff.1 (MonoidHom.mem_ker.1 hφ) ⟨_, mk_mem_classesUpToInverse c i⟩)
      exact ConjClasses.mk_eq_mk_iff_isConj.1 h1
  have : (K.subgroupOf A).FiniteIndex :=
    Subgroup.finiteIndex_of_le hker
  refine Subgroup.fg_of_finiteIndex_fg (K.subgroupOf A) ?_
  rw [← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hKA).symm.toMonoidHom)
    (Subgroup.subgroupOfEquivOfLe hKA).symm.surjective

end FreeGroup

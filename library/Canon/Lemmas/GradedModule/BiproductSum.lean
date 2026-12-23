import Canon.Lemmas.KTheory.GradedSum

/-!
# Finite direct sums of graded modules by bijective sum maps

A finite family of morphisms of graded modules `f a : X a ⟶ Y` exhibits `Y` as the direct sum
of the `X a` as soon as the sum map `⨁ₐ X a → Y` of the underlying additive groups is
bijective; conversely the inclusions of a direct sum, carried along an isomorphism, have
bijective sum.

* `GradedModuleCatB.bijective_toAddMonoid_biproduct_ι`: the inclusions of `⨁ X`.
* `GradedModuleCatB.nonempty_iso_biproduct_of_bijective`: the criterion.
* `GradedModuleCatB.bijective_toAddMonoid_of_iso`: its converse.
-/

universe u w

open CategoryTheory CategoryTheory.Limits

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The inclusions of a finite direct sum of graded modules have bijective sum. -/
theorem bijective_toAddMonoid_biproduct_ι {n : ℕ} (X : Fin n → GradedModuleCatB 𝒜) :
    Function.Bijective (DirectSum.toAddMonoid fun a =>
      ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜)) :
      (DirectSum (Fin n) fun a => X a) → (⨁ X : GradedModuleCatB 𝒜)) := by
  classical
  have ha : ∀ y : (⨁ X : GradedModuleCatB 𝒜),
      ∑ j, (biproduct.ι X j).1 ((biproduct.π X j).1 y) = y := fun y => by
    have h : (∑ j, biproduct.π X j ≫ biproduct.ι X j).1 y = (𝟙 (⨁ X) : ⨁ X ⟶ ⨁ X).1 y :=
      congrArg (fun f : ⨁ X ⟶ ⨁ X => f.1 y) (biproduct.total (f := X))
    rw [sum_val_apply] at h
    exact h
  have hself : ∀ (j : Fin n) (z : X j), (biproduct.π X j).1 ((biproduct.ι X j).1 z) = z :=
    fun j z => congrArg (fun f : X j ⟶ X j => f.1 z) (biproduct.ι_π_self X j)
  have hne : ∀ (i j : Fin n) (z : X i), i ≠ j →
      (biproduct.π X j).1 ((biproduct.ι X i).1 z) = 0 :=
    fun i j z hij => congrArg (fun f : X i ⟶ X j => f.1 z) (biproduct.ι_π_ne X hij)
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y => ∑ j, DirectSum.of (fun a => X a) j ((biproduct.π X j).1 y), fun p => ?_,
      fun y => ?_⟩
  · change ∑ j, DirectSum.of (fun a => X a) j ((biproduct.π X j).1
      (DirectSum.toAddMonoid (fun a =>
        ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜))) p)) = p
    induction p using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [map_zero, map_zero]
    | of i z =>
      rw [DirectSum.toAddMonoid_of, Finset.sum_eq_single i]
      · exact congrArg _ (hself i z)
      · intro j _ hji
        exact (congrArg _ (hne i j z (Ne.symm hji))).trans (map_zero _)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    | add p q hp hq =>
      simp only [map_add, Finset.sum_add_distrib]
      rw [hp, hq]
  · change DirectSum.toAddMonoid (fun a =>
        ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜)))
      (∑ j, DirectSum.of (fun a => X a) j ((biproduct.π X j).1 y)) = y
    rw [map_sum]
    simp only [DirectSum.toAddMonoid_of]
    exact ha y

/-- A finite family of morphisms into `Y` whose sum is bijective exhibits `Y` as the direct
sum of the family. -/
theorem nonempty_iso_biproduct_of_bijective {n : ℕ} (X : Fin n → GradedModuleCatB 𝒜)
    (Y : GradedModuleCatB 𝒜) (f : ∀ a, X a ⟶ Y)
    (hf : Function.Bijective (DirectSum.toAddMonoid fun a => ((f a).1 : X a →+ Y) :
      (DirectSum (Fin n) fun a => X a) → Y)) : Nonempty (Y ≅ ⨁ X) := by
  have hd : ∀ p : DirectSum (Fin n) fun a => X a,
      (biproduct.desc f : ⨁ X ⟶ Y).1
          (DirectSum.toAddMonoid (fun a =>
            ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜))) p) =
        DirectSum.toAddMonoid (fun a => ((f a).1 : X a →+ Y)) p := fun p => by
    induction p using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | of i z =>
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      exact congrArg (fun g : X i ⟶ Y => g.1 z) (biproduct.ι_desc f i)
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  have hbij : Function.Bijective (biproduct.desc f : ⨁ X ⟶ Y).1 := by
    refine (Function.Bijective.of_comp_iff _ (bijective_toAddMonoid_biproduct_ι X)).1 ?_
    have hcomp : (biproduct.desc f : ⨁ X ⟶ Y).1 ∘ (DirectSum.toAddMonoid fun a =>
        ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜))) =
        (DirectSum.toAddMonoid fun a => ((f a).1 : X a →+ Y)) := funext hd
    rw [hcomp]
    exact hf
  exact ⟨(isoOfBijective (biproduct.desc f) hbij).symm⟩

/-- Conversely the inclusions of a direct sum have bijective sum. -/
theorem bijective_toAddMonoid_of_iso {n : ℕ} (X : Fin n → GradedModuleCatB 𝒜)
    (Y : GradedModuleCatB 𝒜) (e : Y ≅ ⨁ X) :
    Function.Bijective (DirectSum.toAddMonoid fun a => ((biproduct.ι X a ≫ e.inv).1 : X a →+ Y) :
      (DirectSum (Fin n) fun a => X a) → Y) := by
  have hd : ∀ p : DirectSum (Fin n) fun a => X a,
      e.inv.1 (DirectSum.toAddMonoid (fun a =>
            ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜))) p) =
        DirectSum.toAddMonoid (fun a => ((biproduct.ι X a ≫ e.inv).1 : X a →+ Y)) p :=
    fun p => by
    induction p using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | of i z =>
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      rfl
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  have hinv : Function.Bijective e.inv.1 :=
    Function.bijective_iff_has_inverse.2 ⟨e.hom.1,
      fun y => congrArg (fun g : ⨁ X ⟶ ⨁ X => g.1 y) e.inv_hom_id,
      fun y => congrArg (fun g : Y ⟶ Y => g.1 y) e.hom_inv_id⟩
  have hcomp : e.inv.1 ∘ (DirectSum.toAddMonoid fun a =>
      ((biproduct.ι X a).1 : X a →+ (⨁ X : GradedModuleCatB 𝒜))) =
      (DirectSum.toAddMonoid fun a => ((biproduct.ι X a ≫ e.inv).1 : X a →+ Y)) := funext hd
  rw [← hcomp]
  exact hinv.comp (bijective_toAddMonoid_biproduct_ι X)

end GradedModuleCatB

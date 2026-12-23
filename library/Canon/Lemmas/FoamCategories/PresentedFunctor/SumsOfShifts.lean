/-
1-morphisms of a graded bicategory that are direct sums of shifts of another one.
-/
import Canon.Bicategory.Shifted

/-!
# Direct sums of shifts of a 1-morphism

* `FoamCat.nonempty_iso_sumOfShifts`: homogeneous 2-morphisms from `g` to `f` and back, whose
  composites are those of a direct sum, make `g` a direct sum of shifts of `f`.
* `FoamCat.exists_sum_comp_eq_id`: if `g` is a direct sum of shifts, its identity is a sum of
  composites through the summands.
-/

universe w v u

noncomputable section

open CategoryTheory Bicategory

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

open Grading

/-- **A direct sum of shifts.** Homogeneous 2-morphisms from `g` to `f` and back of opposite
degrees, whose composites add up to the identity of `g` and are orthogonal, make `g` the direct sum
of shifts of `f`. -/
theorem nonempty_iso_sumOfShifts {a b : B} {f g : a ⟶ b} {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → ℤ) (P : ι → (g ⟶ f)) (Q : ι → (f ⟶ g)) (hP : ∀ i, P i ∈ deg g f (-t i))
    (hQ : ∀ i, Q i ∈ deg f g (t i)) (h₁ : ∑ i, P i ≫ Q i = 𝟙 g)
    (h₂ : ∀ i j, Q i ≫ P j = if i = j then 𝟙 f else 0) :
    Nonempty (Shifted.oneSum (a := FormalSums.of (Shifted.mk a)) (b := FormalSums.of (Shifted.mk b))
      (Shifted.shift g 0) ≅ ⟨ι, fun i => Shifted.Hom.mk f (t i)⟩) := by
  let M : FormalSums.of (Shifted.mk a) ⟶ FormalSums.of (Shifted.mk b) :=
    Shifted.oneSum (Shifted.shift g 0)
  let N : FormalSums.of (Shifted.mk a) ⟶ FormalSums.of (Shifted.mk b) :=
    ⟨ι, fun i => Shifted.Hom.mk f (t i)⟩
  let P' : M ⟶ N := fun _ (i : ι) => ⟨P i, mem_of_eq (zero_sub _).symm (hP i)⟩
  let Q' : N ⟶ M := fun (i : ι) _ => ⟨Q i, mem_of_eq (sub_zero _).symm (hQ i)⟩
  have hval : ∀ {X Y : Shifted.Hom (Shifted.mk a) (Shifted.mk b)} (s : ι → (X ⟶ Y)),
      (∑ i, s i).1 = ∑ i, (s i).1 := fun s => AddSubgroup.val_finsetSum ..
  refine ⟨⟨P', Q', Mat_.hom_ext _ _ fun x y => Subtype.ext ?_, Mat_.hom_ext _ _ fun i j => ?_⟩⟩
  · refine (hval fun i => P' x i ≫ Q' i y).trans (h₁.trans ?_)
    exact congrArg Subtype.val (Mat_.id_apply_self M x).symm
  · refine Subtype.ext ((congrArg Subtype.val (Fintype.sum_unique _)).trans ((h₂ i j).trans ?_))
    split_ifs with h
    · subst h
      exact congrArg Subtype.val (Mat_.id_apply_self N i).symm
    · exact congrArg Subtype.val (Mat_.id_apply_of_ne N i j h).symm

/-- The identity of a direct sum of shifts is a sum of composites through its summands. -/
theorem exists_sum_comp_eq_id {a b : B} {g : a ⟶ b} {ι : Type} [Fintype ι] {f : ι → (a ⟶ b)}
    {t : ι → ℤ} (e : Shifted.oneSum (a := FormalSums.of (Shifted.mk a))
      (b := FormalSums.of (Shifted.mk b)) (Shifted.shift g 0) ≅
        ⟨ι, fun i => Shifted.Hom.mk (f i) (t i)⟩) :
    ∃ (P : ∀ i, g ⟶ f i) (Q : ∀ i, f i ⟶ g), ∑ i, P i ≫ Q i = 𝟙 g := by
  refine ⟨fun i => (e.hom default i).1, fun i => (e.inv i default).1, ?_⟩
  have h : (e.hom ≫ e.inv) default default = 𝟙 _ :=
    (congrFun (congrFun e.hom_inv_id _) _).trans (Mat_.id_apply_self _ _)
  exact (AddSubgroup.val_finsetSum ..).symm.trans (congrArg Subtype.val h)

end FoamCat

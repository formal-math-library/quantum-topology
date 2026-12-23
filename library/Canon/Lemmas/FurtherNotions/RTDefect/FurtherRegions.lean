/-
The regions among which a line lies and further ones.
-/
import Canon.Lemmas.StringNet.UnitLabel
import Canon.Lemmas.TensorCat.CentralizeSum
import Canon.FurtherNotions.RTDefect.LineMultimodule

/-!
# Further regions

The product of the categories of some regions lies in the product of more regions, where the objects
of the further regions centralise it.  The functors of the regions are faithful unless a region is
zero.

## Main results

* `FurtherNotions.RTDefect.centralize_regionInclusion`
* `FurtherNotions.RTDefect.faithful_regionFunctor`
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

section Slots

open PiLinearProduct PiTensorProduct

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (R : RegionProduct k θ)

attribute [local instance] Functor.constUnitMonoidalB

/-- The functors of the factors of a product of regions are faithful unless a region is zero. -/
theorem faithful_slot (h : ∀ i, 𝟙 (𝟙_ (C i)) ≠ 0) (l : Fin n) : (R.slot l).Faithful := by
  suffices ∀ {X Y : C l} (f : X ⟶ Y), (R.slot l).map f = 0 → f = 0 from
    ⟨fun {X Y f g} hfg => sub_eq_zero.1 (this _ (by rw [Functor.map_sub, hfg, sub_self]))⟩
  intro X Y f hf
  by_contra hne
  obtain ⟨e, he⟩ := R.exists_homEquiv ((insertion (C := C) l).obj X) ((insertion l).obj Y)
  have h₁ : (familyFunctor R).map ((insertion l).map f) = 0 := by
    have := (insertionIso R.slot l).hom.naturality f
    rw [hf, Limits.comp_zero] at this
    exact (cancel_mono _).1 (this.trans Limits.zero_comp.symm)
  refine tprod_ne_zero (K := k) (x := (insertion l).map f) (fun i h0 => ?_)
    (e.map_eq_zero_iff.1 ((he _).trans h₁))
  by_cases hi : i = l
  · subst hi
    have := (slotSelfIso (C := C) i).hom.naturality f
    exact hne ((cancel_epi ((slotSelfIso (C := C) i).hom.app X)).1 (this.symm.trans
      ((congrArg (· ≫ _) h0).trans (Limits.zero_comp.trans Limits.comp_zero.symm))))
  · let s := slotNeIso (C := C) (Ne.symm hi)
    have h₂ : s.hom.app X = 0 := (Category.comp_id _).symm.trans
      ((s.hom.naturality f).symm.trans ((congrArg (· ≫ _) h0).trans Limits.zero_comp))
    exact h i ((s.app X).inv_hom_id.symm.trans ((congrArg (_ ≫ ·) h₂).trans Limits.comp_zero))

end Slots

/-- An object that centralises the images of the members of an ordered tensor product centralises
the image of the product. -/
theorem centralize_map_orderedTensor {B : Type u} [Category.{v} B] [MonoidalCategory B] {D : Type w}
    [Category.{v} D] [MonoidalCategory D] [BraidedCategory D] (F : B ⥤ D) [F.Monoidal] {X : D} :
    ∀ {m : ℕ} {Y : Fin m → B}, (∀ i, Centralize X (F.obj (Y i))) →
      Centralize X (F.obj (orderedTensor Y))
  | 0, _, _ => (centralize_unit_right X).of_iso_right (Functor.Monoidal.εIso F)
  | _ + 1, _, h => ((h 0).tensor_right (centralize_map_orderedTensor F fun i =>
      h i.succ)).of_iso_right (Functor.Monoidal.μIso F _ _)

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The functors of the regions are faithful unless a region is zero. -/
theorem faithful_regionFunctor (h : ∀ i, 𝟙 (𝟙_ (C i)) ≠ 0) {R : Finset ι} {r : ι} (hr : r ∈ R) :
    (regionFunctor E R hr).Faithful := by
  have key {n : ℕ} (f : Fin n → ι) (a : Fin n) {i : ι} (hi : f a = i) :
      (factorFunctor @E f a hi).Faithful := by
    subst hi
    exact faithful_slot (E f) (fun _ => h _) a
  exact key _ _ _

/-- The objects of further regions centralise those of the product of the regions in `S`. -/
theorem centralize_regionInclusion {S R : Finset ι} (hR : S ⊆ R) {r : ι} (hr : r ∈ R) (h : r ∉ S)
    (Y : C r) (Z : (regionProduct E S).carrier) :
    Centralize ((regionFunctor E R hr).obj Y) ((regionInclusion E hR).obj Z) := by
  classical
  let F := regionInclusion E hR
  have hS (a) : S.toList.get a ∈ S := S.mem_toList.1 (List.get_mem _ _)
  have key (a b) (hb : S.toList.get b = S.toList.get a) (X)
      (h : Centralize ((regionFunctor E R hr).obj Y)
        (F.obj ((factorFunctor @E S.toList.get b hb).obj X))) :
      Centralize ((regionFunctor E R hr).obj Y) (F.obj (((regionProduct E S).slot a).obj X)) := by
    obtain rfl : b = a := S.nodup_toList.injective_get hb
    exact h
  obtain ⟨m, X, b, ⟨hb⟩, ⟨e⟩⟩ := (regionProduct E S).exists_biproduct Z
  have hF : Centralize (F.obj b.pt) ((regionFunctor E R hr).obj Y) := by
    refine .of_sum_comp_eq_id (fun j => F.map (b.π j)) (fun j => F.map (b.ι j)) ?_
      fun j => (centralize_map_orderedTensor F fun a => ?_).symm
    · simp_rw [← F.map_comp]
      rw [← F.map_sum, Limits.IsBilimit.total hb, F.map_id]
    · exact key a _ (List.idxOf_get (List.idxOf_lt_length_of_mem (S.mem_toList.2 (hS a)))) _
        ((centralize_regionFunctor E R hr (hR (hS a)) (fun e => h (e ▸ hS a)) Y _).of_iso_right
          ((regionInclusionIso E hR _ (hS a)).symm.app _))
  exact hF.symm.of_iso_right (F.mapIso e)

end FurtherNotions.RTDefect

end

import Canon.HigherFusion.FusionTwo.Classification.WittEquivalence
import Canon.Lemmas.TensorCat.Centralizer

/-!
# Properties of Witt equivalences over a symmetric category

## Main results

* `TensorCat.IsWittEquivalenceOver.reverse`: a Witt equivalence from `A` to `B` is one from `B` to
  `A` with the reversed braidings.
* `TensorCat.IsWittEquivalenceOver.isZero`: only over the zero category can it be zero.
* `TensorCat.IsWittEquivalenceOver.essImage_right_le`: if `A` maps onto the Drinfeld centre, then
  the image of `B` lies in that of `E`.
* `TensorCat.IsWittEquivalenceOver.eq_one_of_smul`: no scalar multiple of the identification of the
  functors from `E` is another one.
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat.IsWittEquivalenceOver

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

variable {k : Type w} [Field k] {E : Type u} [Category.{v} E] [MonoidalCategory E] {A : Type u₁}
  [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] {C : Type u₃} [Category.{v₃} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {eA : E ⥤ A} [eA.Monoidal] {eB : E ⥤ B} [eB.Monoidal]
  {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- The functor from `B` is braided for the reversed braiding. -/
@[instance_reducible]
def braidedRight (h : IsWittEquivalenceOver k eA eB L R α) :
    @Functor.Braided B _ _ (reverseBraiding B) (DrinfeldCenter C) _ _ _ R :=
  @Functor.Braided.mk B _ _ (reverseBraiding B) (DrinfeldCenter C) _ _ _ R ‹_› h.braided_right

/-- **The reverse of a Witt equivalence.**  A Witt equivalence from `A` to `B` is one from `B` to
`A`, with the reversed braidings. -/
theorem reverse (h : IsWittEquivalenceOver k eA eB L R α) :
    @IsWittEquivalenceOver k _ E _ _ B _ _ _ _ (reverseBraiding B) A _ _ _ _ (reverseBraiding A)
      C _ _ _ _ eB _ eA _ R h.braidedRight L _ α.symm :=
  @IsWittEquivalenceOver.mk k _ E _ _ B _ _ _ _ (reverseBraiding B) A _ _ _ _ (reverseBraiding A)
    C _ _ _ _ eB _ eA _ R h.braidedRight L _ α.symm h.isMultifusion h.linear_right h.linear_left
    (fun a a' => Functor.LaxBraided.braided a a') (fun b a => (h.centralize a b).symm)
    (by
      have := h.isMonoidal
      exact inferInstanceAs (NatTrans.IsMonoidal α.inv))
    (by
      have := h.fullyFaithful.1
      have := h.fullyFaithful.2
      exact ⟨Functor.Full.of_iso α.symm, Functor.Faithful.of_iso α.symm⟩)
    (by
      rw [sup_comm, ← h.essImage_eq]
      exact Functor.essImage_eq_of_natIso α)

/-- Isomorphic objects of the Drinfeld centre come from isomorphic objects of `E`. -/
theorem nonempty_iso (h : IsWittEquivalenceOver k eA eB L R α) {X Y : E}
    (i : L.obj (eA.obj X) ≅ L.obj (eA.obj Y)) : Nonempty (X ≅ Y) :=
  have := h.fullyFaithful.1
  have := h.fullyFaithful.2
  ⟨(eA ⋙ L).preimageIso i⟩

/-- If every object of a Witt equivalence over `E` is zero, then so is every object of `E`. -/
theorem isZero (h : IsWittEquivalenceOver k eA eB L R α) (hC : ∀ Z : C, IsZero Z) (X : E) :
    IsZero X := by
  have := h.fullyFaithful.1
  have := h.fullyFaithful.2
  have hs (S T : DrinfeldCenter C) : Subsingleton (S ⟶ T) :=
    ⟨fun f g => DrinfeldCenter.hom_ext ((hC _).eq_of_src _ _)⟩
  have hu (S T : E) : Nonempty (Unique (S ⟶ T)) := by
    let f : L.obj (eA.obj S) ⟶ L.obj (eA.obj T) :=
      DrinfeldCenter.homMk 0 fun U => (hC _).eq_of_src _ _
    exact ⟨⟨⟨(eA ⋙ L).preimage f⟩, fun g => (eA ⋙ L).map_injective ((hs _ _).elim _ _)⟩⟩
  exact ⟨fun Y => hu X Y, fun Y => hu Y X⟩

/-- If `A` maps onto the Drinfeld centre, then the image of `B` lies in that of `E`. -/
theorem essImage_right_le (h : IsWittEquivalenceOver k eA eB L R α) [L.EssSurj] :
    R.essImage ≤ (eA ⋙ L).essImage := by
  rintro Y ⟨b, ⟨i⟩⟩
  rw [h.essImage_eq]
  intro Z _
  exact Centralize.of_iso_left i (Centralize.of_iso_right (L.objObjPreimageIso Z)
    (h.centralize (L.objPreimage Z) b).symm)

/-- No scalar multiple of the identification of the two functors from `E` is another one, unless the
Witt equivalence is zero. -/
theorem eq_one_of_smul (h : IsWittEquivalenceOver k eA eB L R α) (hC : ¬ IsZero (𝟙_ C))
    {α' : eB ⋙ R ≅ eA ⋙ L} (h' : IsWittEquivalenceOver k eA eB L R α') (c : k)
    (hc : ∀ X : E, (DrinfeldCenter.forget C).map (α'.hom.app X) =
      c • (DrinfeldCenter.forget C).map (α.hom.app X)) : c = 1 := by
  have h₁ := congrArg (DrinfeldCenter.forget C).map h'.isMonoidal.unit
  rw [Functor.map_comp, hc, Linear.comp_smul, ← Functor.map_comp, h.isMonoidal.unit] at h₁
  by_contra hc1
  refine hC ((IsZero.iff_id_eq_zero _).mpr ?_)
  have h₂ : (c - 1) • (DrinfeldCenter.forget C).map (ε (eA ⋙ L)) = 0 := by
    rw [sub_smul, one_smul, h₁, sub_self]
  have h₃ := (smul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hc1)
  have h₄ := (DrinfeldCenter.forget C).map_comp (ε (eA ⋙ L)) (Functor.OplaxMonoidal.η (eA ⋙ L))
  rw [Functor.Monoidal.ε_η, h₃, zero_comp] at h₄
  exact h₄

end TensorCat.IsWittEquivalenceOver

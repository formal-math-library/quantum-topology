import Canon.Lemmas.FurtherNotions.Chromatographic.SecondPage
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# The filtration of an object with a complex of graded pieces

An object that has a complex of graded pieces is the last step of a filtration, indexed by the
integers, with these pieces.

## Main results

* `FurtherNotions.exists_hasGradedComplex`
-/

open CategoryTheory Limits Pretriangulated

namespace FurtherNotions

/-- A descending sequence of maps, as a functor. -/
theorem exists_functor_iso {C : Type*} [Category* C] {T : ℤ → C} (i : ∀ p, T (p + 1) ⟶ T p) :
    ∃ (W : ℤ ⥤ C) (e : ∀ {s p}, -s = p → (W.obj s ≅ T p)), ∀ {s t p} (h : s ≤ t) (hs : -s = p + 1)
      (ht : -t = p), W.map (homOfLE h) ≫ (e ht).hom = (e hs).hom ≫ i p := by
  refine ⟨sequence (X := fun s ↦ T (-s)) fun s ↦ eqToHom (congrArg T (by lia)) ≫ i (-(s + 1)),
    fun h ↦ eqToIso (congrArg T h), fun {s t p} _ _ ht ↦ ?_⟩
  subst ht
  obtain rfl : t = s + 1 := by lia
  exact (Category.comp_id _).trans (sequence_map _ s)

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object with a complex of graded pieces has a finite filtration. -/
theorem exists_hasGradedComplex {F : C} {K : CochainComplex C ℤ}
    (h : WebsterWilliamson.IsGradedComplex F K) : ∃ W : ℤ ⥤ C, HasGradedComplex W K ∧
      ∃ a b, (∀ s ≤ a, IsZero (W.obj s)) ∧ ∀ s ≥ b, Nonempty (W.obj s ≅ F) := by
  obtain ⟨T, i, g, δ, hT, hδ, a, b, ha, hb, he⟩ := h
  have h (p : ℤ) (hp : p ≤ a) : Nonempty (T p ≅ F) := by
    induction p, hp using Int.leInductionDown with
    | base => exact he
    | pred p hp ih =>
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (sub_add_cancel p 1).symm⟩
      have : IsIso (i q) := (Triangle.isZero₃_iff_isIso₁ _ (hT q)).1
        ((shiftFunctor C (-q)).map_isZero (ha q (Int.lt_of_add_one_le hp)))
      rw [add_sub_cancel_right]
      exact ⟨(asIso (i q)).symm ≪≫ ih.some⟩
  obtain ⟨W, j, hj⟩ := exists_functor_iso i
  refine ⟨W, ⟨fun p ↦ (j (neg_neg p)).hom ≫ g p,
    fun p ↦ δ p ≫ (shiftFunctor C (1 : ℤ)).map (j (neg_neg (p + 1))).inv,
    fun p ↦ isomorphic_distinguished _ (hT p) _ (Triangle.isoMk _ _ (j (neg_neg _)) (j (neg_neg _))
      (Iso.refl _) (hj _ _ _) (Category.comp_id _) ?_), fun p ↦ ?_⟩, -b, -a,
    fun s hs ↦ (hb (-s) (le_neg_of_le_neg hs)).of_iso (j rfl),
    fun s hs ↦ ⟨j rfl ≪≫ (h (-s) (neg_le.1 hs)).some⟩⟩
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp (δ p)).symm)
    exact (congrArg (δ p ≫ ·) ((shiftFunctor C (1 : ℤ)).mapIso
      (j (neg_neg (p + 1)))).inv_hom_id).trans (Category.comp_id _)
  · simpa [← Functor.map_comp] using hδ p

end FurtherNotions

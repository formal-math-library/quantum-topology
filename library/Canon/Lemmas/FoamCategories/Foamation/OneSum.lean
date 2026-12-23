/-
Entries of matrices between sums with one shifted summand.
-/
import Canon.Lemmas.Bicategory.ShiftedFormalSums

/-!
# Sums with one summand

For a graded bicategory, the entries of identities, composites and whiskerings of matrices of
`FormalSums (Shifted B)` between sums with one summand.

* `FoamCat.oneSum_id_apply`, `FoamCat.comp_apply_oneSum`, `FoamCat.comp_apply_oneSum_comp`.
* `FoamCat.whiskerRight_apply_oneSum`, `FoamCat.whiskerLeft_apply_oneSum`.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : FormalSums (Shifted B)}

/-- The entry of an identity of a sum with one summand. -/
theorem oneSum_id_apply (f : a.as ⟶ b.as) (p q : (Shifted.oneSum f).ι) :
    ((𝟙 (Shifted.oneSum f) : Shifted.oneSum f ⟶ Shifted.oneSum f) p q).1 = 𝟙 f.1 := by
  cases p
  cases q
  exact congrArg Subtype.val (Mat_.id_apply_self (Shifted.oneSum f : Mat_ (a.as ⟶ b.as)) PUnit.unit)

/-- An entry of a composite through a sum with one summand. -/
theorem comp_apply_oneSum {F H : a ⟶ b} {g : a.as ⟶ b.as} (η : F ⟶ Shifted.oneSum g)
    (θ : Shifted.oneSum g ⟶ H) (p : F.ι) (q : H.ι) :
    ((η ≫ θ) p q).1 = (η p PUnit.unit).1 ≫ (θ PUnit.unit q).1 :=
  congrArg Subtype.val (Fintype.sum_unique fun j : PUnit => η p j ≫ θ j q)

/-- An entry of a composite through the composite of two sums with one summand. -/
theorem comp_apply_oneSum_comp {F H : a ⟶ c} {f : a.as ⟶ b.as} {g : b.as ⟶ c.as}
    (η : F ⟶ Shifted.oneSum f ≫ Shifted.oneSum g) (θ : Shifted.oneSum f ≫ Shifted.oneSum g ⟶ H)
    (p : F.ι) (q : H.ι) :
    ((η ≫ θ) p q).1 =
      (η p (PUnit.unit, PUnit.unit)).1 ≫ (θ (PUnit.unit, PUnit.unit) q).1 :=
  congrArg Subtype.val (Fintype.sum_eq_single (PUnit.unit, PUnit.unit)
    (f := fun j : PUnit × PUnit => η p j ≫ θ j q) fun _ hj => absurd (Subsingleton.elim _ _) hj)

/-- An entry of a composite through an empty sum. -/
theorem comp_apply_of_isEmpty {F G H : a ⟶ b} [IsEmpty G.ι] (η : F ⟶ G) (θ : G ⟶ H)
    (p : F.ι) (q : H.ι) : ((η ≫ θ) p q).1 = 0 := by
  refine (congrArg Subtype.val
    (Finset.sum_eq_zero (f := fun j => η p j ≫ θ j q) (s := Finset.univ) fun j _ =>
      isEmptyElim j)).trans ?_
  rfl

/-- An entry of a matrix whiskered on the right by a sum with one summand. -/
theorem whiskerRight_apply_oneSum {F G : a ⟶ b} (η : F ⟶ G) (h : b.as ⟶ c.as)
    (p : F.ι × PUnit) (q : G.ι × PUnit) :
    ((η ▷ Shifted.oneSum h : F ≫ Shifted.oneSum h ⟶ G ≫ Shifted.oneSum h) p q).1 =
      (η p.1 q.1).1 ▷ h.1 := by
  obtain ⟨p, ⟨⟩⟩ := p
  obtain ⟨q, ⟨⟩⟩ := q
  show ((η p q).1 ▷ _) ≫ (G.X q).1 ◁
    ((𝟙 (Shifted.oneSum h) : Shifted.oneSum h ⟶ Shifted.oneSum h) PUnit.unit PUnit.unit).1 = _
  rw [oneSum_id_apply, whiskerLeft_id, Category.comp_id]

/-- An entry of a matrix whiskered on the left by a sum with one summand. -/
theorem whiskerLeft_apply_oneSum {F G : b ⟶ c} (h : a.as ⟶ b.as) (η : F ⟶ G)
    (p : PUnit × F.ι) (q : PUnit × G.ι) :
    ((Shifted.oneSum h ◁ η : Shifted.oneSum h ≫ F ⟶ Shifted.oneSum h ≫ G) p q).1 =
      h.1 ◁ (η p.2 q.2).1 := by
  obtain ⟨⟨⟩, p⟩ := p
  obtain ⟨⟨⟩, q⟩ := q
  show ((𝟙 (Shifted.oneSum h) : Shifted.oneSum h ⟶ Shifted.oneSum h) PUnit.unit PUnit.unit).1 ▷ _ ≫
    h.1 ◁ (η p q).1 = _
  rw [oneSum_id_apply, id_whiskerRight, Category.id_comp]

end FoamCat

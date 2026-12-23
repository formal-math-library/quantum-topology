/-
An operation on complexes with a single slot.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SlotColumns
import Canon.Lemmas.BarNatan.JonesWenzl.SummandCorrespondence

/-!
# Operations with a single slot

The total complex of a functor of one slot is the image of the complex in the slot, without signs.

## Main results

* `FurtherTheory.ColouredCircle.nonempty_iso_slotFunctor`: this isomorphism.
-/

open CategoryTheory Limits BarNatan

namespace FurtherTheory.ColouredCircle

universe v u

variable {ι : Type} [Fintype ι] [LinearOrder ι]
variable {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u} [Category.{v} C'] [Preadditive C']
variable {c : ComplexShape ℤ} {F : (∀ i, C i) ⥤ C'}

/-- **An operation with the single slot `i`** is the functor of this slot. -/
theorem nonempty_iso_slotFunctor (hF : IsSlotAdditive F) (hc : StepsByOne c) (i : ι)
    (hi : ∀ l, l = i) (W : ∀ l, C l) (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c)
    (hΩ : ∀ i, boundedAbove (Ω i)) :
    haveI := hF.additive_slotFunctor i W
    Nonempty (boundedAboveOperation F hF hc Ω hΩ ≅
      ((slotFunctor F i W).mapMat_.mapHomologicalComplex c).obj (Ω i)) := by
  classical
  have := hF.additive_slotFunctor i W
  obtain ⟨e, he, hrel⟩ := hc.exists_sign_rel_iff
  have hobj : ∀ x : ∀ l, ComplexSummand (Ω l),
      chosenObj Ω x = Function.update W i (chosenObj Ω x i) := fun x => funext fun l => by
    obtain rfl := hi l
    exact (Function.update_self l (chosenObj Ω x l) W).symm
  have hdeg : ∀ x : ∀ l, ComplexSummand (Ω l), ∑ l, ((x l).1 : ℤ) = (x i).1 := fun x =>
    Fintype.sum_eq_single i fun l hl => absurd (hi l) hl
  have hext : ∀ x y : ∀ l, ComplexSummand (Ω l), x i = y i → x = y := fun x y h =>
    funext fun l => by
      obtain rfl := hi l
      exact h
  refine ⟨HomologicalComplex.isoOfSummandCorrespondence
    (T := fun r => {t : Σ p, ((Ω i).X p).ι // t.1 = r})
    (O := fun r t => (slotFunctor F i W).obj (((Ω i).X t.1.1).X t.1.2))
    (fun r (z : AboveIndex Ω r) => ⟨⟨((z.1 i).1 : ℤ), (z.1 i).2⟩, (hdeg z.1).symm.trans z.2⟩)
    (fun r w => ⟨⟨r, w⟩, rfl⟩)
    (fun r z w h => ?_) (fun r z w h => ?_)
    (fun r (z : AboveIndex Ω r) => eqToIso (congrArg F.obj (hobj z.1)))
    (fun r w => Iso.refl _) (fun r t ht => ?_) (fun r t ht => ?_)
    (fun r s t t' => (slotFunctor F i W).map ((Ω i).d t.1.1 t'.1.1 t.1.2 t'.1.2))
    (fun r s hrs z w => ?_) (fun r s hrs z w => ?_)⟩
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj (congrArg Subtype.val h)
    exact Subtype.ext (hext _ _ (Sigma.ext (Subtype.ext h1) h2))
  · exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    by_cases hp : IsZero ((Ω i).X p)
    · exact (slotFunctor F i W).map_isZero (Mat_.isZero_summand hp w)
    let x : ∀ l, ComplexSummand (Ω l) := fun l => (hi l).symm ▸ ⟨⟨p, hp⟩, w⟩
    have hx : x i = ⟨⟨p, hp⟩, w⟩ := rfl
    refine absurd ?_ (ht ⟨x, (hdeg x).trans (by rw [hx])⟩)
    exact Subtype.ext rfl
  · obtain ⟨⟨p, w⟩, rfl⟩ := t
    exact absurd rfl (ht w)
  · have hsign : operationSign (fun l => ((z.1 l).1 : ℤ)) i = 1 := by
      rw [operationSign, Finset.sum_eq_zero fun l hl =>
        absurd (hi l) (ne_of_lt (Finset.mem_filter.1 hl).2)]
      rfl
    have hd := (boundedAboveOperation_d_apply (hΩ := hΩ) hF hc hrs z w).trans
      (aboveEntry_of_slotRest_eq hF he hrel (funext fun l => absurd (hi l) l.2) (hobj z.1)
        (hobj w.1))
    rw [hsign, one_smul] at hd
    have conj : ∀ {A B D E : C'} (h : A = B) (k : D = E) (f : B ⟶ E),
        (eqToHom h ≫ f ≫ eqToHom k.symm) ≫ (eqToIso k).hom = (eqToIso h).hom ≫ f := by
      rintro A _ D _ rfl rfl f
      simp
    exact (congrArg (· ≫ (eqToIso (congrArg F.obj (hobj w.1))).hom) hd).trans (conj _ _ _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end FurtherTheory.ColouredCircle

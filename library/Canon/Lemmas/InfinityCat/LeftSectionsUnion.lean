import Canon.Lemmas.HigherCat.CechLocalShape
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Maps over a base out of a union of two subcomplexes

The maps over the base out of the union of two subcomplexes are the fibre product of those out of
each over those out of the intersection, and for a left fibration both legs are Kan fibrations.
Applied to the arrows between the values of two quasi-coherent sheaves this makes the mapping
spaces of sheaves on a prestack covered by two pieces homotopy fibre products.

## Main results

* `SSet.Subcomplex.isPushout_whiskerRight_union`
* `InfinityCat.mapOver.isPullback_precomp_union`
* `InfinityCat.mapOver.rlp_precomp_union`: if restriction from one part to the intersection is an
  equivalence, so is restriction from the union to the other part.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet.Subcomplex

variable {L : SSet.{u}} {A B : L.Subcomplex}

/-- A union of two subcomplexes that is everything, tensored with any simplicial set, is a
pushout. -/
theorem isPushout_whiskerRight_union (hAB : A ⊔ B = ⊤) (Z : SSet.{u}) :
    IsPushout (homOfLE (inf_le_left : A ⊓ B ≤ A) ▷ Z) (homOfLE (inf_le_right : A ⊓ B ≤ B) ▷ Z)
      (A.ι ▷ Z) (B.ι ▷ Z) := by
  have sq : BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  have : IsIso (A ⊔ B).ι := by
    rw [hAB]
    infer_instance
  exact (sq.isPushout.map (tensorRight Z)).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso ((tensorRight Z).map (A ⊔ B).ι)) (by simp) (by simp)
    (by simp [← comp_whiskerRight]) (by simp [← comp_whiskerRight])

end SSet.Subcomplex

namespace InfinityCat.mapOver

variable {X T L : SSet.{u}} (q : X ⟶ T) {A B : L.Subcomplex} (h : L ⟶ T)


/-- Maps over the base out of a union are pairs of maps out of the parts that agree on the
intersection. -/
theorem isPullback_precomp_union (hAB : A ⊔ B = ⊤)
    (hA : SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫ A.ι ≫ h = (A ⊓ B).ι ≫ h)
    (hB : SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫ B.ι ≫ h = (A ⊓ B).ι ≫ h) :
    IsPullback (precomp A.ι (rfl : A.ι ≫ h = _) q) (precomp B.ι (rfl : B.ι ≫ h = _) q)
      (precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) hA q)
      (precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB q) := by
  have w : precomp A.ι (rfl : A.ι ≫ h = _) q ≫ precomp (SSet.Subcomplex.homOfLE inf_le_left) hA q =
      precomp B.ι (rfl : B.ι ≫ h = _) q ≫ precomp (SSet.Subcomplex.homOfLE inf_le_right) hB q := by
    refine hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_precomp_ev, whiskerLeft_precomp_ev, whisker_exchange_assoc,
      whisker_exchange_assoc, whiskerLeft_precomp_ev, whiskerLeft_precomp_ev,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι,
      SSet.Subcomplex.homOfLE_ι]
  have hlift : ∀ (s : PullbackCone
      (precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) hA q)
      (precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB q)),
      ∃ l : s.pt ⟶ mapOver h q, l ≫ precomp A.ι (rfl : A.ι ≫ h = _) q = s.fst ∧
        l ≫ precomp B.ι (rfl : B.ι ≫ h = _) q = s.snd := fun s => by
    have sq := SSet.Subcomplex.isPushout_whiskerRight_union hAB s.pt
    have e := congrArg (fun φ => ((A ⊓ B : L.Subcomplex) : SSet.{u}) ◁ φ ≫ ev _ q) s.condition
    simp only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
      whisker_exchange_assoc] at e
    have he : sq.desc _ _ e ≫ q = fst L s.pt ≫ h := by
      refine sq.hom_ext ?_ ?_
      · rw [sq.inl_desc_assoc, whiskerRight_fst_assoc]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ev_comp _ _)).trans
          (whiskerLeft_fst_assoc _ _ _))
      · rw [sq.inr_desc_assoc, whiskerRight_fst_assoc]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ev_comp _ _)).trans
          (whiskerLeft_fst_assoc _ _ _))
    refine ⟨curry h q _ he, hom_ext _ _ ?_, hom_ext _ _ ?_⟩
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
        whiskerLeft_curry_ev]
      exact sq.inl_desc _ _ e
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev, whisker_exchange_assoc,
        whiskerLeft_curry_ev]
      exact sq.inr_desc _ _ e
  have hext : ∀ {Z : SSet.{u}} (l l' : Z ⟶ mapOver h q),
      l ≫ precomp A.ι (rfl : A.ι ≫ h = _) q = l' ≫ precomp A.ι (rfl : A.ι ≫ h = _) q →
      l ≫ precomp B.ι (rfl : B.ι ≫ h = _) q = l' ≫ precomp B.ι (rfl : B.ι ≫ h = _) q → l = l' :=
    fun {Z} l l' h₁ h₂ => by
    refine hom_ext _ _ ((SSet.Subcomplex.isPushout_whiskerRight_union hAB Z).hom_ext ?_ ?_)
    · have e := congrArg (fun φ => (A : SSet.{u}) ◁ φ ≫ ev (A.ι ≫ h) q) h₁
      simpa only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
        whisker_exchange_assoc] using e
    · have e := congrArg (fun φ => (B : SSet.{u}) ◁ φ ≫ ev (B.ι ≫ h) q) h₂
      simpa only [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_precomp_ev,
        whisker_exchange_assoc] using e
  choose l hl₁ hl₂ using hlift
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w l hl₁ hl₂ fun s m h₁ h₂ =>
    hext _ _ (h₁.trans (hl₁ s).symm) (h₂.trans (hl₂ s).symm)⟩⟩

/-- For a left fibration, if restriction from the second part to the intersection is a weak
equivalence then restriction from the union to the first part is a trivial fibration.  So an
extension by a right adjoint from the intersection is a right adjoint to restriction from the
union. -/
theorem rlp_precomp_union (hq : SSet.leftFibrations q) (hAB : A ⊔ B = ⊤)
    (hB : SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫ B.ι ≫ h = (A ⊓ B).ι ≫ h)
    (hw : HigherCat.IsWeakEquivalence
      (precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB q)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp A.ι (rfl : A.ι ≫ h = _) q) := by
  have hA : SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A) ≫ A.ι ≫ h = (A ⊓ B).ι ≫ h := by
    rw [← Category.assoc, SSet.Subcomplex.homOfLE_ι]
  have := hq.kanComplex_mapOver (B.ι ≫ h)
  have := hq.kanComplex_mapOver ((A ⊓ B).ι ≫ h)
  have := hq.fibration_precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB
  refine MorphismProperty.of_isPullback (isPullback_precomp_union q h hAB hA hB).flip ?_
  exact fun _ _ i (hi : Mono i) =>
    HigherCat.hasLiftingProperty_of_fibration_of_isWeakEquivalence hw i

/-- In that case restriction of sections from the union to the first part is a weak equivalence. -/
theorem isWeakEquivalence_precomp_union (hq : SSet.leftFibrations q) (hAB : A ⊔ B = ⊤)
    (hB : SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) ≫ B.ι ≫ h = (A ⊓ B).ι ≫ h)
    (hw : HigherCat.IsWeakEquivalence
      (precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) hB q)) :
    HigherCat.IsWeakEquivalence (precomp A.ι (rfl : A.ι ≫ h = _) q) :=
  HigherCat.isWeakEquivalence_of_rlp_monomorphisms (rlp_precomp_union q h hq hAB hB hw)

end InfinityCat.mapOver

import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LinearFunctors.FibredSections
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjunction

/-!
# Maps to the coCartesian sections along a fibred category

A map to the family of coCartesian sections of `p` along a fibred category `π : D ⥤ O` is known from
its values at the objects of `D` over the same objects of `O`, and equivalent maps are those with
equivalent values.

## Main definitions and results

* `InfinityCat.fibredValue`: the values of a map.
* `InfinityCat.fibredSectionsLift`: the map with given values.
* `InfinityCat.areNaturallyEquivalentOver_fibredValue`,
  `InfinityCat.areNaturallyEquivalentOver_fibredSectionsLift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {E K L : SSet.{u}}
  {p : E ⟶ nerve D}

/-- The values of a map to the family of coCartesian sections at objects of `D` over the same
objects of the base. -/
def fibredValue (f : K ⟶ fibredSections π p) (y : K ⟶ nerve D)
    (h : f ≫ fibredSectionsProj π p = y ≫ nerveMap π) : K ⟶ E :=
  SatakeTheory.SectionFamily.valueMap (f ≫ (fibredSections π p).ι) y h

theorem fibredValue_comp (f : K ⟶ fibredSections π p) (y : K ⟶ nerve D) (h) :
    fibredValue f y h ≫ p = y :=
  SatakeTheory.SectionFamily.valueMap_comp _ _ h

theorem comp_fibredValue (c : L ⟶ K) (f : K ⟶ fibredSections π p) {y : K ⟶ nerve D} (h)
    {y' : L ⟶ nerve D} (hy : c ≫ y = y') (h') :
    c ≫ fibredValue f y h = fibredValue (c ≫ f) y' h' := by
  subst hy
  rfl

/-- Maps to the family of coCartesian sections with the same values are equal. -/
theorem fibredSections_hom_ext {f f' : K ⟶ fibredSections π p}
    (h : f ≫ fibredSectionsProj π p = f' ≫ fibredSectionsProj π p)
    (hv : ∀ {L : SSet.{u}} (c : L ⟶ K) (y : L ⟶ nerve D) (h₁) (h₂),
      fibredValue (c ≫ f) y h₁ = fibredValue (c ≫ f') y h₂) : f = f' := by
  refine (cancel_mono (fibredSections π p).ι).1
    (SatakeTheory.SectionFamily.hom_ext h fun {n} z y h₁ h₂ => ?_)
  have sq := isPullback_matchedPairs (f ≫ fibredSectionsProj π p) (nerveMap π)
  have e := hv ((matchedPairs _ _).ι ≫ fst _ _) ((matchedPairs _ _).ι ≫ snd _ _) sq.w (by
    rw [Category.assoc, ← h]
    exact sq.w)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) ⟨(z, y), h₁.symm⟩

variable {σ : K ⟶ nerve O}

section Lift

variable (g : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ E)
  (hg : g ≫ p = (matchedPairs σ (nerveMap π)).ι ≫ snd _ _)
  (hc : ∀ (k : K _⦋0⦌) (y : (nerve D) _⦋1⦌) (h), IsCoCartesianEdge p (g.app _ ⟨(K.σ 0 k, y), h⟩))

/-- The map to the family of coCartesian sections with given values. -/
def fibredSectionsLift : K ⟶ fibredSections π p :=
  Subcomplex.lift (SatakeTheory.SectionFamily.lift g hg) (range_le_fullSubcomplex _ fun k y h => by
    have e := σ_naturality_apply (SatakeTheory.SectionFamily.lift g hg) 0 k
    have h' : (nerveMap π).app _ y = σ.app _ (K.σ 0 k) := h.trans (congrArg _ e.symm)
    rw [SatakeTheory.SectionFamily.eval_congr e.symm rfl h h',
      SatakeTheory.SectionFamily.eval_lift g hg _ y h' h'.symm]
    exact hc k y _)

/-- The values of the map with given values. -/
theorem fibredValue_lift {c : L ⟶ K} {y : L ⟶ nerve D} (r : L ⟶ matchedPairs σ (nerveMap π))
    (h₁ : r ≫ (matchedPairs _ _).ι ≫ fst _ _ = c) (h₂ : r ≫ (matchedPairs _ _).ι ≫ snd _ _ = y)
    (h) : fibredValue (c ≫ fibredSectionsLift g hg hc) y h = r ≫ g := by
  subst h₁ h₂
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  let w := r.app n z
  exact SatakeTheory.SectionFamily.eval_lift g hg w.1.1 w.1.2 w.2.symm w.2

end Lift

section Equivalence

variable [π.IsFibered] (hp : IsCoCartesianFibration p)

include hp

/-- **Equivalent maps** have equivalent values. -/
theorem areNaturallyEquivalentOver_fibredValue {f f' : K ⟶ fibredSections π p}
    (hf : AreNaturallyEquivalentOver (fibredSectionsProj π p) f f') (y : K ⟶ nerve D) (h h') :
    AreNaturallyEquivalentOver p (fibredValue f y h) (fibredValue f' y h') := by
  have hW := isCoCartesianFibration_fibredSections (π := π) hp
  obtain ⟨H, hH, h₀, h₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hW).1 hf
  have hHy : H ≫ fibredSectionsProj π p = (fst K Δ[1] ≫ y) ≫ nerveMap π := by
    rw [hH.comp_eq, h, Category.assoc]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).2
    ⟨fibredValue H (fst _ _ ≫ y) hHy, Straightening.isVerticalHomotopy_mk' ?_ fun k => ?_, ?_, ?_⟩
  · rw [fibredValue_comp, fibredValue_comp]
  · exact hasCoCartesianValues_of_isCoCartesianEdge hp (hH.isCoCartesianEdge_σ k) _
      (SatakeTheory.SectionFamily.app_eq_of_comp_eq
        (f := H ≫ (fibredSections π p).ι) hHy (K.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])))
  · subst h₀
    rfl
  · subst h₁
    rfl

/-- **Maps with equivalent values** are equivalent. -/
theorem areNaturallyEquivalentOver_fibredSectionsLift
    {g g' : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ E}
    (hg : g ≫ p = (matchedPairs σ (nerveMap π)).ι ≫ snd _ _)
    (hg' : g' ≫ p = (matchedPairs σ (nerveMap π)).ι ≫ snd _ _)
    (hc : ∀ (k : K _⦋0⦌) (y : (nerve D) _⦋1⦌) (h),
      IsCoCartesianEdge p (g.app _ ⟨(K.σ 0 k, y), h⟩))
    (hc' : ∀ (k : K _⦋0⦌) (y : (nerve D) _⦋1⦌) (h),
      IsCoCartesianEdge p (g'.app _ ⟨(K.σ 0 k, y), h⟩))
    (h : AreNaturallyEquivalentOver p g g') :
    AreNaturallyEquivalentOver (fibredSectionsProj π p) (fibredSectionsLift g hg hc)
      (fibredSectionsLift g' hg' hc') := by
  have hW := isCoCartesianFibration_fibredSections (π := π) hp
  obtain ⟨H, hH, h₀, h₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  let P := matchedPairs (fst K Δ[1] ≫ σ) (nerveMap π)
  have sq := isPullback_matchedPairs σ (nerveMap π)
  have hP : (P.ι ≫ fst _ _ ≫ fst _ _) ≫ σ = (P.ι ≫ snd _ _) ≫ nerveMap π :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2
  let R : (P : SSet.{u}) ⟶ (matchedPairs σ (nerveMap π) : SSet.{u}) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (Subcomplex.lift
      (CartesianMonoidalCategory.lift (P.ι ≫ fst _ _ ≫ fst _ _) (P.ι ≫ snd _ _)) (by
        rintro n _ ⟨z, rfl⟩
        exact z.2)) (P.ι ≫ fst _ _ ≫ snd _ _)
  have hR : (R ≫ H) ≫ p = P.ι ≫ snd _ _ := by
    rw [Category.assoc, hH.comp_eq, hg]
    rfl
  have hRc (k : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌) (x : K _⦋0⦌) (hk : k.1 = K.σ 0 x)
      (y : (nerve D) _⦋1⦌) (h) : IsCoCartesianEdge p ((R ≫ H).app _ ⟨(k, y), h⟩) := by
    obtain ⟨_, t⟩ := k
    subst hk
    refine hH.isCoCartesianEdge_app hp ⟨(K.σ 0 x, y), h⟩ ?_ t
    rw [h₀]
    exact hc x y h
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hW).2
    ⟨fibredSectionsLift (R ≫ H) hR fun k => hRc _ k.1 rfl,
      Straightening.isVerticalHomotopy_mk' rfl fun k =>
        isCoCartesianEdge_fibredSections hp _ fun y h => ?_, ?_, ?_⟩
  · exact (congrArg (IsCoCartesianEdge p)
      (SatakeTheory.SectionFamily.eval_lift (R ≫ H) hR _ y h h.symm)).mpr (hRc _ k rfl _ _)
  · refine (cancel_mono (fibredSections π p).ι).1
      (SatakeTheory.SectionFamily.hom_ext rfl fun {n} z y e₁ e₂ => ?_)
    exact (SatakeTheory.SectionFamily.eval_lift (R ≫ H) hR _ y e₁ e₁.symm).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) ⟨(z, y), e₂.symm⟩).trans
        (SatakeTheory.SectionFamily.eval_lift g hg z y e₂ e₂.symm).symm)
  · refine (cancel_mono (fibredSections π p).ι).1
      (SatakeTheory.SectionFamily.hom_ext rfl fun {n} z y e₁ e₂ => ?_)
    exact (SatakeTheory.SectionFamily.eval_lift (R ≫ H) hR _ y e₁ e₁.symm).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) ⟨(z, y), e₂.symm⟩).trans
        (SatakeTheory.SectionFamily.eval_lift g' hg' z y e₂ e₂.symm).symm)

end Equivalence

end InfinityCat

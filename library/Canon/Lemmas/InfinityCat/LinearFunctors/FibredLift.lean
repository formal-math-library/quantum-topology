import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.LinearFunctors.FibredValues

/-!
# Maps to the coCartesian sections of a base change

Let `π : D ⥤ O` be a fibred category and `p'` the base change of a coCartesian fibration `p` along
`t : N(D) ⟶ S`.  A map to the family of coCartesian sections of `p'` along `π` is given by values in
the total space of `p`.

## Main definitions and results

* `InfinityCat.fibredLift`: the map with given values.
* `InfinityCat.fibredValue_fibredLift`: its values.
* `InfinityCat.areNaturallyEquivalentOver_fibredLift`: equivalent values give equivalent maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {π : D ⥤ O} {E K L N S : SSet.{u}}
  {p' : E ⟶ nerve D} {p : N ⟶ S} {a : E ⟶ N} {t : nerve D ⟶ S} (sq : IsPullback a p' p t)

include sq in
/-- Maps to the coCartesian sections of a base change with the same values are equal. -/
theorem fibredSections_hom_ext_of_isPullback {f f' : K ⟶ fibredSections π p'}
    (h : f ≫ fibredSectionsProj π p' = f' ≫ fibredSectionsProj π p')
    (hv : ∀ {L : SSet.{u}} (c : L ⟶ K) (y : L ⟶ nerve D) (h₁) (h₂),
      fibredValue (c ≫ f) y h₁ ≫ a = fibredValue (c ≫ f') y h₂ ≫ a) : f = f' :=
  fibredSections_hom_ext h fun c y h₁ h₂ => sq.hom_ext (hv c y h₁ h₂)
    ((fibredValue_comp _ _ _).trans (fibredValue_comp _ _ _).symm)

variable {σ : K ⟶ nerve O} (g : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ N)
  (hg : g ≫ p = ((matchedPairs σ (nerveMap π)).ι ≫ snd _ _) ≫ t)
  (hc : ∀ (k : K _⦋0⦌) (y : (nerve D) _⦋1⦌) (h), IsCoCartesianEdge p (g.app _ ⟨(K.σ 0 k, y), h⟩))

/-- The map to the coCartesian sections of a base change with given values. -/
def fibredLift : K ⟶ fibredSections π p' :=
  fibredSectionsLift (sq.lift g _ hg) (sq.lift_snd _ _ _) fun k y h => .of_isPullback sq (by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst g _ hg) (op ⦋1⦌))
      ⟨(K.σ 0 k, y), h⟩
    exact (congrArg (IsCoCartesianEdge p) e).mpr (hc k y h))

/-- The values of the map with given values. -/
theorem fibredValue_fibredLift {c : L ⟶ K} {y : L ⟶ nerve D} (r : L ⟶ matchedPairs σ (nerveMap π))
    (h₁ : r ≫ (matchedPairs _ _).ι ≫ fst _ _ = c) (h₂ : r ≫ (matchedPairs _ _).ι ≫ snd _ _ = y)
    (h) : fibredValue (c ≫ fibredLift sq g hg hc) y h ≫ a = r ≫ g :=
  (congrArg (· ≫ a) (fibredValue_lift _ _ _ r h₁ h₂ h)).trans
    ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) (sq.lift_fst g _ hg)))

/-- The map with given values keeps an edge at which the values are coCartesian. -/
theorem isCoCartesianEdge_fibredLift [π.IsFibered] (hp : IsCoCartesianFibration p) {e : K _⦋1⦌}
    (he : ∀ (y : (nerve D) _⦋1⦌) (h), IsCoCartesianEdge p (g.app _ ⟨(e, y), h⟩)) :
    IsCoCartesianEdge (fibredSectionsProj π p') ((fibredLift sq g hg hc).app _ e) :=
  isCoCartesianEdge_fibredSections (hp.of_isPullback sq) _ fun y h => .of_isPullback sq (by
    have e₁ := SatakeTheory.SectionFamily.eval_lift (sq.lift g _ hg) (sq.lift_snd _ _ _) e y h h.symm
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst g _ hg) (op ⦋1⦌))
      ⟨(e, y), h.symm⟩
    exact (congrArg (IsCoCartesianEdge p) ((congrArg (a.app _) e₁).trans e₂)).mpr (he y _))

/-- Maps with equivalent values are equivalent. -/
theorem areNaturallyEquivalentOver_fibredLift [π.IsFibered] (hp : IsCoCartesianFibration p)
    {g' : (matchedPairs σ (nerveMap π) : SSet.{u}) ⟶ N}
    (hg' : g' ≫ p = ((matchedPairs σ (nerveMap π)).ι ≫ snd _ _) ≫ t)
    (hc' : ∀ (k : K _⦋0⦌) (y : (nerve D) _⦋1⦌) (h),
      IsCoCartesianEdge p (g'.app _ ⟨(K.σ 0 k, y), h⟩))
    (h : AreNaturallyEquivalentOver p g g') :
    AreNaturallyEquivalentOver (fibredSectionsProj π p') (fibredLift sq g hg hc)
      (fibredLift sq g' hg' hc') :=
  areNaturallyEquivalentOver_fibredSectionsLift (hp.of_isPullback sq) _ _ _ _
    (.of_isPullback sq ((sq.lift_snd _ _ _).trans (sq.lift_snd _ _ _).symm)
      (by rwa [sq.lift_fst, sq.lift_fst]))

end InfinityCat

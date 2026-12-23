import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# Restriction to a given family, and composition of sections

Restriction of coCartesian sections along `a`, into the sections over any family equal to the
restricted one.  It is functorial, and commutes strictly with composition of sections with a map
of fibrations; when it is an equivalence, it is one over the parameters.

## Main definitions and results

* `InfinityCat.coCartesianSectionsRestrictTo`: the restriction.
* `InfinityCat.coCartesianSectionsRestrictTo_postcomp`: it commutes with composition.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {M X B B' T K K' K'' : SSet.{u}} {p : M ⟶ B'} {q : X ⟶ B}

/-- Restriction of coCartesian sections along `a`, to a given name of the restricted family. -/
noncomputable def coCartesianSectionsRestrictTo (q : X ⟶ B) {g : K ⊗ T ⟶ B} {g₁ : K' ⊗ T ⟶ B}
    (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) :
    (coCartesianSections q g : SSet.{u}) ⟶ coCartesianSections q g₁ :=
  coCartesianSectionsRestrict q g a ≫ Subcomplex.homOfLE (le_of_eq (by rw [h]))

variable {g : K ⊗ T ⟶ B} {g₁ : K' ⊗ T ⟶ B} {g₂ : K'' ⊗ T ⟶ B}

theorem coCartesianSectionsRestrictTo_ι (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) :
    coCartesianSectionsRestrictTo q a h ≫ (coCartesianSections q g₁).ι =
      (coCartesianSections q g).ι ≫ (MonoidalClosed.pre a).app X ▷ T := by
  rw [coCartesianSectionsRestrictTo, Category.assoc, Subcomplex.homOfLE_ι,
    coCartesianSectionsRestrict, Subcomplex.lift_ι]

theorem coCartesianSectionsRestrictTo_proj (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) :
    coCartesianSectionsRestrictTo q a h ≫ coCartesianSectionsProj q g₁ =
      coCartesianSectionsProj q g := by
  rw [coCartesianSectionsProj, reassoc_of% (coCartesianSectionsRestrictTo_ι a h),
    whiskerRight_snd]

theorem coCartesianSectionsRestrictTo_comp (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) (b : K'' ⟶ K')
    (h' : b ▷ T ≫ g₁ = g₂) :
    coCartesianSectionsRestrictTo q a h ≫ coCartesianSectionsRestrictTo q b h' =
      coCartesianSectionsRestrictTo q (b ≫ a)
        (by rw [comp_whiskerRight, Category.assoc, h, h']) := by
  rw [← cancel_mono (coCartesianSections q g₂).ι, Category.assoc,
    coCartesianSectionsRestrictTo_ι, reassoc_of% (coCartesianSectionsRestrictTo_ι a h),
    coCartesianSectionsRestrictTo_ι, MonoidalClosed.pre_map, NatTrans.comp_app, comp_whiskerRight]

/-- Restrictions along the two sides of a commutative square agree. -/
theorem coCartesianSectionsRestrictTo_square {L : SSet.{u}} {g₃ : L ⊗ T ⟶ B} {a : K' ⟶ K}
    {b : K'' ⟶ K'} {a' : L ⟶ K} {b' : K'' ⟶ L} (w : b ≫ a = b' ≫ a') (h : a ▷ T ≫ g = g₁)
    (h' : b ▷ T ≫ g₁ = g₂) (k : a' ▷ T ≫ g = g₃) (k' : b' ▷ T ≫ g₃ = g₂) :
    coCartesianSectionsRestrictTo q a h ≫ coCartesianSectionsRestrictTo q b h' =
      coCartesianSectionsRestrictTo q a' k ≫ coCartesianSectionsRestrictTo q b' k' := by
  rw [← cancel_mono (coCartesianSections q g₂).ι, coCartesianSectionsRestrictTo_comp,
    coCartesianSectionsRestrictTo_comp, coCartesianSectionsRestrictTo_ι,
    coCartesianSectionsRestrictTo_ι, w]

/-- Restriction commutes strictly with composition of sections with a map of the fibrations. -/
theorem coCartesianSectionsRestrictTo_postcomp {j : M ⟶ X} {f : K ⊗ T ⟶ B'} {f₁ : K' ⊗ T ⟶ B'}
    (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁) (h' : a ▷ T ≫ f = f₁)
    {Φ : (coCartesianSections p f : SSet.{u}) ⟶ coCartesianSections q g}
    (hΦ : Φ ≫ (coCartesianSections q g).ι = (coCartesianSections p f).ι ≫ (ihom K).map j ▷ T)
    {Φ₁ : (coCartesianSections p f₁ : SSet.{u}) ⟶ coCartesianSections q g₁}
    (hΦ₁ : Φ₁ ≫ (coCartesianSections q g₁).ι =
      (coCartesianSections p f₁).ι ≫ (ihom K').map j ▷ T) :
    coCartesianSectionsRestrictTo p a h' ≫ Φ₁ = Φ ≫ coCartesianSectionsRestrictTo q a h := by
  rw [← cancel_mono (coCartesianSections q g₁).ι, Category.assoc, Category.assoc, hΦ₁,
    reassoc_of% (coCartesianSectionsRestrictTo_ι a h'), coCartesianSectionsRestrictTo_ι,
    reassoc_of% hΦ, ← comp_whiskerRight, ← comp_whiskerRight, NatTrans.naturality]

/-- A restriction that is an equivalence is one over the parameters. -/
theorem isEquivalenceOver_coCartesianSectionsRestrictTo [Quasicategory B] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (a : K' ⟶ K) (h : a ▷ T ≫ g = g₁)
    (he : IsEquivalence (coCartesianSectionsRestrict q g a)) :
    IsEquivalenceOver (coCartesianSectionsProj q g) (coCartesianSectionsProj q g₁)
      (coCartesianSectionsRestrictTo q a h) := by
  subst h
  refine IsEquivalence.isEquivalenceOver ?_ hq.isCoCartesianFibration_familiesProj
    hq.isCoCartesianFibration_familiesProj (coCartesianSectionsRestrictTo_proj a rfl)
  rwa [coCartesianSectionsRestrictTo, show Subcomplex.homOfLE _ = 𝟙 _ from rfl, Category.comp_id]

end InfinityCat

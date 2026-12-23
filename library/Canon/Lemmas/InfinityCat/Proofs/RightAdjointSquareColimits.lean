import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative

/-!
# Colimits and right adjoints in a commutative square

A functor followed by a conservative functor that preserves small colimits preserves those small
colimits that exist in its target if the composite does.  So in a commutative square of left
adjoints `g ≫ F = f ≫ p` the right adjoint of `F` preserves small colimits when those of `p` and
`f` do and that of `g` does and is conservative: for sheaves, pushforward along a base change of
a map to an affine scheme preserves colimits when pushforward along the map does.

## Main results

* `InfinityCat.preservesSmallColimits_of_comp_conservative`: colimits are reflected.
* `InfinityCat.Adjunction.preservesSmallColimits_of_square`: the right adjoint in a square.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A functor preserves small colimits if its composite with a conservative functor preserving
them does. -/
theorem preservesSmallColimits_of_comp_conservative {X Y Z : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z]
    (hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Y)
    {f : X ⟶ Y} {H : Y ⟶ Z} (hc : IsConservative H) (hH : SSet.PreservesSmallColimits.{w} H)
    (h : SSet.PreservesSmallColimits.{w} (f ≫ H)) : SSet.PreservesSmallColimits.{w} f := by
  rw [preservesSmallColimits_iff] at h hH ⊢
  intro K hK c x hx
  obtain ⟨d, y, hd, hy⟩ := hY K hK ((ι₀ ≫ c) ≫ f)
  refine (IsColimitCocone.iff_forall_comp (ι := Unit) (G := fun _ => H)
    (fun e he => hc e (he ())) hy (fun _ => hH K hK d y hy)
    ((Category.assoc _ _ _).symm.trans hd.symm) ?_).2 fun _ => ?_
  · rw [← Category.assoc, hx.1, const_comp]
  · rw [Category.assoc]
    exact h K hK c x hx

namespace Adjunction

variable {C A B D : SSet.QCat.{u}} {g : C ⟶ A} {Gg : A ⟶ C} {F : A ⟶ B} {GF : B ⟶ A}
  {f : C ⟶ D} {Gf : D ⟶ C} {p : D ⟶ B} {Gp : B ⟶ D}

/-- **In a square of left adjoints** `g ≫ F = f ≫ p` the right adjoint of `F` preserves small
colimits if those of `f` and `p` do and that of `g` does and is conservative. -/
theorem preservesSmallColimits_of_square (adjg : InfinityCat.Adjunction g Gg)
    (adjF : InfinityCat.Adjunction F GF) (adjf : InfinityCat.Adjunction f Gf)
    (adjp : InfinityCat.Adjunction p Gp) (hsq : g ≫ F = f ≫ p)
    (hA : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K A.obj)
    (hC : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K C.obj)
    (hf : SSet.PreservesSmallColimits.{w} Gf.hom) (hp : SSet.PreservesSmallColimits.{w} Gp.hom)
    (hg : SSet.PreservesSmallColimits.{w} Gg.hom) (hc : IsConservative Gg.hom) :
    SSet.PreservesSmallColimits.{w} GF.hom := by
  have : Quasicategory A.obj := A.property
  have : Quasicategory B.obj := B.property
  have : Quasicategory C.obj := C.property
  have : Quasicategory D.obj := D.property
  obtain ⟨a⟩ := nonempty_comp adjg adjF
  obtain ⟨b⟩ := nonempty_comp adjf adjp
  refine preservesSmallColimits_of_comp_conservative hA hc hg
    (preservesSmallColimits_of_areNaturallyEquivalent hC
      (PresentableObj.preservesSmallColimits_comp hp hf) ?_)
  exact b.areNaturallyEquivalent_right a (hsq ▸ areNaturallyEquivalent_refl _)

end Adjunction

end InfinityCat

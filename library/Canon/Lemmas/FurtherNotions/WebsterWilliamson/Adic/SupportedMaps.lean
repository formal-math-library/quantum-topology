import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightMaps

/-!
# Maps to complexes that vanish on an open part

Let the complex `Y` vanish on an open part. A map `X ⟶ Y` is zero if the restriction of `X` to the
closed complement is. If the restriction of `X` lies in degrees at most `e`, and `Y` lies in degrees
at least `e`, then the map is zero if it vanishes in the cohomology of degree `e`.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_zero_of_isZero_closed`
* `FurtherNotions.WebsterWilliamson.eq_zero_of_homology_map_of_isZero`
-/

open CategoryTheory DerivedCategory Limits Pretriangulated Triangulated WebsterWilliamson
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {E R : B ⥤ A} {L : A ⥤ B}
  (adj : E ⊣ L) (adj' : L ⊣ R) [E.Additive] [L.Additive]
  [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit]

include adj' in
/-- Let the restriction of an object to a closed part vanish on another open part. Then so does the
restriction of the extension by zero from this open part. -/
theorem isZero_cokernel_extension {B' : Type*} [Category* B'] [Abelian B'] {E' : B' ⥤ A}
    {L' : A ⥤ B'} (adjV : E' ⊣ L') [∀ Y, Mono (adjV.counit.app Y)] {M : A}
    (h : IsZero (L'.obj ((cokernel adj.counit).obj M))) :
    IsZero ((cokernel adj.counit).obj ((L' ⋙ E').obj M)) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have := adjV.rightAdjoint_preservesLimits
  have h' : IsZero (L'.obj ((cokernel adj.counit).obj ((L' ⋙ E').obj M))) :=
    h.of_mono (L'.map ((cokernel adj.counit).map (adjV.counit.app M)))
  let π : E'.obj (L'.obj M) ⟶ (cokernel adj.counit).obj ((L' ⋙ E').obj M) :=
    (cokernel.π adj.counit).app _
  have : Epi π := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  exact .of_epi_eq_zero π ((adjV.homEquiv _ _).injective (h'.eq_of_tgt _ _))

variable [HasDerivedCategory A] [EnoughInjectives A]
  {X Y : Plus A} (hY : IsZero ((L ⋙ E).rightDerivedFunctorPlus.obj Y)) {f : X ⟶ Y}

include adj' hY

/-- There are no maps from a complex whose cohomology is generated on an open part to a complex that
vanishes there. -/
theorem eq_zero_of_isZero_closed
    (hX : ∀ j, IsZero ((cokernel adj.counit).obj ((Plus.homologyFunctor A j).obj X))) : f = 0 := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have h := isLocalisation_extension adj adj'
  obtain ⟨δ, hδ⟩ := h.1 X
  have := (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((isZero_iff_homology _).2 fun n ↦
    (hX n).of_iso ((homologyRightDerivedIso (cokernel adj.counit) n).app X))
  let τ := derivedMap adj.counit ≫ (rightDerivedIdIso A).hom
  have h' : τ.app X ≫ f = 0 :=
    (τ.naturality f).symm.trans (by rw [hY.eq_of_src (τ.app Y) 0, comp_zero])
  have : IsIso (τ.app X) := this
  exact (cancel_epi (τ.app X)).1 (h'.trans comp_zero.symm)

/-- Let the cohomology of a complex `X` in the degrees above `e` be generated on an open part, and
let a complex `Y` in degrees at least `e` vanish there. Then a map from `X` to `Y` is zero, if it is
zero in the cohomology of degree `e`. -/
theorem eq_zero_of_homology_map_of_isZero {e : ℤ}
    (hX : ∀ j > e, IsZero ((cokernel adj.counit).obj ((Plus.homologyFunctor A j).obj X)))
    (hY' : Y.IsGE e) (hf : (Plus.homologyFunctor A e).map f = 0) : f = 0 := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  let t := Plus.TStructure.t (C := A)
  have hT := t.triangleLEGT_distinguished e X
  have h₁ : ((t.truncLE e).obj X).IsLE e := inferInstanceAs (t.IsLE ((t.truncLE e).obj X) e)
  have h₂ : ((t.truncGT e).obj X).IsGE (e + 1) :=
    inferInstanceAs (t.IsGE ((t.truncGE (e + 1)).obj X) _)
  have h : (t.truncLEι e).app X ≫ f = 0 := by
    have := (Plus.isLE_ι_obj_iff _ _).2 h₁
    have := (Plus.isGE_ι_obj_iff _ _).2 hY'
    refine Plus.ι.map_injective ((eq_zero_of_homology_map e ?_).trans (Plus.ι.map_zero _ _).symm)
    exact ((Plus.homologyFunctor A e).map_comp _ _).trans ((congrArg (_ ≫ ·) hf).trans comp_zero)
  obtain ⟨g, rfl⟩ : ∃ g, f = (t.truncGTπ e).app X ≫ g := Triangle.yoneda_exact₂ _ hT f h
  rw [eq_zero_of_isZero_closed adj adj' hY (f := g) fun j ↦ ?_, comp_zero]
  obtain hj | hj := le_or_gt j e
  · exact (cokernel adj.counit).map_isZero (Plus.isZero_homology_of_isGE _ (e + 1) j (by lia))
  · have : Epi ((Plus.homologyFunctor A j).map ((t.truncGTπ e).app X)) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ (Plus.ι.map_distinguished _ hT) j (j + 1)).2
        ((Plus.isZero_homology_of_isLE ((t.truncLE e).obj X) e (j + 1) (by lia)).eq_of_tgt _ _)
    exact (hX j hj).of_epi ((cokernel adj.counit).map
      ((Plus.homologyFunctor A j).map ((t.truncGTπ e).app X)))

end FurtherNotions.WebsterWilliamson

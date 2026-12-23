import Canon.Lemmas.CategoryTheory.UniversalArrowActions
import Canon.Lemmas.Homology.DerivedProjection
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Base change in derived categories

In a square of exact functors let the vertical ones have exact left adjoints. If the square carries
universal arrows between objects to universal arrows, then it does so in the derived categories.

## Main definitions and results

* `DerivedTensor.squareIso`: the isomorphism along the two sides of a square, in derived categories.
* `DerivedTensor.isUniversalArrowTo_map_complexes`: base change for complexes.
* `DerivedTensor.isUniversalArrowTo_map_derived`: base change in derived categories.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace DerivedTensor

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] {f : A ⥤ B} {f' : A' ⥤ B'} {p : A ⥤ A'} {q : B ⥤ B'}
  {s : A ⥤ B'} [f.Additive] [f'.Additive] [p.Additive] [q.Additive] [s.Additive] {l : B ⥤ A}
  {l' : B' ⥤ A'} [l.Additive] [l'.Additive] (adj : l ⊣ f) (adj' : l' ⊣ f') (c : f ⋙ q ≅ s)
  (c' : p ⋙ f' ≅ s)

include adj' in
/-- Base change for complexes. -/
theorem isUniversalArrowTo_map_complexes (M : CochainComplex B ℤ)
    (h : ∀ n, f'.IsUniversalArrowTo (q.map (adj.unit.app (M.X n)) ≫ c.hom.app (l.obj (M.X n)) ≫
      c'.inv.app (l.obj (M.X n)))) :
    (f'.mapHomologicalComplex (ComplexShape.up ℤ)).IsUniversalArrowTo
      ((q.mapHomologicalComplex (ComplexShape.up ℤ)).map (adj.mapComplexes.unit.app M) ≫
        (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.app
          ((l.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
            (Functor.mapHomologicalComplexCompIso c' (ComplexShape.up ℤ)).inv.app
              ((l.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) := by
  simp only [adj'.isUniversalArrowTo_iff] at h
  rw [adj'.mapComplexes.isUniversalArrowTo_iff]
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ fun n ↦ ?_
  exact ((congrArg (fun φ ↦ HomologicalComplex.Hom.f φ n)
    (adj'.mapComplexes.homEquiv_counit _ _ _)).trans (adj'.homEquiv_counit _ _ _).symm) ▸ h n

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B'] [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [PreservesFiniteLimits f'] [PreservesFiniteColimits f'] [PreservesFiniteLimits p]
  [PreservesFiniteColimits p] [PreservesFiniteLimits q] [PreservesFiniteColimits q]
  [PreservesFiniteLimits s] [PreservesFiniteColimits s] [PreservesFiniteLimits l]
  [PreservesFiniteColimits l] [PreservesFiniteLimits l'] [PreservesFiniteColimits l']

/-- The isomorphism of the functors of derived categories along the two sides of a square of exact
functors. -/
def squareIso (c : f ⋙ q ≅ p ⋙ f') : f.mapDerivedCategory ⋙ q.mapDerivedCategory ≅
    p.mapDerivedCategory ⋙ f'.mapDerivedCategory :=
  have := comp_preservesFiniteLimits p f'
  have := comp_preservesFiniteColimits p f'
  derivedCompIso c ≪≫ (derivedCompIso (Iso.refl _)).symm

/-- The composition of derived functors on the class of a complex. -/
theorem derivedCompIso_inv_app (K : CochainComplex A ℤ) :
    (derivedCompIso c).inv.app (Q.obj K) = s.mapDerivedCategoryFactors.hom.app K ≫
      Q.map ((Functor.mapHomologicalComplexCompIso c _).inv.app K) ≫
        q.mapDerivedCategoryFactors.inv.app ((f.mapHomologicalComplex _).obj K) ≫
          q.mapDerivedCategory.map (f.mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi ((derivedCompIso c).hom.app (Q.obj K)), Iso.hom_inv_id_app,
    derivedCompIso_hom_app]
  have h {X Y Z V W : DerivedCategory B'} (a : X ≅ Y) (b : Y ≅ Z) (d : Z ≅ V) (e : V ≅ W) :
      𝟙 X = (a.hom ≫ b.hom ≫ d.hom ≫ e.hom) ≫ e.inv ≫ d.inv ≫ b.inv ≫ a.inv := by simp
  exact h (q.mapDerivedCategory.mapIso (f.mapDerivedCategoryFactors.app K))
    (q.mapDerivedCategoryFactors.app _)
    (Q.mapIso ((Functor.mapHomologicalComplexCompIso c _).app K))
    (s.mapDerivedCategoryFactors.symm.app K)

/-- The isomorphism along the two sides of a square, followed by the composition of the functors
along one of them. -/
theorem squareIso_hom_comp (c : f ⋙ q ≅ p ⋙ f') (d : p ⋙ f' ≅ s) :
    (squareIso c).hom ≫ (derivedCompIso d).hom = (derivedCompIso (c ≪≫ d)).hom := by
  have := comp_preservesFiniteLimits p f'
  have := comp_preservesFiniteColimits p f'
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  have h : (Functor.mapHomologicalComplexCompIso c (.up ℤ)).hom.app K ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (p ⋙ f')) (.up ℤ)).inv.app K ≫
        (Functor.mapHomologicalComplexCompIso d (.up ℤ)).hom.app K =
      (Functor.mapHomologicalComplexCompIso (c ≪≫ d) (.up ℤ)).hom.app K := by
    ext n
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have key {X Y Z W V U X' Y' T S : DerivedCategory B'} {a : X ⟶ Y} {b : Y ⟶ Z} {m : Z ⟶ W}
      {t : V ≅ W} {r : W ⟶ U} {b' : Y' ≅ U} {a' : X' ≅ Y'} {m' : U ⟶ T} {i : T ⟶ S}
      {m'' : Z ⟶ T} (h : m ≫ r ≫ m' = m'') :
      ((a ≫ b ≫ m ≫ t.inv) ≫ t.hom ≫ r ≫ b'.inv ≫ a'.inv) ≫ a'.hom ≫ b'.hom ≫ m' ≫ i =
        a ≫ b ≫ m'' ≫ i := by
    simp [← h]
  refine (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (derivedCompIso_hom_app c K)
    (derivedCompIso_inv_app (Iso.refl (p ⋙ f')) K)) (derivedCompIso_hom_app d K)).trans
      (Eq.trans ?_ (derivedCompIso_hom_app (c ≪≫ d) K).symm)
  exact key (t := (p ⋙ f').mapDerivedCategoryFactors.app K)
    (b' := f'.mapDerivedCategoryFactors.app ((p.mapHomologicalComplex _).obj K))
    (a' := f'.mapDerivedCategory.mapIso (p.mapDerivedCategoryFactors.app K))
    (((congrArg (_ ≫ ·) (Q.map_comp _ _)).symm.trans (Q.map_comp _ _).symm).trans
      (congrArg Q.map h))

/-- The isomorphism along the two sides of a square, on bounded below derived categories. -/
theorem ι_map_derivedPlusCompIso_comp (c : f ⋙ q ≅ p ⋙ f') (d : p ⋙ f' ≅ s) (N : Plus A) :
    Plus.ι.map ((derivedPlusCompIso (c ≪≫ d)).hom.app N ≫ (derivedPlusCompIso d).inv.app N) =
      (squareIso c).hom.app N.obj := by
  have h : ((derivedPlusCompIso (c ≪≫ d)).hom.app N ≫ (derivedPlusCompIso d).inv.app N) ≫
      (derivedPlusCompIso d).hom.app N = (derivedPlusCompIso (c ≪≫ d)).hom.app N := by simp
  exact (cancel_mono (Plus.ι.map ((derivedPlusCompIso d).hom.app N))).1
    ((Plus.ι.map_comp _ _).symm.trans ((congrArg Plus.ι.map h).trans
      ((ι_map_derivedPlusCompIso_hom_app _ N).trans
        ((congr_app (squareIso_hom_comp c d) N.obj).symm.trans
          (congrArg (_ ≫ ·) (ι_map_derivedPlusCompIso_hom_app d N).symm)))))

/-- A universal arrow of bounded below complexes along a square, in derived categories. -/
theorem bijective_map_comp_squareIso (c : f ⋙ q ≅ p ⋙ f') (d : p ⋙ f' ≅ s) {K : Plus B}
    {N : Plus A} {η : K ⟶ f.mapDerivedPlus.obj N} (hη : f'.mapDerivedPlus.IsUniversalArrowTo
      (q.mapDerivedPlus.map η ≫ (derivedPlusCompIso (c ≪≫ d)).hom.app N ≫
        (derivedPlusCompIso d).inv.app N)) (Z : Plus A') :
    Function.Bijective fun φ : p.mapDerivedCategory.obj N.obj ⟶ Z.obj ↦
      (q.mapDerivedCategory.map η.hom ≫ (squareIso c).hom.app N.obj) ≫
        f'.mapDerivedCategory.map φ := by
  refine (Function.Bijective.of_comp_iff _
    (TStructure.t.plus.fullyFaithfulι.homEquiv (X := p.mapDerivedPlus.obj N)).bijective).1
      ((congrArg Function.Bijective (funext fun φ ↦ ?_)).mpr
        (TStructure.t.plus.fullyFaithfulι.homEquiv.bijective.comp (hη Z)))
  exact congrArg (fun t ↦ (q.mapDerivedCategory.map η.hom ≫ t) ≫ f'.mapDerivedCategory.map φ.hom)
    (ι_map_derivedPlusCompIso_comp c d N).symm

include adj adj' in
/-- Base change in derived categories. -/
theorem isUniversalArrowTo_map_derived (h : ∀ M, f'.IsUniversalArrowTo
      (q.map (adj.unit.app M) ≫ c.hom.app (l.obj M) ≫ c'.inv.app (l.obj M)))
    {M : DerivedCategory B} {N : DerivedCategory A} {η : M ⟶ f.mapDerivedCategory.obj N}
    (hη : f.mapDerivedCategory.IsUniversalArrowTo η) :
    f'.mapDerivedCategory.IsUniversalArrowTo (q.mapDerivedCategory.map η ≫
      (derivedCompIso c).hom.app N ≫ (derivedCompIso c').inv.app N) := by
  let L := l.mapHomologicalComplex (ComplexShape.up ℤ)
  let K := Q.objPreimage M
  have h₀ := isUniversalArrowTo_derived adj (adj.mapComplexes.isUniversalArrowTo_unit K)
  have h₁ := isUniversalArrowTo_derived adj'
    (isUniversalArrowTo_map_complexes adj adj' c c' K fun n ↦ h (K.X n))
  obtain ⟨i, hi⟩ := h₀.exists_iso
    ((Functor.IsUniversalArrowTo.precomp_iff (Q.objObjPreimageIso M).hom η).2 hη)
  have key : q.mapDerivedCategory.map (Q.objObjPreimageIso M).hom ≫ q.mapDerivedCategory.map η ≫
      (derivedCompIso c).hom.app N ≫ (derivedCompIso c').inv.app N =
        q.mapDerivedCategoryFactors.hom.app K ≫
          (Q.map ((q.mapHomologicalComplex (ComplexShape.up ℤ)).map (adj.mapComplexes.unit.app K) ≫
            (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.app (L.obj K) ≫
              (Functor.mapHomologicalComplexCompIso c' (ComplexShape.up ℤ)).inv.app (L.obj K)) ≫
            f'.mapDerivedCategoryFactors.inv.app _) ≫ f'.mapDerivedCategory.map
              (p.mapDerivedCategoryFactors.inv.app (L.obj K) ≫ p.mapDerivedCategory.map i.hom) := by
    have h₂ := (derivedCompIso c).hom.naturality i.hom
    have h₃ := (derivedCompIso c').inv.naturality i.hom
    have h₄ := q.mapDerivedCategoryFactors.hom.naturality (adj.mapComplexes.unit.app K)
    have aux {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ Y W₁ W₂ W₃ : DerivedCategory B'} {a : X₀ ⟶ X₁}
        {b : X₁ ≅ X₂} {m : X₁ ⟶ X₃} {n : X₃ ⟶ X₄} {t : X₄ ≅ X₅} {n' : X₄ ⟶ X₆} {m' : X₆ ⟶ X₇}
        {r : X₇ ⟶ X₈} {w : X₈ ⟶ Y} {w₁ : X₂ ⟶ W₁} {w₂ : X₅ ⟶ W₂} {g : W₁ ⟶ W₂} {g' : W₂ ⟶ Y}
        {v : X₀ ⟶ W₃} {k : W₃ ⟶ X₃} (e₁ : w₁ ≫ g = (b.inv ≫ m ≫ n ≫ t.hom) ≫ w₂)
        (e₂ : w₂ ≫ g' = (t.inv ≫ n' ≫ m' ≫ r) ≫ w) (e₃ : a ≫ m = v ≫ k) :
        ((a ≫ b.hom) ≫ w₁) ≫ g ≫ g' = v ≫ ((k ≫ n ≫ n') ≫ m') ≫ r ≫ w := by
      simp [reassoc_of% e₁, e₂, reassoc_of% e₃]
    rw [derivedCompIso_hom_app] at h₂
    rw [derivedCompIso_inv_app] at h₃
    rw [← Functor.map_comp_assoc, ← hi, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_comp]
    exact aux (b := q.mapDerivedCategory.mapIso (f.mapDerivedCategoryFactors.symm.app _))
      (t := s.mapDerivedCategoryFactors.symm.app _) h₂ h₃ h₄
  rw [← Functor.IsUniversalArrowTo.precomp_iff
    (q.mapDerivedCategory.map (Q.objObjPreimageIso M).hom), key,
    Functor.IsUniversalArrowTo.precomp_iff, Functor.IsUniversalArrowTo.postcomp_iff]
  exact h₁

end DerivedTensor

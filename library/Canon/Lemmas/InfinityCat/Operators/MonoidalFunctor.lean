import Canon.Lemmas.InfinityCat.Operators.Monoidal
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Maps of categories of operators give monoidal functors

A functor of categories of operators over pointed finite sets that preserves universal arrows
gives a strong monoidal functor of the symmetric monoidal categories of objects over `{*, 1}`,
and a vertical natural transformation of two such functors gives a monoidal transformation.

See more: Lurie, *Higher algebra*, Section 2.1.3.

## Main definitions and results

* `InfinityCat.Operators.colourFunctor`: the functor, with its `Monoidal` instance.
* `InfinityCat.Operators.colourTrans`: the transformation.
* `InfinityCat.Operators.preservesUniversal_of_exists_lift`: universal arrows are preserved if
  some universal lift of each map is.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P')

/-- A functor over pointed finite sets that preserves universal arrows. -/
structure OperatorMap (P : E ⥤ FinPtd.{w}) (P' : E' ⥤ FinPtd.{w}) where
  /-- The functor. -/
  functor : E ⥤ E'
  /-- It lies over pointed finite sets. -/
  over_eq : functor ⋙ P' = P
  /-- It preserves universal arrows. -/
  preservesUniversal : ∀ {a b : E} (f : a ⟶ b),
    IsUniversalArrow P f → IsUniversalArrow P' (functor.map f)

/-- A functor over pointed finite sets preserves universal arrows as soon as every map out of
the image of an object has a universal lift with universal image. -/
theorem preservesUniversal_of_exists_lift (R : E ⥤ E')
    (h : ∀ (a : E) {d : FinPtd.{w}} (φ : P.obj a ⟶ d), ∃ (b : E) (f : a ⟶ b),
      P.IsHomLift φ f ∧ IsUniversalArrow P f ∧ IsUniversalArrow P' (R.map f))
    {a b : E} (f : a ⟶ b) (hf : IsUniversalArrow P f) : IsUniversalArrow P' (R.map f) := by
  obtain ⟨c, g, hgφ, hg, hg'⟩ := h a (P.map f)
  have hc : P.obj c = P.obj b := IsHomLift.codomain_eq P (P.map f) g
  obtain ⟨χ, ⟨hχ, e⟩, -⟩ := hg b f (eqToHom hc) (by
    rw [IsHomLift.fac' P (P.map f) g]
    simp)
  obtain ⟨χ', ⟨hχ', e'⟩, -⟩ := hf c g (eqToHom hc.symm) (by
    rw [IsHomLift.fac' P (P.map f) g]
    simp)
  have : IsIso χ := ⟨χ', hg.hom_ext (by simp [hχ, hχ']) (by rw [reassoc_of% e, e']; simp),
    hf.hom_ext (by simp [hχ, hχ']) (by rw [reassoc_of% e', e]; simp)⟩
  rw [← e, R.map_comp]
  exact hg'.comp (isUniversalArrow_of_isIso _)

variable (R : OperatorMap P P')

theorem OperatorMap.obj_eq (a : E) : P'.obj (R.functor.obj a) = P.obj a :=
  congrArg (fun F : E ⥤ FinPtd.{w} => F.obj a) R.over_eq

theorem OperatorMap.map_eq {a b : E} (f : a ⟶ b) :
    P'.map (R.functor.map f) = eqToHom (R.obj_eq a) ≫ P.map f ≫ eqToHom (R.obj_eq b).symm :=
  Functor.congr_hom R.over_eq f

/-- The image of an object over `{*, 1}`. -/
abbrev OperatorMap.colour (x : Colour P) : Colour P' :=
  ⟨R.functor.obj x.1, (R.obj_eq x.1).trans x.2⟩

/-- An operation, mapped. -/
abbrev OperatorMap.op {a : E} {x : Colour P} (f : a ⟶ x.1) :
    R.functor.obj a ⟶ (R.colour x).1 :=
  R.functor.map f

theorem selection_op {a : E} {x : Colour P} (f : a ⟶ x.1) :
    selection (R.op f) = eqToHom (R.obj_eq a) ≫ selection f := by
  simp only [selection, R.map_eq, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_trans _ _))

theorem disjoint_op {a : E} {x y : Colour P} {f : a ⟶ x.1} {g : a ⟶ y.1}
    (H : Disjoint (selection f) (selection g)) :
    Disjoint (selection (R.op f)) (selection (R.op g)) := by
  rw [selection_op, selection_op]
  exact H.comp _

/-- The functor on objects over `{*, 1}`. -/
noncomputable def colourFunctor : Colours hP ⥤ Colours hP' where
  obj x := R.colour x
  map {x y} u := ⟨R.functor.map u.1, IsHomLift.of_fac' P' _ _ ((R.obj_eq x.1).trans x.2)
    ((R.obj_eq y.1).trans y.2) (by
      refine (R.map_eq u.1).trans ?_
      rw [map_colourHom (P := P) (x := x) (y := y) u]
      simp)⟩
  map_id x := Subtype.ext (R.functor.map_id x.1)
  map_comp u v := Subtype.ext (R.functor.map_comp u.1 v.1)

theorem isUniversalArrow_pairing (x y : Colour P) :
    IsUniversalArrow P' (combine hP' (R.op (pairFst hP x y)) (R.op (pairSnd hP x y))
      (disjoint_op R (disjoint_pairProj hP x y))) :=
  isUniversalArrow_combine hP' _
    (R.preservesUniversal _ ((pairObj_spec hP x y).2.isUniversalArrow 0))
    (R.preservesUniversal _ ((pairObj_spec hP x y).2.isUniversalArrow 1))

/-- The comparison of tensor products. -/
noncomputable def tensorComparison (x y : Colour P) :
    tensorColour hP' (R.colour x) (R.colour y) ≅ R.colour (tensorColour hP x y) :=
  descIso (g := R.op (mul hP x y)) (isUniversalArrow_pairing hP hP' R x y)
    (R.preservesUniversal _ (isUniversalArrow_mul hP x y)) (by
      rw [selection_combine, selection_op, selection_op, selection_op, selection_mul, comp_union])

/-- The comparison carries combinations to combinations. -/
@[reassoc]
theorem combine_tensorComparison {a : E} {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) :
    combine hP' (R.op f) (R.op g) (disjoint_op R H) ≫ (tensorComparison hP hP' R x y).hom.1 =
      R.op (combine hP f g H) := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  have e : combine hP' (R.op f) (R.op g) (disjoint_op R H) =
      R.functor.map (exists_pairing hP f g H).choose ≫
        combine hP' (R.op (pairFst hP x y)) (R.op (pairSnd hP x y))
          (disjoint_op R (disjoint_pairProj hP x y)) := by
    rw [comp_combine]
    exact combine_congr hP' ((congrArg R.functor.map e₀).symm.trans (R.functor.map_comp _ _))
      ((congrArg R.functor.map e₁).symm.trans (R.functor.map_comp _ _)) _
  rw [e, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (R.functor.map_comp _ _).symm
  exact fac_descIso

/-- The comparison of units. -/
noncomputable def unitComparison : unitColour hP' ≅ R.colour (unitColour hP) :=
  descIso (g := R.op (unitOp hP (emptyObj hP)))
    (isUniversalArrow_unitOp hP' (R.functor.obj (emptyObj hP)))
    (R.preservesUniversal _ (isUniversalArrow_unitOp hP _)) (by
      rw [selection_unitOp, selection_op, selection_unitOp]
      funext k
      change none = Option.bind _ (fun _ => none)
      simp)

/-- The comparison carries the operation to the unit to that operation. -/
@[reassoc]
theorem unitOp_unitComparison (a : E) :
    unitOp hP' (R.functor.obj a) ≫ (unitComparison hP hP' R).hom.1 = R.op (unitOp hP a) := by
  rw [← comp_unitOp hP' (R.functor.map (existsUnique_toEmpty hP a).choose), Category.assoc]
  refine (congrArg (_ ≫ ·) fac_descIso).trans ((R.functor.map_comp _ _).symm.trans ?_)
  exact congrArg R.functor.map (comp_unitOp hP _)

theorem tensorComparison_natural {x x' y y' : Colours hP} (f : x ⟶ x') (g : y ⟶ y') :
    tensorMap hP' ((colourFunctor hP hP' R).map f) ((colourFunctor hP hP' R).map g) ≫
        (tensorComparison hP hP' R x' y').hom =
      (tensorComparison hP hP' R x y).hom ≫ (colourFunctor hP hP' R).map (tensorMap hP f g) := by
  refine colourHom_ext (isUniversalArrow_pairing hP hP' R x y) ?_
  have hfx : R.functor.map (pairFst hP x y) ≫ ((colourFunctor hP hP' R).map f).1 =
      R.op (pairFst hP x y ≫ f.1) := (R.functor.map_comp _ _).symm
  have hgy : R.functor.map (pairSnd hP x y) ≫ ((colourFunctor hP hP' R).map g).1 =
      R.op (pairSnd hP x y ≫ g.1) := (R.functor.map_comp _ _).symm
  refine ((combine_tensorMap_assoc hP' _ _ _ _ _ _).trans ?_).trans
    (combine_tensorComparison_assoc hP hP' R _ _ (disjoint_pairProj hP x y) _).symm
  refine (congrArg (· ≫ _) (combine_congr hP' hfx hgy _)).trans ?_
  exact (combine_tensorComparison hP hP' R _ _
    (by
      have h₁ := selection_comp_colourHom (pairFst hP x y) f
      have h₂ := selection_comp_colourHom (pairSnd hP x y) g
      exact h₁.symm ▸ h₂.symm ▸ disjoint_pairProj hP x y)).trans
    ((congrArg R.functor.map (combine_tensorMap hP _ _ (disjoint_pairProj hP x y) f g).symm).trans
      (R.functor.map_comp _ _))

/-- The strong monoidal structure. -/
noncomputable def colourCoreMonoidal : (colourFunctor hP hP' R).CoreMonoidal where
  εIso := unitComparison hP hP' R
  μIso := tensorComparison hP hP' R
  μIso_hom_natural_left f z := by
    have := tensorComparison_natural hP hP' R f (𝟙 z)
    rwa [(colourFunctor hP hP' R).map_id] at this
  μIso_hom_natural_right z f := by
    have := tensorComparison_natural hP hP' R (𝟙 z) f
    rwa [(colourFunctor hP hP' R).map_id] at this
  associativity x y z := by
    refine colourHom_ext (f := combine hP' (combine hP' (R.op (tripleFst hP x y z))
        (R.op (tripleMid hP x y z)) (disjoint_op R (disjoint_tripleFst_tripleMid hP x y z)))
        (R.op (tripleLast hP x y z)) (by
          rw [selection_combine, disjoint_union_left]
          exact ⟨disjoint_op R (disjoint_tripleFst_tripleLast hP x y z),
            disjoint_op R (disjoint_tripleMid_tripleLast hP x y z)⟩))
      (isUniversalArrow_combine hP' _ (isUniversalArrow_combine hP' _
        (R.preservesUniversal _ ((tripleObj_spec hP x y z).2.isUniversalArrow 0))
        (R.preservesUniversal _ ((tripleObj_spec hP x y z).2.isUniversalArrow 1)))
        (R.preservesUniversal _ ((tripleObj_spec hP x y z).2.isUniversalArrow 2))) ?_
    have hab := disjoint_tripleFst_tripleMid hP x y z
    have hbc := disjoint_tripleMid_tripleLast hP x y z
    have hac := disjoint_tripleFst_tripleLast hP x y z
    have h₁ : Disjoint (selection (combine hP (tripleFst hP x y z) (tripleMid hP x y z) hab))
        (selection (tripleLast hP x y z)) := by
      exact (selection_combine hP _ _ hab).symm ▸ disjoint_union_left.2 ⟨hac, hbc⟩
    have h₂ : Disjoint (selection (tripleFst hP x y z))
        (selection (combine hP (tripleMid hP x y z) (tripleLast hP x y z) hbc)) := by
      exact (selection_combine hP _ _ hbc).symm ▸ disjoint_union_right.2 ⟨hab, hac⟩
    refine Eq.trans (b := R.op (combine hP (tripleFst hP x y z)
      (combine hP (tripleMid hP x y z) (tripleLast hP x y z) hbc) h₂)) ?_ ?_
    · refine (combine_tensorMap_assoc hP' _ _ _ (tensorComparison hP hP' R x y).hom
        (𝟙 (R.colour z)) _).trans ?_
      refine (congrArg (· ≫ _) (combine_congr hP'
        (combine_tensorComparison hP hP' R _ _ hab) (Category.comp_id _) _)).trans ?_
      refine (combine_tensorComparison_assoc hP hP' R _ _ h₁ _).trans ?_
      exact (R.functor.map_comp _ _).symm.trans (congrArg R.functor.map
        (combine_assocIso hP _ _ _ hab h₁))
    · refine Eq.symm ((combine_assocIso_assoc hP' _ _ _ _ _ _).trans ?_)
      refine (combine_tensorMap_assoc hP' _ _ _ (𝟙 (R.colour x))
        (tensorComparison hP hP' R y z).hom _).trans ?_
      refine (congrArg (· ≫ _) (combine_congr hP' (Category.comp_id _)
        (combine_tensorComparison hP hP' R _ _ hbc) _)).trans ?_
      exact combine_tensorComparison hP hP' R _ _ h₂
  left_unitality x := by
    refine colourHom_ext (isUniversalArrow_combine_unitLeft hP' (R.colour x)) ?_
    refine (combine_id_unitLeft hP' (R.colour x)).trans (Eq.symm ?_)
    refine (combine_tensorMap_assoc hP' _ _ _ (unitComparison hP hP' R).hom
      (𝟙 (R.colour x)) _).trans ?_
    refine (congrArg (· ≫ _) (combine_congr hP' (unitOp_unitComparison hP hP' R x.1)
      ((Category.comp_id _).trans (R.functor.map_id x.1).symm) _)).trans ?_
    refine (combine_tensorComparison_assoc hP hP' R _ _
      (disjoint_noPoint_selection (x := x) hP (𝟙 x.1)) _).trans ?_
    exact ((R.functor.map_comp _ _).symm.trans
      (congrArg R.functor.map (combine_id_unitLeft hP x))).trans (R.functor.map_id x.1)
  right_unitality x := by
    refine colourHom_ext (isUniversalArrow_combine_unitRight hP' (R.colour x)) ?_
    refine (combine_id_unitRight hP' (R.colour x)).trans (Eq.symm ?_)
    refine (combine_tensorMap_assoc hP' _ _ _ (𝟙 (R.colour x))
      (unitComparison hP hP' R).hom _).trans ?_
    refine (congrArg (· ≫ _) (combine_congr hP'
      ((Category.comp_id _).trans (R.functor.map_id x.1).symm)
      (unitOp_unitComparison hP hP' R x.1) _)).trans ?_
    refine (combine_tensorComparison_assoc hP hP' R _ _
      (disjoint_selection_noPoint (x := x) hP (𝟙 x.1)) _).trans ?_
    exact ((R.functor.map_comp _ _).symm.trans
      (congrArg R.functor.map (combine_id_unitRight hP x))).trans (R.functor.map_id x.1)

noncomputable instance : (colourFunctor hP hP' R).Monoidal :=
  (colourCoreMonoidal hP hP' R).toMonoidal

variable {R} {R' : OperatorMap P P'} (τ : R.functor ⟶ R'.functor)
  (hτ : ∀ a, P'.map (τ.app a) = eqToHom ((R.obj_eq a).trans (R'.obj_eq a).symm))

/-- A vertical transformation, on objects over `{*, 1}`. -/
noncomputable def colourTrans : colourFunctor hP hP' R ⟶ colourFunctor hP hP' R' where
  app x := ⟨τ.app x.1, IsHomLift.of_fac' P' _ _ ((R.obj_eq x.1).trans x.2)
    ((R'.obj_eq x.1).trans x.2) (by
      refine (hτ x.1).trans ?_
      rw [Category.id_comp]
      exact (eqToHom_trans _ _).symm)⟩
  naturality _ _ u := Subtype.ext (τ.naturality u.1)

instance : NatTrans.IsMonoidal (colourTrans hP hP' τ hτ) where
  unit := by
    refine colourHom_ext (isUniversalArrow_unitOp hP' (R.functor.obj (emptyObj hP))) ?_
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ τ.app _) (unitOp_unitComparison hP hP' R (emptyObj hP))).trans ?_)
    refine (τ.naturality _).trans ?_
    refine (congrArg (_ ≫ ·) (unitOp_unitComparison hP hP' R' (emptyObj hP))).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_unitOp hP' _))
  tensor x y := by
    refine colourHom_ext (isUniversalArrow_pairing hP hP' R x y) ?_
    refine ((combine_tensorMap_assoc hP' _ _ _ _ _ _).trans ?_).symm
    refine (congrArg (· ≫ _) (combine_congr hP' (τ.naturality (pairFst hP x y))
      (τ.naturality (pairSnd hP x y)) _)).trans ?_
    refine (congrArg (· ≫ _) (comp_combine hP' (τ.app (pairObj hP x y))
      (R'.op (pairFst hP x y)) (R'.op (pairSnd hP x y))
      (disjoint_op R' (disjoint_pairProj hP x y))).symm).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (combine_tensorComparison hP hP' R' _ _ (disjoint_pairProj hP x y)))).trans ?_
    refine (τ.naturality _).symm.trans ?_
    exact (congrArg (· ≫ _)
      (combine_tensorComparison hP hP' R _ _ (disjoint_pairProj hP x y))).symm.trans
      (Category.assoc _ _ _)

end Operators

end InfinityCat

import Canon.HigherCat.DualizableObject
import Canon.Lemmas.HigherCat.IsoArrowEnds
import Canon.Lemmas.HigherCat.ZeroLineSquareAdjoint

/-!
# The object `Z` has a dual whose evaluation has adjoints that stop there

The strict symmetric monoidal 2-category of `Canon.Lemmas.HigherCat.ZeroLineSquare`, with the
two objects `1` and `Z` and truth values as 1-morphisms and 2-morphisms, is regarded here as a
symmetric monoidal 3-category with only identity 3-morphisms: the functor
`zeroSquareGamma ⋙ extensionFunctor 2` from Segal's category to 3-uple simplicial spaces. The
1-morphisms, 2-morphisms and 3-morphisms of its bar construction are the objects, the
1-morphisms and the 2-morphisms of the 2-category.

The object `Z` is its own dual, and the evaluation and the coevaluation lie in chains of
adjoints without end, as every 1-morphism of the 2-category does. But the counit of any
adjunction between an evaluation of `Z` and a right adjoint of it is a 2-morphism from an
idempotent of `1` that is not the identity to the identity of `1`, and such a 2-morphism has no
right adjoint among identity 3-morphisms. So `Z` is a 2-dualizable object whose adjunction data
cannot be continued one step further.

## Main definitions

* `HigherCat.zeroSquareCellsOneIso`, `HigherCat.zeroSquareCellsTwoIso`,
  `HigherCat.zeroSquareCellsThreeIso`: the bisimplicial spaces of morphisms of the bar
  construction are the double nerve of the category of the line and the zero space, the double
  nerve of the 2-category, and a row of the latter taken constant in the second direction.
* `HigherCat.zeroSquareGamma.object x`: the object with truth value `x`.

## Main results

* `HigherCat.zeroSquareGamma.hasAdjointChain`: every 2-morphism of the bar construction lies
  in a chain of adjoints.
* `HigherCat.zeroSquareGamma.exists_dual_adjoints`: the object `Z` has a dual whose evaluation
  and coevaluation lie in chains of adjoints, and the evaluation has a right adjoint with a
  unit and a counit.
* `HigherCat.zeroSquareGamma.not_exists_counit_adjoint`: no counit of an adjunction between an
  evaluation of `Z` and a right adjoint of it has a right adjoint.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace (extensionFunctor)

section Cells

/-- The 2-morphisms and the 3-morphisms of the bar construction of the 2-category of the unit
and the object `Z`, regarded as a symmetric monoidal 3-category: they are the 1-morphisms and
the 2-morphisms of the 2-category, and their bisimplicial space is its double nerve. -/
noncomputable def zeroSquareCellsTwoIso :
    (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2 ≅ zeroSquareNerve :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    have key : ∀ c : MonoidChain (ZeroLineSquare a.unop.len b.unop.len) 1,
        MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id g.unop.toOrderHom)
          (ZeroLineSquare.reindex_monotone _ _) _
          (MonoidChain.push (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom) c) =
        MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id g.unop.toOrderHom)
          (ZeroLineSquare.reindex_monotone _ _) _ c := by
      intro c
      rw [MonoidChain.push_cutIndex]
      rfl
    ext l c
    exact key c)) (by
    intro a a' f
    have key : ∀ (b : SimplexCategoryᵒᵖ)
        (c : MonoidChain (ZeroLineSquare a.unop.len b.unop.len) 1),
        MonoidChain.mapHom (ZeroLineSquare.reindex f.unop.toOrderHom OrderHom.id)
          (ZeroLineSquare.reindex_monotone _ _) _
          (MonoidChain.push (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom) c) =
        MonoidChain.mapHom (ZeroLineSquare.reindex f.unop.toOrderHom OrderHom.id)
          (ZeroLineSquare.reindex_monotone _ _) _ c := by
      intro b c
      rw [MonoidChain.push_cutIndex]
      rfl
    apply NatTrans.ext
    funext b
    ext l c
    exact key b c)

/-- The 3-morphisms and the 4-morphisms of the bar construction of the 2-category of the unit
and the object `Z`, regarded as a symmetric monoidal 3-category: the 3-morphisms are the
2-morphisms of the 2-category, and the only 4-morphisms are identities. Their bisimplicial
space is the row of single 1-morphisms of the double nerve, constant in the second
direction. -/
noncomputable def zeroSquareCellsThreeIso :
    (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3 ≅
      zeroSquareNerve.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' g
    have key : ∀ c : MonoidChain (ZeroLineSquare 1 a.unop.len) 1,
        MonoidChain.push (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom) c = c := by
      intro c
      rw [MonoidChain.push_cutIndex]
      rfl
    ext l c
    exact key c)) (by
    intro a a' f
    have key : ∀ c : MonoidChain (ZeroLineSquare 1 a.unop.len) 1,
        MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id f.unop.toOrderHom)
          (ZeroLineSquare.reindex_monotone _ _) _
          (MonoidChain.push (cutIndex (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom) c) =
        MonoidChain.mapHom (ZeroLineSquare.reindex OrderHom.id f.unop.toOrderHom)
          (ZeroLineSquare.reindex_monotone _ _) _ c := by
      intro c
      rw [MonoidChain.push_cutIndex]
      rfl
    apply NatTrans.ext
    funext b
    ext l c
    exact key c)

/-- Tuples of pasting diagrams without 2-morphisms are tuples of chains of maps of the category
of the line and the zero space. -/
def zeroSquareBaseIso (m i : ℕ) :
    discrete.obj (MonoidChain (ZeroLineSquare i 0) m) ≅
      discrete.obj (MonoidChain (ZeroLineChain i) m) where
  hom := discrete.map (↾(MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone m))
  inv := discrete.map (↾(MonoidChain.mapHom (ZeroLineSquare.ofChain 0)
    (ZeroLineSquare.ofChain_monotone 0) m))
  hom_inv_id := by
    ext l c
    exact Subtype.ext (funext fun P => funext fun Q => ZeroLineSquare.ofChain_base _)
  inv_hom_id := by
    ext l c
    rfl

/-- The 1-morphisms and the 2-morphisms of the bar construction of the 2-category of the unit
and the object `Z`, regarded as a symmetric monoidal 3-category: they are the objects and the
1-morphisms of the 2-category, which are the spaces and the maps of the category of the line
and the zero space, and their bisimplicial space is the double nerve of that category. -/
noncomputable def zeroSquareCellsOneIso :
    (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 ≅ zeroLineNerve :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => zeroSquareBaseIso a.unop.len b.unop.len) (by
    intro b b' g
    have key : ∀ c : MonoidChain (ZeroLineSquare b.unop.len 0) a.unop.len,
        MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _
          (MonoidChain.mapHom (ZeroLineSquare.reindex g.unop.toOrderHom OrderHom.id)
            (ZeroLineSquare.reindex_monotone _ _) _
            (MonoidChain.push (cutIndex (𝟙 a.unop : a.unop ⟶ a.unop).toOrderHom) c)) =
        MonoidChain.mapHom (ZeroLineChain.reindex g.unop.toOrderHom)
          (ZeroLineChain.reindex_monotone _) _
          (MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _ c) := by
      intro c
      rw [MonoidChain.push_cutIndex]
      rfl
    ext l c
    exact key c)) (by
    intro a a' f
    have key : ∀ (b : SimplexCategoryᵒᵖ)
        (c : MonoidChain (ZeroLineSquare b.unop.len 0) a.unop.len),
        MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _
          (MonoidChain.push (cutIndex f.unop.toOrderHom) c) =
        MonoidChain.reindex f.unop.toOrderHom
          (MonoidChain.mapHom ZeroLineSquare.base ZeroLineSquare.base_monotone _ c) := by
      intro b c
      rw [MonoidChain.mapHom_push, MonoidChain.push_cutIndex]
    apply NatTrans.ext
    funext b
    ext l c
    exact key b c)

/-- The object of the 2-category with truth value `x`, as an object of the functor from
Segal's category: `true` is the unit and `false` is the object `Z`. -/
def zeroSquareGamma.object (x : Bool) :
    ((zeroSquareGamma ⋙ extensionFunctor 2).obj (1 : ℕ)).Obj :=
  (MonoidChain.ofList [ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 0 x x x)] 1 :
    MonoidChain (ZeroLineSquare 0 0) 1)

/-- The object `Z`, as a 1-morphism of the bar construction, is the 1-morphism of the double
nerve of the category of the line and the zero space given by the zero space. -/
theorem zeroSquareCellsOneIso_hom_deloopingArrow :
    ((zeroSquareCellsOneIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false)) =
        zeroLineNerve.zeroPoint 1 :=
  MonoidChain.ext_val (by decide)

end Cells

section Dual

/-- Every arrow between `j`-morphisms of the bar construction that is given by a point of the
space of arrows is the arrow of a `(j + 1)`-morphism. -/
theorem zeroSquareGamma.exists_cellArrow_eq_ofEdge (j : ℕ)
    (e : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells j) _⦋1⦌) _⦋1⦌) _⦋0⦌) :
    ∃ f, (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow j f =
      HoArrow.ofEdge e := by
  refine ⟨((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).map
    (eqToHom (cellIndexFunctor_obj_succ j 4).symm).op).app (op ⦋0⦌) e, ?_⟩
  refine congrArg HoArrow.ofEdge ?_
  have h := congrArg (fun m => m.app (op ⦋0⦌) e)
    ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).map_comp
      (eqToHom (cellIndexFunctor_obj_succ j 4).symm).op
      (eqToHom (cellIndexFunctor_obj_succ j 4)).op)
  rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id, CategoryTheory.Functor.map_id] at h
  exact h.symm

/-- An adjunction between 1-morphisms of the double nerve is an adjunction between the
corresponding 2-morphisms of the bar construction, whose unit and counit are 3-morphisms. -/
theorem zeroSquareGamma.exists_isAdjointPairOf {l r : ((zeroSquareNerve _⦋1⦌) _⦋0⦌) _⦋0⦌}
    (h : AdmitsAdjoints.IsAdjointPair zeroSquareNerve l r) :
    ∃ u v : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) _⦋1⦌) _⦋0⦌)
        _⦋0⦌,
      IsTwoDualizableObject.IsAdjointPairOf
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2)
        (((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
        (((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 u)
        ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 v) := by
  obtain ⟨ω, hω, ⟨e, he, hes, het⟩, ⟨e', he', hes', het'⟩⟩ := h
  obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf ω).1 hω
  obtain ⟨a, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroSquareNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroSquareRow 1 1).obj (op ⦋0⦌))) η
  obtain ⟨b, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroSquareNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroSquareRow 1 1).obj (op ⦋0⦌))) ε
  have h' := UnitCounitCellOf.map zeroSquareCellsTwoIso.inv h
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge] at h'
  obtain ⟨u, hu⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 2
    (((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
  obtain ⟨v, hv⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 2
    (((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) b)
  refine ⟨u, v, ((zeroSquareCellsTwoIso.inv.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω, ?_,
    ⟨e.map (zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)), he.map _, ?_, ?_⟩,
    ⟨e'.map (zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)), he'.map _, ?_, ?_⟩⟩
  · rw [hu, hv]
    exact h'
  · rw [HoArrow.src_map, hes]
  · rw [HoArrow.tgt_map, het, edgeOf_map]
  · rw [HoArrow.src_map, hes']
  · rw [HoArrow.tgt_map, het', edgeOf_map]

/-- Every 2-morphism of the bar construction of the 2-category of the unit and the object `Z`
lies in a chain of adjoints indexed by the integers: the chain alternates between the
2-morphism and the one with the same truth value in the other direction. -/
theorem zeroSquareGamma.hasAdjointChain
    (f : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsTwoDualizableObject.HasAdjointChain
      ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) f := by
  have hf := zeroSquareNerve.eq_chainPoint_alternating
    (((zeroSquareCellsTwoIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
  generalize (zeroSquareNerve.square
    (((zeroSquareCellsTwoIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)).val 0 0 0 0 = x
    at hf
  generalize (zeroSquareNerve.square
    (((zeroSquareCellsTwoIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)).val 1 1 0 0 = y
    at hf
  generalize (zeroSquareNerve.square
    (((zeroSquareCellsTwoIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)).val 0 1 0 0 = t
    at hf
  have hf' : f = ((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 x y t)) := hf
  refine ⟨fun n => ((zeroSquareCellsTwoIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
    (zeroSquareNerve.chainPoint (ZeroLineChain.alternating 1 (if Even n then x else y)
      (if Even n then y else x) t)), ?_, fun n => ?_⟩
  · rw [hf']
    rfl
  · by_cases hn : Even n
    · have hn' : ¬ Even (n + 1) := by
        rw [Int.even_add_one]
        exact not_not.2 hn
      simp only [if_pos hn, if_neg hn']
      obtain ⟨u, v, h⟩ := zeroSquareGamma.exists_isAdjointPairOf
        (zeroSquareNerve.isAdjointPair_alternating y x t)
      exact ⟨_, _, h⟩
    · have hn' : Even (n + 1) := by
        rw [Int.even_add_one]
        exact hn
      simp only [if_neg hn, if_pos hn']
      obtain ⟨u, v, h⟩ := zeroSquareGamma.exists_isAdjointPairOf
        (zeroSquareNerve.isAdjointPair_alternating x y t)
      exact ⟨_, _, h⟩

/-- The object `Z` of the 2-category of the unit and the object `Z`, regarded as a symmetric
monoidal 3-category, has a dual, which is `Z` itself, with an evaluation and a coevaluation
that lie in chains of adjoints without end; and the evaluation is left adjoint to some
2-morphism by an adjunction whose unit and counit are 3-morphisms. -/
theorem zeroSquareGamma.exists_dual_adjoints :
    ∃ (x' : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) _⦋1⦌) _⦋0⦌)
        _⦋0⦌)
      (ev coev evR : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) _⦋1⦌)
        _⦋0⦌) _⦋0⦌)
      (u v : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) _⦋1⦌) _⦋0⦌)
        _⦋0⦌),
      IsTwoDualizableObject.IsAdjointPairOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) x'
          (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false))
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 coev)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev) ∧
        IsTwoDualizableObject.HasAdjointChain
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev ∧
        IsTwoDualizableObject.HasAdjointChain
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) coev ∧
        IsTwoDualizableObject.IsAdjointPairOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev evR
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 u)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 v) := by
  obtain ⟨η, ε, h⟩ := (unitCounitCell_iff_exists_unitCounitCellOf _).1
    ((unitCounitCell_iff_adjunctionArrows _).2 zeroLineNerve.adjunctionArrows_zeroPoint)
  obtain ⟨a, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) η
  obtain ⟨b, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋1⦌)
    (hasConstantPaths_discrete ((zeroLineRow 1).obj (op ⦋0⦌))) ε
  have h' := UnitCounitCellOf.map zeroSquareCellsOneIso.inv h
  rw [HoArrow.map_ofEdge, HoArrow.map_ofEdge] at h'
  obtain ⟨coev, hcoev⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 1
    (((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a)
  obtain ⟨ev, hev⟩ := zeroSquareGamma.exists_cellArrow_eq_ofEdge 1
    (((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) b)
  obtain ⟨u, v, hR⟩ := zeroSquareGamma.exists_isAdjointPairOf
    (zeroSquareNerve.exists_isAdjointPair
      (((zeroSquareCellsTwoIso.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).2.choose_spec
  have hx : deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2)
      (zeroSquareGamma.object false) =
      ((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (zeroLineNerve.zeroPoint 1) := by
    rw [← zeroSquareCellsOneIso_hom_deloopingArrow]
    exact (congrArg (fun t : (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 ⟶
        (deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1 =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false)))
      zeroSquareCellsOneIso.hom_inv_id).symm
  have e12 : edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 1 2 = zeroLineNerve.zeroPoint 1 :=
    MonoidChain.ext_val (by decide)
  have e23 : edgeOf zeroLineNerve (zeroLineNerve.zeroPoint 4) 2 3 = zeroLineNerve.zeroPoint 1 :=
    MonoidChain.ext_val (by decide)
  refine ⟨((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
    (zeroLineNerve.zeroPoint 1), ev, coev, _, u, v,
    ⟨((zeroSquareCellsOneIso.inv.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (zeroLineNerve.zeroPoint 4), ?_,
      ⟨HoArrow.id (((zeroSquareCellsOneIso.inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (zeroLineNerve.zeroPoint 1)), HoArrow.isIso_id _, rfl, ?_⟩,
      ⟨HoArrow.id (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2)
        (zeroSquareGamma.object false)), HoArrow.isIso_id _, rfl, ?_⟩⟩,
    zeroSquareGamma.hasAdjointChain ev, zeroSquareGamma.hasAdjointChain coev, hR⟩
  · rw [hcoev, hev]
    exact h'
  · exact (congrArg _ e12.symm).trans (edgeOf_map zeroSquareCellsOneIso.inv _ 1 2).symm
  · exact hx.trans ((congrArg _ e23.symm).trans
      (edgeOf_map zeroSquareCellsOneIso.inv _ 2 3).symm)

/-- In the 2-category of the unit and the object `Z`, regarded as a symmetric monoidal
3-category with only identity 3-morphisms, no counit of an adjunction between an evaluation of
`Z` and a right adjoint of it has a right adjoint. Whatever the dual, the evaluation goes from
`Z` to the unit; so the counit of an adjunction between it and a right adjoint goes from a
1-morphism of the unit with truth value `false` to the identity of the unit, and a 2-morphism
with a right adjoint among identity 3-morphisms is invertible. -/
theorem zeroSquareGamma.not_exists_counit_adjoint :
    ¬ ∃ (x' : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) _⦋1⦌) _⦋0⦌)
        _⦋0⦌)
      (ev coev evR : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) _⦋1⦌)
        _⦋0⦌) _⦋0⦌)
      (u v : ((((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) _⦋1⦌) _⦋0⦌)
        _⦋0⦌),
      IsTwoDualizableObject.IsDualityOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 1) x'
          (deloopingArrow (zeroSquareGamma ⋙ extensionFunctor 2) (zeroSquareGamma.object false))
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 coev)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 1 ev) ∧
        IsTwoDualizableObject.IsDualityOf
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 2) ev evR
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 u)
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cellArrow 2 v) ∧
        ∃ r, AdmitsAdjoints.IsAdjointPair
          ((deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)).cells 3) v r := by
  rintro ⟨x', ev, coev, evR, u, v, ⟨η₁, ε₁, ⟨ω, hω, -, ⟨e', he', hes', het'⟩⟩, -, hε₁⟩,
    ⟨η₂, ε₂, ⟨ω₂, hω₂, ⟨e, he, hes, het⟩, -⟩, -, hε₂⟩, r, ω₃, hω₃, ⟨e₃, he₃, hes₃, het₃⟩,
    ⟨e₄, he₄, hes₄, het₄⟩⟩
  obtain ⟨T, T', η', ε', lη, εl, ηr, rε, hTs, hTt, hT1, hT2, -, -, hs, ht, -⟩ := hω
  obtain ⟨⟨pe, hpe, hpes, hpet⟩, qe, hqe, hqes, hqet⟩ := hε₁.exists_isIso_ends
  obtain ⟨⟨pv, hpv, hpvs, hpvt⟩, qv, hqv, hqvs, hqvt⟩ := hε₂.exists_isIso_ends
  let B := deloopingSpace (zeroSquareGamma ⋙ extensionFunctor 2)
  let Ψ : B.cells 1 ⟶ zeroLineNerve := zeroSquareCellsOneIso.hom
  let Φ : B.cells 2 ⟶ zeroSquareNerve := zeroSquareCellsTwoIso.hom
  let Θ : B.cells 3 ⟶ zeroSquareNerve.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ :=
    zeroSquareCellsThreeIso.hom
  have hheq : ∀ {k k' : Fin 4 → SimplexCategory} (p : k = k') (z : (B.obj (op k')).obj (op ⦋0⦌)),
      HEq ((B.map (eqToHom p).op).app (op ⦋0⦌) z) z := by
    intro k k' p z
    subst p
    rw [eqToHom_refl, op_id, B.map_id]
    rfl
  have h23 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 =
      false := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (he'.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hes', het', ← edgeOf_map,
      zeroLineNerve.isLine_edgeOf _ (by decide)] at h9
    exact h9.symm.trans ((congrArg (fun p => zeroLineNerve.isLine p 0 1)
      zeroSquareCellsOneIso_hom_deloopingArrow).trans rfl)
  have h01 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 0 1 =
      zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 2 3 := by
    have hT : T.IsIso := ⟨⟨T', hT1⟩, ⟨T', hT2⟩⟩
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hT.map (Ψ.app (op ⦋2⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hTs, hTt, ← triangleOf_map, ← triangleOf_map,
      zeroLineNerve.isLine_triangleOf_zero_one _ 2 (by decide),
      zeroLineNerve.isLine_triangleOf_zero_one _ 4 (by decide)] at h9
    exact h9
  have h02 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 0 2 =
      false := by
    rw [← zeroLineNerve.isLine_and_isLine _ (p := 0) (q := 1) (r := 2) (by decide) (by decide),
      h01, h23, Bool.false_and]
  let c : (((B.cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 1 4)).op).app (op ⦋0⦌) ev
  have hs' : zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeSource ((B.cells 1) _⦋1⦌) c)) 0 1 = zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (B.cells 1) ω 0 2)) 0 1 := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hpe.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hpes, hpet, hs] at h9
    exact h9.symm
  have ht' : zeroLineNerve.isLine (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeTarget ((B.cells 1) _⦋1⦌) c)) 0 1 = zeroLineNerve.isLine
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (edgeOf (B.cells 1) ω 2 2)) 0 1 := by
    have h9 := zeroLineNerve.isLine_eq_of_isIso (hqe.map (Ψ.app (op ⦋1⦌))) 0 1
    rw [HoArrow.src_map, HoArrow.tgt_map, hqes, hqet, ht] at h9
    exact h9.symm
  have hc0 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 0 0 = false :=
    ((congrArg (fun p => zeroLineNerve.isLine p 0 1) (edgeSource_map (Ψ.app (op ⦋1⦌)) c)).trans
      (hs'.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        (edgeOf_map Ψ ω 0 2).symm))).trans
      ((zeroLineNerve.isLine_edgeOf _ (by decide)).trans h02)
  have hc1 : ((show MonoidChain (ZeroLineChain 1) 1 from
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c).1 0 1).val 1 1 = true :=
    ((congrArg (fun p => zeroLineNerve.isLine p 0 1) (edgeTarget_map (Ψ.app (op ⦋1⦌)) c)).trans
      (ht'.trans (congrArg (fun p => zeroLineNerve.isLine p 0 1)
        (edgeOf_map Ψ ω 2 2).symm))).trans
      ((zeroLineNerve.isLine_edgeOf _ le_rfl).trans (zeroLineNerve.isLine_of_le _ le_rfl))
  have hcev : (show MonoidChain (ZeroLineSquare 1 0) 1 from c) =
      (show MonoidChain (ZeroLineSquare 1 0) 1 from ev) :=
    eq_of_heq (hheq (cellIndexFunctor_obj_succ 1 4) ev)
  have hev0 : (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val 0 0 0 0 = false :=
    (congrArg (fun z : MonoidChain (ZeroLineSquare 1 0) 1 => (z.1 0 1).val 0 0 0 0)
      hcev).symm.trans hc0
  have hev1 : (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val 1 1 0 0 = true :=
    (congrArg (fun z : MonoidChain (ZeroLineSquare 1 0) 1 => (z.1 0 1).val 1 1 0 0)
      hcev).symm.trans hc1
  have hiso : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 1 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (he.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hes, het, ← edgeOf_map] at h9
    exact h9
  have hq22 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 2 2 0 0 = true :=
    (hiso 1 1).symm.trans hev1
  have hq12 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 1 2 0 0 = false := by
    have k1 := (zeroSquareNerve.square (i := 1) (j := 0)
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ev)).and₁ 0 0 1 0 0 (by decide) (by decide)
    rw [hev0, Bool.false_and] at k1
    exact (hiso 0 1).symm.trans k1.symm
  have hq02 : (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).val 0 2 0 0 = false := by
    rw [← (zeroSquareNerve.square (i := 4) (j := 0)
      (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂)).and₁ 0 1 2 0 0 (by decide) (by decide),
      hq12, Bool.and_false]
  obtain ⟨-, -, hs₂, ht₂⟩ := (UnitCounitCellOf.map Φ hω₂).ends
  let c₂ : (((B.cells 2) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
    (B.map (eqToHom (cellIndexFunctor_obj_succ 2 4)).op).app (op ⦋0⦌) v
  have hs₂' : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (edgeSource (zeroSquareNerve _⦋1⦌)
        (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂))).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 0 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (hpv.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hpvs, hpvt, ← HoArrow.src_map, hs₂] at h9
    exact (congrArg (fun z => (zeroSquareNerve.square (i := 1) (j := 0) z).val a b 0 0)
      (edgeSource_map (Φ.app (op ⦋1⦌)) c₂)).trans h9.symm
  have ht₂' : ∀ a b : Fin 2, (zeroSquareNerve.square (i := 1) (j := 0)
      (edgeTarget (zeroSquareNerve _⦋1⦌)
        (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂))).val a b 0 0 =
      (zeroSquareNerve.square (i := 1) (j := 0) (edgeOf zeroSquareNerve
        (((Φ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₂) 2 2)).val a b 0 0 := by
    intro a b
    have h9 := zeroSquareNerve.val_eq_of_isIso (hqv.map (Φ.app (op ⦋1⦌))) a b
    rw [HoArrow.src_map, HoArrow.tgt_map, hqvs, hqvt, ← HoArrow.tgt_map, ht₂] at h9
    exact (congrArg (fun z => (zeroSquareNerve.square (i := 1) (j := 0) z).val a b 0 0)
      (edgeTarget_map (Φ.app (op ⦋1⦌)) c₂)).trans h9.symm
  have hv0 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂)).val 0 1 0 0 = false :=
    (hs₂' 0 1).trans
      hq02
  have hv1 : (zeroSquareNerve.square (i := 1) (j := 1)
      (((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂)).val 0 1 1 1 = true :=
    (ht₂' 0 1).trans
      hq22
  have hpair : AdmitsAdjoints.IsAdjointPair
      (zeroSquareNerve.obj (op ⦋1⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)
      (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v)
      (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r) :=
    ⟨((Θ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω₃, UnitCounitCell.map Θ hω₃,
      ⟨e₃.map (Θ.app (op ⦋1⦌)), he₃.map _, by rw [HoArrow.src_map, hes₃],
        by rw [HoArrow.tgt_map, het₃, edgeOf_map]⟩,
      ⟨e₄.map (Θ.app (op ⦋1⦌)), he₄.map _, by rw [HoArrow.src_map, hes₄],
        by rw [HoArrow.tgt_map, het₄, edgeOf_map]⟩⟩
  have hcv : (show MonoidChain (ZeroLineSquare 1 1) 1 from
      ((Φ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₂) =
      (show MonoidChain (ZeroLineSquare 1 1) 1 from
        ((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) v) :=
    eq_of_heq (hheq (cellIndexFunctor_obj_succ 2 4) v)
  have h5 := zeroSquareNerve.val_of_isAdjointPair_const hpair
    ((congrArg (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 1 1)
      hcv).symm.trans hv1)
  exact absurd (((congrArg (fun z : MonoidChain (ZeroLineSquare 1 1) 1 => (z.1 0 1).val 0 1 0 0)
    hcv).trans h5).symm.trans hv0) (by decide)

end Dual

end HigherCat

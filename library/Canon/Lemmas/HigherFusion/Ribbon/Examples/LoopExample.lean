import Canon.Lemmas.HigherCat.BicharacterDelooping
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# The ribbon category of the loops of an abelian group

For an abelian group `A` the category with one object whose automorphisms are the elements of
`A` is braided monoidal, with the sum for the two products.  Its double delooping is the
classifying space of the twice delooped group: the value on a cell is the classifying space of
the group of labellings of its gaps.  Pictures pull labellings back by fluxes, so this is a
ribbon category, with trivial twist.

## Main definitions and results

* `HigherFusion.LoopExample.category`: the double delooping.
* `HigherFusion.LoopExample.ribbon`: the ribbon category.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace HigherFusion.LoopExample

variable (A : Type) [AddCommGroup A]

/-- The labellings of the boxes of a grid, as a group. -/
def labels (m : Fin 2 → SimplexCategory) :
    AddSubgroup (GridVertex m → GridVertex m → A) where
  carrier := {f | IsBoxFunction A f}
  zero_mem' := (barSet.zero A m).2
  add_mem' {f g} hf hg :=
    ⟨fun p q h => by simp only [Pi.add_apply, hf.1 p q h, hg.1 p q h, add_zero],
      fun i p q y hp hq => by
        simp only [Pi.add_apply]
        rw [hf.2 i p q y hp hq, hg.2 i p q y hp hq, add_add_add_comm]⟩
  neg_mem' {f} hf :=
    ⟨fun p q h => by simp only [Pi.neg_apply, hf.1 p q h, neg_zero],
      fun i p q y hp hq => by
        simp only [Pi.neg_apply]
        rw [hf.2 i p q y hp hq, neg_add]⟩

/-- The groups of labellings, pulled back along operators. -/
def labelsFunctor : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ MonCat.{0} where
  obj m := MonCat.of (Multiplicative (labels A m.unop))
  map θ := MonCat.ofHom (AddMonoidHom.toMultiplicative
    (AddMonoidHom.mk' (fun f : labels A _ => (⟨_, f.2.comp_map θ.unop⟩ : labels A _))
      fun _ _ => rfl))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The classifying space of a monoid, as a functor. -/
abbrev classify : MonCat.{0} ⥤ SSet.{0} :=
  MonCat.toCat ⋙ nerveFunctor

/-- The classifying spaces of the groups of labellings. -/
def bisimplicial : NUpleSimplicialSpace.{0} 2 :=
  labelsFunctor A ⋙ classify

/-- The double delooping of the category of the loops. -/
def category : NUpleSimplicialSpace.{0} (2 + 1) :=
  (bisimplicial A).extension

/-- The classifying space of a commutative group is a Kan complex. -/
theorem kanComplex_classify (G : Type) [Group G] :
    SSet.KanComplex (classify.obj (MonCat.of G)) :=
  kanComplex_nerve_of_groupoid (SingleObj G)

/-- The classifying space of a trivial group is a point. -/
theorem isIso_toUnit_classify (G : Type) [Group G] [Subsingleton G] :
    IsIso (toUnit (classify.obj (MonCat.of G))) :=
  isIso_toUnit_nerve (SingleObj G) (fun _ _ => rfl) fun _ _ => inferInstanceAs (Subsingleton G)

/-- A grid without cells in some direction carries only one labelling. -/
theorem subsingleton_labels {m : Fin 2 → SimplexCategory} {i : Fin 2} (h : (m i).len = 0) :
    Subsingleton (labels A m) :=
  ⟨fun f g => Subtype.ext (congrArg Subtype.val
    ((barSet.eq_zero_of_len_eq_zero (A := A) h ⟨f.1, f.2⟩).trans
      (barSet.eq_zero_of_len_eq_zero (A := A) h ⟨g.1, g.2⟩).symm))⟩

/-- The classifying spaces form a double Segal space. -/
theorem isNUpleSegal_bisimplicial : IsNUpleSegal (bisimplicial A) := fun i x => by
  let T : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0} :=
    (sliceFunctor i x).op ⋙ labelsFunctor A ⋙ MonCat.toCat
  refine isSegalSpace_nerve_of_isEquivalence T (fun _ => kanComplex_classify _) ?_ fun a b => ?_
  · have := subsingleton_labels A (m := (sliceFunctor i x).obj ⦋0⦌) (i := i) (by
      show ((if i = i then 𝟭 SimplexCategory else _).obj ⦋0⦌).len = 0
      rw [if_pos rfl]
      rfl)
    exact @isWeakEquivalence_of_isIso _ _ _ (isIso_toUnit_classify
      (Multiplicative (labels A ((sliceFunctor i x).obj ⦋0⦌))))
  · refine { faithful := ⟨fun {_ _} f g h => ?_⟩
             full := ⟨fun {_ _} f => ?_⟩
             essSurj := ⟨fun _ => ⟨PUnit.unit, ⟨Iso.refl _⟩⟩⟩ }
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
      exact (barSet_slice_existsUnique_glue A i x a b _ _).unique ⟨rfl, rfl⟩
        ⟨e₁.symm, e₂.symm⟩
    · obtain ⟨z, ⟨h₁, h₂⟩, -⟩ := barSet_slice_existsUnique_glue A i x a b f.1 f.2
      exact ⟨z, Prod.ext h₁ h₂⟩

/-- It is a double delooping. -/
theorem isKMonoidal_category : IsKMonoidal 2 0 (category A) :=
  isKMonoidal_extension (isNUpleSegal_bisimplicial A) (fun _ => kanComplex_classify _)
    fun x i h => by
      have := subsingleton_labels A (m := x) (i := i) (congrArg SimplexCategory.len h)
      exact isIso_toUnit_classify (Multiplicative (labels A x))

/-- The spaces of the double delooping have one point each. -/
theorem subsingleton_vertices (m : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Subsingleton (((category A).obj m) _⦋0⦌) :=
  ⟨fun _ _ => (nerveEquiv (C := SingleObj
    (Multiplicative (labels A ((initFunctor 2).obj m.unop))))).injective
    (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

/-- It is rigid: all cells of positive dimension are identities. -/
theorem hasAdjoints_category : HasAdjoints (category A) := fun j _ _ f => by
  have hs : ∀ a b, Subsingleton ((((category A).cells j).obj a).obj b _⦋0⦌) := fun a b =>
    subsingleton_vertices A _
  obtain ⟨x⟩ : Nonempty ((((category A).cells j _⦋0⦌) _⦋0⦌) _⦋0⦌) :=
    ⟨(Functor.const _).obj PUnit.unit⟩
  have hf : f = degenerateSimplex ((category A).cells j) 1 x := (hs _ _).elim _ _
  rw [hf]
  let C := (category A).cells j
  have hx : AdmitsAdjoints.IsAdjointPair C (degenerateSimplex C 1 x) (degenerateSimplex C 1 x) :=
    exists_simplex_edges_degenerateSimplex C x (unitCounitCell_degenerateSimplex x) 1 2 2 3
  exact ⟨⟨_, hx⟩, ⟨_, hx⟩⟩

/-- The groups of labellings of cells, pulled back along tubes by fluxes. -/
def boxes : Cellᵒᵖ ⥤ MonCat.{0} where
  obj J := MonCat.of (Multiplicative (labels A fun i => ⦋J.unop.len i.castSucc⦌))
  map {J K} f := MonCat.ofHom (AddMonoidHom.toMultiplicative (AddMonoidHom.mk'
    (fun β : labels A fun i => ⦋J.unop.len i.castSucc⦌ =>
      (⟨_, ((GroupExample.boxes A).map f ⟨β.1, β.2⟩).2⟩ :
        labels A fun i => ⦋K.unop.len i.castSucc⦌))
    fun β γ => Subtype.ext (funext fun P => funext fun Q => by
      change ∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • (β.1 + γ.1) q.lo q.hi =
        ∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • β.1 q.lo q.hi +
          ∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • γ.1 q.lo q.hi
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])))
  map_id J := MonCat.hom_ext (MonoidHom.ext fun β =>
    ConcreteCategory.congr_hom ((GroupExample.boxes A).map_id J) β)
  map_comp f g := MonCat.hom_ext (MonoidHom.ext fun β =>
    ConcreteCategory.congr_hom ((GroupExample.boxes A).map_comp f g) β)

/-- The labellings on the operators of cells are those of the double delooping. -/
def boxesIso : BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ boxes A ≅
    BoxCell.toIndex.op ⋙ (initFunctor 2).op ⋙ labelsFunctor A :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {J K} e => by
    exact MonCat.hom_ext (MonoidHom.ext fun β => Subtype.ext (funext fun P => funext fun Q =>
      GroupExample.sum_flux_tube_smul e.unop β P Q))

/-- The ribbon category of the loops of an abelian group. -/
def ribbon : RotatedPictureExtension where
  Y := category A
  isPresentation := ⟨(isKMonoidal_category A).1.1, (isKMonoidal_category A).2 1 rfl, category A,
    𝟙 _, isDwyerKanEquivalence_id_hom _, isKMonoidal_category A, hasAdjoints_category A⟩
  G := Picture.forget.op ⋙ boxes A ⋙ classify
  kanComplex _ := kanComplex_classify _
  comparison := coherentNat.ofNatTrans (Functor.whiskerRight (boxesIso A).hom classify)
  isWeakEquivalence_comparison J := by
    have : IsIso ((Functor.whiskerRight (boxesIso A).hom classify).app J) :=
      inferInstanceAs (IsIso (classify.map ((boxesIso A).hom.app J)))
    have h : coherentNat.component
        (coherentNat.ofNatTrans (Functor.whiskerRight (boxesIso A).hom classify)) J =
        (Functor.whiskerRight (boxesIso A).hom classify).app J := by
      let F := BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ boxes A ⋙ classify
      ext c x
      exact congrArg (fun f : F.obj J ⟶ F.obj J =>
        ((Functor.whiskerRight (boxesIso A).hom classify).app J).app c (f.app c x)) (F.map_id J)
    exact h ▸ @isWeakEquivalence_of_isIso _ _ _ this

end HigherFusion.LoopExample

end

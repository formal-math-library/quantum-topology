import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Calculus
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Reflection
import Mathlib.Data.Finsupp.Basic

/-!
# Free groups on the labellings of cells

The free abelian groups on the labellings of the gaps by integers are pulled back along pictures,
so they are values on framed pictures over their levels.  But they have too few values: the
expansion of a labelling into the labels of single cells is natural for the operators and not for
all pictures, as the reflected square shows.  So they are not a right Kan extension.

## Main definitions and results

* `HigherFusion.FreeLabels.levels`, `HigherFusion.FreeLabels.values`: the diagrams.
* `HigherFusion.FreeLabels.exists_ne_operators`: two families natural for the operators that
  agree on the identity and differ.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.FreeLabels

/-- The free abelian group on a set, as a set. -/
def freeType : Type ⥤ Type where
  obj S := S →₀ ℤ
  map f := TypeCat.ofHom (Finsupp.mapDomain f)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun _ => Finsupp.mapDomain_comp (f := f) (g := g)

/-- The labellings of the grids of the first two directions. -/
abbrev gridLabels : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type := (initFunctor 2).op ⋙ barSet 2 ℤ

/-- The levels: the free abelian groups on the labellings of grids. -/
abbrev levels : NUpleSimplicialSpace.{0} 3 := gridLabels ⋙ freeType ⋙ discrete

/-- The values on framed pictures: the free abelian groups on the labellings of cells. -/
abbrev values : FramedPictureCellᵒᵖ ⥤ Type := GroupExample.framedBoxes ℤ ⋙ freeType

/-- On operators the values are the levels. -/
def valuesIso : BoxCell.toFramed.op ⋙ values ⋙ discrete ≅ BoxCell.toIndex.op ⋙ levels :=
  Functor.isoWhiskerRight (GroupExample.boxesIso ℤ) (freeType ⋙ discrete)

variable {m m' : Fin 2 → SimplexCategory}

/-- The labelling of one cell of a grid by one. -/
def single (c : GridCell m) : (barSet 2 ℤ).obj (op m) :=
  (barSet.cellsEquiv ℤ m).symm (Pi.single c 1)

/-- The labelling by zero. -/
abbrev zero (m : Fin 2 → SimplexCategory) : (barSet 2 ℤ).obj (op m) :=
  barSet.zero ℤ m

/-- The difference of a labelling and zero. -/
def fromZero (β : (barSet 2 ℤ).obj (op m)) : (barSet 2 ℤ).obj (op m) →₀ ℤ :=
  Finsupp.single β 1 - Finsupp.single (zero m) 1

/-- The expansion of a labelling into the labels of single cells. -/
def expand (β : (barSet 2 ℤ).obj (op m)) : (barSet 2 ℤ).obj (op m) →₀ ℤ :=
  Finsupp.single (zero m) 1 + ∑ c, barSet.cellsEquiv ℤ m β c • fromZero (single c)

open scoped Classical in
/-- The difference from zero of the pullback of the label of one cell is that of the cell over
it. -/
theorem fromZero_map_single (θ : m ⟶ m') (c' : GridCell m') :
    fromZero ((barSet 2 ℤ).map θ.op (single c')) =
      ∑ c, if (∀ i, GridVertex.map θ c.low i ≤ (c' i).castSucc ∧
        (c' i).succ ≤ GridVertex.map θ c.high i) then fromZero (single c) else 0 := by
  set p : GridCell m → Prop := fun c => ∀ i, GridVertex.map θ c.low i ≤ (c' i).castSucc ∧
    (c' i).succ ≤ GridVertex.map θ c.high i
  have huniq : ∀ c d, p c → p d → c = d := fun c d hc hd => funext fun i => by
    have key : ∀ a b : GridCell m, p a → p b → (a i : ℕ) < b i → False := fun a b ha hb h => by
      have h1 : ((θ i).toOrderHom (a.high i) : ℕ) ≤ (θ i).toOrderHom (b.low i) :=
        (θ i).toOrderHom.monotone (Fin.le_def.2 h)
      have h2 := Fin.le_def.1 (ha i).2
      have h3 := Fin.le_def.1 (hb i).1
      simp only [GridVertex.map, Fin.val_succ, Fin.val_castSucc] at h1 h2 h3
      omega
    rcases lt_trichotomy (c i : ℕ) (d i) with h | h | h
    · exact (key c d hc hd h).elim
    · exact Fin.ext h
    · exact (key d c hd hc h).elim
  have hcells : ∀ c, barSet.cellsEquiv ℤ m ((barSet 2 ℤ).map θ.op (single c')) c =
      if p c then 1 else 0 := fun c => by
    change (single c').1 (GridVertex.map θ c.low) (GridVertex.map θ c.high) = _
    rw [barSet.apply_eq_sum, single, Equiv.apply_symm_apply, Finset.sum_pi_single']
    simp [p]
  by_cases h : ∃ c, p c
  · obtain ⟨c, hc⟩ := h
    rw [Finset.sum_eq_single c (fun d _ hd => if_neg fun h' => hd (huniq d c h' hc)) (by simp),
      if_pos hc]
    refine congrArg fromZero ((barSet.cellsEquiv ℤ m).injective (funext fun d => ?_))
    rw [hcells, single, Equiv.apply_symm_apply]
    rcases eq_or_ne d c with rfl | hd
    · simp [hc]
    · rw [Pi.single_eq_of_ne hd, if_neg fun h' => hd (huniq d c h' hc)]
  · push Not at h
    rw [Finset.sum_eq_zero fun c _ => if_neg (by simpa [p] using h c)]
    rw [show (barSet 2 ℤ).map θ.op (single c') = zero m from
      (barSet.cellsEquiv ℤ m).injective (funext fun c => (hcells c).trans (if_neg (h c))),
      fromZero, sub_self]

open scoped Classical in
/-- The expansion is natural. -/
theorem mapDomain_expand (θ : m ⟶ m') (β : (barSet 2 ℤ).obj (op m')) :
    Finsupp.mapDomain ((barSet 2 ℤ).map θ.op) (expand β) =
      expand ((barSet 2 ℤ).map θ.op β) := by
  have hz : (barSet 2 ℤ).map θ.op (zero m') = zero m := rfl
  have hd : ∀ c', Finsupp.mapDomain.addMonoidHom ((barSet 2 ℤ).map θ.op)
      (fromZero (single c')) = fromZero ((barSet 2 ℤ).map θ.op (single c')) := fun c' => by
    rw [fromZero, map_sub]
    simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    rfl
  rw [← Finsupp.mapDomain.addMonoidHom_apply, expand, map_add, map_sum]
  simp only [map_zsmul, hd, fromZero_map_single, Finset.smul_sum, smul_ite, smul_zero]
  rw [Finset.sum_comm, expand, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hz]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← Finset.sum_filter, ← Finset.sum_smul]
  refine congrArg (· • _) ?_
  exact (barSet.apply_eq_sum β (GridVertex.map θ c.low) (GridVertex.map θ c.high)).symm

/-- The expansion, as a natural transformation. -/
def expandHom : barSet 2 ℤ ⟶ barSet 2 ℤ ⋙ freeType where
  app _ := TypeCat.ofHom expand
  naturality _ _ e := ConcreteCategory.hom_ext _ _ fun _ => (mapDomain_expand e.unop _).symm

/-- A labelling as a generator, as a natural transformation. -/
def generatorHom : barSet 2 ℤ ⟶ barSet 2 ℤ ⋙ freeType where
  app _ := TypeCat.ofHom fun β => Finsupp.single β 1
  naturality _ _ e := ConcreteCategory.hom_ext _ _ fun _ =>
    (Finsupp.mapDomain_single (f := (barSet 2 ℤ).map e)).symm

/-- The labels of the gap of the square by one. -/
def squareLabel : GroupExample.Labels ℤ (square 0) :=
  single (m := fun i : Fin 2 => ⦋(square 0).len i.castSucc⦌) Reflection.gap

/-- Two families on the framed pictures into the square that are natural for the operators and
agree on the identity differ at the reflection. -/
theorem exists_ne_operators :
    ∃ θ θ' : BoxCell.toFramed.op ⋙ yoneda.obj (FramedPictureCell.mk (square 0)) ⟶
        BoxCell.toIndex.op ⋙ gridLabels ⋙ freeType,
      θ.app (op (show BoxCell from square 0)) (𝟙 _) =
        θ'.app (op (show BoxCell from square 0)) (𝟙 _) ∧ θ ≠ θ' := by
  let K := FramedPictureCell.mk (square 0)
  let pb : BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ BoxCell.toIndex.op ⋙ gridLabels :=
    Functor.whiskerLeft BoxCell.toFramed.op
      ((yonedaEquiv (F := GroupExample.framedBoxes ℤ)).symm squareLabel :
        yoneda.obj K ⟶ GroupExample.framedBoxes ℤ) ≫
      ((GroupExample.boxesIso ℤ).hom :
        BoxCell.toFramed.op ⋙ GroupExample.framedBoxes ℤ ⟶ BoxCell.toIndex.op ⋙ gridLabels)
  let θ : BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ BoxCell.toIndex.op ⋙ gridLabels ⋙ freeType :=
    pb ≫ Functor.whiskerLeft BoxCell.toIndex.op (Functor.whiskerLeft (initFunctor 2).op expandHom)
  let θ' : BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ BoxCell.toIndex.op ⋙ gridLabels ⋙ freeType :=
    pb ≫ Functor.whiskerLeft BoxCell.toIndex.op
      (Functor.whiskerLeft (initFunctor 2).op generatorHom)
  let J : BoxCellᵒᵖ := op (show BoxCell from square 0)
  have : Subsingleton (GridCell fun i : Fin 2 => ⦋(square 0).len i.castSucc⦌) :=
    ⟨fun c d => funext fun i => Fin.ext (by
      have h1 : (c i : ℕ) < squareLen i.castSucc := (c i).2
      have h2 : (d i : ℕ) < squareLen i.castSucc := (d i).2
      fin_cases i <;> simp [squareLen] at h1 h2 ⊢ <;> omega)⟩
  have hcell : ∀ β, expand (m := fun i : Fin 2 => ⦋(square 0).len i.castSucc⦌) β =
      Finsupp.single (zero _) 1 + β.1 Reflection.gap.lo Reflection.gap.hi • fromZero squareLabel :=
    fun β => congrArg (_ + ·) (Fintype.sum_subsingleton _ Reflection.gap)
  have hone : squareLabel.1 Reflection.gap.lo Reflection.gap.hi = 1 := by
    change barSet.cellsEquiv ℤ _ (single Reflection.gap) Reflection.gap = 1
    simp [single]
  have hid : pb.app J (𝟙 _) = squareLabel := by
    change (GroupExample.framedBoxes ℤ).map (𝟙 (op K)) squareLabel = squareLabel
    rw [(GroupExample.framedBoxes ℤ).map_id]
    rfl
  have hg : (pb.app J Reflection.picture).1 Reflection.gap.lo Reflection.gap.hi = -1 := by
    change ∑ q : (square 0).GapIndex,
      TubeMap.flux Reflection.picture.1.tube q Reflection.gap.lo Reflection.gap.hi •
        squareLabel.1 q.lo q.hi = -1
    rw [Fintype.sum_subsingleton _ Reflection.gap, Reflection.flux_picture, hone, neg_one_smul]
  have hne : zero (fun i : Fin 2 => ⦋(square 0).len i.castSucc⦌) ≠ squareLabel := fun h => by
    rw [← h] at hone
    exact zero_ne_one hone
  have hne' : zero (fun i : Fin 2 => ⦋(square 0).len i.castSucc⦌) ≠ pb.app J Reflection.picture :=
    fun h => by
      rw [← h] at hg
      exact absurd hg (by norm_num [zero, barSet.zero])
  refine ⟨θ, θ', ?_, fun h => ?_⟩
  · refine (congrArg expand hid).trans ((hcell _).trans ?_) |>.trans
      (congrArg (fun x => Finsupp.single x (1 : ℤ)) hid).symm
    rw [hone, one_smul]
    exact add_sub_cancel _ _
  · have h1 : expand (pb.app J Reflection.picture) =
        Finsupp.single (pb.app J Reflection.picture) 1 :=
      congrArg (fun t : BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ _ => t.app J Reflection.picture) h
    have h3 := (hcell _).symm.trans h1
    rw [hg] at h3
    have h2 := DFunLike.congr_fun h3 (zero _)
    simp [fromZero, Finsupp.single_eq_of_ne hne] at h2
    exact absurd (h2.trans (Finsupp.single_eq_of_ne hne')) two_ne_zero

end HigherFusion.FreeLabels

end

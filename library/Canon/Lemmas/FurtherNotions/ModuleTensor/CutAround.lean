import Canon.Lemmas.InfinityCat.BarContraction.Decalage
import Canon.Lemmas.FurtherNotions.ModuleTensor.Swap

/-!
# A further last vertex among the steps of an interval

The steps of an interval form a set with two marked points: along a map the steps before its image
go to one of them and those after it to the other.  A further last vertex adds a further step, and
this is a point split off from the marked one that takes the steps after the image.  So leaving the
vertex out sends the point back, and keeping it alone sends all steps to the other marked point.

## Main definitions and results

* `FurtherNotions.MarkedFin.cutAround`: the steps as sets with two marked points.
* `FurtherNotions.MarkedFin.addMarked_cutAround`: adding a last vertex splits off a point.
* `FurtherNotions.MarkedFin.skipMarked_cutAround`: leaving it out sends the point back.
* `FurtherNotions.MarkedFin.lastVertex_cutAround`: keeping it alone forgets the steps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

namespace MarkedFin

open InfinityCat.MarkedFin

section

variable {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) (i : Fin (cut.obj x).card)

/-- The number of a step is the number of its cell. -/
theorem val_cellEquiv_symm (X : DeltaN.{u} 1) (i : Fin (DeltaN.numCells X.shape)) :
    ((DeltaN.cellEquiv X.shape).symm i 0 : ℕ) = i := by
  rw [← DeltaN.cellEquiv_one, Equiv.apply_symm_apply]

variable {f i}

/-- A step between the images of the ends of a step goes to it. -/
theorem cut_map_eq_elem {j : Fin (cut.obj y).card} (d : Fin (y.unop.shape 0).len)
    (hd : (d : ℕ) = j) (h₁ : ((f.unop 0).toOrderHom d.castSucc : ℕ) ≤ i)
    (h₂ : (i : ℕ) < (f.unop 0).toOrderHom d.succ) : cut.map f i = .elem j := by
  have hv := val_cellEquiv_symm x.unop i
  have h : DeltaN.cutCell f.unop ((DeltaN.cellEquiv x.unop.shape).symm i) =
      some ((DeltaN.cellEquiv y.unop.shape).symm j) :=
    (DeltaN.cutCell_eq_some_iff _ _ _).2 fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      obtain rfl : d = (DeltaN.cellEquiv y.unop.shape).symm j 0 :=
        Fin.ext (hd.trans (val_cellEquiv_symm _ _).symm)
      exact ⟨Fin.le_def.2 (h₁.trans hv.ge), Fin.le_def.2 (Nat.succ_le_of_lt (hv.trans_lt h₂))⟩
  change cutPos f.unop _ = _
  rw [cutPos, h]
  exact congrArg MarkedPos.elem (Equiv.apply_symm_apply _ j)

/-- A step after the image goes to the marked point. -/
theorem cut_map_eq_marked (h : ((f.unop 0).toOrderHom (Fin.last _) : ℕ) ≤ i) :
    cut.map f i = .marked () := by
  have hv := val_cellEquiv_symm x.unop i
  have hc : DeltaN.cutCell f.unop ((DeltaN.cellEquiv x.unop.shape).symm i) = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_
    have h₁ := (Fin.le_def.1 ((lt_of_cutCell_eq_some f.unop hd).2.trans
      ((f.unop 0).toOrderHom.monotone (Fin.le_last _)))).trans h
    rw [Fin.val_succ, hv] at h₁
    omega
  change cutPos f.unop _ = _
  rw [cutPos, hc]
  exact if_pos (Fin.le_def.2 (h.trans hv.ge))

/-- A step before the image goes to the base point. -/
theorem cut_map_eq_base (h : (i : ℕ) < (f.unop 0).toOrderHom 0) : cut.map f i = .base := by
  have hv := val_cellEquiv_symm x.unop i
  have hc : DeltaN.cutCell f.unop ((DeltaN.cellEquiv x.unop.shape).symm i) = none := by
    refine Option.eq_none_iff_forall_ne_some.2 fun d hd => ?_
    have h₁ := Fin.le_def.1 (((f.unop 0).toOrderHom.monotone (Fin.zero_le _)).trans
      (lt_of_cutCell_eq_some f.unop hd).1)
    rw [Fin.val_castSucc, hv] at h₁
    omega
  change cutPos f.unop _ = _
  rw [cutPos, hc]
  refine if_neg fun h' => ?_
  have h₁ := Fin.le_def.1 (((f.unop 0).toOrderHom.monotone (Fin.zero_le _)).trans h')
  rw [Fin.val_castSucc, hv] at h₁
  omega

variable (f i)

/-- A step lies before the image, after it or in the image of a step. -/
theorem cut_map_cases :
    ((i : ℕ) < (f.unop 0).toOrderHom 0 ∧ cut.map f i = .base) ∨
      (((f.unop 0).toOrderHom (Fin.last _) : ℕ) ≤ i ∧ cut.map f i = .marked ()) ∨
      ∃ (d : Fin (y.unop.shape 0).len) (j : Fin (cut.obj y).card), (d : ℕ) = j ∧
        ((f.unop 0).toOrderHom d.castSucc : ℕ) ≤ i ∧ (i : ℕ) < (f.unop 0).toOrderHom d.succ ∧
          cut.map f i = .elem j := by
  have hv := val_cellEquiv_symm x.unop i
  cases hc : DeltaN.cutCell f.unop ((DeltaN.cellEquiv x.unop.shape).symm i) with
  | some d =>
    obtain ⟨h₁, h₂⟩ := lt_of_cutCell_eq_some f.unop hc
    rw [Fin.le_def, Fin.val_castSucc, hv] at h₁
    rw [Fin.le_def, Fin.val_succ, hv] at h₂
    exact .inr (.inr ⟨d 0, DeltaN.cellEquiv _ d, (DeltaN.cellEquiv_one _ _).symm, h₁, h₂,
      cut_map_eq_elem (d 0) (DeltaN.cellEquiv_one _ _).symm h₁ h₂⟩)
  | none =>
    rcases le_of_cutCell_eq_none f.unop hc with h | h
    · rw [Fin.le_def, Fin.val_succ, hv] at h
      exact .inl ⟨h, cut_map_eq_base h⟩
    · rw [Fin.le_def, Fin.val_castSucc, hv] at h
      exact .inr (.inl ⟨h, cut_map_eq_marked h⟩)

end

/-- With a further last vertex, the steps after the image and the last step go to the last one. -/
theorem cut_map_addMarked {x y : (DeltaN.{u} 1)ᵒᵖ} (f : x ⟶ y) (i : Fin ((cut.obj x).card + 1)) :
    cut.map (DeltaN.addMarked.op.map f) i =
      Option.map Sum.inr (MarkedPos.keepMap (cut.map f) i) := by
  have hs (k : Fin ((y.unop.shape 0).len + 1)) :
      ((DeltaN.addMarked.map f.unop 0).toOrderHom k.castSucc : ℕ) = (f.unop 0).toOrderHom k :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f.unop 0) k)
  have hl : ((DeltaN.addMarked.map f.unop 0).toOrderHom (Fin.last _) : ℕ) =
      (x.unop.shape 0).len + 1 :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f.unop 0))
  have hc (z : (DeltaN.{u} 1)ᵒᵖ) : (cut.obj z).card = (z.unop.shape 0).len :=
    Fin.prod_univ_one fun k => (z.unop.shape k).len
  -- the last step of the source
  have key {i : Fin ((cut.obj x).card + 1)}
      (h : ((f.unop 0).toOrderHom (Fin.last _) : ℕ) ≤ i) :
      cut.map (DeltaN.addMarked.op.map f) i =
        (.elem (Fin.last (cut.obj y).card) : MarkedPos Unit ((cut.obj y).card + 1)) :=
    cut_map_eq_elem (y := DeltaN.addMarked.op.obj y) (j := Fin.last (cut.obj y).card)
      (Fin.last (y.unop.shape 0).len) (hc y).symm ((hs (Fin.last _)).trans_le h)
      (Nat.lt_of_lt_of_eq (i.isLt.trans_eq (congrArg (· + 1) (hc x))) hl.symm)
  induction i using Fin.lastCases with
  | last =>
    rw [MarkedPos.keepMap, Fin.lastCases_last]
    exact key ((Fin.is_le _).trans_eq (hc x).symm)
  | cast i =>
    rw [MarkedPos.keepMap, Fin.lastCases_castSucc]
    rcases cut_map_cases f i with ⟨h, e⟩ | ⟨h, e⟩ | ⟨d, j, hd, h₁, h₂, e⟩
    · rw [e]
      exact cut_map_eq_base (h.trans_eq (hs 0).symm)
    · rw [e]
      exact key h
    · rw [e]
      exact cut_map_eq_elem (y := DeltaN.addMarked.op.obj y) (j := j.castSucc) d.castSucc hd
        ((hs d.castSucc).trans_le h₁) (h₂.trans_eq (hs d.succ).symm)

/-- The steps of an interval with two marked points: along a map those before its image go to the
second one and those after it to the first one. -/
abbrev cutAround : (DeltaN.{u} 1)ᵒᵖ ⥤ MarkedFin.{u} (Fin 2) :=
  cut ⋙ markBase ⋙ relabel NMarked.otherPoint

/-- Adding a last vertex is adding an ordinary point from the first marked one. -/
theorem addMarked_cutAround :
    DeltaN.addMarked.{u}.op ⋙ cutAround = cutAround ⋙ promote ⋙ asSecond := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq (funext
    fun (i : Fin ((cut.obj x).card + 1)) => ?_)
  change ((MarkedPos.markBase (cut.map (DeltaN.addMarked.op.map f) i)).relabel NMarked.otherPoint :
      MarkedPos (Fin 2) ((cut.obj y).card + 1)) =
    (MarkedPos.promoteMap (fun k => (MarkedPos.markBase (cut.map f k)).relabel NMarked.otherPoint)
      i).relabel asSecondIndex
  rw [cut_map_addMarked]
  induction i using Fin.lastCases with
  | last =>
    rw [MarkedPos.keepMap, MarkedPos.promoteMap, Fin.lastCases_last, Fin.lastCases_last]
    rfl
  | cast i =>
    rw [MarkedPos.keepMap, MarkedPos.promoteMap, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    rcases cut.map f i with _ | a | k <;> rfl

/-- Leaving out the added vertex sends the added point back to the first marked one. -/
theorem skipMarked_cutAround :
    nerveHomotopy (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _) ≫
        nerveMap cutAround =
      nerveMap cutAround ▷ Δ[1] ≫ nerveHomotopy promotedToFirst := by
  refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_
    (nerveMap_whiskerRight_nerveHomotopy _ _).symm)
  refine nerveHomotopy_congr addMarked_cutAround rfl fun x => heq_of_eq (funext
    fun (i : Fin ((cut.obj x).card + 1)) => ?_)
  change (MarkedPos.markBase (cut.map ((NatTrans.op DeltaN.skipMarked.{u} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x) i)).relabel NMarked.otherPoint =
    MarkedPos.lastToFirst (cut.obj x).card i
  have hs (k : Fin ((x.unop.shape 0).len + 1)) :
      (((DeltaN.skipMarked.{u}.app x.unop) 0).toOrderHom k : ℕ) = k :=
    congrArg Fin.val (Fin.succAbove_last_apply k)
  have hc : (cut.obj x).card = (x.unop.shape 0).len :=
    Fin.prod_univ_one fun k => (x.unop.shape k).len
  induction i using Fin.lastCases with
  | last =>
    rw [MarkedPos.lastToFirst, Fin.lastCases_last]
    refine congrArg (fun z : MarkedPos Unit (cut.obj x).card =>
      (MarkedPos.markBase z).relabel NMarked.otherPoint)
      (cut_map_eq_marked (x := DeltaN.addMarked.op.obj x) (i := Fin.last (cut.obj x).card) ?_)
    exact ((hs (Fin.last _)).trans hc.symm).le
  | cast i =>
    rw [MarkedPos.lastToFirst, Fin.lastCases_castSucc]
    refine congrArg (fun z : MarkedPos Unit (cut.obj x).card =>
      (MarkedPos.markBase z).relabel NMarked.otherPoint)
      (cut_map_eq_elem (x := DeltaN.addMarked.op.obj x) (i := i.castSucc) (i.cast hc) rfl ?_ ?_)
    · exact (hs _).le
    · exact (Nat.lt_succ_self (i : ℕ)).trans_eq (hs (i.cast hc).succ).symm

/-- The added points and all others go to the marked point. -/
def absorbAround : cutAround.{u} ⋙ promote ⟶
    (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (of 0) :=
  absorb _ fun {x y} f i => by
    change Fin ((cut.obj x).card + 1) at i
    change MarkedPos.promoteMap (fun k => (MarkedPos.markBase (cut.map f k)).relabel
      NMarked.otherPoint) i ≠ MarkedPos.base
    induction i using Fin.lastCases with
    | last =>
      rw [MarkedPos.promoteMap, Fin.lastCases_last]
      exact Option.some_ne_none _
    | cast i =>
      rw [MarkedPos.promoteMap, Fin.lastCases_castSucc]
      rcases cut.map f i with _ | a | k <;> exact Option.some_ne_none _

/-- Keeping only the added vertex sends all steps to the second marked point. -/
theorem lastVertex_cutAround :
    nerveHomotopy DeltaN.lastVertex.{u} ≫ nerveMap cutAround =
      nerveHomotopy absorbAround ≫ nerveMap asSecond := by
  refine (nerveHomotopy_whiskerRight _ _).trans (Eq.trans ?_
    (nerveHomotopy_whiskerRight _ _).symm)
  refine nerveHomotopy_congr addMarked_cutAround ?_ fun x => heq_of_eq (funext
    fun (i : Fin ((cut.obj x).card + 1)) => ?_)
  · refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq ?_
    exact funext fun i => i.elim0
  · refine congrArg (fun z : MarkedPos Unit 0 => (MarkedPos.markBase z).relabel NMarked.otherPoint)
      (cut_map_eq_base (x := DeltaN.addMarked.op.obj x) (y := DeltaN.opPoint) (i := i) ?_)
    exact i.isLt.trans_eq (congrArg (· + 1) (Fin.prod_univ_one fun k => (x.unop.shape k).len))

/-- After merging the points all of them go to the marked point. -/
def absorbMerged : cutAround.{u} ⋙ relabel NMarked.keepBoth ⟶
    (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (of 0) :=
  absorb _ fun {x y} f i => by
    change ((MarkedPos.markBase (cut.map f i)).relabel NMarked.otherPoint).relabel
      NMarked.keepBoth ≠ MarkedPos.base
    rcases cut.map f i with _ | a | k <;> exact Option.some_ne_none _

/-- The homotopy of `absorbMerged` is that of all steps going to the marked point. -/
theorem nerveHomotopy_absorbMerged : nerveHomotopy absorbMerged.{u} = NMarked.absorbSteps :=
  nerveHomotopy_congr (congrArg (fun F => cut ⋙ markBase ⋙ F)
    (relabel_comp NMarked.otherPoint NMarked.keepBoth NMarked.keepBoth fun _ => rfl)) rfl
    fun _ => HEq.rfl

/-- Merging the added point into the marked one and sending all points there is sending all
points there. -/
theorem mergePromoted_absorbMerged :
    Functor.whiskerLeft cutAround.{u} mergePromoted ≫ absorbMerged = absorbAround := by
  refine NatTrans.ext (funext fun x => funext fun (i : Fin ((cut.obj x).card + 1)) => ?_)
  change (MarkedPos.sendLast (n := (cut.obj x).card) (.marked ()) i).bind
    (fun _ => (MarkedPos.marked () : MarkedPos Unit 0)) = MarkedPos.marked ()
  induction i using Fin.lastCases with
  | last => rw [MarkedPos.sendLast, Fin.lastCases_last]; rfl
  | cast i => rw [MarkedPos.sendLast, Fin.lastCases_castSucc]; rfl

end MarkedFin

end FurtherNotions

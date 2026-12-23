import Canon.Lemmas.HigherCat.OrderedBar
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SlabFlux
import Canon.Lemmas.HigherFusion.Ribbon.TerminalTarget
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# A flagged ribbon category

For an abelian group `A` put one labelling of the gaps by elements of `A` at every interval of
heights, any two labellings being joined by exactly one arrow.  Pictures pull these back by the
fluxes refined by intervals of heights.  This is a ribbon category with completion the point, and
it is not complete when `A` has two elements.

## Main definitions and results

* `HigherFusion.FlaggedExample.category`: the chaotic category on the labellings, delooped twice.
* `HigherFusion.FlaggedExample.ribbon`: the ribbon category.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat Limits NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.FlaggedExample

/-- Functors into a codiscrete category with the same objects are equal. -/
theorem functor_ext_of_codiscrete {C S : Type*} [Category C] {F G : C ⥤ Codiscrete S}
    (h : ∀ x, (F.obj x).as = (G.obj x).as) : F = G :=
  CategoryTheory.Functor.ext (fun x => congrArg Codiscrete.mk (h x))
    fun _ _ _ => Subsingleton.elim (α := Unit) _ _

variable (A : Type) [AddCommGroup A]

/-- The sequences of labellings, with the operators acting termwise and on the index. -/
def flagSet : ((Fin 2 → SimplexCategory) × SimplexCategory)ᵒᵖ ⥤ Type where
  obj y := ComposableArrows (Codiscrete ((barSet 2 A).obj (op y.unop.1))) y.unop.2.len
  map f := TypeCat.ofHom fun c => (SimplexCategory.toCat.map f.unop.2).toFunctor ⋙ c ⋙
    Codiscrete.functorOfFun fun β => (barSet 2 A).map f.unop.1.op β
  map_id y := by
    ext c
    exact functor_ext_of_codiscrete fun t => by
      show (barSet 2 A).map (𝟙 _) (c.obj t).as = (c.obj t).as
      simp
  map_comp f g := by
    ext c
    exact functor_ext_of_codiscrete fun t => by
      show (barSet 2 A).map (g.unop.1 ≫ f.unop.1).op _ =
        (barSet 2 A).map g.unop.1.op ((barSet 2 A).map f.unop.1.op _)
      rw [op_comp, CategoryTheory.Functor.map_comp_apply]
      rfl

/-- The chaotic category on the labellings, delooped twice. -/
def category : NUpleSimplicialSpace.{0} 3 :=
  (splitLast 2).op ⋙ flagSet A ⋙ discrete

/-- Without cells in one of the first directions there is one sequence of labellings. -/
theorem subsingleton_flagSet {m : Fin 2 → SimplexCategory} {i : Fin 2} (h : (m i).len = 0)
    (n : SimplexCategory) : Subsingleton ((flagSet A).obj (op (m, n))) :=
  ⟨fun _ _ => functor_ext_of_codiscrete fun _ =>
    (barSet.eq_zero_of_len_eq_zero h _).trans (barSet.eq_zero_of_len_eq_zero h _).symm⟩

/-- The sequence of zero labellings. -/
def zeroFlags (y : ((Fin 2 → SimplexCategory) × SimplexCategory)ᵒᵖ) : (flagSet A).obj y :=
  (Functor.const _).obj ⟨barSet.zero A _⟩

/-- A slice in the last direction is the nerve of a codiscrete category. -/
theorem category_slice_last (x : Fin 3 → SimplexCategory) :
    (category A).slice (Fin.last 2) x =
      nerve (Codiscrete ((barSet 2 A).obj (op ((initFunctor 2).obj x)))) ⋙ discrete := by
  have e₁ : sliceFunctor (Fin.last 2) x ⋙ splitLast 2 =
      ((Functor.const SimplexCategory).obj ((initFunctor 2).obj x)).prod'
        (𝟭 SimplexCategory) := by
    show (sliceFunctor (Fin.last 2) x ⋙ initFunctor 2).prod'
      (sliceFunctor (Fin.last 2) x ⋙ Pi.eval _ (Fin.last 2)) = _
    rw [sliceFunctor_last_comp_initFunctor, sliceFunctor_last_comp_eval]
  have e₂ : (((Functor.const SimplexCategory).obj ((initFunctor 2).obj x)).prod'
      (𝟭 SimplexCategory)).op ⋙ flagSet A =
        nerve (Codiscrete ((barSet 2 A).obj (op ((initFunctor 2).obj x)))) := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun l l' g => ?_
    show _ = 𝟙 _ ≫ (nerve (Codiscrete ((barSet 2 A).obj (op ((initFunctor 2).obj x))))).map g ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    ext c
    exact functor_ext_of_codiscrete fun t => by
      show (barSet 2 A).map (𝟙 _) (c.obj _).as = (c.obj _).as
      simp
  show ((sliceFunctor (Fin.last 2) x ⋙ splitLast 2).op ⋙ flagSet A) ⋙ discrete = _
  rw [e₁, e₂]

/-- In the first directions sequences of labellings glue term by term. -/
theorem flagSet_slice_isStrictSegal (i : Fin 2) (m : Fin 2 → SimplexCategory)
    (n : SimplexCategory) :
    SSet.IsStrictSegal (((sliceFunctor i m).prod' ((Functor.const SimplexCategory).obj n)).op ⋙
      flagSet A : SSet.{0}) := by
  rw [isStrictSegal_iff_forall_isPullback]
  intro a b
  rw [isPullback_glue_iff]
  intro y z _
  choose g hg using fun t => (barSet_slice_existsUnique_glue A i m a b (y.obj t).as
    (z.obj t).as).exists
  refine ⟨Codiscrete.functor g, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · exact functor_ext_of_codiscrete fun t => (hg t).1
  · exact functor_ext_of_codiscrete fun t => (hg t).2
  · exact functor_ext_of_codiscrete fun t =>
      (barSet_slice_existsUnique_glue A i m a b (y.obj t).as (z.obj t).as).unique
        ⟨congrArg (fun c : ComposableArrows _ _ => (c.obj t).as) hx'.1,
          congrArg (fun c : ComposableArrows _ _ => (c.obj t).as) hx'.2⟩ (hg t)

/-- It is a triple Segal space. -/
theorem isNFoldSegal_category : IsNFoldSegal (category A) := by
  refine ⟨fun i x => ?_, fun i x => ?_⟩ <;> induction i using Fin.lastCases
  · rw [category_slice_last]
    exact isSegalSpace_comp_discrete_of_isStrictSegal _
  · rename_i i
    have e : sliceFunctor i.castSucc x ⋙ splitLast 2 =
        (sliceFunctor i ((initFunctor 2).obj x)).prod'
          ((Functor.const SimplexCategory).obj (x (Fin.last 2))) := by
      show (sliceFunctor i.castSucc x ⋙ initFunctor 2).prod'
        (sliceFunctor i.castSucc x ⋙ Pi.eval _ (Fin.last 2)) = _
      rw [sliceFunctor_castSucc_comp_initFunctor, sliceFunctor_castSucc_comp_eval]
    show IsSegalSpace (((sliceFunctor i.castSucc x ⋙ splitLast 2).op ⋙ flagSet A) ⋙ discrete)
    rw [e]
    have := flagSet_slice_isStrictSegal A i ((initFunctor 2).obj x) (x (Fin.last 2))
    exact isSegalSpace_comp_discrete_of_isStrictSegal _
  · exact isEssentiallyConstant_freeze_last _ x
  · rename_i i
    intro y
    have := fun z => subsingleton_flagSet A (i := i)
      (m := (initFunctor 2).obj ((freezeFunctor i.castSucc x).obj z))
      (freezeFunctor_len_self i.castSucc x z) ((freezeFunctor i.castSucc x).obj z (Fin.last 2))
    exact (isWeakEquivalence_discrete_map_iff _).2
      ⟨fun a b _ => (this _).elim a b, fun b => ⟨zeroFlags A _, (this _).elim _ b⟩⟩

/-- It is connected in the delooping directions. -/
theorem isJConnected_category : IsJConnected 1 (category A) := fun i hi k => by
  obtain rfl : i = (1 : Fin 2).castSucc := Fin.ext hi
  have := subsingleton_flagSet A (i := 1)
    (m := (initFunctor 2).obj ((freezeFunctor (1 : Fin 2).castSucc fun _ => ⦋1⦌).obj k))
    (freezeFunctor_len_self (1 : Fin 2).castSucc (fun _ => ⦋1⦌) k)
    ((freezeFunctor (1 : Fin 2).castSucc fun _ => ⦋1⦌).obj k (Fin.last 2))
  exact (isWeakEquivalence_toUnit_discrete_iff _).2
    ⟨{ default := zeroFlags A _, uniq := fun _ => this.elim _ _ }⟩

/-- It is not complete in the last direction: different labellings are isomorphic. -/
theorem not_satisfiesCSS_category [Nontrivial A] : ¬ SatisfiesCSS (category A) (Fin.last 2) := by
  intro h
  have h' := h fun _ => ⦋1⦌
  rw [category_slice_last, isCompleteSegalSpace_nerve_comp_discrete_iff] at h'
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have hm : (initFunctor 2).obj (zeroAfter (Fin.last 2) fun _ => ⦋1⦌) = fun _ => ⦋1⦌ :=
    funext fun i => if_neg (not_lt.2 i.castSucc.le_last)
  rw [hm] at h'
  obtain ⟨e, -⟩ := h' ⟨barSet.ofCube A 0⟩ ⟨barSet.ofCube A a⟩ (Codiscrete.iso _ _).hom
    inferInstance
  exact ha ((barSet.cubeEquiv (k := 2) A).symm.injective (congrArg Codiscrete.as e)).symm

/-! ### The completion -/

/-- The map to the point is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_to_point {T : NUpleSimplicialSpace.{0} 3} (f : category A ⟶ T)
    (hT : ∀ K, Nonempty (IsTerminal (T.obj K))) : IsDwyerKanEquivalence f := by
  have : Nonempty (((splitLast 2).op ⋙ flagSet A).obj (op (zeroIndex 3))) := ⟨zeroFlags A _⟩
  refine isDwyerKanEquivalence_to_points_of_iso_discrete (D := (splitLast 2).op ⋙ flagSet A)
    (fun K => subsingleton_flagSet A (i := 0) rfl _) (Iso.refl _) f hT fun X S e g hS => ?_
  have : Nonempty ((behindOne ((splitLast 2).op ⋙ flagSet A)).obj (op (zeroIndex 2))) :=
    ⟨zeroFlags A _⟩
  refine isDwyerKanEquivalence_to_points_of_iso_discrete
    (fun K => subsingleton_flagSet A (i := 1) rfl _) e g hS fun X' S' e' g' hS' => ?_
  have : Nonempty ((behindOne (behindOne ((splitLast 2).op ⋙ flagSet A))).obj
      (op (zeroIndex 1))) := ⟨zeroFlags A _⟩
  -- the levels behind two `1` have the same grid at every last index
  let grid : SimplexCategory → Fin 2 → SimplexCategory := fun a =>
    ((splitLast 2).obj ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌,
      (consFunctor 0).obj (a, zeroIndex 0))))).1
  let move : ∀ {a b : SimplexCategory}, (a ⟶ b) → (grid a ⟶ grid b) := fun {a b} θ =>
    ((splitLast 2).map ((consFunctor 2).map ((𝟙 ⦋1⦌, (consFunctor 1).map ((𝟙 ⦋1⦌,
      (consFunctor 0).map ((θ, 𝟙 _) : ((a, zeroIndex 0) :
        SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (b, zeroIndex 0))) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, _))) :
      ((⦋1⦌, _) : SimplexCategory × (Fin 2 → SimplexCategory)) ⟶ (⦋1⦌, _)))).1
  let σ := SimplexCategory.const ⦋1⦌ ⦋0⦌ 0
  have hk : ∀ u : ⦋0⦌ ⟶ ⦋1⦌, move u ≫ move σ = 𝟙 _ ∧ move σ ≫ move u = 𝟙 _ := fun u => by
    constructor <;> funext i <;> fin_cases i <;> rfl
  have back : ∀ (u : ⦋0⦌ ⟶ ⦋1⦌) (β : (barSet 2 A).obj (op (grid ⦋0⦌))),
      (barSet 2 A).map (move u).op ((barSet 2 A).map (move σ).op β) = β := fun u β => by
    rw [← Functor.map_comp_apply, ← op_comp, (hk u).1, op_id, Functor.map_id_apply]
  have forth : ∀ (u : ⦋0⦌ ⟶ ⦋1⦌) (β : (barSet 2 A).obj (op (grid ⦋1⦌))),
      (barSet 2 A).map (move σ).op ((barSet 2 A).map (move u).op β) = β := fun u β => by
    rw [← Functor.map_comp_apply, ← op_comp, (hk u).2, op_id, Functor.map_id_apply]
  refine isDwyerKanEquivalence_to_points_one ⟨fun c c' h => ?_, fun d => ?_⟩ e' g' hS'
  · refine functor_ext_of_codiscrete fun t => ?_
    fin_cases t
    · exact (forth _ _).symm.trans
        ((congrArg (fun q => (barSet 2 A).map (move σ).op ((Prod.fst q).obj 0).as) h).trans
          (forth _ _))
    · exact (forth _ _).symm.trans
        ((congrArg (fun q => (barSet 2 A).map (move σ).op ((Prod.snd q).obj 0).as) h).trans
          (forth _ _))
  · refine ⟨Codiscrete.functor fun t => (barSet 2 A).map (move σ).op
      (if t = 0 then (d.1.obj 0).as else (d.2.obj 0).as), Prod.ext ?_ ?_⟩ <;>
      refine functor_ext_of_codiscrete fun t => ?_ <;>
      obtain rfl : t = 0 := Fin.ext (Nat.lt_one_iff.1 t.2) <;>
      exact back _ _

/-! ### The ribbon category -/

variable {A}

/-- The pull-back of a sequence of labellings along a tube, at an interval of heights. -/
def pullAt {J K : Cell} (f : TubeMap J K)
    (φ : Fin (K.len 2 + 1) → (GroupExample.boxes A).obj (op K))
    (j : Fin (J.len 2 + 1)) : (GroupExample.boxes A).obj (op J) :=
  ⟨fun P Q => ∑ k, ∑ q : K.GapIndex, f.slabFlux j k q P Q • (φ k).1 q.lo q.hi,
    fun P Q ⟨i, hi⟩ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun q _ => by
      rw [f.slabFlux_eq_zero j k q P Q i hi, zero_smul],
    fun i P Q y hP hQ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by
        rw [← add_smul, ← f.slabFlux_split j k q P Q i y hP hQ]⟩

/-- An operator pulls back along the maps of the intervals. -/
theorem pullAt_tube {J K : Cell} (e : CellOperator J K)
    (φ : Fin (K.len 2 + 1) → (GroupExample.boxes A).obj (op K)) (j : Fin (J.len 2 + 1))
    (P Q : J.GridPoint) :
    (pullAt e.tube φ j).1 P Q =
      (φ (e.1.2 2 j)).1 (fun i => e.1.2 i.castSucc (P i)) (fun i => e.1.2 i.castSucc (Q i)) := by
  classical
  refine Eq.trans ?_ (GroupExample.sum_flux_tube_smul e (φ (e.1.2 2 j)) P Q)
  refine (Finset.sum_eq_single (e.1.2 2 j) (fun k _ hk => Finset.sum_eq_zero fun q _ => ?_)
    fun h => (h (Finset.mem_univ _)).elim).trans (Finset.sum_congr rfl fun q _ => ?_)
  · rw [CellOperator.slabFlux_tube, if_neg fun h => hk h.1, zero_smul]
  · rw [CellOperator.slabFlux_tube, CellOperator.flux_tube]
    exact congrArg (· • _) (if_congr (and_iff_right rfl) rfl rfl)

variable (A)

/-- The sequences of labellings on cells, pulled back along tubes. -/
def flags : Cellᵒᵖ ⥤ Type where
  obj J := ComposableArrows (Codiscrete ((GroupExample.boxes A).obj J)) (J.unop.len 2)
  map f := TypeCat.ofHom fun c => Codiscrete.functor (pullAt f.unop fun k => (c.obj k).as)
  map_id J := by
    ext c
    refine functor_ext_of_codiscrete fun j => Subtype.ext (funext fun P => funext fun Q => ?_)
    change (pullAt (𝟙 J.unop) (fun k => (c.obj k).as) j).1 P Q = (c.obj j).as.1 P Q
    have ht : CellOperator.tube (J := J.unop) (K := J.unop)
        (𝟙 (show BoxCell from J.unop)) = 𝟙 J.unop :=
      congrArg Picture.tube (CellOperator.picture_id (show BoxCell from J.unop))
    rw [← ht, pullAt_tube]
    rfl
  map_comp {J K N} f g := by
    ext c
    refine functor_ext_of_codiscrete fun j => Subtype.ext (funext fun P => funext fun Q => ?_)
    change ∑ l, ∑ r, TubeMap.slabFlux (TubeMap.comp g.unop f.unop) j l r P Q •
        (c.obj l).as.1 r.lo r.hi =
      ∑ k : Fin (K.unop.len 2 + 1), ∑ q : K.unop.GapIndex, TubeMap.slabFlux g.unop j k q P Q •
        ∑ l, ∑ r, TubeMap.slabFlux f.unop k l r q.lo q.hi • (c.obj l).as.1 r.lo r.hi
    simp only [TubeMap.slabFlux_comp, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact ((Finset.sum_congr rfl fun l _ => Finset.sum_comm_cycle).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun k _ => Finset.sum_comm_cycle)

/-- On the operators of cells the sequences are those of the chaotic category. -/
def flagsIso : BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ flags A ≅
    BoxCell.toIndex.op ⋙ (splitLast 2).op ⋙ flagSet A :=
  NatIso.ofComponents (fun J => Iso.refl _) fun {J K} e => by
    exact ConcreteCategory.hom_ext _ _ fun c => functor_ext_of_codiscrete fun j =>
      Subtype.ext (funext fun P => funext fun Q => pullAt_tube e.unop (fun k => (c.obj k).as) j P Q)

/-- The flagged ribbon category. -/
def ribbon : RotatedPictureExtension where
  Y := category A
  isPresentation := by
    let T := GroupExample.category PUnit.{1}
    have hT : ∀ K, Nonempty (IsTerminal (T.obj K)) := fun K => by
      have : Unique ((barSet 2 PUnit.{1}).obj ((initFunctor 2).op.obj K)) :=
        { default := barSet.zero _ _
          uniq := fun a => Subtype.ext (funext fun P => funext fun Q => Subsingleton.elim _ _) }
      exact ⟨IsTerminal.ofUniqueHom (fun _ => discreteHomEquiv.symm fun _ => this.default)
        fun _ _ => discreteHomEquiv.injective
          (funext fun _ => (this.uniq _).trans (this.uniq _).symm)⟩
    exact ⟨isNFoldSegal_category A, isJConnected_category A, T,
      { app := fun K => (hT K).some.from _
        naturality := fun K L g => (hT L).some.hom_ext _ _ },
      isDwyerKanEquivalence_to_point A _ hT, GroupExample.isKMonoidal_category _,
      GroupExample.hasAdjoints_category _⟩
  G := Picture.forget.op ⋙ flags A ⋙ discrete
  kanComplex _ := discrete_kanComplex _
  comparison := coherentNat.ofNatTrans (Functor.whiskerRight (flagsIso A).hom discrete)
  isWeakEquivalence_comparison J := by
    have : IsIso ((Functor.whiskerRight (flagsIso A).hom discrete).app J) :=
      inferInstanceAs (IsIso (discrete.map ((flagsIso A).hom.app J)))
    have h : coherentNat.component
        (coherentNat.ofNatTrans (Functor.whiskerRight (flagsIso A).hom discrete)) J =
        (Functor.whiskerRight (flagsIso A).hom discrete).app J := by
      let F := BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ flags A ⋙ discrete
      ext c x
      exact congrArg (fun f : F.obj J ⟶ F.obj J =>
        ((Functor.whiskerRight (flagsIso A).hom discrete).app J).app c (f.app c x)) (F.map_id J)
    exact h ▸ @isWeakEquivalence_of_isIso _ _ _ this

end HigherFusion.FlaggedExample

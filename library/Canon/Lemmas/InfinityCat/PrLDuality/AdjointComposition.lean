import Canon.Lemmas.InfinityCat.PrLDuality.AdjointFamily
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrLDuality.Contraction

/-!
# Composition of adjoint families

Adjoint families between presentable infinity-categories over one parameter compose strictly
associatively, with strict units, and composition commutes with restriction.

## Main definitions and results

* `InfinityCat.AdjointFamily.comp`, `InfinityCat.AdjointFamily.id`.
* `InfinityCat.AdjointFamily.assoc`, `id_comp`, `comp_id`, `comp_restrict`, `id_restrict`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A C D E K : SSet.{u}}

/-- A composite of families with invertible edges inverts edges. -/
theorem isInvertibleFamily_compFamily [Quasicategory D] [Quasicategory E] {F : C ⊗ K ⟶ D}
    {F' : D ⊗ K ⟶ E} (hF : IsInvertibleFamily F) (hF' : IsInvertibleFamily F') :
    IsInvertibleFamily (compFamily F F') := by
  intro c e
  let k : Edge (K.δ 1 e) (K.δ 0 e) := Edge.mk' e
  let p : Edge _ _ := Edge.mk' (F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, e))
  let a := (LocalizationExistence.pairEdge p (Edge.id (K.δ 1 e))).map F'
  let b := (LocalizationExistence.pairEdge (Edge.id (D.δ 0 p.edge)) k).map F'
  have hpi : D.IsInvertibleEdge p.edge := hF c e
  have ha : IsIso (HomotopyCategory.homMk a.toTruncated) := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_
    refine cast (congrArg E.IsInvertibleEdge ?_)
      (LocalizationExistence.isInvertibleEdge_app (memberAt F' (K.δ 1 e)) hpi)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F'.app _ (p.edge, K.map φ.op _)) (Subsingleton.elim _ _)
  have hb : IsIso (HomotopyCategory.homMk b.toTruncated) := by
    refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ?_
    refine cast (congrArg E.IsInvertibleEdge ?_) (hF' (D.δ 0 p.edge) e)
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => F'.app _ (D.map φ.op _, e)) (Subsingleton.elim _ _)
  have hcomp := HomotopyCategory.homMk_comp_homMk
    (((LocalizationExistence.pairCompStruct (Edge.CompStruct.compId p)
      (Edge.CompStruct.idComp k)).map F').toTruncated)
  refine (SSet.isInvertibleEdge_iff_isIso_homMk
    ((LocalizationExistence.pairEdge p k).map F')).2 ?_
  exact cast (congrArg IsIso hcomp) (@IsIso.comp_isIso _ _ _ _ _ _ _ ha hb)

/-- The constant family of identities inverts edges. -/
theorem isInvertibleFamily_fst : IsInvertibleFamily (fst C K) :=
  fun c _ => isInvertibleEdge_map_const c

/-- The member of the constant family of identities. -/
theorem memberAt_fst (k : K _⦋0⦌) : memberAt (fst C K) k = 𝟙 C :=
  lift_fst _ _

section

variable {F : C ⊗ K ⟶ D} {G : D ⊗ K ⟶ C} {ψ : arrowsTo G ⊗ Δ[1] ⟶ D} (h : IsMate F G ψ)
  {G' : E ⊗ K ⟶ D} (s : A ⟶ arrowsTo (compFamily G' G))

/-- The objects of arrows read in the first family. -/
theorem comp_innerArrows_base :
    (s ≫ innerArrows h G') ≫ arrowsTo.base G' = s ≫ arrowsTo.base (compFamily G' G) := by
  rw [Category.assoc, innerArrows, arrowsTo.mk_base]

/-- The objects of arrows read in the last family. -/
theorem comp_outerArrows_base :
    (s ≫ outerArrows G G') ≫ arrowsTo.base G =
      (s ≫ arrowsTo.base (compFamily G' G)) ≫ lift G' (snd E K) :=
  comp_map_base s _ _

/-- The arrows read in the last family. -/
theorem homotopy_comp_outerArrows :
    arrowsTo.homotopy (s ≫ outerArrows G G') = arrowsTo.homotopy s :=
  arrowsTo.homotopy_comp_map _ _ s

/-- The arrows read in the first family are the mates of the arrows read in the last. -/
theorem homotopy_comp_innerArrows :
    arrowsTo.homotopy (s ≫ innerArrows h G') = ((s ≫ outerArrows G G') ▷ Δ[1]) ≫ ψ := by
  rw [arrowsTo.homotopy_comp, innerArrows, arrowsTo.homotopy_mk, comp_whiskerRight_assoc]

/-- A composite mate on arrows. -/
theorem comp_compMate (ψ' : arrowsTo G' ⊗ Δ[1] ⟶ E) :
    (s ▷ Δ[1]) ≫ compMate h ψ' = ((s ≫ innerArrows h G') ▷ Δ[1]) ≫ ψ' := by
  rw [compMate, comp_whiskerRight_assoc]

end

namespace AdjointFamily

variable {W X Y Z : PresentableObj.{w, u}} {K' : SSet.{u}}

/-- Terminal arrows exist for the left adjoints. -/
theorem hasTerminalArrows_left (a : AdjointFamily X Y K) (k : K _⦋0⦌) :
    HasTerminalArrows (memberAt a.left k) :=
  hasTerminalArrows_of_preservesSmallColimits X.isPresentable Y.isPresentable
    (a.left_cocontinuous k)

/-- The composite of two adjoint families. -/
noncomputable def comp (a : AdjointFamily X Y K) (b : AdjointFamily Y Z K) :
    AdjointFamily X Z K where
  left := compFamily a.left b.left
  right := compFamily b.right a.right
  mate := compMate a.isMate b.mate
  left_invertible := isInvertibleFamily_compFamily a.left_invertible b.left_invertible
  left_cocontinuous k := by
    rw [memberAt_compFamily]
    exact PresentableObj.preservesSmallColimits_comp (a.left_cocontinuous k) (b.left_cocontinuous k)
  right_invertible := isInvertibleFamily_compFamily b.right_invertible a.right_invertible
  right_isRightMap k := by
    rw [memberAt_compFamily]
    exact isRightMap_comp (b.right_isRightMap k) (a.right_isRightMap k)
  isMate := a.isMate.comp b.isMate a.hasTerminalArrows_left b.hasTerminalArrows_left fun k => by
    rw [memberAt_compFamily]
    exact hasTerminalArrows_of_preservesSmallColimits X.isPresentable Z.isPresentable
      (PresentableObj.preservesSmallColimits_comp (a.left_cocontinuous k) (b.left_cocontinuous k))

/-- The identity adjoint family. -/
noncomputable def id (X : PresentableObj.{w, u}) (K : SSet.{u}) : AdjointFamily X X K where
  left := fst X.carrier K
  right := fst X.carrier K
  mate := arrowsTo.homotopy (𝟙 (arrowsTo (fst X.carrier K)))
  left_invertible := isInvertibleFamily_fst
  left_cocontinuous k := by
    rw [memberAt_fst]
    exact PresentableObj.preservesSmallColimits_id _
  right_invertible := isInvertibleFamily_fst
  right_isRightMap k := by
    rw [memberAt_fst]
    exact isRightMap_id _
  isMate := isMate_id (hasTerminalArrows_of_preservesSmallColimits X.isPresentable X.isPresentable
    (PresentableObj.preservesSmallColimits_id _))

/-- Composition of adjoint families is associative. -/
theorem assoc (a : AdjointFamily W X K) (b : AdjointFamily X Y K) (c : AdjointFamily Y Z K) :
    (a.comp b).comp c = a.comp (b.comp c) := by
  refine ext' ?_ ?_ fun A s t hb hh => ?_
  · change lift (lift a.left (snd _ _) ≫ b.left) (snd _ _) ≫ c.left =
      lift a.left (snd _ _) ≫ lift b.left (snd _ _) ≫ c.left
    rw [← Category.assoc (lift a.left _), comp_lift, lift_snd]
  · change lift c.right (snd _ _) ≫ lift b.right (snd _ _) ≫ a.right =
      lift (lift c.right (snd _ _) ≫ b.right) (snd _ _) ≫ a.right
    rw [← Category.assoc (lift c.right _), comp_lift, lift_snd]
  · refine (comp_compMate (a.comp b).isMate s c.mate).trans (Eq.trans ?_
      ((comp_compMate a.isMate t (b.comp c).mate).trans
        (comp_compMate b.isMate (t ≫ innerArrows a.isMate _) c.mate)).symm)
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ c.mate) (arrowsTo.hom_ext ?_ ?_)
    · exact (comp_innerArrows_base (a.comp b).isMate s).trans (hb.trans
        ((comp_innerArrows_base b.isMate _).trans (comp_innerArrows_base a.isMate t)).symm)
    refine (homotopy_comp_innerArrows (a.comp b).isMate s).trans (Eq.trans ?_
      (homotopy_comp_innerArrows b.isMate (t ≫ innerArrows a.isMate _)).symm)
    refine (comp_compMate a.isMate (s ≫ outerArrows _ _) b.mate).trans
      (congrArg (fun q => (q ▷ Δ[1]) ≫ b.mate) (arrowsTo.hom_ext ?_ ?_))
    · exact (comp_innerArrows_base a.isMate _).trans ((comp_outerArrows_base s).trans
        ((congrArg (· ≫ _) (hb.trans (comp_innerArrows_base a.isMate t).symm)).trans
          (comp_outerArrows_base _).symm))
    refine (homotopy_comp_innerArrows a.isMate _).trans (Eq.trans ?_
      ((homotopy_comp_outerArrows (t ≫ innerArrows a.isMate _)).trans
        (homotopy_comp_innerArrows a.isMate t)).symm)
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ a.mate) (arrowsTo.hom_ext ?_ ?_)
    · refine (comp_outerArrows_base _).trans ((congrArg (· ≫ _)
        ((comp_outerArrows_base s).trans (congrArg (· ≫ _) hb))).trans
          (Eq.trans ?_ (comp_outerArrows_base t).symm))
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      rw [comp_lift, lift_snd]
      rfl
    · exact (homotopy_comp_outerArrows _).trans ((homotopy_comp_outerArrows s).trans
        (hh.trans (homotopy_comp_outerArrows t).symm))

/-- The identity is neutral on the left. -/
theorem id_comp (a : AdjointFamily X Y K) : (id X K).comp a = a := by
  refine ext' ?_ ?_ fun A s t hb hh => ?_
  · change lift (fst _ _) (snd _ _) ≫ a.left = a.left
    rw [lift_fst_snd, Category.id_comp]
  · exact lift_fst a.right (snd _ _)
  · refine (comp_compMate (id X K).isMate s a.mate).trans
      (congrArg (fun q => (q ▷ Δ[1]) ≫ a.mate) (arrowsTo.hom_ext ?_ ?_))
    · exact (comp_innerArrows_base (id X K).isMate s).trans hb
    · refine (homotopy_comp_innerArrows (id X K).isMate s).trans ?_
      refine (arrowsTo.homotopy_comp _ (𝟙 _)).symm.trans ?_
      exact (congrArg arrowsTo.homotopy (Category.comp_id _)).trans
        ((homotopy_comp_outerArrows s).trans hh)

/-- The identity is neutral on the right. -/
theorem comp_id (a : AdjointFamily X Y K) : a.comp (id Y K) = a := by
  refine ext' ?_ ?_ fun A s t hb hh => ?_
  · exact lift_fst a.left (snd _ _)
  · change lift (fst _ _) (snd _ _) ≫ a.right = a.right
    rw [lift_fst_snd, Category.id_comp]
  · refine (comp_compMate a.isMate s _).trans ((arrowsTo.homotopy_comp _ (𝟙 _)).symm.trans ?_)
    refine (congrArg arrowsTo.homotopy (Category.comp_id _)).trans
      ((homotopy_comp_innerArrows a.isMate s).trans
        (congrArg (fun q => (q ▷ Δ[1]) ≫ a.mate) (arrowsTo.hom_ext ?_ ?_)))
    · refine (comp_outerArrows_base s).trans ((congrArg (· ≫ _) hb).trans ?_)
      change (t ≫ arrowsTo.base a.right) ≫ lift (fst _ _) (snd _ _) = _
      rw [lift_fst_snd, Category.comp_id]
    · exact (homotopy_comp_outerArrows s).trans hh

/-- Composition commutes with restriction. -/
theorem comp_restrict (a : AdjointFamily X Y K) (b : AdjointFamily Y Z K) (φ : K' ⟶ K) :
    (a.comp b).restrict φ = (a.restrict φ).comp (b.restrict φ) := by
  refine ext' ?_ ?_ fun A s t hb hh => ?_
  · change (X.carrier ◁ φ) ≫ lift a.left (snd _ _) ≫ b.left =
      lift ((X.carrier ◁ φ) ≫ a.left) (snd _ _) ≫ (Y.carrier ◁ φ) ≫ b.left
    rw [← Category.assoc (lift _ (snd _ K')), lift_whiskerLeft, ← Category.assoc, comp_lift,
      whiskerLeft_snd]
  · change (Z.carrier ◁ φ) ≫ lift b.right (snd _ _) ≫ a.right =
      lift ((Z.carrier ◁ φ) ≫ b.right) (snd _ _) ≫ (Y.carrier ◁ φ) ≫ a.right
    rw [← Category.assoc (lift _ (snd _ K')), lift_whiskerLeft, ← Category.assoc, comp_lift,
      whiskerLeft_snd]
  · refine (comp_whiskerRight_assoc s _ Δ[1] (a.comp b).mate).symm.trans
      ((comp_compMate a.isMate (s ≫ _) b.mate).trans (Eq.trans ?_
        ((comp_compMate (a.restrict φ).isMate t (b.restrict φ).mate).trans
          (comp_whiskerRight_assoc _ _ Δ[1] b.mate).symm).symm))
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ b.mate) (arrowsTo.hom_ext ?_ ?_)
    · exact (comp_innerArrows_base a.isMate _).trans ((comp_map_base s _ _).trans
        ((congrArg (· ≫ _) (hb.trans (comp_innerArrows_base (a.restrict φ).isMate t).symm)).trans
          (comp_map_base _ _ _).symm))
    refine (homotopy_comp_innerArrows a.isMate _).trans (Eq.trans ?_
      ((arrowsTo.homotopy_comp_map _ _ _).trans
        ((homotopy_comp_innerArrows (a.restrict φ).isMate t).trans
          (comp_whiskerRight_assoc _ _ Δ[1] a.mate).symm)).symm)
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ a.mate) (arrowsTo.hom_ext ?_ ?_)
    · refine (comp_outerArrows_base _).trans ((congrArg (· ≫ _)
        ((comp_map_base s _ _).trans (congrArg (· ≫ _) hb))).trans (Eq.trans ?_
          ((comp_map_base _ _ _).trans (congrArg (· ≫ _) (comp_outerArrows_base t))).symm))
      refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
        (Category.assoc _ _ _).symm)
      change (Z.carrier ◁ φ) ≫ lift b.right (snd _ _) =
        lift ((Z.carrier ◁ φ) ≫ b.right) (snd _ _) ≫ (Y.carrier ◁ φ)
      rw [lift_whiskerLeft, comp_lift, whiskerLeft_snd]
    · exact (homotopy_comp_outerArrows _).trans ((arrowsTo.homotopy_comp_map _ _ s).trans
        (hh.trans ((homotopy_comp_outerArrows t).symm.trans
          (arrowsTo.homotopy_comp_map _ _ _).symm)))

/-- Restrictions of identities are identities. -/
theorem id_restrict (X : PresentableObj.{w, u}) (φ : K' ⟶ K) :
    (id X K).restrict φ = id X K' := by
  refine ext' (whiskerLeft_fst _ _) (whiskerLeft_fst _ _) fun A s t hb hh => ?_
  refine (comp_whiskerRight_assoc s _ Δ[1] _).symm.trans
    ((arrowsTo.homotopy_comp _ (𝟙 _)).symm.trans (Eq.trans ?_
      (arrowsTo.homotopy_comp t (𝟙 _))))
  exact (congrArg arrowsTo.homotopy (Category.comp_id _)).trans
    ((arrowsTo.homotopy_comp_map _ _ s).trans
      (hh.trans (congrArg arrowsTo.homotopy (Category.comp_id t)).symm))

end AdjointFamily

end InfinityCat

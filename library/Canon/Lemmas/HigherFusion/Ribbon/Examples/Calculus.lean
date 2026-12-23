import Canon.Lemmas.HigherCat.CoherentDiscrete
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample

/-!
# A criterion for the calculus of the ribbon category of a group

Transformations into discrete values are the natural families.  So the values of the ribbon
category of a group on framed pictures are the calculus of the twice delooped group as soon as
every family of labellings on the framed pictures into a cell that is natural for the operators
and vanishes at the identity vanishes everywhere.

## Main definitions and results

* `HigherFusion.GroupExample.IsNatural`: naturality for operators.
* `HigherFusion.GroupExample.isWeakEquivalence_reindex_of_forall_eq_zero`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.GroupExample

variable {A : Type} [AddCommGroup A]

variable (A) in
/-- The labellings of the boxes of a cell. -/
abbrev Labels (J : Cell) : Type := (boxes A).obj (op J)

variable (A) in
/-- A family of labellings indexed by the framed pictures into a cell. -/
abbrev Family (K : Cell) : Type :=
  ∀ J : Cell, (FramedPictureCell.mk J ⟶ FramedPictureCell.mk K) → Labels A J

/-- A family is natural for the operators of cells. -/
def IsNatural {K : Cell} (δ : Family A K) : Prop :=
  ∀ (J' J : Cell) (e : CellOperator J' J) (f : FramedPictureCell.mk J ⟶ FramedPictureCell.mk K)
    (P Q : J'.GridPoint), (δ J' (BoxCell.toFramed.map e ≫ f)).1 P Q =
      (δ J f).1 (fun i => e.1.2 i.castSucc (P i)) (fun i => e.1.2 i.castSucc (Q i))

/-- The difference of two labellings. -/
def Labels.sub {J : Cell} (β γ : Labels A J) : Labels A J :=
  ⟨β.1 - γ.1, fun P Q h => by simp [β.2.1 P Q h, γ.2.1 P Q h],
    fun i P Q y hP hQ => by
      simp only [Pi.sub_apply]
      rw [β.2.2 i P Q y hP hQ, γ.2.2 i P Q y hP hQ]
      abel⟩

variable (A) in
/-- The values on framed pictures, as sets. -/
abbrev framedBoxes : FramedPictureCellᵒᵖ ⥤ Type :=
  FramedPictureCell.incl.op ⋙ Picture.forget.op ⋙ boxes A

/-- The labelling of a picture, pulled back along an operator, is that of the composite. -/
theorem framedBoxes_map_operator {J' J : Cell} (e : CellOperator J' J) (β : Labels A J)
    (P Q : J'.GridPoint) :
    ((framedBoxes A).map (BoxCell.toFramed.map (X := J') (Y := J) e).op β).1 P Q =
      β.1 (fun i => e.1.2 i.castSucc (P i)) (fun i => e.1.2 i.castSucc (Q i)) :=
  sum_flux_tube_smul e β P Q

/-- Between diagrams of sets, restriction along a functor that is onto on objects is a weak
equivalence as soon as every natural family of the restrictions extends. -/
theorem isWeakEquivalence_reindex_discrete {D D' : Type} [SmallCategory D] [SmallCategory D']
    (Φ : D' ⥤ D) (hΦ : Function.Surjective Φ.obj) (P V : D ⥤ Type)
    (h : ∀ θ : Φ ⋙ P ⟶ Φ ⋙ V, ∃ α : P ⟶ V, Functor.whiskerLeft Φ α = θ) :
    IsWeakEquivalence (coherentNat.reindex Φ (P ⋙ discrete) (V ⋙ discrete)) := by
  have hev : ∀ {n : SimplexCategoryᵒᵖ}
      (φ : (coherentNat (P ⋙ discrete) (V ⋙ discrete)).obj n) (d : D') (x : P.obj (Φ.obj d)),
      SSet.yonedaEquiv ((φ.1.reindex Φ).evalAt d x) =
        SSet.yonedaEquiv (φ.1.evalAt (Φ.obj d) x) := fun {n} φ d x =>
    congrArg (fun t => t.app n φ)
      (coherentNat.reindex_evalAt Φ (P ⋙ discrete) (V ⋙ discrete) d x)
  have : ∀ n, IsIso ((coherentNat.reindex Φ (P ⋙ discrete) (V ⋙ discrete)).app n) := by
    intro n
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ hφψ => Subtype.ext ?_, fun χ => ?_⟩
    · refine CoherentFamily.ext_of_evalAt (P := P) (V := V) φ.2 ψ.2 fun d x =>
        SSet.yonedaEquiv.injective ?_
      obtain ⟨d, rfl⟩ := hΦ d
      have e1 : (⟨φ.1.reindex Φ, φ.2.reindex Φ⟩ :
          {t : CoherentFamily (Φ ⋙ P ⋙ discrete) (Φ ⋙ V ⋙ discrete)
            (SSet.stdSimplex.obj n.unop) // t.IsCoherent}) = ⟨ψ.1.reindex Φ, ψ.2.reindex Φ⟩ := hφψ
      have e2 : φ.1.reindex Φ = ψ.1.reindex Φ := congrArg Subtype.val e1
      refine (hev φ d x).symm.trans (Eq.trans ?_ (hev ψ d x))
      rw [e2]
    · let θ : Φ ⋙ P ⟶ Φ ⋙ V :=
        { app := fun d => TypeCat.ofHom fun x => SSet.yonedaEquiv (χ.1.evalAt d x)
          naturality := fun d d' g => ConcreteCategory.hom_ext _ _ fun x =>
            (congrArg SSet.yonedaEquiv (χ.2.evalAt_map g (hasConstantPaths_discrete _) x)).trans
              (SSet.yonedaEquiv_comp _ _) }
      obtain ⟨α, hα⟩ := h θ
      let φ : (coherentNat (P ⋙ discrete) (V ⋙ discrete)).obj n :=
        ⟨CoherentFamily.ofNatTrans (Functor.whiskerRight α discrete) _,
          CoherentFamily.ofNatTrans_isCoherent _ _⟩
      refine ⟨φ, Subtype.ext ?_⟩
      refine CoherentFamily.ext_of_evalAt (P := Φ ⋙ P) (V := Φ ⋙ V) (φ.2.reindex Φ) χ.2
        fun d x => SSet.yonedaEquiv.injective ((hev φ d x).trans ?_)
      rw [CoherentFamily.evalAt_ofNatTrans]
      exact (congrArg (fun u : Φ ⋙ P ⟶ Φ ⋙ V => (u.app d x : V.obj (Φ.obj d))) hα :)
  have : IsIso (coherentNat.reindex Φ (P ⋙ discrete) (V ⋙ discrete)) :=
    NatIso.isIso_of_isIso_app _
  exact isWeakEquivalence_of_isIso _

/-- The natural families on operators extend as soon as those vanishing at the identity vanish. -/
theorem exists_whiskerLeft_eq (K : FramedPictureCell)
    (h : ∀ δ : Family A K.cell, IsNatural δ → (∀ P Q, (δ K.cell (𝟙 K)).1 P Q = 0) →
      ∀ J f P Q, (δ J f).1 P Q = 0)
    (θ : BoxCell.toFramed.op ⋙ yoneda.obj K ⟶ BoxCell.toFramed.op ⋙ framedBoxes A) :
    ∃ α : yoneda.obj K ⟶ framedBoxes A, Functor.whiskerLeft BoxCell.toFramed.op α = θ := by
  let t : ∀ J : Cell, (FramedPictureCell.mk J ⟶ K) → Labels A J := fun J x =>
    θ.app (op (show BoxCell from J)) x
  let β : Labels A K.cell := t K.cell (𝟙 K)
  let γ : ∀ J : Cell, (FramedPictureCell.mk J ⟶ K) → Labels A J := fun J x =>
    (framedBoxes A).map x.op β
  have hδ := h (fun J x => (t J x).sub (γ J x)) (fun J' J e x P Q => by
      have ht : t J' (BoxCell.toFramed.map e ≫ x) =
          (framedBoxes A).map (BoxCell.toFramed.map (X := J') (Y := J) e).op (t J x) :=
        NatTrans.naturality_apply θ (Quiver.Hom.op (V := BoxCell) (X := J') (Y := J) e) x
      have hγ : γ J' (BoxCell.toFramed.map e ≫ x) =
          (framedBoxes A).map (BoxCell.toFramed.map (X := J') (Y := J) e).op (γ J x) :=
        congrArg (fun u : (framedBoxes A).obj (op K) ⟶ (framedBoxes A).obj (op J') => u β)
          ((framedBoxes A).map_comp x.op (BoxCell.toFramed.map (X := J') (Y := J) e).op)
      change (t J' _).1 P Q - (γ J' _).1 P Q = (t J x).1 _ _ - (γ J x).1 _ _
      rw [ht, hγ, framedBoxes_map_operator, framedBoxes_map_operator])
    (fun P Q => by
      have hγ : γ K.cell (𝟙 K) = β := congrArg (fun u => u β) ((framedBoxes A).map_id (op K))
      change β.1 P Q - (γ K.cell (𝟙 K)).1 P Q = 0
      rw [hγ, sub_self])
  refine ⟨yonedaEquiv.symm β, ?_⟩
  ext d x
  exact Subtype.ext (funext fun P => funext fun Q => (sub_eq_zero.1 (hδ d.unop x P Q)).symm)

/-- The criterion for the values to be right Kan extended from the operators. -/
theorem isWeakEquivalence_reindex_of_forall_eq_zero
    (h : ∀ (K : Cell) (δ : Family A K), IsNatural δ → (∀ P Q, (δ K (𝟙 _)).1 P Q = 0) →
      ∀ J f P Q, (δ J f).1 P Q = 0) (K : FramedPictureCell) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj K ⋙ SimplicialObject.const Type)
      (FramedPictureCell.incl.op ⋙ (ribbon A).G)) :=
  isWeakEquivalence_reindex_discrete BoxCell.toFramed.op (fun d => ⟨d, rfl⟩) _ _
    (exists_whiskerLeft_eq K (h K.cell))

end HigherFusion.GroupExample

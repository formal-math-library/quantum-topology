import Canon.HigherCat.CoherentNat
import Canon.HigherCat.DwyerKan
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Colimits of the empty diagram in labelled spaces

A label on a multiple simplicial space is a map to a constant discrete one. Arrows keep labels,
so no object is a colimit of the empty diagram when two labels occur. In a space with terminal
levels all diagrams form a point.

## Main results

* `HigherFusion.LabelledDiagram.not_isDwyerKanEquivalence_restrict`: objects with two labels.
* `HigherFusion.LabelledDiagram.nonempty_isTerminal_diagrams`: diagrams in a point.
-/

noncomputable section

namespace HigherFusion.LabelledDiagram

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- The point, the shape of the cocones on the empty diagram. -/
abbrev ptShape (n : ℕ) : NUpleSimplicialSpace.{0} n :=
  NUpleSimplicialSpace.const n (discrete.obj PUnit)

/-- The empty shape in the point. -/
abbrev emptyToPt (n : ℕ) : NUpleSimplicialSpace.const n (discrete.obj PEmpty) ⟶ ptShape n :=
  (Functor.const _).map (discrete.map (↾PEmpty.elim))

variable {T : Type} {Y : NUpleSimplicialSpace.{0} n}
  (φ : Y ⟶ NUpleSimplicialSpace.const n (discrete.obj T))

/-- The label of a diagram on the point at the top cell. -/
def label : coherentHom (𝟭 _) (ptShape n) Y ⟶ NUpleSimplicialSpace.const n (discrete.obj T) where
  app K := coherentNat.postcomp _ φ ≫ coherentNat.evalAt
    (F := ptShape n ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj K.unop))
    (G := NUpleSimplicialSpace.const n (discrete.obj T)) K
    ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 K.unop))))
  naturality K K' v := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    have h := coherentNat.evalAt_map
      (F := ptShape n ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj K.unop))
      (G := NUpleSimplicialSpace.const n (discrete.obj T)) v (hasConstantPaths_discrete T)
      ((PUnit.unit, ULift.up (Quot.mk _ (𝟙 K.unop))))
    refine Eq.trans ?_ ((congrArg (coherentNat.postcomp _ φ ≫ ·) h).trans
      (congrArg (coherentNat.postcomp _ φ ≫ ·) (Category.comp_id _)))
    change (coherentNat.postcomp _ φ ≫ coherentNat.precomp _ _ ≫ coherentNat.evalAt _ _) = _
    refine congrArg (coherentNat.postcomp _ φ ≫ ·) ((coherentNat.precomp_evalAt _ K' _).trans
      (congrArg (coherentNat.evalAt K') (Prod.ext rfl (congrArg ULift.up (congrArg (Quot.mk _)
        ((Category.id_comp v.unop).trans (Category.comp_id v.unop).symm))))))

variable {Y : NUpleSimplicialSpace.{0} 2}
  (φ : Y ⟶ NUpleSimplicialSpace.const 2 (discrete.obj T))

/-- With two labels the restriction to the empty diagram is no equivalence on arrows. -/
theorem not_isDwyerKanEquivalence_restrict (P Q : (coherentHom (𝟭 _) (ptShape 2) Y).Obj)
    (h : objMap (label φ) P ≠ objMap (label φ) Q) :
    ¬ IsDwyerKanEquivalence (homSpaceMap
      (coherentHom.map (𝟭 _) rfl (emptyToPt 2) (𝟙 Y) :
        coherentHom (𝟭 _) (ptShape 2) Y ⟶
          coherentHom (𝟭 _) (NUpleSimplicialSpace.const 2 (discrete.obj PEmpty)) Y) P Q) :=
  fun hE => h <| by
    let E₀ := NUpleSimplicialSpace.const.{0} 2 (discrete.obj PEmpty)
    have hsub : Subsingleton (coherentHom (𝟭 _) E₀ Y).Obj := ⟨fun ξ η =>
      Subtype.ext (funext fun k => funext fun σ => NatTrans.ext (funext fun Δ =>
        ConcreteCategory.hom_ext _ _ fun p => (p.1.1 : PEmpty).elim))⟩
    obtain ⟨a, -⟩ := hE.1 (cast
      (congrArg (fun t => ((coherentHom (𝟭 _) E₀ Y).homSpace _ t).Obj)
        (hsub.elim _ _)) ((coherentHom (𝟭 _) E₀ Y).idHom _))
    exact eq_of_homSpace_const_discrete (objMap (homSpaceMap (label φ) P Q) a)

/-- Diagrams in a space with terminal levels form a point. -/
theorem nonempty_isTerminal_diagrams {n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (J : NUpleSimplicialSpace.{0} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Nonempty (IsTerminal ((coherentHom (𝟭 _) J X).obj K)) := by
  let F := J ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj K.unop)
  let c : (Functor.const _).obj (Δ[0] : SSet.{0}) ⟶ X :=
    { app := fun L => (hX L).some.from _
      naturality := fun _ _ _ => (hX _).some.hom_ext _ _ }
  refine ⟨IsTerminal.ofUniqueHom
    (fun W => SSet.stdSimplex.isTerminalObj₀.from W ≫ coherentNat.constMap F c) fun W m => ?_⟩
  ext Δ w
  exact Subtype.ext (funext fun k => funext fun σ => (hX _).some.hom_ext _ _)

end HigherFusion.LabelledDiagram

end

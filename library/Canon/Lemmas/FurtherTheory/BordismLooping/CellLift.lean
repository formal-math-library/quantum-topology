import Canon.Lemmas.FurtherTheory.BordismLooping.PartialContraction

/-!
# Cells with empty boundary and loopings

For a `Γ`-object whose value at `⟨0⟩` contracts to an object, the simplices whose boundary in the
first `k` directions has no entries lift to the `k`-fold looping at this object. This lift is a weak
homotopy equivalence in every level.

## Main results

* `FurtherTheory.isWeakEquivalence_cellLift`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

variable {n k : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k))

/-- Forgetting the entries of the simplices with empty boundary. -/
def forgetBoundary (m : SegalGamma) : (emptyBoundary k A).obj m ⟶ A.obj (0 : ℕ) :=
  (emptyBoundaryIncl k A).app m ≫ A.map (SegalGamma.zeroHom m)

/-- Forgetting the entries of a simplex without entries changes nothing. -/
theorem emptyBoundaryUnit_comp_forgetBoundary (m : SegalGamma) :
    emptyBoundaryUnit k A m ≫ forgetBoundary A m = 𝟙 _ := by
  have h : A.map (SegalGamma.unitHom m) ≫ A.map (SegalGamma.zeroHom m) = 𝟙 _ := by
    rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
  exact h

/-- At a level with a `⦋0⦌` the simplices with empty boundary have no entries. -/
theorem forgetBoundary_comp_emptyBoundaryUnit (m : SegalGamma)
    (M : (Fin (n + k) → SimplexCategory)ᵒᵖ) (i : Fin (n + k)) (hi : (i : ℕ) < k)
    (hM : M.unop i = ⦋0⦌) :
    (forgetBoundary A m).app M ≫ (emptyBoundaryUnit k A m).app M = 𝟙 _ := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun (p :
    {p : ((A.obj m).obj M).obj q // HasEmptyBoundary k A m M q p}) => Subtype.ext ?_
  have h := p.2 M (𝟙 _) i hi fun a b => by
    have : Subsingleton (Fin ((M.unop i).len + 1)) := by
      rw [hM]
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact congrArg _ (Subsingleton.elim a b)
  have h' : ((noEntries A m).app M).app q p.1 = p.1 := by simpa using h
  exact h'

/-- Maps carry degenerate images to degenerate images. -/
theorem app_degenerate {n : ℕ} {U V : NUpleSimplicialSpace.{u} n} (f : U ⟶ V) (e : U.Obj)
    (M : (Fin n → SimplexCategory)ᵒᵖ) :
    (f.app M).app (op ⦋0⦌) (degenerate U e M) = degenerate V (objMap f e) M :=
  congrArg (fun t => t.app (op ⦋0⦌) e) (f.naturality (toZero M.unop).op)

/-- Maps carry degenerate images to degenerate images. -/
theorem const_degenerate_comp {n : ℕ} {U V : NUpleSimplicialSpace.{u} n} (f : U ⟶ V) (e : U.Obj)
    (M : (Fin n → SimplexCategory)ᵒᵖ) (W : SSet.{u}) :
    (SSet.const (degenerate U e M) : W ⟶ U.obj M) ≫ f.app M =
      SSet.const (degenerate V (objMap f e) M) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (app_degenerate f e M))

variable {A} {e : (A.obj (0 : ℕ)).Obj} (P : Contraction (A.obj (0 : ℕ)) e)

/-- The simplices with empty boundary contract, up to their entries, when `A⟨0⟩` does. -/
def partialContractionEmptyBoundary (m : SegalGamma) :
    PartialContraction k ((emptyBoundary k A).obj m)
      (gammaBase (emptyBoundary k A) (emptyBoundaryObj k A e) m) where
  homotopy M := (Δ[1] ◁ (forgetBoundary A m).app M) ≫ P.homotopy M ≫
    (emptyBoundaryUnit k A m).app M
  naturality {M M'} φ := by
    rw [← whiskerLeft_comp_assoc, (forgetBoundary A m).naturality, whiskerLeft_comp_assoc,
      reassoc_of% P.naturality φ, (emptyBoundaryUnit k A m).naturality, Category.assoc,
      Category.assoc]
  incl_zero M i hi hM := by
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_zero M,
      forgetBoundary_comp_emptyBoundaryUnit A m M i hi hM]
  incl_one M := by
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_one M, const_degenerate_comp]
    exact SSet.comp_const _ _
  base M := by
    have h : objMap (forgetBoundary A m) (gammaBase (emptyBoundary k A)
        (emptyBoundaryObj k A e) m) = e :=
      congrArg (fun t => objMap t e) (emptyBoundaryUnit_comp_forgetBoundary A m)
    rw [← whiskerLeft_comp_assoc, const_degenerate_comp, h, reassoc_of% P.base M,
      const_degenerate_comp]
    rfl

/-- The natural lift of the cells with empty boundary to the looping is a weak equivalence. -/
theorem isWeakEquivalence_cellLift (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((cellLift k A P).app m).app K) := by
  refine IsWeakEquivalence.of_comp_right
    ((partialContractionEmptyBoundary P m).isWeakEquivalence_toCell k K.unop) ?_
  have h : ((cellLift k A P).app m).app K ≫ iteratedLooping.toCell k ((emptyBoundary k A).obj m)
      (gammaBase (emptyBoundary k A) (emptyBoundaryObj k A e) m) K.unop = 𝟙 _ :=
    congrArg (fun t => t.app K) (cellLift_comp_cells k A P m)
  rw [h]
  exact isWeakEquivalence_id _

end FurtherTheory

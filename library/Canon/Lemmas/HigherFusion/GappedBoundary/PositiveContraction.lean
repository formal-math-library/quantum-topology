import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.Lemmas.FurtherTheory.BordismLooping.CellLift
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEndsSimplex
import Canon.Lemmas.HigherFusion.GappedBoundary.PositiveBord

/-!
# The loops of the bordisms of positive dimension

The only objects of the bordisms of positive dimension are empty 0-manifolds, and these contract to
the one with unit intervals. So a loop at the latter is a 1-morphism, up to homotopy.

* `HigherFusion.positiveContraction`: the contraction.
* `HigherFusion.isWeakEquivalence_toCell_positiveBord`: loops and 1-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord FurtherTheory

noncomputable section

namespace HigherFusion

/-- A contraction passes along isomorphisms. -/
def contractionOfIso {n : ℕ} {U V : NUpleSimplicialSpace.{u} n} (φ : U ≅ V) {e : U.Obj} {e' : V.Obj}
    (he : objMap φ.hom e = e') (P : Contraction V e') : Contraction U e where
  homotopy M := (Δ[1] ◁ φ.hom.app M) ≫ P.homotopy M ≫ φ.inv.app M
  naturality {M M'} ψ := by
    rw [← whiskerLeft_comp_assoc, φ.hom.naturality, whiskerLeft_comp_assoc,
      reassoc_of% P.naturality ψ, φ.inv.naturality, Category.assoc, Category.assoc]
  incl_zero M := by
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_zero M]
    exact φ.hom_inv_id_app M
  incl_one M := by
    subst he
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_one M, const_degenerate_comp]
    refine (SSet.comp_const _ _).trans (congrArg (fun t ↦ SSet.const (degenerate U t M)) ?_)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) e) (φ.hom_inv_id_app _)
  base M := by
    subst he
    rw [← whiskerLeft_comp_assoc, const_degenerate_comp, reassoc_of% P.base M,
      const_degenerate_comp]
    refine congrArg (fun t ↦ snd _ _ ≫ SSet.const (degenerate U t M)) ?_
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) e) (φ.hom_inv_id_app _)

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} {e : (A.obj (0 : ℕ)).Obj}

/-- If `A⟨0⟩` contracts and has all the objects of `A⟨m⟩`, these contract. -/
def partialContractionOfUnits (P : Contraction (A.obj (0 : ℕ)) e) (m : SegalGamma)
    (h : ∀ M : (Fin (n + 1) → SimplexCategory)ᵒᵖ, M.unop 0 = ⦋0⦌ →
      (A.map (SegalGamma.zeroHom m)).app M ≫ (A.map (SegalGamma.unitHom m)).app M = 𝟙 _) :
    PartialContraction 1 (A.obj m) (gammaBase A e m) where
  homotopy M := (Δ[1] ◁ (A.map (SegalGamma.zeroHom m)).app M) ≫ P.homotopy M ≫
    (A.map (SegalGamma.unitHom m)).app M
  naturality {M M'} φ := by
    rw [← whiskerLeft_comp_assoc, (A.map (SegalGamma.zeroHom m)).naturality, whiskerLeft_comp_assoc,
      reassoc_of% P.naturality φ, (A.map (SegalGamma.unitHom m)).naturality, Category.assoc,
      Category.assoc]
  incl_zero M i hi hM := by
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_zero M, h M hM]
  incl_one M := by
    rw [reassoc_of% incl_comp_whiskerLeft, reassoc_of% P.incl_one M, const_degenerate_comp]
    exact SSet.comp_const _ _
  base M := by
    have h : objMap (A.map (SegalGamma.zeroHom m)) (gammaBase A e m) = e := by
      have h' : A.map (SegalGamma.unitHom m) ≫ A.map (SegalGamma.zeroHom m) = 𝟙 _ := by
        rw [← A.map_comp, SegalGamma.unitHom_comp_zeroHom, A.map_id]
      exact congrArg (fun t ↦ objMap t e) h'
    rw [← whiskerLeft_comp_assoc, const_degenerate_comp, h, reassoc_of% P.base M,
      const_degenerate_comp]

/-- Tuples without entries are tuples of bordisms of positive dimension. -/
def positiveBordZeroIso : positiveBord.obj (0 : ℕ) ≅ (framedBordThree.{0}).obj (0 : ℕ) where
  hom :=
    { app := fun M ↦ { app := fun L ↦ ↾fun p ↦ ULift.up p.1 } }
  inv :=
    { app := fun M ↦
        { app := fun L ↦ ↾fun p ↦ ⟨p.down, fun g v ↦ ⟨fun φ ↦ funext fun j ↦
            Set.eq_empty_of_forall_notMem fun x hx ↦ by
              obtain ⟨β, -⟩ := Set.mem_iUnion.1 hx
              exact β.elim0, fun _ ↦ trivial⟩⟩ } }

/-- The empty 0-manifold with unit intervals, as an object of positive dimension. -/
def positiveBase : (positiveBord.obj (0 : ℕ)).Obj :=
  objMap positiveBordZeroIso.inv emptyBordBase

/-- The objects of the bordisms of positive dimension contract. -/
def positiveContraction (m : SegalGamma) :
    PartialContraction 1 (positiveBord.obj m) (gammaBase positiveBord positiveBase m) :=
  partialContractionOfUnits
    (contractionOfIso positiveBordZeroIso (e := positiveBase) rfl emptyContraction) m fun M hM ↦ by
      ext L s
      refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun β ↦ ?_)))
      refine Eq.trans ?_ (positiveBord_entry_eq_empty (congrArg SimplexCategory.len hM) s β).symm
      exact Set.iUnion_eq_empty.2 fun b : Fin 0 ↦ b.elim0

/-- The loops of the bordisms of positive dimension are their 1-morphisms. -/
theorem isWeakEquivalence_toCell_positiveBord (m : SegalGamma) (K : Fin 2 → SimplexCategory) :
    IsWeakEquivalence (iteratedLooping.toCell 1 (positiveBord.obj m)
      (gammaBase positiveBord positiveBase m) K) :=
  (positiveContraction m).isWeakEquivalence_toCell 1 K

end HigherFusion

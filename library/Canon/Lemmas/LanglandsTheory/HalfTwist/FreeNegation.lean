import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DGModule.ConstantNegation
import Canon.Lemmas.DerivedGeometry.NegatedSheavesEdge
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# The identity of a free module of rank one is not negation

On the free module of rank one over the ground ring the identity is not homotopic to negation, as
the module has homology and `2` is invertible.  So neither is it on the value of a sheaf at a dg
point over the ground ring when an equivalent sheaf has the free module there.

## Main results

* `LanglandsTheory.not_isNegationEdge_free`
* `LanglandsTheory.not_isNegationEdge_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace LanglandsTheory

variable (k : Type u) [CommRing k]

/-- The ground ring as a semifree algebra. -/
abbrev groundSemifreeObj : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- The free module of rank one over the ground ring. -/
abbrev groundUnitObject : (moduleCategory (groundSemifreeObj k)) _⦋0⦌ :=
  moduleObject (groundSemifreeObj k) (SemifreeModule.unit (groundAlgebra k).obj)

variable [Algebra ℚ k] [Nontrivial k]

/-- The identity of the free module of rank one over the ground ring is not negation. -/
theorem not_isNegationEdge_free :
    ¬ IsNegationEdge (algebraVertex (groundSemifreeObj k)) (groundUnitObject k).1.1
      ((moduleFamily k).σ 0 (groundUnitObject k).1.1) := fun h => by
  have : Nontrivial (groundAlgebra k).zeroHomology := ⟨1, 0, fun h₁ => by
    obtain ⟨y, -, hy⟩ := (Ideal.Quotient.eq_zero_iff_mem.1 h₁ :
      (1 : CommDGAlgCat.zeroCycles (groundAlgebra k)) ∈ (groundAlgebra k).zeroBoundaries)
    exact one_ne_zero (α := k) hy.symm⟩
  exact not_unit_homologyVanishes (groundAlgebra k)
    (homologyVanishes_of_homId_eq_zero (homId_eq_zero_of_isNegationEdge h) 0)

variable {k} {W : Prestack k}

/-- **The identity of the value of a sheaf equivalent to one that is free of rank one at a point
over the ground ring is not negation.** -/
theorem not_isNegationEdge_value {H G : (QCoh W : SSet.{u + 1}) _⦋0⦌} (r : Edge H G)
    (hr : (QCoh W : SSet.{u + 1}).IsInvertibleEdge r.edge)
    {z : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPoints.algebra W).app _ z = algebraVertex (groundSemifreeObj k))
    (hG : (sectionMap W G).app _ z = (groundUnitObject k).1.1) :
    ¬ IsNegationEdge (algebraVertex (groundSemifreeObj k)) ((sectionMap W H).app _ z)
      ((moduleFamily k).σ 0 ((sectionMap W H).app _ z)) := by
  let R := algebraVertex (groundSemifreeObj k)
  rintro ⟨σ, hσ, h₂, h₁, h₀⟩
  have := quasicategory_mod R
  have halg : qcohFamily W ≫ moduleFamilyToAlgebra k = fst _ _ ≫ dgPoints.algebra W := by
    have := qcohFamily_comp_proj W =≫ fst _ _
    rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_fst, lift_fst] at this
  have hfin : qcohFamily W ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have := qcohFamily_comp_proj W =≫ snd _ _
    rwa [moduleFamilyProj, Category.assoc, Category.assoc, lift_snd, lift_snd,
      SSet.comp_const] at this
  let ψ : (QCoh W : SSet.{u + 1}) ⟶ Mod R :=
    Subcomplex.lift (lift (SSet.const z) (𝟙 _) ≫ qcohFamily W) (range_le_fibre _ _ _ (by
      rw [Category.assoc, halg, lift_fst_assoc, SSet.const_comp, hz]))
  have hψ : ∀ A : (QCoh W : SSet.{u + 1}) _⦋0⦌, (ψ.app _ A).1 = (sectionMap W A).app _ z :=
    fun A => by
      rw [sectionMap_eq_qcohFamily]
      exact congrArg ((qcohFamily W).app _) (Prod.ext (InfinityCat.const_app_zero z A)
        (InfinityCat.const_app_zero A z).symm)
  let a := ψ.app _ H
  let b := ψ.app _ G
  let q : Edge a b := r.map ψ
  have hq : IsIso (homMk q.toTruncated) := by
    rw [← isInvertibleEdge_iff_isIso_homMk]
    obtain ⟨I⟩ := hr
    exact ⟨(I.map ψ).ofEq rfl⟩
  obtain ⟨na, nb, hna, hnb, hn⟩ := exists_natural_negEdges q
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hfin (op ⦋1⦌)) _).trans
      (InfinityCat.const_app_one _ _))
  obtain ⟨c⟩ := nonempty_compStruct_transfer q (ma := Edge.id a) (mb := Edge.id b)
    ((congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm))
    hn (Edge.CompStruct.mk ⟨σ, hσ⟩
      (Subtype.ext (h₂.trans (congrArg ((moduleFamily k).σ 0) (hψ H)).symm))
      (Subtype.ext (h₀.trans (congrArg ((moduleFamily k).σ 0) (hψ H)).symm))
      (Subtype.ext (h₁.trans ((congrArg (fun v : (moduleFamily k) _⦋0⦌ =>
        SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩)) (hψ H).symm).trans hna.symm))))
  have hb : b.1 = (groundUnitObject k).1.1 := (hψ G).trans hG
  exact not_isNegationEdge_free k ⟨c.simplex.1, c.simplex.2,
    (congrArg Subtype.val c.d₂).trans (congrArg ((moduleFamily k).σ 0) hb),
    (congrArg Subtype.val c.d₁).trans (hnb.trans (congrArg (fun v : (moduleFamily k) _⦋0⦌ =>
      SemifreeTuple.negEdge (v.obj ⟨⟨0⟩⟩)) hb)),
    (congrArg Subtype.val c.d₀).trans (congrArg ((moduleFamily k).σ 0) hb)⟩

end LanglandsTheory

end

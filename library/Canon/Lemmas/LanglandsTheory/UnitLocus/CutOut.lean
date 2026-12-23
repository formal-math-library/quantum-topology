import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.UnitLocus.Modification

/-!
# The unit locus of the Beilinson–Drinfeld Grassmannian is cut out

The points of the Grassmannian whose trivialisation extends over the points, the unit locus, are
cut out by finitely many functions at each point, so they and the points avoiding them are cut-out
loci and Kashiwara's theorem applies to them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.UnitLocus.unitLocus`: the points with trivial modification.

## Main results

* `LanglandsTheory.UnitLocus.cutOut_unitLocus`: the unit locus is cut out.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation DerivedGeometry

namespace LanglandsTheory.UnitLocus

/-- Along an identity of operations the nodes of all labels lie over each other. -/
theorem le_lift_eqToHom {ρ ρ' : FactorisationOperation.{u + 1}} {f : ρ ⟶ ρ'} (e : ρ = ρ')
    (hf : f = eqToHom e) (h : (colour ρ).isHecke = true) (h' : (colour ρ').isHecke = true) :
    ((ChainPoint.startNode h).around Set.univ ≤
        ((ChainPoint.startNode h').around Set.univ).lift f) ∧
      ((ChainPoint.endNode h).around Set.univ ≤
        ((ChainPoint.endNode h').around Set.univ).lift f) ∧
      ((ChainPoint.endNode h).offPoints Set.univ ≤
        ((ChainPoint.endNode h').offPoints Set.univ).lift f) ∧
      Set.univ ⊆ labelMap f '' Set.univ := by
  subst e
  rw [eqToHom_refl] at hf
  subst hf
  simp only [ChainNode.lift_id]
  exact ⟨le_rfl, le_rfl, le_rfl, fun j _ => ⟨j, trivial, labelMap_id j⟩⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {n : ℕ}

/-- The start agrees with the end off the points. -/
theorem startNode_le_offPoints (A : RootedGrassmannianPoint k H X n) :
    (ChainPoint.startNode A.isHecke).around Set.univ ≤
      (ChainPoint.endNode A.isHecke).offPoints Set.univ :=
  ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial

/-- The modification of a point is trivial: its trivialisation, seen off the points in the second
bundle, extends over the points. -/
def IsTrivialModification (A : RootedGrassmannianPoint k H X n) : Prop :=
  SectionExtends A.point.chain (startNode_le_offPoints A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) A.frame

variable (k H X n) in
/-- The points of the Grassmannian with trivial modification. -/
def unitLocus : Set (grassmannianGerbe k H X n).obj :=
  {A | IsTrivialModification A.obj}

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (n : ℕ)

variable (k H X) in
/-- **The unit locus and the points avoiding it are cut out.** -/
theorem cutOut_unitLocus :
    Kashiwara.CutOut (grassmannianGerbe k H X n) (unitLocus k H X n)
      (Kashiwara.avoiding _ (unitLocus k H X n)) := by
  refine Kashiwara.cutOut_avoiding fun A => ?_
  obtain ⟨T, hT⟩ := exists_finset_sectionExtends A.obj.point.chain (startNode_le_offPoints A.obj)
    ((ChainPoint.endNode A.obj.isHecke).around_le_offPoints Set.univ) rfl rfl rfl A.obj.frame
    A.obj.frame_proj
  refine ⟨T, fun B φ => ?_⟩
  obtain ⟨hl₀, hl₁, hlm, hsub⟩ := le_lift_eqToHom _ φ.hom.operation_eq A.obj.isHecke B.obj.isHecke
  exact hT B.obj.point.chain φ.hom.hom.chain (startNode_le_offPoints B.obj)
    ((ChainPoint.endNode B.obj.isHecke).around_le_offPoints Set.univ) hl₀ hl₁ hlm rfl rfl rfl hsub
    B.obj.frame B.obj.frame_proj φ.hom.frame_eq

end LanglandsTheory.UnitLocus

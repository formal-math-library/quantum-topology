import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.FrameLattice
import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart

/-!
# Cuts over the output of an operation

A map of operations that is a change of names of one onto the output of another matches the labels
and takes the first and the last cut there to the first and the last of the whole; a chain is framed
in its own first bundle.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.startInputs`, `LanglandsTheory.Hecke.endInputs`: the first and the last cut.
* `LanglandsTheory.Hecke.labelsAt`, `LanglandsTheory.Hecke.inputsAt`: changes of names.
* `LanglandsTheory.Hecke.startBase`, `LanglandsTheory.Hecke.startFrame`: the frame in the first bundle.

## Main results

* `LanglandsTheory.Hecke.outputMap_facts`, `LanglandsTheory.Hecke.identityMap_facts`
* `LanglandsTheory.Hecke.cut_le_lift`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Operations

variable {ρ σ σ' : FactorisationOperation.{w}}

/-- No modification made. -/
abbrev startInputs (σ : FactorisationOperation.{w}) : InputSet σ :=
  ⟨∅, Set.empty_subset _, fun _ _ _ h => h.elim⟩

/-- Every modification made. -/
abbrev endInputs (σ : FactorisationOperation.{w}) : InputSet σ :=
  ⟨heckeInputs σ, subset_rfl, fun _ _ h _ => (mem_heckeInputs_of_precedes h).1⟩

/-- Labels under an equality of operations. -/
abbrev labelsAt (e : σ = ρ) (j : Label ρ) : Label σ :=
  cast (congrArg Label e.symm) j

/-- Inputs under an equality of operations. -/
abbrev inputsAt (e : σ = ρ) (U : InputSet ρ) : InputSet σ :=
  cast (congrArg InputSet e.symm) U

theorem inputsAt_start (e : σ = ρ) : inputsAt e (startInputs ρ) = startInputs σ := by
  subst e; rfl

theorem inputsAt_end (e : σ = ρ) : inputsAt e (endInputs ρ) = endInputs σ := by
  subst e; rfl

theorem bijective_labelsAt (e : σ = ρ) : Function.Bijective (labelsAt e) := by
  subst e
  exact Function.bijective_id

/-- The labels where two cuts differ under an equality of operations. -/
theorem changedLabels_inputsAt (e : σ = ρ) (h : (colour ρ).isHecke = true)
    (h' : (colour σ).isHecke = true) (U U' : InputSet ρ) :
    changedLabels (fullNode h' (inputsAt e U) ∅) (fullNode h' (inputsAt e U') ∅) =
      labelsAt e '' changedLabels (fullNode h U ∅) (fullNode h U' ∅) := by
  subst e
  exact (Set.image_id _).symm

/-- **An equality of operations changes names only.** -/
theorem identityMap_facts {o : σ ⟶ σ'} (e : σ = ρ) (e' : σ' = ρ)
    (ho : o = eqToHom (e.trans e'.symm)) :
    inputsBelow o = heckeInputs σ ∧ Function.Bijective (labelMap o) ∧
      (∀ j, labelMap o (labelsAt e' j) = labelsAt e j) ∧
        ∀ (h : (colour σ).isHecke = true) (h' : (colour σ').isHecke = true) (U : InputSet ρ),
          fullNode h (inputsAt e U) ∅ ≤ (fullNode h' (inputsAt e' U) ∅).lift o := by
  subst e e' ho
  refine ⟨?_, ?_, fun j => labelMap_id j, fun h h' U => ?_⟩
  · exact Set.Subset.antisymm inputsBelow_subset fun a ha => ⟨ha.1, a, trivial, rfl, ha.2⟩
  · show Function.Bijective (labelMap (𝟙 _))
    have : labelMap (𝟙 _) = id := funext (labelMap_id (ρ := σ'))
    exact this ▸ Function.bijective_id
  · exact (ChainNode.lift_id (fullNode h U ∅)).ge

/-- The first and last cuts go to the first and last cuts. -/
theorem cut_le_lift {o : σ ⟶ σ'} (hb : inputsBelow o = heckeInputs σ)
    (hl : Function.Surjective (labelMap o)) (h : (colour σ).isHecke = true)
    (h' : (colour σ').isHecke = true) :
    fullNode h (startInputs σ) ∅ ≤ (fullNode h' (startInputs σ') ∅).lift o ∧
      fullNode h (endInputs σ) ∅ ≤ (fullNode h' (endInputs σ') ∅).lift o := by
  have hpred : predecessors σ (inputsBelow o) = ∅ :=
    Set.eq_empty_of_forall_notMem fun a ⟨ha, b, _, hab⟩ => by
      obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
      exact ha (hb ▸ (mem_heckeInputs_of_precedes hc).1)
  constructor <;> refine le_of_eq (ChainNode.ext (Set.image_univ.trans hl.range_eq).symm
    (Set.image_empty _).symm ?_)
  · show ∅ = inputsOver o ∅ ∪ predecessors σ (inputsBelow o)
    rw [hpred, Set.union_empty]
    exact Eq.symm (Set.eq_empty_of_forall_notMem fun a ⟨_, _, hU, _⟩ => hU)
  · show heckeInputs σ = inputsOver o (heckeInputs σ') ∪ predecessors σ (inputsBelow o)
    rw [hpred, Set.union_empty]
    refine Set.Subset.antisymm (fun a ha => ?_) fun a ha => hb.le (mem_inputsBelow ha)
    obtain ⟨hk, a', -, hf, hr⟩ := hb.ge ha
    exact ⟨hk, a', ⟨o.pre.hecke_of_meets hf hk, hr⟩, hf, hr⟩

end Operations

/-- **A change of names onto the output of an operation.** -/
theorem outputMap_facts {ρ σ σ' : FactorisationOperation.{u + 1}} {o : σ ⟶ σ'} (e : σ = ρ)
    (e' : σ' = outputPart ρ) (ho : o = eqToHom e ≫ toOutputPart ρ ≫ eqToHom e'.symm) :
    inputsBelow o = heckeInputs σ ∧ Function.Bijective (labelMap o) ∧
      ∀ j, labelMap o (labelsAt e' j) = labelsAt e j := by
  subst e e'
  obtain rfl : o = toOutputPart σ := by simpa using ho
  refine ⟨inputsBelow_toOutputPart σ, ?_, fun j => labelMap_toOutputPart σ j⟩
  have : labelMap (toOutputPart σ) = id := funext (labelMap_toOutputPart σ)
  exact this ▸ Function.bijective_id

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) (hA : (colour A.operation).isHecke = true)

omit [IsAlgClosed k] in
theorem startBase_mem (i : ULift.{u} (Label A.operation)) :
    A.points i.down ∈ ((fullNode hA (startInputs _) ∅).disc A.points).points :=
  (ChainNode.mem_pointsAt _).2 ⟨i.down, Set.mem_univ _, rfl⟩

omit [IsAlgClosed k] in
theorem startBase_covers (q : testScheme A.algebra ⟶ X)
    (hq : q ∈ ((fullNode hA (startInputs _) ∅).disc A.points).points) :
    ∃ i : ULift.{u} (Label A.operation), A.points i.down = q := by
  obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact ⟨⟨j⟩, rfl⟩

/-- The first bundle of a chain, on the disc of its labelled points. -/
def startBase : FrameBase X H (ULift.{u} (Label A.operation)) where
  disc := (fullNode hA (startInputs _) ∅).disc A.points
  punctured_eq := Finset.eq_empty_of_forall_notMem fun _ hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1
  tuple i := A.points i.down
  mem := startBase_mem A hA
  covers := startBase_covers A hA
  bundle := A.torsor (fullNode hA (startInputs _) ∅)
  restriction := (exists_affineRestriction (A.torsor (fullNode hA (startInputs _) ∅)) _).some

/-- The frame of a chain in its first bundle. -/
def startFrame : Frame (startBase A hA) A where
  isHecke := hA
  map := 𝟙 A.algebra
  label := ULift.up
  surjective_label i := ⟨i.down, rfl⟩
  points_eq j := ((congrArg (· ≫ A.points j) (PuncturedDiscData.testHom_id _)).trans
    (Category.id_comp _)).symm
  top := (A.restrict (le_topNode hA (fullNode hA (startInputs _) ∅) ∅)).compOver
    (MapOver.idMap _ rfl) (Category.comp_id _)

theorem startFrame_label : (startFrame A hA).label = ULift.up :=
  rfl

end LanglandsTheory.Hecke

/-
The signs over a cylinder along a path of complex structures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TurnedStructures
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels

/-!
# Paths of complex structures over a cylinder

Signs of the operators over the cylinder over a three-orbifold are in normal form with respect to
the complex structure of a one-form of length one on the slice.  If the one-form moves, these signs
are carried along, and the signs between critical connections stay the same.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.LabelSigns.IsNormal.exists_of_path`: **the signs between
  critical connections** do not depend on the complex structure.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (IsLabelling IsLineModel IsMultiple)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

/-- The operators over the cylinder with their terms. -/
private theorem isLineModel (N : SliceDatum I) :
    IsLineModel atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) (by norm_num) a) N.conjugateJets
      N.conjugateLp conjugateTerm N.bundle.cylinder.imaginaryForms.jetValue N.valueTerm N.line (-1)
      (N.lines (-1)) where
  map_one := valueTerm_one
  map_mul b b' := valueTerm_comp fun _ => rfl
  map_add := valueTerm_add
  map_smul := valueTerm_smul
  continuous := continuous_valueTerm
  line_add := line_add
  mem_iff := Iff.rfl
  injective := injective_line_const
  line_conj g β K := line_conjugateJets g (fun _ => carriesTerm_conjugateTerm g β) K
  conj_mem g := conjugate_mem g
  isCarried := (isLineAction_lines (by norm_num) (β := fun B : {B // N.term.IsCritical B} =>
    N.term.limitTerm B.2.1) conjugateTerm_limitTerm).isCarried
  isBoundedBy := ⟨4, .of_forall fun a => eventually_isBoundedBy_cuts (by norm_num) a⟩
  isGlueing {β γ δ} hβ hγ hδ := .of_forall fun a => isGlueing_lines (by norm_num)
    (β := fun s : {β : N.ZeroTerm // (N.line (.const ℝ β)).IsInvertible} => s.1) (fun s => s.2) a
    ⟨β, hβ⟩ ⟨γ, hγ⟩ ⟨δ, hδ⟩
  exists_isMoving := exists_isMoving_lines (by norm_num)

/-- The complex structure of a one-form with its complex linear limits. -/
private theorem isLabelling (hN : N.term.IsRegular) (v : N.UnitForm) :
    IsLabelling N.conjugateJets N.conjugateLp conjugateTerm
      N.bundle.cylinder.imaginaryForms.jetValue N.valueTerm N.line (N.lines (-1)) v.product
        v.commutator v.jetStructure (Label.term : Label v → N.ZeroTerm) where
  mul_self := v.product_comp_self
  comp_self := v.jetStructure_comp_self
  value := v.jetValue_jetStructure
  line := v.line_jetStructure
  comm := conjugateJets_jetStructure v
  comm' := conjugateLp_lpStructure v
  smul g s := by
    rcases s with B | β
    exacts [(conjugateTerm_limitTerm g B).symm, rfl]
  isInvertible := Label.isInvertible_line hN
  injective := Subtype.val_injective
  line_comp t := t.2.2
  exists_eq hβ h := ⟨⟨_, hβ, h⟩, rfl⟩
  isAlmostComplex {t t'} _ hT := isAlmostComplex_of_mem_lines (by norm_num) (β := t) (β' := t') hT

private theorem term_inl (v : N.UnitForm) (B : {B // N.term.IsCritical B}) :
    Label.term (.inl B : Label v) = N.term.limitTerm B.2.1 := rfl

/-- **A path of complex structures** keeps the signs between critical connections. -/
theorem LabelSigns.IsNormal.exists_of_path (hN : N.term.IsRegular)
    {f : Icc (0 : ℝ) 1 → N.UnitForm} (h : Continuous fun s => (f s).product)
    (h' : Continuous fun s => (f s).jetStructure)
    {σ : LabelSigns (f ⟨0, by simp⟩)} (hσ : σ.IsNormal) :
    ∃ σ' : LabelSigns (f ⟨1, by simp⟩), σ'.IsNormal ∧ ∀ X Y : {B // N.term.IsCritical B},
      IsMultiple 1 (N.lines (-1) (Label.term (.inl X : Label (f ⟨0, by simp⟩)))
        (Label.term (.inl Y : Label (f ⟨0, by simp⟩)))) (σ (.inl X) (.inl Y))
          (σ' (.inl X) (.inl Y)) :=
  N.isLineModel.exists_isNormalLine (fun s => isLabelling hN (f s)) h h'
    (fun s s' B => (term_inl (f s') B).trans (term_inl (f s) B).symm) hσ _

end FurtherProofs.Orbifold.SliceDatum

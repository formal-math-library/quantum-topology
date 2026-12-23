/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightImage

/-!
# The weight of a coupon between slits

The strands at a coupon have slits, each with an upper and a lower label.  A morphism between the
products of the colours of these slits gives a number for cells below and above the coupon, between
two sides from the bottom to the top.  It is computed with the labels of finitely many degrees and
does not depend on the set of degrees.

## Main definitions

* `FurtherTheorems.GraphHQFT.slit`: the colour of a slit.
* `FurtherTheorems.GraphHQFT.pairingIn`: the number in a finite set of degrees.
* `FurtherTheorems.GraphHQFT.couponWeight`: the number.

## Main results

* `FurtherTheorems.GraphHQFT.couponWeight_eq`: it is the same in all sets that have the degrees there.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v u

noncomputable section

namespace FieldTheoryResults.CouponRows

/-- The labels of a cell. -/
def Cell.labels {J I₀ : Type*} (y : Cell J I₀) : List J :=
  [y.upLeft, y.downLeft, y.upRight, y.cut, y.side]

theorem Cell.map_congr {J J' I₀ : Type*} {e e' : J → J'} {y : Cell J I₀}
    (h : ∀ j ∈ y.labels, e j = e' j) : y.map e = y.map e' := by
  simp only [Cell.labels, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  simp only [Cell.map, h]

end FieldTheoryResults.CouponRows

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open _root_.StateSum (slotsObj scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {ι : Type}

/-- A label of a degree in the finite set `E`. -/
abbrev labelIn {E : Finset G} (j : R.Label) (h : j.1 ∈ E) : R.FinLabel E :=
  ⟨⟨j.1, h⟩, j.2⟩

section Degrees

variable [Finite ι] (hi lo : ι → R.Label) (r : List (G × ι)) (v t : R.Label)
  {l : List (Cell R.Label ℕ)}

variable (l) in
/-- The degrees of slits, inputs, sides and cells at a coupon. -/
def weightDegrees : Finset G :=
  haveI := Classical.decEq G
  (Set.finite_range fun a => (hi a).1).toFinset ∪ (Set.finite_range fun a => (lo a).1).toFinset ∪
    (r.map fun s => s.1⁻¹).toFinset ∪ ((v :: t :: l.flatMap Cell.labels).map Sigma.fst).toFinset

theorem slit_mem_weightDegrees (a : ι) :
    (hi a).1 ∈ weightDegrees hi lo r v t l ∧ (lo a).1 ∈ weightDegrees hi lo r v t l := by
  classical
  simp [weightDegrees]

theorem input_mem_weightDegrees {s : G × ι} (hs : s ∈ r) :
    s.1⁻¹ ∈ weightDegrees hi lo r v t l := by
  classical
  simp only [weightDegrees, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact .inl (.inr ⟨s, hs, rfl⟩)

theorem side_mem_weightDegrees :
    v.1 ∈ weightDegrees hi lo r v t l ∧ t.1 ∈ weightDegrees hi lo r v t l := by
  classical
  simp [weightDegrees]

theorem cell_mem_weightDegrees {y : Cell R.Label ℕ} (hy : y ∈ l) {j : R.Label}
    (hj : j ∈ y.labels) : j.1 ∈ weightDegrees hi lo r v t l := by
  classical
  simp only [weightDegrees, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_cons,
    List.mem_flatMap]
  exact .inr ⟨j, .inr (.inr ⟨y, hy, hj⟩), rfl⟩

end Degrees

variable (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

/-- The colour of the slit with the upper label `hi a` and the lower label `lo a`. -/
abbrev slit (hi lo : ι → R.Label) (a : ι) : γ.GCentre :=
  induced (R.isRepresentative 1) (R.obj (lo a) ⊗ ((R.obj (hi a))ᘁ : C))

variable {hi lo : ι → R.Label} {r r' : List (G × ι)}
  (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
    rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r')

open scoped Classical in
/-- The number that a morphism between slits gives for cells whose labels have degrees in a finite
set: the action of its mate on the cells `l` below it, paired with the cells `l'` above it. -/
def pairingIn {E : Finset G} (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E) (v t : R.FinLabel E)
    (l l' : List (Cell (R.FinLabel E) ℕ)) : k :=
  segPairing (_root_.StateSum.Graded.label R.S E)
    (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
    (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) R.isRepresentative
    (deg := _root_.StateSum.Graded.labelDeg E)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E).mem
    (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
    (fun _ : Fin 1 => r) (fun _ => r') (fun _ => 1)
    (fun _ => rowMate hγ R cr E (fun a => labelIn (hi a) (hE a).1)
      (fun a => labelIn (lo a) (hE a).2) r r' f) 0 v t l l'

/-- The mate of a morphism between slits is the same in more degrees. -/
theorem rowMate_mono {E E' : Finset G} (h : E ⊆ E') (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E) :
    rowMate hγ R cr E' (fun a => labelIn (hi a) (h (hE a).1))
        (fun a => labelIn (lo a) (h (hE a).2)) r r' f ≍
      rowMate hγ R cr E (fun a => labelIn (hi a) (hE a).1)
        (fun a => labelIn (lo a) (hE a).2) r r' f := by
  refine DefectTQFT.SurgeryHQFT.rightMate_heq _ _ _ _ ?_ ?_ ?_ ?_ _
  · exact slotsObj_map (mapLabel R h) (_root_.StateSum.Graded.label R.S E')
      (fun j => ((_root_.StateSum.Graded.label R.S E' j)ᘁ : C))
      (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2) _ _
  · exact slotsObj_map (mapLabel R h) (_root_.StateSum.Graded.label R.S E')
      (fun j => ((_root_.StateSum.Graded.label R.S E' j)ᘁ : C))
      (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2) _ _
  · exact rowPairing_map R.isRepresentative hγ.anchor cr (mapLabel R h)
      (fun j => R.finTraceDual j) (fun a => labelIn (hi a) (hE a).1)
      (fun a => labelIn (lo a) (hE a).2) (scalarDim_reps_ne_zero hγ R) _
  · exact rowPairing_map R.isRepresentative hγ.anchor cr (mapLabel R h)
      (fun j => R.finTraceDual j) (fun a => labelIn (hi a) (hE a).1)
      (fun a => labelIn (lo a) (hE a).2) (scalarDim_reps_ne_zero hγ R) _

/-- **The number is the same in more degrees.** -/
theorem pairingIn_mono {E E' : Finset G} (h : E ⊆ E') (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
    (hr : ∀ s ∈ r, s.1⁻¹ ∈ E) (v t : R.FinLabel E) (l l' : List (Cell (R.FinLabel E) ℕ)) :
    pairingIn hγ cr f (fun a => ⟨h (hE a).1, h (hE a).2⟩) (mapLabel R h v) (mapLabel R h t)
        (l.map (Cell.map (mapLabel R h))) (l'.map (Cell.map (mapLabel R h))) =
      pairingIn hγ cr f hE v t l l' := by
  classical
  refine segPairing_map (mapLabel R h) _ _ _ _ _ _ _
    (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
    (mapLabel_injective R h) _ _ _ _ _ 0 (rowMate_mono hγ cr f h hE) (fun s hs j => ?_) _ _ _ _
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
  have hd : (moveLabel 1 a).1⁻¹ ∈ E := by simpa [moveLabel] using hr a ha
  exact cutPi_map (mapLabel R h) _ _ _ _ _ _ _ (mapLabel_injective R h) _
    (_root_.StateSum.isResolution_cutIota (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E) R.isRepresentative _
      (_root_.StateSum.Graded.covers_label R.isRepresentative E hd))
    (_root_.StateSum.isResolution_cutIota (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E') R.isRepresentative _
      (_root_.StateSum.Graded.covers_label R.isRepresentative E' (h hd))) j

variable [Finite ι]

/-- **The number that a morphism between slits gives** for the cells `l` below and `l'` above it,
between the sides `v` and `t`. -/
def couponWeight (v t : R.Label) (l l' : List (Cell R.Label ℕ)) : k :=
  let j₀ : R.FinLabel (weightDegrees hi lo r v t (l ++ l')) :=
    labelIn v (side_mem_weightDegrees hi lo r v t).1
  pairingIn hγ cr f (slit_mem_weightDegrees hi lo r v t) j₀ (finLabel R _ j₀ t)
    (l.map (Cell.map (finLabel R _ j₀))) (l'.map (Cell.map (finLabel R _ j₀)))

/-- **The number is computed in any set of degrees** that has those at the coupon. -/
theorem couponWeight_eq {E : Finset G} (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
    (hr : ∀ s ∈ r, s.1⁻¹ ∈ E) {v t : R.Label} (hv : v.1 ∈ E) (ht : t.1 ∈ E)
    {l l' : List (Cell R.Label ℕ)} (hl : ∀ y ∈ l ++ l', ∀ j ∈ y.labels, j.1 ∈ E)
    (j₀ : R.FinLabel E) :
    couponWeight hγ cr f v t l l' =
      pairingIn hγ cr f hE (finLabel R E j₀ v) (finLabel R E j₀ t)
        (l.map (Cell.map (finLabel R E j₀))) (l'.map (Cell.map (finLabel R E j₀))) := by
  classical
  have key : ∀ {E E' : Finset G} (h : E ⊆ E') (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
      (_ : ∀ s ∈ r, s.1⁻¹ ∈ E) (_ : v.1 ∈ E) (_ : t.1 ∈ E)
      (_ : ∀ y ∈ l ++ l', ∀ j ∈ y.labels, j.1 ∈ E) (j₀ : R.FinLabel E) (j₀' : R.FinLabel E'),
      pairingIn hγ cr f (fun a => ⟨h (hE a).1, h (hE a).2⟩) (finLabel R E' j₀' v)
          (finLabel R E' j₀' t) (l.map (Cell.map (finLabel R E' j₀')))
          (l'.map (Cell.map (finLabel R E' j₀'))) =
        pairingIn hγ cr f hE (finLabel R E j₀ v) (finLabel R E j₀ t)
          (l.map (Cell.map (finLabel R E j₀))) (l'.map (Cell.map (finLabel R E j₀))) := by
    intro E E' h hE hr hv ht hl j₀ j₀'
    have hm : ∀ m : List (Cell R.Label ℕ), (∀ y ∈ m, ∀ j ∈ y.labels, j.1 ∈ E) →
        m.map (Cell.map (finLabel R E' j₀')) =
          (m.map (Cell.map (finLabel R E j₀))).map (Cell.map (mapLabel R h)) := fun m hm => by
      rw [List.map_map]
      exact List.map_congr_left fun y hy => Cell.map_congr fun j hj =>
        finLabel_of_subset R h j₀ j₀' (hm y hy j hj)
    rw [finLabel_of_subset R h j₀ j₀' hv, finLabel_of_subset R h j₀ j₀' ht,
      hm l fun y hy => hl y (List.mem_append_left _ hy),
      hm l' fun y hy => hl y (List.mem_append_right _ hy)]
    exact pairingIn_mono hγ cr f h hE hr _ _ _ _
  have hv' := side_mem_weightDegrees hi lo r v t (l := l ++ l')
  set D := weightDegrees hi lo r v t (l ++ l')
  have e : labelIn v hv'.1 = finLabel R D (labelIn v hv'.1) v := by
    simp [finLabel, hv'.1]
  refine Eq.trans ?_ (key (Finset.subset_union_left (s₂ := D)) hE hr hv ht hl j₀
    (mapLabel R Finset.subset_union_left j₀))
  refine Eq.trans ?_ (key (Finset.subset_union_right (s₁ := E)) (slit_mem_weightDegrees hi lo r v t)
    (fun s hs => input_mem_weightDegrees hi lo r v t hs) hv'.1 hv'.2
    (fun y hy j hj => cell_mem_weightDegrees hi lo r v t hy hj) (labelIn v hv'.1) _).symm
  rw [← e]
  rfl

end FurtherTheorems.GraphHQFT

end

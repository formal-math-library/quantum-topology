/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.MovedImage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualPairing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StrandMate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowTrace

/-!
# The weight of a coupon as a trace

The weight of a coupon between slits is the trace of a composite: of the vectors of its inputs, its
colour, and the covectors of its outputs, for the dual labels.

## Main definitions

* `FurtherTheorems.GraphHQFT.dualLabel`: the dual of a label.

## Main results

* `FurtherTheorems.GraphHQFT.couponWeight_eq_trace`: the weight for lists of cells.
* `FurtherTheorems.GraphHQFT.pageWeight_eq_trace`: the weight for labels and states on the pages.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open FurtherTheory.GraphHQFT (map_moveLabel_one movedHom_one)
open _root_.StateSum (scalarTraceForm)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

/-- Cells with labels renamed back. -/
theorem map_map_cells {J J' I₀ : Type*} {e : J → J'} {e' : J' → J} {w : List (Cell J I₀)}
    (h : ∀ z ∈ w, ∀ j ∈ z.labels, e' (e j) = j) : (w.map (Cell.map e)).map (Cell.map e') = w := by
  rw [List.map_map]
  exact (List.map_congr_left fun z hz =>
    (Cell.map_congr (e := e' ∘ e) (e' := id) (h z hz) : _ = z)).trans (List.map_id w)

theorem pageCells_comp {n : ℕ} (hn : 0 < n) {J J' I₀ : Type*} (e : J → J') (χ : couponPage n → J)
    (s : couponPage n → I₀) : pageCells hn (e ∘ χ) s = (pageCells hn χ s).map (Cell.map e) := by
  rw [pageCells, pageCells, List.map_ofFn]
  rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} {ι : Type} {V : ι → γ.GCentre}

/-- The trivial change of the colours of a coupon does not matter. -/
theorem rowVector_moved (S : BraidedGCrossed k G γ.GCentre) {J I₀ : Type*} [DecidableEq J]
    (T : J → C) (X : ∀ (s : G × ι) (v : J) (y : Cell J I₀),
      T v ⟶ ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side)
    (Y : ∀ (s : G × ι) (v : J) (y : Cell J I₀), ((S.action.F s.1).obj (V s.2)).1 ⊗ T y.side ⟶ T v)
    {r r' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r') (t v : J) (l l' : List (Cell J I₀)) :
    rowVector S V T X t (r.map (moveLabel 1)) v l ≫ (movedHom S 1 f).f ▷ T t ≫
        rowCovector S V T Y t (r'.map (moveLabel 1)) v l' =
      rowVector S V T X t r v l ≫ f.f ▷ T t ≫ rowCovector S V T Y t r' v l' := by
  have h := rowVector_eqToHom X t (map_moveLabel_one r) (rfl : v = v) (rfl : l = l)
  have h' := rowCovector_eqToHom Y t (map_moveLabel_one r').symm (rfl : v = v) (rfl : l' = l')
  rw [eqToHom_refl, Category.id_comp] at h
  rw [eqToHom_refl, Category.comp_id] at h'
  have hm : (movedHom S 1 f).f = (eqToHom (congrArg (rowObj S V) (map_moveLabel_one r))).f ≫ f.f ≫
      (eqToHom (congrArg (rowObj S V) (map_moveLabel_one r').symm)).f :=
    congrArg (·.f) (movedHom_one V f)
  rw [← h, ← h', hm]
  simp only [comp_whiskerRight, Category.assoc]

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {R R' : Reps k γ}
  (D : R.Dual R')

include D in
/-- The degree of the dual of a label. -/
theorem component_dual_iff (j : R.Label) (g : G) :
    γ.component g (R'.obj (D.label.symm j)) ↔ j.1 = g⁻¹ := by
  rw [R'.component_obj_iff, ← inv_inj, ← D.label_fst, Equiv.apply_symm_apply]

variable (E : Finset G)

/-- The dual of a label of finitely many degrees. -/
abbrev dualLabel (j : R.FinLabel E) : R'.Label := D.label.symm (R.incl E j)

/-- The pairing of the dual of a label with its object. -/
@[instance_reducible]
def dualPairing (j : R.FinLabel E) : ExactPairing (R'.obj (dualLabel D E j)) (finObj R j) :=
  D.pairingOf (D.label.apply_symm_apply _)

variable [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] (hγ : γ.IsGFusion k)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

open scoped Classical in
/-- The pairing of the rows of a coupon for labels of finitely many degrees. -/
theorem pairingIn_eq_trace (m : ∀ a, SlitMap R (V a))
    (hE : ∀ a, (m a).hi.1 ∈ E ∧ (m a).lo.1 ∈ E)
    (y : ∀ a, R'.obj (D.label.symm (m a).hi) ⟶ R'.obj (D.label.symm (m a).lo) ⊗ (V a).1)
    (y' : ∀ a, R'.obj (D.label.symm (m a).lo) ⊗ (V a).1 ⟶ R'.obj (D.label.symm (m a).hi))
    (hy : ∀ a, letI := D.pairingOf (D.label.apply_symm_apply (m a).hi)
      letI := D.pairingOf (D.label.apply_symm_apply (m a).lo)
      rightMate (R'.obj (D.label.symm (m a).hi)) (R.obj (m a).hi)
        (R'.obj (D.label.symm (m a).lo) ⊗ (V a).1)
        (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (y a) = slitCovector R (m a).q ((V a).1ᘁ : C))
    (hy' : ∀ a, letI := D.pairingOf (D.label.apply_symm_apply (m a).hi)
      letI := D.pairingOf (D.label.apply_symm_apply (m a).lo)
      rightMate (R'.obj (D.label.symm (m a).lo) ⊗ (V a).1) (((V a).1ᘁ : C) ⊗ R.obj (m a).lo)
        (R'.obj (D.label.symm (m a).hi))
        (R.obj (m a).hi) (y' a) = slitVector R hγ (m a).p ((V a).1ᘁ : C))
    {r r' : List (G × ι)} (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') (v t : R.FinLabel E)
    (x x' : List (Cell (R.FinLabel E) ℕ)) :
    pairingIn hγ cr (slitHom hγ cr m f) hE v t x x' =
      (x'.map fun z => scalarDim k (finObj R z.cut)).prod *
        scalarTraceForm k (R'.obj (dualLabel D E v))
        (rowVector (Crossing.structure' hγ.anchor cr) V (fun j => R'.obj (dualLabel D E j))
            (strandVector cr (T := fun j => R'.obj (dualLabel D E j))
              (hi := fun a => labelIn (m a).hi (hE a).1) (lo := fun a => labelIn (m a).lo (hE a).2)
              (fun a b c => R'.B (dualLabel D E a) (dualLabel D E b) (dualLabel D E c))
              (fun a b c => R'.B' (dualLabel D E a) (dualLabel D E b) (dualLabel D E c)) y) t r v
            x' ≫ f.f ▷ R'.obj (dualLabel D E t) ≫
          rowCovector (Crossing.structure' hγ.anchor cr) V (fun j => R'.obj (dualLabel D E j))
            (strandCovector cr (T := fun j => R'.obj (dualLabel D E j))
              (hi := fun a => labelIn (m a).hi (hE a).1) (lo := fun a => labelIn (m a).lo (hE a).2)
              (fun a b c => R'.B (dualLabel D E a) (dualLabel D E b) (dualLabel D E c))
              (fun a b c => R'.B' (dualLabel D E a) (dualLabel D E b) (dualLabel D E c)) y') t r'
            v x) := by
  have hX := comp_cellCovector_eq (V := V) (hi := fun a => labelIn (m a).hi (hE a).1)
    (lo := fun a => labelIn (m a).lo (hE a).2) (q := fun a => (m a).q) (y := y) cr hγ
    (P := dualPairing D E) (fun j => component_dual_iff D (R.incl E j))
    (fun a b c => D.mate_B (D.label.apply_symm_apply (R.incl E a))
      (D.label.apply_symm_apply (R.incl E b)) (D.label.apply_symm_apply (R.incl E c)))
    (fun a b c => D.mate_B' (D.label.apply_symm_apply (R.incl E a))
      (D.label.apply_symm_apply (R.incl E b)) (D.label.apply_symm_apply (R.incl E c))) hy
  have hY := cellVector_comp_eq (V := V) (hi := fun a => labelIn (m a).hi (hE a).1)
    (lo := fun a => labelIn (m a).lo (hE a).2) (p := fun a => (m a).p) (y := y') cr hγ
    (P := dualPairing D E) (fun j => component_dual_iff D (R.incl E j))
    (fun a b c => D.mate_B (D.label.apply_symm_apply (R.incl E a))
      (D.label.apply_symm_apply (R.incl E b)) (D.label.apply_symm_apply (R.incl E c)))
    (fun a b c => D.mate_B' (D.label.apply_symm_apply (R.incl E a))
      (D.label.apply_symm_apply (R.incl E b)) (D.label.apply_symm_apply (R.incl E c))) hy'
  exact (segPairing_eq_trace (T := fun j => R'.obj (dualLabel D E j)) (V := V)
    (hi := fun a => labelIn (m a).hi (hE a).1) (lo := fun a => labelIn (m a).lo (hE a).2)
    hγ cr (dualPairing D E) (fun a => (m a).q) (fun a => (m a).p) _ hX _ hY f v t x x').trans
      (congrArg (fun g => _ * scalarTraceForm k _ g) (rowVector_moved
        (Crossing.structure' hγ.anchor cr) (fun j => R'.obj (dualLabel D E j)) _ _ f t v x' x))

open scoped Classical in
/-- **The weight of a coupon** for lists of cells. -/
theorem couponWeight_eq_trace [Finite ι] (m : ∀ a, SlitMap R (V a)) {h l : ι → R'.Label}
    (hh : ∀ a, D.label (h a) = (m a).hi) (hl : ∀ a, D.label (l a) = (m a).lo)
    (y : ∀ a, R'.obj (h a) ⟶ R'.obj (l a) ⊗ (V a).1)
    (y' : ∀ a, R'.obj (l a) ⊗ (V a).1 ⟶ R'.obj (h a))
    (hy : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (h a)) (R.obj (m a).hi) (R'.obj (l a) ⊗ (V a).1)
        (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (y a) = slitCovector R (m a).q ((V a).1ᘁ : C))
    (hy' : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (l a) ⊗ (V a).1) (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (R'.obj (h a))
        (R.obj (m a).hi) (y' a) = slitVector R hγ (m a).p ((V a).1ᘁ : C))
    {r r' : List (G × ι)} (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') (v t : R'.Label)
    (x x' : List (Cell R'.Label ℕ)) :
    couponWeight hγ cr (slitHom hγ cr m f) (D.label v) (D.label t) (x.map (Cell.map D.label))
        (x'.map (Cell.map D.label)) =
      (x'.map fun z => R'.weight z.cut).prod * scalarTraceForm k (R'.obj v)
        (rowVector (Crossing.structure' hγ.anchor cr) V R'.obj (strandVector cr R'.B R'.B' y) t r v
            x' ≫ f.f ▷ R'.obj t ≫
          rowCovector (Crossing.structure' hγ.anchor cr) V R'.obj
            (strandCovector cr R'.B R'.B' y') t r' v x) := by
  obtain rfl : h = fun a => D.label.symm (m a).hi :=
    funext fun a => (D.label.eq_symm_apply).2 (hh a)
  obtain rfl : l = fun a => D.label.symm (m a).lo :=
    funext fun a => (D.label.eq_symm_apply).2 (hl a)
  obtain ⟨E, hE, hr, hv, ht, hx⟩ : ∃ E : Finset G, (∀ a, (m a).hi.1 ∈ E ∧ (m a).lo.1 ∈ E) ∧
      (∀ s ∈ r, s.1⁻¹ ∈ E) ∧ (D.label v).1 ∈ E ∧ (D.label t).1 ∈ E ∧
        ∀ z ∈ x ++ x', ∀ j ∈ z.labels, (D.label j).1 ∈ E := by
    refine ⟨weightDegrees (fun a => (m a).hi) (fun a => (m a).lo) r (D.label v) (D.label t)
      ((x ++ x').map (Cell.map D.label)), slit_mem_weightDegrees _ _ _ _ _,
      fun s hs => input_mem_weightDegrees _ _ _ _ _ hs, (side_mem_weightDegrees _ _ _ _ _).1,
      (side_mem_weightDegrees _ _ _ _ _).2, fun z hz j hj => ?_⟩
    exact cell_mem_weightDegrees _ _ _ _ _ (List.mem_map_of_mem hz)
      (List.mem_map_of_mem (f := D.label) hj : _ ∈ z.labels.map D.label)
  have hs : ∀ j, (D.label j).1 ∈ E → ∃ j₁ : R.FinLabel E, dualLabel D E j₁ = j := fun j hj =>
    ⟨labelIn (D.label j) hj, D.label.symm_apply_apply j⟩
  obtain ⟨v, rfl⟩ := hs v hv
  obtain ⟨t, rfl⟩ := hs t ht
  have hc : ∀ w : List (Cell R'.Label ℕ), (∀ z ∈ w, ∀ j ∈ z.labels, (D.label j).1 ∈ E) →
      ∃ w₁ : List (Cell (R.FinLabel E) ℕ), w₁.map (Cell.map (dualLabel D E)) = w := by
    refine fun w hw => ⟨w.map (Cell.map fun j => finLabel R E v (D.label j)),
      map_map_cells fun z hz j hj => ?_⟩
    have h := hw z hz j hj
    rw [dualLabel, finLabel, dif_pos h]
    exact D.label.symm_apply_apply j
  obtain ⟨x, rfl⟩ := hc x fun z hz => hx z (List.mem_append_left _ hz)
  obtain ⟨x', rfl⟩ := hc x' fun z hz => hx z (List.mem_append_right _ hz)
  have hw : ∀ w : List (Cell (R.FinLabel E) ℕ),
      ((w.map (Cell.map (dualLabel D E))).map (Cell.map D.label)).map (Cell.map (finLabel R E v)) =
        w := fun w => by
    have h : (w.map (Cell.map (dualLabel D E))).map (Cell.map D.label) =
        w.map (Cell.map (R.incl E)) := by
      rw [List.map_map]
      exact List.map_congr_left fun z _ => Cell.map_congr (e := D.label ∘ dualLabel D E) fun j _ =>
        D.label.apply_symm_apply _
    rw [h]
    exact map_map_cells fun z _ j _ => finLabel_incl v j
  have hd : ∀ j : R.FinLabel E, finLabel R E v (D.label (dualLabel D E j)) = j := fun j =>
    (congrArg (finLabel R E v) (D.label.apply_symm_apply _)).trans (finLabel_incl v j)
  have hl : ∀ z ∈ (x.map (Cell.map (dualLabel D E))).map (Cell.map D.label) ++
      (x'.map (Cell.map (dualLabel D E))).map (Cell.map D.label), ∀ j ∈ z.labels, j.1 ∈ E := by
    intro z hz j hj
    rw [← List.map_append] at hz
    obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
    obtain ⟨j, hj', rfl⟩ := List.mem_map.1 (show j ∈ z.labels.map D.label from hj)
    exact hx z hz' j hj'
  rw [couponWeight_eq hγ cr (slitHom hγ cr m f) hE hr hv ht hl v, hw, hw, hd, hd]
  have hi : Function.Injective (dualLabel D E) := D.label.symm.injective.comp (R.incl_injective E)
  refine (pairingIn_eq_trace D E hγ cr m hE y y' hy hy' f v t x x').trans
    (congrArg₂ (fun a g => a * scalarTraceForm k (R'.obj (dualLabel D E v)) g) ?_
      (congrArg₂ (fun g g' => g ≫ f.f ▷ R'.obj (dualLabel D E t) ≫ g') ?_ ?_))
  · rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
    rw [Function.comp_apply, ← _root_.StateSum.scalarTraceForm_id k hγ.unit_end]
    exact (R.weight_eq_scalarTraceForm (R.incl E z.cut)).symm.trans
      ((congrArg R.weight (D.label.apply_symm_apply _)).symm.trans (D.weight_label _))
  · exact rowVector_map (Crossing.structure' hγ.anchor cr) V (T := R'.obj) (e := dualLabel D E)
      hi (strandVector cr R'.B R'.B' y) t r v x'
  · exact rowCovector_map (Crossing.structure' hγ.anchor cr) V (T := R'.obj) (e := dualLabel D E)
      hi (strandCovector cr R'.B R'.B' y') t r' v x

open scoped Classical in
/-- **The weight of a coupon between slits** in terms of the dual labels: the trace of the composite
of the vectors of its inputs, its colour and the covectors of its outputs. -/
theorem pageWeight_eq_trace [Finite ι] (m : ∀ a, SlitMap R (V a)) {h l : ι → R'.Label}
    (hh : ∀ a, D.label (h a) = (m a).hi) (hl : ∀ a, D.label (l a) = (m a).lo)
    (y : ∀ a, R'.obj (h a) ⟶ R'.obj (l a) ⊗ (V a).1)
    (y' : ∀ a, R'.obj (l a) ⊗ (V a).1 ⟶ R'.obj (h a))
    (hy : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (h a)) (R.obj (m a).hi) (R'.obj (l a) ⊗ (V a).1)
        (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (y a) = slitCovector R (m a).q ((V a).1ᘁ : C))
    (hy' : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (l a) ⊗ (V a).1) (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (R'.obj (h a))
        (R.obj (m a).hi) (y' a) = slitVector R hγ (m a).p ((V a).1ᘁ : C))
    {r r' : List (G × ι)} (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') {n : ℕ} (hn : 0 < n)
    (χ : Bool → couponPage n → R'.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m f hn (fun b => D.label ∘ χ b) s =
      scalarTraceForm k (R'.obj (χ false (pageSide hn ⟨0, hn⟩ 0 0 2)))
        (rowVector (Crossing.structure' hγ.anchor cr) V R'.obj (strandVector cr R'.B R'.B' y)
            (χ false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2)) r _
            (pageCells hn (χ false) (s false)) ≫ f.f ▷ R'.obj _ ≫
          rowCovector (Crossing.structure' hγ.anchor cr) V R'.obj
            (strandCovector cr R'.B R'.B' y') _ r' _ (pageCells hn (χ true) (s true))) := by
  have h₀ : ((pageCells hn (χ false) (s false)).map fun z => R'.weight z.cut).prod ≠ 0 := by
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨z, -, hz⟩ := List.mem_map.1 h
    exact FieldTheoryResults.SurgeryHQFT.weight_ne_zero R' hγ _ hz
  have h₁ : ((pageCells hn (D.label ∘ χ false) (s false)).map fun z => R.weight z.cut) =
      (pageCells hn (χ false) (s false)).map fun z => R'.weight z.cut := by
    rw [pageCells_comp, List.map_map]
    exact List.map_congr_left fun z _ => D.weight_label _
  rw [pageWeight, h₁, pageCells_comp, pageCells_comp]
  refine (congrArg (· * _) (couponWeight_eq_trace D hγ cr m hh hl y y' hy hy' f _ _ _ _)).trans ?_
  rw [mul_comm, inv_mul_cancel_left₀ h₀]

end FurtherTheorems.GraphHQFT

end

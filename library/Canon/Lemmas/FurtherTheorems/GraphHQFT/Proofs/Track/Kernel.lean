/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.CollarInner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.PageWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Double
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Track.CouponTracks

/-!
# The collar of a coupon on its weight

A coupon has its weight, read at the outer end of the collar of the double of its page.  The collar
makes of it the weight of the coupon with its morphism moved by the degree of the side at the bottom
of the collar.

## Main definitions

* `FurtherTheorems.GraphHQFT.finFactor`: the weight of a morphism between rows of slits at cells.

## Main results

* `FurtherTheorems.GraphHQFT.collarKernel_outerWeight`: the collar of a segment on such a weight.
* `FurtherTheorems.GraphHQFT.collarKernel_pageWeight`: the collar on the weight of a coupon.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar FieldTheoryResults.CouponWeights
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple Pivotal
open _root_.StateSum (slotsObj scalarTraceForm)
open scoped Classical

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Moved

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  {V V' : ι → C}

/-- Moving is natural in the colours. -/
theorem movedHom_rowMap (g : G) {r r' : List (G × ι)} (f : rowObj S V r ⟶ rowObj S V r')
    (φ : ℕ → ∀ a, V' a ⟶ V a) (ψ : ℕ → ∀ a, V a ⟶ V' a) :
    rowMap S (r.map (moveLabel g)) φ ≫ movedHom S g f ≫ rowMap S (r'.map (moveLabel g)) ψ =
      movedHom S g (rowMap S r φ ≫ f ≫ rowMap S r' ψ) := by
  have h : (rowMoveIso S V g r').inv ≫ rowMap S (r'.map (moveLabel g)) ψ =
      (S.action.F g).map (rowMap S r' ψ) ≫ (rowMoveIso S V' g r').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← rowMap_rowMoveIso, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [movedHom, Category.assoc, Functor.map_comp, h]
  rw [← Category.assoc, rowMap_rowMoveIso, Category.assoc]

end Moved

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type}

section Mate

variable {E : Finset G} (hi lo : ι → R.FinLabel E) (g : G) {r r' : List (G × ι)}
  (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r ⟶
    rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r')

/-- The action on slits of a morphism between rows. -/
def slotsMate :
    slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S (dualRow hi lo r') (𝟙_ C) ⟶
      slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S (dualRow hi lo r) (𝟙_ C) :=
  letI := finRowPairing hγ R cr E hi lo r
  letI := finRowPairing hγ R cr E hi lo r'
  rightMate (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r).1 _
    (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r').1 _ f.f

end Mate

section Collar

variable {F : Finset G} (hi lo : ι → R.FinLabel F) {N : ℕ}

variable (N) in
/-- The weight of a morphism between rows of slits at cells with labels of finitely many degrees. -/
def finFactor {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) r') (v t : R.FinLabel F)
    (l y : List (Cell (R.FinLabel F) (Fin N))) : k :=
  slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
    (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
    (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
    (deg := _root_.StateSum.Graded.labelDeg F)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (slotsMate hγ cr hi lo f) v t l y

/-- A moved morphism and the same moved by the neutral element have the same weight. -/
theorem finFactor_movedHom_one (g : G) {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) r') :
    finFactor hγ cr hi lo N (movedHom (Crossing.structure' hγ.anchor cr) 1
        (movedHom (Crossing.structure' hγ.anchor cr) g f)) =
      finFactor hγ cr hi lo N (movedHom (Crossing.structure' hγ.anchor cr) g f) := by
  have h := rowMoveIso_map_mul (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) 1 g f
  have key : ∀ {I I' O O' : List (G × ι)} (hI : I = I') (hO : O = O')
      (ψ : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) I ⟶
        rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) O)
      (φ : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) I' ⟶
        rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) O')
      (_ : ψ = eqToHom (by rw [hI]) ≫ φ ≫ eqToHom (by rw [hO])),
      finFactor hγ cr hi lo N ψ = finFactor hγ cr hi lo N φ := by
    rintro _ _ _ _ rfl rfl ψ φ rfl
    simp
  have hg : ∀ (g' : G) (e : g' = g), movedHom (Crossing.structure' hγ.anchor cr) g' f =
      eqToHom (by rw [e]) ≫ movedHom (Crossing.structure' hγ.anchor cr) g f ≫
        eqToHom (by rw [e]) := by
    rintro _ rfl
    simp
  refine key (by rw [map_moveLabel_map_moveLabel, one_mul])
    (by rw [map_moveLabel_map_moveLabel, one_mul]) _ _ (h.trans ?_)
  rw [← movedHom, hg _ (one_mul g)]
  simp

variable (hN : ∀ a b e : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F e) ≤ N)
  {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n) {i o : Fin s.size → G × ι}
  (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) (List.ofFn i) ⟶
    rowObj (Crossing.structure' hγ.anchor cr) (finSlit R F hi lo) (List.ofFn o))
  (ρ : PathDegree (s.doublePattern w).Space G)
  {μ₀ : (s.doublePattern w).Space → R.FinLabel F} {r₀ : (s.doublePattern w).Space → Fin N}

/-- The weight on the outer end of the collar of a segment. -/
def outerWeight (μ : (s.doublePattern w).Space → R.FinLabel F)
    (r : (s.doublePattern w).Space → Fin N) : k :=
  let L := s.topLayer (μ ∘ s.edgePoint w) (r ∘ s.facePoint w)
  finFactor hγ cr hi lo N (movedHom (Crossing.structure' hγ.anchor cr) 1 f) L.first
    (L.sides false (Fin.last _)) (L.list false) (L.list true)

variable {g : G}
  (hg : colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl false)) = g)
  (hdeg : ∀ d l, _root_.StateSum.Graded.labelDeg F (μ₀ (s.innerSide w d l)) =
    colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d l))

include hg hdeg in
/-- **With a cut of another degree** the collar on the weight at the outer end and the weight at the
inner end both vanish. -/
theorem collarKernel_outerWeight_of_cut (hcut : ¬ ((∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ (s.innerSide w ((j, .inr true), false) 2)) = (g * (o j).1)⁻¹) ∧
      ∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ (s.innerSide w ((j, .inr true), true) 2)) = (g * (i j).1)⁻¹)) :
    collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ (R.model hN).gp
        (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b e => Finset.univ.filter fun i : Fin N =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _))
        (PivotalCategoryB.categoryDim k (R.S 1)) (outerWeight hγ cr hi lo w s f) μ₀ r₀ =
      finFactor hγ cr hi lo N (movedHom (Crossing.structure' hγ.anchor cr) g f)
        (s.innerFirst w μ₀) (μ₀ (s.innerGap w false (Fin.last s.size)))
        (List.ofFn (s.innerCells w μ₀ r₀ false)) (List.ofFn (s.innerCells w μ₀ r₀ true)) := by
  refine Eq.trans ?_ (slotsFactor_eq_zero_of_cut _ _ _ _ _ _ _ _ ?_).symm
  · refine (collarKernel_eq_mul _ _ ρ _ _ _ _ _ _ 0 (f' := outerWeight hγ cr hi lo w s f) μ₀ r₀
      fun μ r hμE hμ _ => ?_).trans (zero_mul _)
    rw [zero_mul]
    refine slotsFactor_eq_zero_of_cut _ _ _ _ _ _ _ _ ?_
    have hout : ∀ e j, _root_.StateSum.Graded.labelDeg F
          (μ (s.edgePoint w (.inr (.inl ((j, true, e), false))))) =
        _root_.StateSum.Graded.labelDeg F (μ₀ (s.innerSide w ((j, .inr true), e) 2)) * g :=
      fun e j => by
      rw [(Finset.mem_filter.1 (hμE _ ((s.mem_edgeCentres_iff w _).2 (.inl ⟨_, rfl⟩))
        (s.edgePoint_height_ne_zero w _))).2, (s.colourDeg_edgePoint w ρ (j, true, e)).1, hdeg]
      exact congrArg (_ * ·) hg
    have hmove : ∀ {a b : G}, a * g = b⁻¹ → a = (g * b)⁻¹ := fun h => by
      rw [mul_inv_rev, ← h, mul_inv_cancel_right]
    by_contra hno
    obtain ⟨h₁, h₂⟩ := not_or.1 hno
    rw [not_not, dualRow_ofFn_moveLabel, Layer.list] at h₁ h₂
    refine hcut ⟨fun j => hmove ?_, fun j => hmove ?_⟩
    · rw [← hout]
      exact (deg_cut_of_forall₂ _ _ h₁ j).trans (congrArg (·⁻¹) (one_mul _))
    · rw [← hout]
      exact (deg_cut_of_forall₂ _ _ h₂ j).trans (congrArg (·⁻¹) (one_mul _))
  · by_contra hno
    obtain ⟨h₁, h₂⟩ := not_or.1 hno
    rw [not_not, dualRow_ofFn_moveLabel] at h₁ h₂
    exact hcut ⟨deg_cut_of_forall₂ _ _ h₁, deg_cut_of_forall₂ _ _ h₂⟩

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  [IsIdempotentComplete C] in
/-- The rows on the inner end are moved rows when the cuts have their degrees and the slits their
labels. -/
theorem dualRow_eq_innerRow (e : Bool) (a : Fin s.size → G × ι)
    (hd : ∀ j, _root_.StateSum.Graded.labelDeg F (μ₀ (s.innerSide w ((j, .inr true), e) 2)) =
      (g * (a j).1)⁻¹)
    (hu : ∀ j, μ₀ (s.innerSide w ((j, .inl true), e) 2) = hi (a j).2)
    (hl : ∀ j, μ₀ (s.innerSide w ((j, .inl false), e) 0) = lo (a j).2) :
    dualRow hi lo ((List.ofFn a).map (moveLabel g)) =
      List.ofFn (s.innerRow w (_root_.StateSum.Graded.labelDeg F) μ₀ e) := by
  rw [dualRow_ofFn_moveLabel]
  exact congrArg List.ofFn (funext fun j => Prod.ext (hd j).symm (Prod.ext (hu j).symm (hl j).symm))

set_option maxHeartbeats 400000 in
include hg hdeg in
/-- **The collar on the weight at its outer end** is the weight of the moved morphism at the inner
end, with enough degrees, when the slits there are those of the rows. -/
theorem collarKernel_outerWeight (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D : Finset G}
    (h1 : (1 : G) ∈ D) (hDF : ∀ {a b d : G}, a ∈ D → b ∈ D → d ∈ D → a * b * d ∈ F)
    (hinv : ∀ g ∈ F, g⁻¹ ∈ F)
    (hD : ∀ v ∈ ((s.doublePattern w).collarSystem id).edgeCentres,
      colourDeg ρ ((s.doublePattern w).collarSystem id) v ∈ D)
    (hσ : ∀ d, (r₀ (s.innerMiddle w d) : ℕ) < R.rank (R.incl F (μ₀ (s.innerSide w d 0)))
      (R.incl F (μ₀ (s.innerSide w d 1))) (R.incl F (μ₀ (s.innerSide w d 2))))
    (hslit : ∀ j e, μ₀ (s.innerSide w ((j, .inl true), e) 2) = hi (bif e then i j else o j).2 ∧
      μ₀ (s.innerSide w ((j, .inl false), e) 0) = lo (bif e then i j else o j).2) :
    collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ (R.model hN).gp
        (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b e => Finset.univ.filter fun i : Fin N =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _))
        (PivotalCategoryB.categoryDim k (R.S 1)) (outerWeight hγ cr hi lo w s f) μ₀ r₀ =
      finFactor hγ cr hi lo N (movedHom (Crossing.structure' hγ.anchor cr) g f)
        (s.innerFirst w μ₀) (μ₀ (s.innerGap w false (Fin.last s.size)))
        (List.ofFn (s.innerCells w μ₀ r₀ false)) (List.ofFn (s.innerCells w μ₀ r₀ true)) := by
  by_cases hcut : (∀ j, _root_.StateSum.Graded.labelDeg F
        (μ₀ (s.innerSide w ((j, .inr true), false) 2)) = (g * (o j).1)⁻¹) ∧
      ∀ j, _root_.StateSum.Graded.labelDeg F
        (μ₀ (s.innerSide w ((j, .inr true), true) 2)) = (g * (i j).1)⁻¹
  swap
  · exact collarKernel_outerWeight_of_cut hγ cr hi lo hN w s f ρ hg hdeg hcut
  let T := (s.doublePattern w).collarSystem id
  let deg : R.FinLabel F → G := _root_.StateSum.Graded.labelDeg F
  let st : R.FinLabel F → R.FinLabel F → R.FinLabel F → Finset (Fin N) := fun a b e =>
    Finset.univ.filter fun i : Fin N => (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e)
  have hL := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F
  have hdim := fun j => _root_.StateSum.Graded.tr_id_ne_zero hL hγ j
  have hD₁ : ∀ {a : G}, a ∈ D → a ∈ F := fun ha => by simpa using hDF ha h1 h1
  have hD₂ : ∀ {a b : G}, a ∈ D → b ∈ D → a * b ∈ F := fun ha hb => by simpa using hDF ha hb h1
  have hcov : ∀ {a : G}, a ∈ F → _root_.StateSum.Graded.Covers γ deg
      (_root_.StateSum.Graded.label R.S F) a :=
    fun ha => _root_.StateSum.Graded.covers_label R.isRepresentative F ha
  have hside : ∀ d l, s.innerSide w d l ∈ T.edgeCentres := fun d l =>
    (s.mem_edgeCentres_iff w _).2 (.inr ⟨d, l, rfl⟩)
  have hts : dualRow hi lo ((List.ofFn o).map (moveLabel g)) =
      List.ofFn (s.innerRow w deg μ₀ false) :=
    dualRow_eq_innerRow hi lo w s false o hcut.1 (fun j => (hslit j false).1)
      fun j => (hslit j false).2
  have hus : dualRow hi lo ((List.ofFn i).map (moveLabel g)) =
      List.ofFn (s.innerRow w deg μ₀ true) :=
    dualRow_eq_innerRow hi lo w s true i hcut.2 (fun j => (hslit j true).1)
      fun j => (hslit j true).2
  let h := colourDeg ρ T (s.edgePoint w (.inl true))
  have hgD : g ∈ D := hg ▸ hD _ ((s.mem_edgeCentres_iff w _).2 (.inl ⟨_, rfl⟩))
  have hh : h ∈ D := hD _ ((s.mem_edgeCentres_iff w _).2 (.inl ⟨_, rfl⟩))
  have hstB := R.isStateBases_model hN
  have hsd : ∀ d l, deg (μ₀ (s.innerSide w d l)) ∈ D := fun d l =>
    (congrArg (· ∈ D) (hdeg d l)).mpr (hD _ (hside d l))
  have hgap : ∀ e i, deg (μ₀ (s.innerGap w e i)) ∈ D := fun e i => by
    cases i using Fin.cases <;> exact hsd _ _
  have hσ' : ∀ d, r₀ (s.innerMiddle w d) ∈ st (μ₀ (s.innerSide w d 0)) (μ₀ (s.innerSide w d 1))
      (μ₀ (s.innerSide w d 2)) := fun d => Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ d⟩
  have hstates : ∀ e, IsStateCells deg st (μ₀ (s.innerGap w false (Fin.last s.size)))
      (List.ofFn (s.innerRow w deg μ₀ e)) (s.innerFirst w μ₀)
      (List.ofFn (s.innerCells w μ₀ r₀ e)) := fun e => by
    refine (isStateCells_ofFn deg st _ _ _ _).2 ⟨fun j => ?_, ?_⟩
    · rw [s.leftSide_innerCells]
      exact isStateCell_innerCells w s μ₀ r₀ (deg := deg) hσ' e j
    · rw [s.leftSide_innerCells, s.innerGap_last w e false]
  have hcovered : ∀ {a b : G}, a ∈ D → b ∈ D → ∀ e,
      IsCellsCovered (_root_.StateSum.Graded.label R.S F) γ deg
        ((List.ofFn (s.innerRow w deg μ₀ e)).map fun t => (t.1 * b, t.2))
        (a * deg (μ₀ (s.innerGap w false (Fin.last s.size))) * b) := fun ha hb e =>
    (isCellsCovered_moved hL.mem hstB (p := fun j => deg j ∈ D)
      (fun j hj => ⟨by simpa using hcov (hDF ha hj h1), by simpa using hcov (hDF hj hb h1),
        hcov (hDF ha hj hb)⟩) _ _ _ _ (hstates e) (hgap true 0) fun y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
          exact ⟨hsd _ _, hsd _ _, hsd _ _, hsd _ _, hsd _ _⟩).1
  have hsph := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  have key := sum_collar_slotsFactor R.isRepresentative (fun j => R.finTraceDual j) hL.mem
    (fun _ _ a b => _root_.StateSum.scalarTraceForm_comp_comm k a b)
    (fun y y' h => Reps.finLabel_separates hγ y y' h) hL
    (fun a b c => R.isDualPair_cutoff (hN a b c)) (fun j => hcov (hinv _ j.1.2)) hstB
    (FieldTheoryResults.CouponRows.B_eq_zero_of_notMem R) hdim w s ρ
    (g := g) (h := h) hg rfl
    (sum_finLabel_sq hγ R (hD₁ h1) (hD₁ hgD)) (sum_finLabel_sq hγ R (hD₁ h1) (hD₁ hh))
    (fun a b => by
      simp only [_root_.StateSum.scalarTraceForm_id k hγ.unit_end,
        PivotalCategoryB.scalarDim_tensor k hγ.unit_end])
    hdeg hσ' hts hus (dualRow_moveLabel_one _ _ _ _) (dualRow_moveLabel_one _ _ _ _)
    (slotsMate hγ cr hi lo (movedHom (Crossing.structure' hγ.anchor cr) g f))
    (slotsMate hγ cr hi lo (movedHom (Crossing.structure' hγ.anchor cr) 1 f))
    (fun z hz e e' Y => pushCuts_slotsHom_movedBack hγ.anchor cr R.isRepresentative
      (fun j => R.finTraceDual j) hL.mem hi lo (scalarDim_reps_ne_zero hγ R)
      (fun _ _ => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
      z hz _ _ f Y e e')
    (hcov (hD₂ (hgap true 0) hgD))
    (mul_assoc h _ g ▸ hcov (hDF hh (hgap true 0) hgD))
    (hcov (hD₂ (hgap false _) hgD))
    (mul_assoc h _ g ▸ hcov (hDF hh (hgap false _) hgD))
    (fun t ht => by
      rw [hus] at ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
      exact ⟨hcov (hD₁ (hsd _ _)), hcov (hinv _ (hD₁ (hsd _ _)))⟩)
    (by rw [hus]; simpa [Function.comp_def] using hcovered h1 h1 true)
    (by rw [dualRow_moveLabel_one _ _ g, hts]; simpa using hcovered h1 hgD false)
    (by rw [dualRow_moveLabel_one _ _ g, hus]; simpa using hcovered h1 hgD true)
    (by rw [dualRow_moveLabel_one _ _ g, hts, ← mul_assoc]; exact hcovered hh hgD false)
    (by rw [dualRow_moveLabel_one _ _ g, hus, ← mul_assoc]; exact hcovered hh hgD true)
    (PivotalCategoryB.categoryDim k (R.S 1)) (outerWeight hγ cr hi lo w s f)
    (fun μ r _ _ _ => rfl)
  refine Eq.trans key ?_
  field_simp
  rfl

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  [IsIdempotentComplete C] in
/-- The collar with values of finitely many degrees on its inner end, in the finite model. -/
theorem collarKernel_eq_model
    (hF : ∀ v ∈ ((s.doublePattern w).collarSystem id).edgeCentres,
      colourDeg ρ ((s.doublePattern w).collarSystem id) v ∈ F) (q : k)
    (f : ((s.doublePattern w).Space → R.Label) → ((s.doublePattern w).Space → ℕ) → k)
    (hf : ∀ ⦃μ μ' r r'⦄, EqOn μ μ' ↑((s.doublePattern w).collarSystem id).edgeCentres →
      EqOn r r' ↑((s.doublePattern w).collarSystem id).faceCentres → f μ r = f μ' r')
    {χ : (s.doublePattern w).Space → R.Label} {σ : (s.doublePattern w).Space → ℕ}
    (hχ : ∀ d l, χ (s.innerSide w d l) = R.incl F (μ₀ (s.innerSide w d l)))
    (hσ : ∀ d, σ (s.innerMiddle w d) = r₀ (s.innerMiddle w d)) :
    collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
        R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight q f χ σ =
      collarKernel ((s.doublePattern w).collarSystem id) {z | z.1.2 = 0} ρ (R.model hN).gp
        (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b e => Finset.univ.filter fun i : Fin N =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _)) q
        (fun μ r => f (fun v => R.incl F (μ v)) fun v => (r v : ℕ)) μ₀ r₀ := by
  refine (collarKernel_congr _ _ ρ R.gp R.gn R.labelsOfDegree _ R.weight _ hf
    (κ' := fun v => R.incl F (μ₀ v)) (fun v hv hi => ?_) (τ' := fun v => (r₀ v : ℕ))
    fun v hv hi => ?_).trans (collarKernel_reps_eq_model R hN _ _ ρ hF _ f μ₀ r₀)
  · rcases (s.mem_edgeCentres_iff w v).1 hv with ⟨y, rfl⟩ | ⟨d, l, rfl⟩
    · exact absurd hi (s.edgePoint_height_ne_zero w y)
    · exact hχ d l
  · rcases (s.mem_faceCentres_iff w v).1 hv with ⟨y, rfl⟩ | ⟨d, rfl⟩
    · exact absurd hi (s.facePoint_height_ne_zero w y)
    · exact hσ d

/-- The named middles are middles of edges and faces. -/
theorem middles_mem :
    (∀ x, s.edgePoint w x ∈ ((s.doublePattern w).collarSystem id).edgeCentres) ∧
      (∀ x, s.facePoint w x ∈ ((s.doublePattern w).collarSystem id).faceCentres) ∧
      ∀ d l, s.innerSide w d l ∈ ((s.doublePattern w).collarSystem id).edgeCentres :=
  ⟨fun x => (s.mem_edgeCentres_iff w _).2 (.inl ⟨x, rfl⟩),
    fun x => (s.mem_faceCentres_iff w _).2 (.inl ⟨x, rfl⟩),
    fun d l => (s.mem_edgeCentres_iff w _).2 (.inr ⟨d, l, rfl⟩)⟩

end Collar

section Page

variable {V : ι → γ.GCentre} (m : ∀ a, SlitMap R (V a)) {F : Finset G} {N : ℕ} {n : ℕ} (hn : 0 < n)

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  [IsIdempotentComplete C] in
/-- The cells of a page with labels of finitely many degrees. -/
theorem map_pageCells_incl (j₀ : R.FinLabel F) (χ : couponPage n → R.FinLabel F)
    (s : couponPage n → Fin N) :
    (pageCells hn (fun z => R.incl F (χ z)) fun z => (s z : ℕ)).map
        (Cell.map (finLabel R F j₀)) =
      (pageCells hn χ s).map (Cell.mapState Fin.val) := by
  simp only [pageCells, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [Function.comp_apply, Cell.map, Cell.mapState, finLabel_incl]

/-- **The weight of a coupon with labels of finitely many degrees.** -/
theorem pageWeight_incl [Finite ι] {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r')
    (hF : ∀ a, (m a).hi.1 ∈ F ∧ (m a).lo.1 ∈ F) (hr : ∀ s ∈ r, s.1⁻¹ ∈ F)
    (χ : Bool → couponPage n → R.FinLabel F) (s : Bool → couponPage n → Fin N) :
    pageWeight hγ cr m f hn (fun b z => R.incl F (χ b z)) (fun b z => (s b z : ℕ)) =
      finFactor hγ cr (fun a => labelIn (m a).hi (hF a).1) (fun a => labelIn (m a).lo (hF a).2) N
        (movedHom (Crossing.structure' hγ.anchor cr) 1 (slitHom hγ cr m f))
        (χ false (pageSide hn ⟨0, hn⟩ 0 0 2))
        (χ false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2))
        (pageCells hn (χ true) (s true)) (pageCells hn (χ false) (s false)) := by
  let j₀ := χ false (pageSide hn ⟨0, hn⟩ 0 0 2)
  have hcells : ∀ b, ∀ y ∈ pageCells hn (fun z => R.incl F (χ b z)) (fun z => (s b z : ℕ)),
      ∀ j ∈ y.labels, j.1 ∈ F := fun b y hy j hj => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    simp only [Cell.labels, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact (χ b _).1.2
  rw [pageWeight, couponWeight_eq hγ cr (slitHom hγ cr m f) hF hr (χ false _).1.2 (χ false _).1.2
    (fun y hy => (List.mem_append.1 hy).elim (hcells true y) (hcells false y)) j₀, finLabel_incl,
    finLabel_incl, map_pageCells_incl, map_pageCells_incl, pairingIn]
  have hweights : ((pageCells hn (fun z => R.incl F (χ false z)) fun z => (s false z : ℕ)).map
      fun y => R.weight y.cut) = (pageCells hn (χ false) (s false)).map fun y =>
        scalarTraceForm k (_root_.StateSum.Graded.label R.S F y.cut) (𝟙 _) := by
    simp only [pageCells, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => R.weight_eq_scalarTraceForm _)
  rw [hweights]
  refine Eq.trans ?_ (segPairing_mul_inv_cuts R.isRepresentative (fun j => R.finTraceDual j)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (fun a => labelIn (m a).hi (hF a).1) (fun a => labelIn (m a).lo (hF a).2)
    (fun _ : Fin 1 => r) (fun _ => r') (fun _ => 1)
    (fun _ => rowMate hγ R cr F (fun a => labelIn (m a).hi (hF a).1)
      (fun a => labelIn (m a).lo (hF a).2) r r' (slitHom hγ cr m f)) 0 _ _ _ _)
  exact congrArg₂ (· * ·) (segPairing_states _ _ _ _ _ _ _ _ _ _ _ _ _ Fin.val 0 _ _ _ _).symm rfl

end Page

section Ends

variable {n : ℕ} (hn : 0 < n)

/-- The middle of a side of a triangle of a copy of the page, by the opposite corner. -/
theorem doublePoint_pageSide (b : Bool) (j : Fin n) (t : Fin 4) (l : Fin 3) :
    doublePoint hn b (pageSide hn j t (l.succAbove 0) (l.succAbove 1)) =
      (wholeSegment hn).doubleTri [] (cellPlace hn j t, !b)
        (stdSimplex.map l.succAbove stdSimplex.barycenter) := by
  rw [pageSide, doublePoint_stdFace, edgeMiddle]
  exact congrArg (fun f => (wholeSegment hn).doubleTri [] (cellPlace hn j t, !b)
    (stdSimplex.map f stdSimplex.barycenter)) (funext fun i => by fin_cases i <;> rfl)

/-- The middle of a triangle of a copy of the page. -/
theorem doublePoint_pageMiddle (b : Bool) (j : Fin n) (t : Fin 4) :
    doublePoint hn b (pageMiddle hn j t) =
      (wholeSegment hn).doubleTri [] (cellPlace hn j t, !b) stdSimplex.barycenter :=
  doublePoint_stdFace hn b j t _

variable {J I₀ : Type*}

/-- Cells with the same labels and states are equal. -/
theorem cell_eq {c c' : Cell J I₀} (h₁ : c.upLeft = c'.upLeft) (h₂ : c.downLeft = c'.downLeft)
    (h₃ : c.upRight = c'.upRight) (h₄ : c.cut = c'.cut) (h₅ : c.side = c'.side)
    (h : ∀ t, c.state t = c'.state t) : c = c' := by
  cases c
  cases c'
  obtain rfl := funext h
  congr

/-- The cells on the inner end. -/
theorem pageCells_inner (χ : (wholeSegment hn).DoublePoint → J)
    (σ : (wholeSegment hn).DoublePoint → I₀) (b : Bool) :
    pageCells hn (fun z => χ (doublePoint hn b z)) (fun z => σ (doublePoint hn b z)) =
      List.ofFn ((wholeSegment hn).innerCells [] (fun z => χ z.1.1) (fun z => σ z.1.1) !b) := by
  refine congrArg List.ofFn (funext fun j => ?_)
  have h := fun t l => congrArg χ (doublePoint_pageSide hn b j t l)
  refine cell_eq (h 0 0) (h 0 2) (h 3 0) (h 3 2) (h 3 1) fun t => ?_
  refine (congrArg σ (doublePoint_pageMiddle hn b j t)).trans ?_
  fin_cases t <;> rfl

/-- The cells on the outer end. -/
theorem pageCells_outer (μ : ((wholeSegment hn).doublePattern []).Space → J)
    (r : ((wholeSegment hn).doublePattern []).Space → I₀) (b : Bool) :
    pageCells hn (fun z => μ (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
        (fun z => r (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z))) =
      ((wholeSegment hn).topLayer (μ ∘ (wholeSegment hn).edgePoint [])
        (r ∘ (wholeSegment hn).facePoint [])).list !b := by
  refine congrArg List.ofFn (funext fun j => ?_)
  have h := fun t l => congrArg (fun y => μ (((wholeSegment hn).doublePattern []).outer y))
    (doublePoint_pageSide hn b j t l)
  have hs := fun c => (wholeSegment hn).outer_halfSide [] (j, c, !b)
  refine cell_eq ((h 0 0).trans (congrArg μ (hs false).1))
    ((h 0 2).trans (congrArg μ (hs false).2.1)) ((h 3 0).trans (congrArg μ (hs true).1))
    ((h 3 2).trans (congrArg μ (hs true).2.1)) ((h 3 1).trans (congrArg μ (hs true).2.2))
    fun t => ?_
  refine (congrArg (fun y => r (((wholeSegment hn).doublePattern []).outer y))
    (doublePoint_pageMiddle hn b j t)).trans ?_
  fin_cases t
  · exact congrArg r ((wholeSegment hn).outer_halfMiddle [] (j, false, !b))
  · exact congrArg r ((wholeSegment hn).outer_slitMiddle [] j true !b)
  · exact congrArg r ((wholeSegment hn).outer_slitMiddle [] j false !b)
  · exact congrArg r ((wholeSegment hn).outer_halfMiddle [] (j, true, !b))

/-- The sides at the two ends of the row on the outer end. -/
theorem sides_outer (μ : ((wholeSegment hn).doublePattern []).Space → J)
    (r : ((wholeSegment hn).doublePattern []).Space → I₀) :
    μ (((wholeSegment hn).doublePattern []).outer
        (doublePoint hn false (pageSide hn ⟨0, hn⟩ 0 0 2))) =
        ((wholeSegment hn).topLayer (μ ∘ (wholeSegment hn).edgePoint [])
          (r ∘ (wholeSegment hn).facePoint [])).first ∧
      μ (((wholeSegment hn).doublePattern []).outer
        (doublePoint hn false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2))) =
        ((wholeSegment hn).topLayer (μ ∘ (wholeSegment hn).edgePoint [])
          (r ∘ (wholeSegment hn).facePoint [])).sides false (Fin.last _) := by
  have h := fun j t l => congrArg (fun y => μ (((wholeSegment hn).doublePattern []).outer y))
    (doublePoint_pageSide hn false j t l)
  have hs := fun j c => (wholeSegment hn).outer_halfSide [] (j, c, true)
  constructor
  · exact (h _ 0 1).trans (congrArg μ (hs ⟨0, hn⟩ false).2.2)
  · refine (h _ 3 1).trans ((congrArg μ (hs ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ true).2.2).trans ?_)
    rw [Segment.sides_topLayer, Segment.gapSideOf_eq_gapAt,
      (wholeSegment hn).gapAt_end false true (i := Fin.last _) (by simp)]
    refine congrArg (fun i => μ ((wholeSegment hn).edgePoint []
      (.inr (.inr ((wholeSegment hn).gapAt true i, true))))) (Fin.ext ?_)
    exact Nat.succ_pred_eq_of_pos hn

end Ends

section Main

variable [Finite ι] {V : ι → γ.GCentre} (m : ∀ a, SlitMap R (V a)) {n : ℕ} (hn : 0 < n)

/-- The weight on the outer end of the collar sees the values at the named middles. -/
theorem pageWeight_outer_congr {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r')
    {μ μ' : ((wholeSegment hn).doublePattern []).Space → R.Label}
    {ν ν' : ((wholeSegment hn).doublePattern []).Space → ℕ}
    (hμ : ∀ x, μ ((wholeSegment hn).edgePoint [] x) = μ' ((wholeSegment hn).edgePoint [] x))
    (hν : ∀ x, ν ((wholeSegment hn).facePoint [] x) = ν' ((wholeSegment hn).facePoint [] x)) :
    pageWeight hγ cr m f hn
        (fun b z => μ (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
        (fun b z => ν (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z))) =
      pageWeight hγ cr m f hn
        (fun b z => μ' (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
        fun b z => ν' (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)) := by
  simp only [pageWeight, pageCells_outer, (sides_outer hn μ ν).1, (sides_outer hn μ' ν').1,
    (sides_outer hn μ ν).2, (sides_outer hn μ' ν').2]
  rw [show μ ∘ _ = μ' ∘ _ from funext hμ, show ν ∘ _ = ν' ∘ _ from funext hν]

omit [IsIdempotentComplete C] in
/-- Finite sets of degrees: one with those of finitely many points, and one closed under inverses
with the products of three of them and the degrees of the slits and rows at a coupon. -/
theorem exists_degrees {W : Type*} (A : Finset W) (φ : W → G) (g : G) (i : Fin n → G × ι) :
    ∃ D F : Finset G, 1 ∈ D ∧ (∀ v ∈ A, φ v ∈ D) ∧ (∀ a ∈ F, a⁻¹ ∈ F) ∧
      (∀ {a b d : G}, a ∈ D → b ∈ D → d ∈ D → a * b * d ∈ F) ∧
      (∀ a, (m a).hi.1 ∈ F ∧ (m a).lo.1 ∈ F) ∧ ∀ j, (i j).1⁻¹ ∈ F ∧ (g * (i j).1)⁻¹ ∈ F := by
  let D : Finset G := insert 1 (A.image φ)
  let E : Finset G := (D ×ˢ D ×ˢ D).image (fun p => p.1 * p.2.1 * p.2.2) ∪
    ((Set.finite_range fun a => (m a).hi.1).toFinset ∪
      (Set.finite_range fun a => (m a).lo.1).toFinset) ∪
    (Finset.univ.image (fun j => (i j).1⁻¹) ∪ Finset.univ.image fun j => (g * (i j).1)⁻¹)
  refine ⟨D, E ∪ E.image (·⁻¹), Finset.mem_insert_self _ _,
    fun v hv => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv), fun a ha => ?_,
    fun {a b d} ha hb hd => ?_, fun a => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · rcases Finset.mem_union.1 ha with ha | ha
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_union_left _ (by rwa [inv_inv])
  all_goals refine Finset.mem_union_left _ ?_
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(a, b, d),
      Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, hd⟩⟩, rfl⟩))
  all_goals simp [E]

/-- The sides at the two ends of the row on the inner end. -/
theorem sides_inner {J : Type*} (χ : (wholeSegment hn).DoublePoint → J) :
    χ (doublePoint hn false (pageSide hn ⟨0, hn⟩ 0 0 2)) =
        (wholeSegment hn).innerFirst [] (fun z => χ z.1.1) ∧
      χ (doublePoint hn false (pageSide hn ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3 0 2)) =
        χ ((wholeSegment hn).innerGap [] false (Fin.last _)).1.1 := by
  have h := fun j t l => congrArg χ (doublePoint_pageSide hn false j t l)
  refine ⟨h _ 0 1, (h _ 3 1).trans ?_⟩
  rw [(wholeSegment hn).innerGap_last [] false true, show Fin.last (wholeSegment hn).size =
    (⟨n - 1, Nat.sub_one_lt hn.ne'⟩ : Fin (wholeSegment hn).size).succ from
    Fin.ext (Nat.succ_pred_eq_of_pos hn).symm]
  rfl

variable {F : Finset G} {N : ℕ} (hF : ∀ a, (m a).hi.1 ∈ F ∧ (m a).lo.1 ∈ F)

/-- The weight of a coupon with a moved morphism on the inner end. -/
theorem pageWeight_movedHom {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') {g : G} (hr : ∀ s ∈ r, (g * s.1)⁻¹ ∈ F)
    (χ : (wholeSegment hn).DoublePoint → R.FinLabel F)
    (σ : (wholeSegment hn).DoublePoint → Fin N) :
    pageWeight hγ cr m (movedHom (Crossing.structure' hγ.anchor cr) g f) hn
        (fun b z => R.incl F (χ (doublePoint hn b z))) (fun b z => (σ (doublePoint hn b z) : ℕ)) =
      finFactor hγ cr (fun a => labelIn (m a).hi (hF a).1) (fun a => labelIn (m a).lo (hF a).2) N
        (movedHom (Crossing.structure' hγ.anchor cr) g (slitHom hγ cr m f))
        ((wholeSegment hn).innerFirst [] fun z => χ z.1.1)
        (χ ((wholeSegment hn).innerGap [] false (Fin.last _)).1.1)
        (List.ofFn ((wholeSegment hn).innerCells [] (fun z => χ z.1.1) (fun z => σ z.1.1) false))
        (List.ofFn ((wholeSegment hn).innerCells [] (fun z => χ z.1.1) (fun z => σ z.1.1) true)) :=
    by
  rw [pageWeight_incl hγ cr m hn _ hF (fun s hs => ?_) (fun b z => χ (doublePoint hn b z))
    fun b z => σ (doublePoint hn b z), pageCells_inner, pageCells_inner, (sides_inner hn χ).1,
    (sides_inner hn χ).2, slitHom, movedHom_rowMap]
  · exact congrFun (congrFun (congrFun (congrFun (finFactor_movedHom_one hγ cr _ _ g _) _) _) _) _
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact hr t ht

/-- The weight of a coupon on the outer end. -/
theorem pageWeight_outer {i o : Fin n → G × ι}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn i) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn o)) (hi : ∀ j, (i j).1⁻¹ ∈ F)
    (μ : ((wholeSegment hn).doublePattern []).Space → R.FinLabel F)
    (ν : ((wholeSegment hn).doublePattern []).Space → Fin N) :
    pageWeight hγ cr m f hn
        (fun b z => R.incl F (μ (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z))))
        (fun b z => (ν (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)) : ℕ)) =
      outerWeight hγ cr (fun a => labelIn (m a).hi (hF a).1) (fun a => labelIn (m a).lo (hF a).2)
        [] (wholeSegment hn) (slitHom hγ cr m f) μ ν := by
  rw [pageWeight_incl hγ cr m hn _ hF (fun s hs => ?_)
    (fun b z => μ (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
    fun b z => ν (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)),
    pageCells_outer, pageCells_outer, (sides_outer hn μ ν).1, (sides_outer hn μ ν).2]
  · rfl
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    exact hi j

variable {i o : Fin n → G × ι}
  (f : rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn i) ⟶
    rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn o))

set_option maxHeartbeats 400000 in
/-- **What the collar of a coupon makes of its weight**: the weight of the coupon with its morphism
moved by the degree of the side at the bottom of the collar. -/
theorem collarKernel_pageWeight [Nonempty R.Label]
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (ρ : PathDegree ((wholeSegment hn).doublePattern []).Space G) {g : G}
    (hg : colourDeg ρ (((wholeSegment hn).doublePattern []).collarSystem id)
      ((wholeSegment hn).edgePoint [] (.inl false)) = g)
    (χ : (wholeSegment hn).DoublePoint → R.Label) (σ : (wholeSegment hn).DoublePoint → ℕ)
    (hχ : ∀ d l, (χ ((wholeSegment hn).innerSide [] d l).1.1).1 =
      colourDeg ρ (((wholeSegment hn).doublePattern []).collarSystem id)
        ((wholeSegment hn).innerSide [] d l))
    (hσ : ∀ d, σ ((wholeSegment hn).innerMiddle [] d).1.1 <
      R.rank (χ ((wholeSegment hn).innerSide [] d 0).1.1)
        (χ ((wholeSegment hn).innerSide [] d 1).1.1) (χ ((wholeSegment hn).innerSide [] d 2).1.1))
    (hslit : ∀ (j : Fin n) (b e : Bool), χ ((wholeSegment hn).innerSide [] ((j, .inl b), e)
        (bif b then 2 else 0)).1.1 =
      bif b then (m (bif e then (i j).2 else (o j).2)).hi
      else (m (bif e then (i j).2 else (o j).2)).lo) :
    collarKernel (((wholeSegment hn).doublePattern []).collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
        R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1))
        (fun μ ν => pageWeight hγ cr m f hn
          (fun b z => (((wholeSegment hn).doublePattern []).collarSystem id).edgeCentres.piecewise μ
            (fun _ => Classical.arbitrary R.Label)
            (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
          fun b z => (((wholeSegment hn).doublePattern []).collarSystem id).faceCentres.piecewise ν
            (fun _ => Classical.arbitrary ℕ)
            (((wholeSegment hn).doublePattern []).outer (doublePoint hn b z)))
        (fun z => χ z.1.1) (fun z => σ z.1.1) =
      pageWeight hγ cr m (movedHom (Crossing.structure' hγ.anchor cr) g f) hn
        (fun b z => χ (doublePoint hn b z)) fun b z => σ (doublePoint hn b z) := by
  let s := wholeSegment hn
  let T := (s.doublePattern []).collarSystem id
  obtain ⟨hE, hS, hside⟩ := middles_mem [] s
  obtain ⟨D, F, h1, hD, hinv, hDF, hF, hi⟩ := exists_degrees m T.edgeCentres (colourDeg ρ T) g i
  have hDF' : ∀ {a : G}, a ∈ D → a ∈ F := fun ha => by
    have := hDF ha h1 h1
    rwa [mul_one, mul_one] at this
  obtain ⟨M, hM⟩ := R.exists_rank_le F
  have hN : ∀ a b e : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F e) ≤ M + 1 :=
    fun a b e => (hM a b e).trans M.le_succ
  have hχF : ∀ d l, (χ (s.innerSide [] d l).1.1).1 ∈ F := fun d l => by
    rw [hχ]
    exact hDF' (hD _ (hside d l))
  let χ₀ : s.DoublePoint → R.FinLabel F := fun y =>
    finLabel R F (labelIn _ (hχF ((⟨0, hn⟩, .inl true), true) 0)) (χ y)
  let σ₀ : s.DoublePoint → Fin (M + 1) := fun y =>
    ⟨min (σ y) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hχ₀ : ∀ d l, χ (s.innerSide [] d l).1.1 = R.incl F (χ₀ (s.innerSide [] d l).1.1) :=
    fun d l => by
    simp only [χ₀, finLabel, dif_pos (hχF d l)]
    rfl
  have hσ₀ : ∀ d, σ (s.innerMiddle [] d).1.1 = (σ₀ (s.innerMiddle [] d).1.1 : ℕ) := fun d => by
    have h := hσ d
    rw [hχ₀, hχ₀, hχ₀] at h
    exact (min_eq_left (h.le.trans (hM _ _ _))).symm
  refine Eq.trans ?_ ((pageWeight_congr hγ cr m _ hn
    (χ' := fun b z => R.incl F (χ₀ (doublePoint hn b z)))
    (s' := fun b z => (σ₀ (doublePoint hn b z) : ℕ)) (fun b j t l l' hl => ?_)
    fun b j t => ?_).trans (pageWeight_movedHom hγ cr m hn hF f (fun x hx => ?_) χ₀ σ₀)).symm
  rotate_left
  · obtain ⟨p, rfl, rfl⟩ : ∃ p : Fin 3, p.succAbove 0 = l ∧ p.succAbove 1 = l' := by
      revert l l'
      decide
    rw [doublePoint_pageSide]
    exact hχ₀ (cellPlace hn j t, !b) p
  · rw [doublePoint_pageMiddle]
    exact hσ₀ (cellPlace hn j t, !b)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact (hi j).2
  refine Eq.trans (collarKernel_eq_model hN [] s ρ (fun v hv => hDF' (hD v hv)) _ _ ?_
    (μ₀ := fun z => χ₀ z.1.1) (r₀ := fun z => σ₀ z.1.1) ?_ ?_) ?_
  · exact fun μ μ' r r' hμ hr => congrArg₂ (pageWeight hγ cr m f hn)
      (funext₂ fun b z => piecewise_apply_congr _ _ fun h => hμ h)
      (funext₂ fun b z => piecewise_apply_congr _ _ fun h => hr h)
  · exact hχ₀
  · exact hσ₀
  · have hf := fun (μ : (s.doublePattern []).Space → R.FinLabel F)
        (r : (s.doublePattern []).Space → Fin (M + 1)) =>
      (pageWeight_outer_congr hγ cr m hn f
        (μ := T.edgeCentres.piecewise (fun v => R.incl F (μ v))
          fun _ => Classical.arbitrary R.Label) (μ' := fun v => R.incl F (μ v))
        (ν := T.faceCentres.piecewise (fun v => (r v : ℕ)) fun _ => Classical.arbitrary ℕ)
        (ν' := fun v => (r v : ℕ)) (fun x => Finset.piecewise_eq_of_mem _ _ _ (hE x))
        fun x => Finset.piecewise_eq_of_mem _ _ _ (hS x)).trans
        (pageWeight_outer hγ cr m hn hF f (fun j => (hi j).1) μ r)
    refine (congrArg (fun f => collarKernel T _ ρ _ _ _ _ _ _ f _ _) (funext₂ hf)).trans ?_
    refine collarKernel_outerWeight hγ cr (fun a => labelIn (m a).hi (hF a).1)
      (fun a => labelIn (m a).lo (hF a).2) hN [] s (slitHom hγ cr m f) ρ hg ?_ hc h1 hDF hinv hD
      ?_ ?_
    · exact fun d l => (congrArg Sigma.fst (hχ₀ d l)).symm.trans (hχ d l)
    · intro d
      have h := hσ d
      rwa [hχ₀, hχ₀, hχ₀, hσ₀] at h
    · intro j e
      refine ⟨R.incl_injective F ((hχ₀ _ _).symm.trans ((hslit j true e).trans ?_)),
        R.incl_injective F ((hχ₀ _ _).symm.trans ((hslit j false e).trans ?_))⟩ <;>
      cases e <;> rfl

end Main

end FurtherTheorems.GraphHQFT

end

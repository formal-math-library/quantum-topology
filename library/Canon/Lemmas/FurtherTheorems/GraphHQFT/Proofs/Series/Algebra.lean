/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.PageCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotSum

/-!
# The sum of the collar between a coupon and a coupon with one slot

A coupon with one slot stands next to a coupon.  With the annulus of the composite frozen, the state
sum of the collar between the two makes the weight of the composite of their weights.

## Main results

* `FurtherTheorems.GraphHQFT.norm_mul_systemSumWith_cells`: the sum by the cells of the collar.
* `FurtherTheorems.GraphHQFT.norm_mul_systemSumWith_comp`,
  `FurtherTheorems.GraphHQFT.norm_mul_systemSumWith_placeHom`: the coupon with one slot above and below
  the other one.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open DefectTQFT.TetraSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar FieldTheoryResults.DeltaSurface
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction CategoryTheory.Semisimple DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped Classical

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section General

variable {V : Type} [TopologicalSpace V] {B : Set V} {G : Type*} [Group G] {k : Type*} [Field k]
  {J I₀ : Type*} (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
  (gp gn : _root_.StateSum.TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀)
  (d : J → k) (q : k)

/-- A kernel is additive. -/
theorem collarKernel_sum {σ : Type*} (A : Finset σ) (f : σ → (V → J) → (V → I₀) → k) (κ : V → J)
    (τ : V → I₀) : collarKernel T inner ρ gp gn col st d q (fun μ r => ∑ a ∈ A, f a μ r) κ τ =
      ∑ a ∈ A, collarKernel T inner ρ gp gn col st d q (f a) κ τ := by
  have h := map_sum (AddMonoidHom.mk' (fun f : (V → J) → (V → I₀) → k =>
    collarKernel T inner ρ gp gn col st d q f κ τ) fun f f' => by
      simp only [collarKernel, _root_.StateSum.assignSum, Pi.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]) f A
  refine (congrArg (fun f => collarKernel T inner ρ gp gn col st d q f κ τ) ?_).trans h
  funext μ r
  simp only [Finset.sum_apply]

end General

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} [Finite ι] {V : ι → γ.GCentre}
  [Nonempty R.Label] {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2))
  {ρ : PathDegree slotPattern.Space G} {K : Type*} [Fintype K] (m' : K → ∀ a, SlitMap R (V a))

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  [IsIdempotentComplete C] [Nonempty R.Label] in
/-- The product of the weights of six sides of an annulus. -/
theorem prod_ringSideAt (label : Fin 4 → Fin 3 → R.Label) (state : Fin 4 → ℕ) :
    ∏ i ∈ {0, 2, 3, 4, 5, 6}, R.weight (label (ringSideAt i).1 (ringSideAt i).2) =
      sideDims (ringCell label state) * (R.weight (label 1 2) * R.weight (label 2 0)) := by
  simp [ringSideAt, sideDims, ringCell]
  ring

theorem slotFace_side_mem (o e : Bool) (t : Fin 4) (l : Fin 3) :
    slotFace o e t (sideMiddlePoint l) ∈ (slotPattern.collarSystem id).edgeCentres := by
  obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e t
  exact ha _ ▸ faceMapping_side_mem _ _ _

theorem slotFace_barycenter_mem (o e : Bool) (t : Fin 4) :
    slotFace o e t stdSimplex.barycenter ∈ (slotPattern.collarSystem id).faceCentres := by
  obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e t
  exact ha _ ▸ (slotPattern.collarSystem id).mem_faceCentres.2 ⟨a.1, a.2, rfl⟩

/-- **The sum of the collar by its cells**: with one annulus on the inner end frozen, the weight of
the coupon with one slot on the outer end goes to the two annuli on the inner end. -/
theorem norm_mul_systemSumWith_cells (hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    {Y : Type} [TopologicalSpace Y] {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (htri : IsRing tri)
    {d : Fin 4 → Fin 3 → G} (c₀ : Colouring tri d R) (e : Bool)
    (hslit : ∀ κ, c₀.label 1 2 = (m' κ (cond e x y).2).hi ∧
      c₀.label 2 0 = (m' κ (cond e x y).2).lo)
    {F : (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k}
    {W : K → Cell R.Label ℕ → k}
    (hF : ∀ μ r, (∀ t l, μ (slotFace false e t (sideMiddlePoint l)) = c₀.label t l) →
      (∀ t, r (slotFace false e t stdSimplex.barycenter) = c₀.state t) → F μ r = ∑ κ,
        (if μ (slotFace false (!e) 1 (sideMiddlePoint 2)) = (m' κ (cond e y x).2).hi ∧
            μ (slotFace false (!e) 2 (sideMiddlePoint 0)) = (m' κ (cond e y x).2).lo then
          PivotalCategoryB.categoryDim k (R.S 1) ^ 2 * (R.weight (m' κ (cond e y x).2).hi *
            R.weight (m' κ (cond e y x).2).lo)⁻¹ else 0) *
        cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m' κ) h) [])
          (μ (slotFace true true 0 (sideMiddlePoint 1)))
          (μ (slotFace true true 3 (sideMiddlePoint 1)))
          [annulusCell μ r true false] [annulusCell μ r true true] *
        W κ (annulusCell μ r false !e)) :
    c₀.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b c => Finset.range (R.rank a b c)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ t l, μ (slotFace false e t (sideMiddlePoint l)) = c₀.label t l) ∧
            ∀ t, r (slotFace false e t stdSimplex.barycenter) = c₀.state t then 1 else 0) * F μ r) =
      ∑ κ, ∑ c : Colouring slotTri (slotDegree ρ) R,
        if ((∀ t l, c.label (e, t) l = c₀.label t l) ∧ ∀ t, c.state (e, t) = c₀.state t) ∧
          c.label (!e, 1) 2 = (m' κ (cond e y x).2).hi ∧
          c.label (!e, 2) 0 = (m' κ (cond e y x).2).lo then
          let z := ringCell (fun t => c.label (!e, t)) fun t => c.state (!e, t)
          let z₀ := ringCell c₀.label c₀.state
          sideDims z * cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m' κ) h) [])
            (c₀.label 0 1) (c₀.label 3 1) [cond e z z₀] [cond e z₀ z] * W κ z
        else 0 := by
  have hw := FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ
  refine (norm_mul_systemSumWith_frozen ρ hq hw htri c₀ e F).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (∀ t l, c.label (e, t) l = c₀.label t l) ∧ ∀ t, c.state (e, t) = c₀.state t
  swap
  · rw [if_neg hc, mul_zero]
    exact (Finset.sum_eq_zero fun κ _ => if_neg fun h => hc h.1).symm
  rw [if_pos hc]
  let z := ringCell (fun t => c.label (!e, t)) fun t => c.state (!e, t)
  have hz₀ : ringCell (fun t => c.label (e, t)) (fun t => c.state (e, t)) =
      ringCell c₀.label c₀.state := congrArg₂ ringCell (funext₂ hc.1) (funext hc.2)
  let A : K → k := fun κ => if c.label (!e, 1) 2 = (m' κ (cond e y x).2).hi ∧
      c.label (!e, 2) 0 = (m' κ (cond e y x).2).lo then
    PivotalCategoryB.categoryDim k (R.S 1) ^ 2 * (R.weight (m' κ (cond e y x).2).hi *
      R.weight (m' κ (cond e y x).2).lo)⁻¹ else 0
  let D : K → (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k := fun κ μ r =>
    pageWeight hγ cr (m' κ) (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) Nat.one_pos
      (fun b z => (slotPattern.collarSystem id).edgeCentres.piecewise μ
        (fun _ => Classical.arbitrary R.Label) (slotPattern.outer (doublePoint Nat.one_pos b z)))
      fun b z => (slotPattern.collarSystem id).faceCentres.piecewise r
        (fun _ => Classical.arbitrary ℕ) (slotPattern.outer (doublePoint Nat.one_pos b z))
  have hD : ∀ κ μ r, D κ μ r =
      cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr (m' κ) h) [])
        (μ (slotFace true true 0 (sideMiddlePoint 1)))
        (μ (slotFace true true 3 (sideMiddlePoint 1)))
        [annulusCell μ r true false] [annulusCell μ r true true] := fun κ μ r => by
    refine pageWeight_outerCells hγ cr (m' κ) h Nat.one_pos rfl 0 (fun b t l => ?_) fun b t => ?_
    · rw [doublePoint_stdFace]
      exact Finset.piecewise_eq_of_mem _ _ _ (slotFace_side_mem true (!b) t l)
    · rw [doublePoint_stdFace]
      exact Finset.piecewise_eq_of_mem _ _ _ (slotFace_barycenter_mem true (!b) t)
  have key : collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
      R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) F c.labelAt c.stateAt =
        ∑ κ, A κ * W κ z * collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
          R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) (D κ) c.labelAt c.stateAt := by
    simp only [← collarKernel_mul]
    rw [← collarKernel_sum]
    refine (collarKernel_eq_mul _ _ _ _ _ _ _ _ _ 1 _ _ fun μ r _ hμ hr => ?_).trans (one_mul _)
    have hl : ∀ e t l, μ (slotFace false e t (sideMiddlePoint l)) = c.label (e, t) l :=
      fun e t l => (hμ _ rfl).trans (c.labelAt_slotFace e t l)
    have hs : ∀ e t, r (slotFace false e t stdSimplex.barycenter) = c.state (e, t) := fun e t =>
      (hr _ rfl).trans (c.stateAt_slotFace e t)
    rw [one_mul, hF μ r (fun t l => (hl e t l).trans (hc.1 t l)) fun t => (hs e t).trans (hc.2 t)]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hW : annulusCell μ r false (!e) = z :=
      congrArg₂ ringCell (funext₂ (hl !e)) (funext (hs !e))
    rw [hD, hl, hl, hW]
    ring
  have hshared : ∀ t, t = 0 ∨ t = 3 → c.label (true, t) 1 = c₀.label t 1 := fun t ht =>
    (c.label_eq (true, t) 1 (e, t) 1 (slotSide_eq_iff.2 ⟨rfl, .inr (by
      rcases ht with rfl | rfl <;> simp [ringSide])⟩)).trans (hc.1 t 1)
  rw [key, prod_ringSideAt (fun t => c.label (!e, t)) fun t => c.state (!e, t), Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases hκ : c.label (!e, 1) 2 = (m' κ (cond e y x).2).hi ∧
    c.label (!e, 2) 0 = (m' κ (cond e y x).2).lo
  swap
  · rw [if_neg fun h => hκ h.2, show A κ = 0 from if_neg hκ]
    ring
  rw [if_pos ⟨hc, hκ⟩, show A κ = _ from if_pos hκ]
  have hK := collarKernel_slot hγ cr (m' κ) h c hq hρ
    (by cases e
        exacts [hκ, ⟨(hc.1 1 2).trans (hslit κ).1, (hc.1 2 0).trans (hslit κ).2⟩])
    (by cases e
        exacts [⟨(hc.1 1 2).trans (hslit κ).1, (hc.1 2 0).trans (hslit κ).2⟩, hκ])
  rw [hshared 0 (.inl rfl), hshared 3 (.inr rfl)] at hK
  have hcells : [ringCell (fun t => c.label (false, t)) fun t => c.state (false, t)] =
        [cond e z (ringCell c₀.label c₀.state)] ∧
      [ringCell (fun t => c.label (true, t)) fun t => c.state (true, t)] =
        [cond e (ringCell c₀.label c₀.state) z] := by
    cases e
    exacts [⟨congrArg (fun y => [y]) hz₀, rfl⟩, ⟨rfl, congrArg (fun y => [y]) hz₀⟩]
  rw [hcells.1, hcells.2] at hK
  rw [hK, hκ.1, hκ.2]
  have h₁ := hw (m' κ (cond e y x).2).hi
  have h₂ := hw (m' κ (cond e y x).2).lo
  field_simp
  exact mul_right_comm _ _ _

section Pages

variable (m : ∀ a, SlitMap R (V a)) {r r₁ r₂ : List (G × ι)} {n : ℕ} (hn : 0 < n) (j : Fin n)
  (hj : r₁.length = j) {nD : ℕ} (hnD : 0 < nD) (hD : nD = 1) (jD : Fin nD)
  (hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (hρ : colourDeg ρ (slotPattern.collarSystem id)
    ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
  {Y : Type} [TopologicalSpace Y] {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (htri : IsRing tri)
  {d : Fin 4 → Fin 3 → G} (c : Colouring tri d R)
  (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ)
  (F : (slotPattern.Space → R.Label) → (slotPattern.Space → ℕ) → k)

include hj hD hq hρ htri

/-- **A coupon with one slot above an output of a coupon**: with the annulus of the output of the
composite frozen, the state sum of the collar makes the weight of the composite of the weights of
the two. -/
theorem norm_mul_systemSumWith_comp (hm : ∀ κ a, a ≠ x.2 → m' κ a = m a)
    (hK : ∑ κ, (m' κ x.2).p ≫ (m' κ x.2).q = 𝟙 (V x.2))
    (hr : ∀ a ∈ r ++ (r₁ ++ y :: r₂), a.2 ≠ x.2)
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ x :: r₂))
    (hd : ∀ i l, slotDegree ρ (false, i) l = d i l)
    (hhi : ∀ κ, (m' κ x.2).hi.1 = slotDegree ρ (true, 1) 2)
    (hcut : slotDegree ρ (true, 3) 2 = x.1⁻¹)
    (hslit : c.label 1 2 = (m y.2).hi ∧ c.label 2 0 = (m y.2).lo)
    (hχ : ∀ i l, χ true (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) = c.label i l)
    (hs : ∀ i, s true (stdFace hn (cellTriangle j i) stdSimplex.barycenter) = c.state i)
    (hfirst : χ true (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)) =
      χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
    (hF : ∀ μ u, (∀ i l, μ (slotFace false false i (sideMiddlePoint l)) = c.label i l) →
      (∀ i, u (slotFace false false i stdSimplex.barycenter) = c.state i) →
      ∃ (χ' : Bool → couponPage n → R.Label) (s' : Bool → couponPage n → ℕ)
        (χD : Bool → couponPage nD → R.Label) (sD : Bool → couponPage nD → ℕ),
        (∀ b j' i l, ¬(b = true ∧ j' = j) →
          χ' b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l)) =
            χ b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l))) ∧
        (∀ b j' i, ¬(b = true ∧ j' = j) →
          s' b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter) =
            s b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter)) ∧
        (∀ i l, χ' true (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) =
          μ (slotFace false true i (sideMiddlePoint l))) ∧
        (∀ i, s' true (stdFace hn (cellTriangle j i) stdSimplex.barycenter) =
          u (slotFace false true i stdSimplex.barycenter)) ∧
        (∀ b i l, χD b (stdFace hnD (cellTriangle jD i) (sideMiddlePoint l)) =
          μ (slotFace true (!b) i (sideMiddlePoint l))) ∧
        (∀ b i, sD b (stdFace hnD (cellTriangle jD i) stdSimplex.barycenter) =
          u (slotFace true (!b) i stdSimplex.barycenter)) ∧
        F μ u = ∑ κ, (if μ (slotFace false true 1 (sideMiddlePoint 2)) = (m' κ x.2).hi ∧
            μ (slotFace false true 2 (sideMiddlePoint 0)) = (m' κ x.2).lo then
          PivotalCategoryB.categoryDim k (R.S 1) ^ 2 *
            (R.weight (m' κ x.2).hi * R.weight (m' κ x.2).lo)⁻¹ else 0) *
          pageWeight hγ cr (m' κ) (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) hnD
            χD sD * pageWeight hγ cr (m' κ) f hn χ' s') :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ u =>
          (if (∀ i l, μ (slotFace false false i (sideMiddlePoint l)) = c.label i l) ∧
            ∀ i, u (slotFace false false i stdSimplex.barycenter) = c.state i then 1 else 0) *
              F μ u) =
      pageWeight hγ cr m (f ≫ placeHom _ V r₂ h r₁) hn χ s := by
  refine (norm_mul_systemSumWith_cells hγ cr h m' hq hρ htri c false (fun κ => ?_)
    (W := fun κ z => cellsWeight hγ cr (slitHom hγ cr (m' κ) f)
      (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
      (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
      (changedCells hn χ s j false z true) (changedCells hn χ s j false z false))
    fun μ u hμ hu => ?_).trans ?_
  · exact (hm κ y.2 (hr y (by simp))).symm ▸ hslit
  · obtain ⟨χ', s', χD, sD, h₁, h₂, h₃, h₄, h₅, h₆, hF'⟩ := hF μ u hμ hu
    refine hF'.trans (Finset.sum_congr rfl fun κ _ => ?_)
    rw [pageWeight_outerCells hγ cr (m' κ) h hnD hD jD h₅ h₆,
      pageWeight_changed hγ cr (m' κ) hn j false f (fun i l => (hμ i l).trans (hχ i l).symm)
        h₁ h₂ h₃ h₄]
    rfl
  rw [pageWeight_comp_placeHom hγ cr hn h hm hK hr f χ s]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hl : ((pageCells hn (χ true) (s true)).take j).length = r₁.length := by
    rw [hj, List.length_take, pageCells, List.length_ofFn, min_eq_left j.2.le]
  have key := sum_slotColouring_comp hγ cr (strandSlit hγ cr (m' κ) h)
    (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
    (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
    (pageCells hn (χ false) (s false)) (l₂ := (pageCells hn (χ true) (s true)).drop (j + 1)) hl
    htri c (hfirst ▸ endSide_pageCells hn χ s j hχ) (slitHom hγ cr (m' κ) f) hd (hhi κ) hcut
  rw [← pageCells_eq_append hn χ s j hχ hs] at key
  have hside := fun (i : Fin n) t => congrArg (fun q => χ false (stdFace hn (cellTriangle i t) q))
    (edgeMiddle_succAbove 1)
  refine Eq.trans (Finset.sum_congr rfl fun c' _ => ?_) (key.trans (congrFun₂
    (congr (congrArg (cellsWeight hγ cr _) (hside _ 0)) (hside _ 3)) _ _).symm)
  exact if_congr Iff.rfl (congrArg₂ (fun l l' => _ * cellsWeight hγ cr _ _ _ l l')
    (changedCells_not hn χ s j false _) (changedCells_self hn χ s j false _)) rfl

/-- **A coupon with one slot below an input of a coupon**: with the annulus of the input of the
composite frozen, the state sum of the collar makes the weight of the composite of the weights of
the two. -/
theorem norm_mul_systemSumWith_placeHom (hm : ∀ κ a, a ≠ y.2 → m' κ a = m a)
    (hK : ∑ κ, (m' κ y.2).p ≫ (m' κ y.2).q = 𝟙 (V y.2))
    (hr : ∀ a ∈ (r₁ ++ x :: r₂) ++ r, a.2 ≠ y.2)
    (f : rowObj (Crossing.structure' hγ.anchor cr) V (r₁ ++ y :: r₂) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r)
    (hd : ∀ i l, slotDegree ρ (true, i) l = d i l)
    (hhi : ∀ κ, (m' κ y.2).hi.1 = slotDegree ρ (false, 1) 2)
    (hcut : slotDegree ρ (false, 3) 2 = y.1⁻¹)
    (hslit : c.label 1 2 = (m x.2).hi ∧ c.label 2 0 = (m x.2).lo)
    (hχ : ∀ i l, χ false (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) = c.label i l)
    (hs : ∀ i, s false (stdFace hn (cellTriangle j i) stdSimplex.barycenter) = c.state i)
    (hF : ∀ μ u, (∀ i l, μ (slotFace false true i (sideMiddlePoint l)) = c.label i l) →
      (∀ i, u (slotFace false true i stdSimplex.barycenter) = c.state i) →
      ∃ (χ' : Bool → couponPage n → R.Label) (s' : Bool → couponPage n → ℕ)
        (χD : Bool → couponPage nD → R.Label) (sD : Bool → couponPage nD → ℕ),
        (∀ b j' i l, ¬(b = false ∧ j' = j) →
          χ' b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l)) =
            χ b (stdFace hn (cellTriangle j' i) (sideMiddlePoint l))) ∧
        (∀ b j' i, ¬(b = false ∧ j' = j) →
          s' b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter) =
            s b (stdFace hn (cellTriangle j' i) stdSimplex.barycenter)) ∧
        (∀ i l, χ' false (stdFace hn (cellTriangle j i) (sideMiddlePoint l)) =
          μ (slotFace false false i (sideMiddlePoint l))) ∧
        (∀ i, s' false (stdFace hn (cellTriangle j i) stdSimplex.barycenter) =
          u (slotFace false false i stdSimplex.barycenter)) ∧
        (∀ b i l, χD b (stdFace hnD (cellTriangle jD i) (sideMiddlePoint l)) =
          μ (slotFace true (!b) i (sideMiddlePoint l))) ∧
        (∀ b i, sD b (stdFace hnD (cellTriangle jD i) stdSimplex.barycenter) =
          u (slotFace true (!b) i stdSimplex.barycenter)) ∧
        F μ u = ∑ κ, (if μ (slotFace false false 1 (sideMiddlePoint 2)) = (m' κ y.2).hi ∧
            μ (slotFace false false 2 (sideMiddlePoint 0)) = (m' κ y.2).lo then
          PivotalCategoryB.categoryDim k (R.S 1) ^ 2 *
            (R.weight (m' κ y.2).hi * R.weight (m' κ y.2).lo)⁻¹ else 0) *
          pageWeight hγ cr (m' κ) (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) hnD
            χD sD * pageWeight hγ cr (m' κ) f hn χ' s') :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ u =>
          (if (∀ i l, μ (slotFace false true i (sideMiddlePoint l)) = c.label i l) ∧
            ∀ i, u (slotFace false true i stdSimplex.barycenter) = c.state i then 1 else 0) *
              F μ u) =
      pageWeight hγ cr m (placeHom _ V r₂ h r₁ ≫ f) hn χ s := by
  refine (norm_mul_systemSumWith_cells hγ cr h m' hq hρ htri c true (fun κ => ?_)
    (W := fun κ z => cellsWeight hγ cr (slitHom hγ cr (m' κ) f)
      (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
      (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
      (changedCells hn χ s j true z true) (changedCells hn χ s j true z false))
    fun μ u hμ hu => ?_).trans ?_
  · exact (hm κ x.2 (hr x (by simp))).symm ▸ hslit
  · obtain ⟨χ', s', χD, sD, h₁, h₂, h₃, h₄, h₅, h₆, hF'⟩ := hF μ u hμ hu
    refine hF'.trans (Finset.sum_congr rfl fun κ _ => ?_)
    rw [pageWeight_outerCells hγ cr (m' κ) h hnD hD jD h₅ h₆,
      pageWeight_changed hγ cr (m' κ) hn j true f (fun i l => (hμ i l).trans (hχ i l).symm)
        h₁ h₂ h₃ h₄]
    rfl
  rw [pageWeight_placeHom_comp hγ cr hn h hm hK hr f χ s]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hl : ((pageCells hn (χ false) (s false)).take j).length = r₁.length := by
    rw [hj, List.length_take, pageCells, List.length_ofFn, min_eq_left j.2.le]
  have key := sum_slotColouring_placeHom hγ cr (strandSlit hγ cr (m' κ) h)
    (χ false (stdFace hn (cellTriangle ⟨0, hn⟩ 0) (sideMiddlePoint 1)))
    (χ false (stdFace hn (cellTriangle ⟨n - 1, Nat.sub_one_lt hn.ne'⟩ 3) (sideMiddlePoint 1)))
    (pageCells hn (χ true) (s true)) (l₂ := (pageCells hn (χ false) (s false)).drop (j + 1)) hl
    htri c (endSide_pageCells hn χ s j hχ) (slitHom hγ cr (m' κ) f) hd (hhi κ) hcut
  rw [← pageCells_eq_append hn χ s j hχ hs] at key
  have hside := fun (i : Fin n) t => congrArg (fun q => χ false (stdFace hn (cellTriangle i t) q))
    (edgeMiddle_succAbove 1)
  refine Eq.trans (Finset.sum_congr rfl fun c' _ => ?_) (key.trans (congrFun₂
    (congr (congrArg (cellsWeight hγ cr _) (hside _ 0)) (hside _ 3)) _ _).symm)
  exact if_congr Iff.rfl (congrArg₂ (fun l l' => _ * cellsWeight hγ cr _ _ _ l l')
    (changedCells_self hn χ s j true _) (changedCells_not hn χ s j true _)) rfl

end Pages

end FurtherTheorems.GraphHQFT

end

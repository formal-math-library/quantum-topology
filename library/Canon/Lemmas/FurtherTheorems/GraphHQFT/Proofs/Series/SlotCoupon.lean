/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotSplit
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Kernel

/-!
# The collar of a coupon with one slot

With a side of degree one at the bottom the collar makes of the weight of a coupon with one slot the
same weight at the cells of the two annuli on its inner end.

## Main results

* `FurtherTheorems.GraphHQFT.collarKernel_slot`: the weight at the inner end.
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

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) {ι : Type} [Finite ι] {V : ι → γ.GCentre}
  (m : ∀ a, SlitMap R (V a))

/-- The cells of a page by its annuli. -/
theorem pageCells_eq_ringCell {J I₀ : Type*} {n : ℕ} (hn : 0 < n) (χ : couponPage n → J)
    (s : couponPage n → I₀) : pageCells hn χ s = List.ofFn fun j => ringCell
      (fun t l => χ (stdFace hn (cellTriangle j t) (sideMiddlePoint l)))
      fun t => s (stdFace hn (cellTriangle j t) stdSimplex.barycenter) := by
  have h := fun (j : Fin n) t l => congrArg (fun q => χ (stdFace hn (cellTriangle j t) q))
    (edgeMiddle_succAbove l)
  exact congrArg List.ofFn (funext fun j => (Cell.mk.injEq ..).mpr
    ⟨h j 0 0, h j 0 2, h j 3 0, h j 3 2, h j 3 1, rfl⟩)

/-- A morphism moved by the neutral element has the same weight. -/
theorem pageWeight_movedHom_one {n : ℕ} (hn : 0 < n) {i : Fin n → G × ι} {r : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V (List.ofFn i) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r)
    {χ : (wholeSegment hn).DoublePoint → R.Label} {σ : (wholeSegment hn).DoublePoint → ℕ}
    (hχ : (range χ).Finite) (hσ : (range σ).Finite) :
    pageWeight hγ cr m (movedHom (Crossing.structure' hγ.anchor cr) 1 f) hn
        (fun b z => χ (doublePoint hn b z)) (fun b z => σ (doublePoint hn b z)) =
      pageWeight hγ cr m f hn (fun b z => χ (doublePoint hn b z))
        fun b z => σ (doublePoint hn b z) := by
  obtain ⟨D, F, h1, hD, -, hDF, hF, hi⟩ := exists_degrees m hχ.toFinset Sigma.fst 1 i
  obtain ⟨M, hM⟩ := hσ.bddAbove
  have hχF : ∀ z, (χ z).1 ∈ F := fun z => by
    have := hDF (hD (χ z) (hχ.mem_toFinset.2 (mem_range_self z))) h1 h1
    rwa [mul_one, mul_one] at this
  let χ₀ : (wholeSegment hn).DoublePoint → R.FinLabel F := fun z => labelIn (χ z) (hχF z)
  let σ₀ : (wholeSegment hn).DoublePoint → Fin (M + 1) := fun z =>
    ⟨σ z, Nat.lt_succ_of_le (hM ⟨z, rfl⟩)⟩
  refine (pageWeight_movedHom hγ cr m hn hF f (g := 1) (fun s hs => ?_) χ₀ σ₀).trans
    (Eq.trans ?_ (pageWeight_incl hγ cr m hn f hF (fun s hs => ?_)
      (fun b z => χ₀ (doublePoint hn b z)) fun b z => σ₀ (doublePoint hn b z)).symm)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    exact (hi j).2
  · rw [pageCells_inner, pageCells_inner, (sides_inner hn χ₀).1, (sides_inner hn χ₀).2]
    rfl
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    exact (hi j).1

variable [Nonempty R.Label] {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (V x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (V y.2))
  {ρ : PathDegree slotPattern.Space G} (c : Colouring slotTri (slotDegree ρ) R)

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  [IsIdempotentComplete C] in
/-- The labels and states of a colouring take finitely many values. -/
theorem finite_range_labelAt : (range c.labelAt).Finite ∧ (range c.stateAt).Finite := by
  constructor
  · refine (((finite_range (uncurry c.label)).insert (Classical.arbitrary R.Label)).subset ?_)
    rintro - ⟨z, rfl⟩
    by_cases hz : ∃ p, Colouring.side slotTri p = z
    · obtain ⟨p, rfl⟩ := hz
      exact .inr ⟨p, (c.labelAt_slotFace p.1.1 p.1.2 p.2).symm⟩
    · exact .inl (extend_apply' _ _ _ hz)
  · refine (((finite_range c.state).insert (Classical.arbitrary ℕ)).subset ?_)
    rintro - ⟨z, rfl⟩
    by_cases hz : ∃ p : Bool × Fin 4, slotTri p stdSimplex.barycenter = z
    · obtain ⟨p, rfl⟩ := hz
      exact .inr ⟨p, (c.stateAt_slotFace p.1 p.2).symm⟩
    · exact .inl (extend_apply' _ _ _ hz)

/-- **The collar of a coupon with one slot** on its weight, with the colouring `c` on the inner
end. -/
theorem collarKernel_slot (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (hx : c.label (true, 1) 2 = (m x.2).hi ∧ c.label (true, 2) 0 = (m x.2).lo)
    (hy : c.label (false, 1) 2 = (m y.2).hi ∧ c.label (false, 2) 0 = (m y.2).lo) :
    collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
        (fun μ ν => pageWeight hγ cr m (placeHom (Crossing.structure' hγ.anchor cr) V [] h [])
          Nat.one_pos
          (fun b z => (slotPattern.collarSystem id).edgeCentres.piecewise μ (fun _ =>
            Classical.arbitrary R.Label) (slotPattern.outer (doublePoint Nat.one_pos b z)))
          fun b z => (slotPattern.collarSystem id).faceCentres.piecewise ν
            (fun _ => Classical.arbitrary ℕ) (slotPattern.outer (doublePoint Nat.one_pos b z)))
        c.labelAt c.stateAt =
      cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) _ [] (strandSlit hγ cr m h) [])
        (c.label (true, 0) 1) (c.label (true, 3) 1)
        [ringCell (fun t => c.label (false, t)) fun t => c.state (false, t)]
        [ringCell (fun t => c.label (true, t)) fun t => c.state (true, t)] := by
  have hinner : ∀ z : slotPattern.Space, z.1.2 = 0 → z = slotPattern.inner z.1.1 := fun z hz =>
    Subtype.ext (Prod.ext rfl hz)
  have key := collarKernel_pageWeight hγ cr m Nat.one_pos (i := fun _ => x) (o := fun _ => y)
    (placeHom (Crossing.structure' hγ.anchor cr) V [] h []) hc ρ hρ
    (fun z => c.labelAt (slotPattern.inner z)) (fun z => c.stateAt (slotPattern.inner z))
    (fun d l => by
      obtain ⟨t, e, rfl⟩ := exists_eq_cellKind d
      rw [innerSide_eq_slotFace]
      exact (congrArg Sigma.fst (c.labelAt_slotFace e t l)).trans
        (R.mem_labelsOfDegree.1 (c.label_mem (e, t) l)))
    (fun d => by
      obtain ⟨t, e, rfl⟩ := exists_eq_cellKind d
      refine (c.stateAt_slotFace e t).trans_lt ((c.state_lt (e, t)).trans_eq ?_)
      rw [← c.labelAt_slotFace, ← c.labelAt_slotFace, ← c.labelAt_slotFace, innerSide_eq_slotFace,
        innerSide_eq_slotFace, innerSide_eq_slotFace]
      rfl)
    (fun j b e => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have h := fun t l => (congrArg c.labelAt (innerSide_eq_slotFace t e l)).trans
        (c.labelAt_slotFace e t l)
      cases b <;> cases e
      exacts [(h 2 0).trans hy.2, (h 2 0).trans hx.2, (h 1 2).trans hy.1, (h 1 2).trans hx.1])
  refine (collarKernel_congr _ _ ρ _ _ _ _ _ _ (fun μ μ' r r' hμ hr => ?_) (fun v _ hv => ?_)
    fun v _ hv => ?_).trans (key.trans ?_)
  · exact congrArg₂ (pageWeight hγ cr m _ Nat.one_pos)
      (funext₂ fun b z => piecewise_apply_congr _ _ fun h => hμ h)
      (funext₂ fun b z => piecewise_apply_congr _ _ fun h => hr h)
  · exact congrArg c.labelAt (hinner v hv)
  · exact congrArg c.stateAt (hinner v hv)
  refine (pageWeight_movedHom_one hγ cr m Nat.one_pos (i := fun _ => x) (r := [y])
    (placeHom (Crossing.structure' hγ.anchor cr) V [] h [])
    (χ := fun z => c.labelAt (slotPattern.inner z)) (σ := fun z => c.stateAt (slotPattern.inner z))
    ((finite_range_labelAt c).1.subset (range_comp_subset_range _ _))
    ((finite_range_labelAt c).2.subset (range_comp_subset_range _ _))).trans ?_
  have hl : ∀ b t l, c.labelAt (slotPattern.inner (doublePoint Nat.one_pos b
      (stdFace Nat.one_pos (cellTriangle 0 t) (sideMiddlePoint l)))) = c.label (!b, t) l :=
    fun b t l => (congrArg (c.labelAt ∘ slotPattern.inner)
      (doublePoint_stdFace Nat.one_pos b 0 t _)).trans (c.labelAt_slotFace (!b) t l)
  have hs : ∀ b t, c.stateAt (slotPattern.inner (doublePoint Nat.one_pos b
      (stdFace Nat.one_pos (cellTriangle 0 t) stdSimplex.barycenter))) = c.state (!b, t) :=
    fun b t => (congrArg (c.stateAt ∘ slotPattern.inner)
      (doublePoint_stdFace Nat.one_pos b 0 t _)).trans (c.stateAt_slotFace (!b) t)
  have hcells : ∀ b, pageCells Nat.one_pos
      (fun z => c.labelAt (slotPattern.inner (doublePoint Nat.one_pos b z)))
      (fun z => c.stateAt (slotPattern.inner (doublePoint Nat.one_pos b z))) =
        [ringCell (fun t => c.label (!b, t)) fun t => c.state (!b, t)] := fun b => by
    rw [pageCells_eq_ringCell]
    exact congrArg (fun y => [y]) (congrArg₂ ringCell (funext₂ (hl b)) (funext (hs b)))
  have hends := fun t => (congrArg (fun q => c.labelAt (slotPattern.inner
    (doublePoint Nat.one_pos false (stdFace Nat.one_pos (cellTriangle 0 t) q))))
      (edgeMiddle_succAbove 1)).trans (hl false t 1)
  rw [← slitHom_placeHom]
  exact congr (congr (congr (congrArg (cellsWeight hγ cr _) (hends 0)) (hends 3)) (hcells true))
    (hcells false)

end FurtherTheorems.GraphHQFT

end

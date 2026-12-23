/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Middle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PageTrace

/-!
# The weight of a page of an upright graph

The weight of a page is the trace of the morphism of its coupon between the vectors and covectors of
its rows. These rows come from the cells on the legs of the coupon.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.pageWeight_eq_trace`: the weight of a page.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.Grading
open TensorCat.Grading.GCentre CategoryTheory.Semisimple CenterInduction Pivotal
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook.Stages HQFT HQFT.StateSum
open FurtherProofs.HQFTComparison FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.DeltaSurface (sideMiddlePoint edgeMiddle_succAbove)
open FurtherTheorems.GraphHQFT (ColouredCutGraph strandVector strandCovector rowVector rowCovector
  pageWeight pageSide)
open _root_.StateSum (scalarTraceForm)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} {R R' : Reps k γ} (D : R.Dual R')
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hB : R'.B = fun a b c n => vec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
  (hB' : R'.B' = fun a b c n => covec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
  (hγ : γ.IsGFusion k) {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)
  {g : C(↥h.cutGraph.supportᶜ, X)}
  (u : h.cutGraph.Colouring (Crossing.structure' (k := k) hγ.anchor cr) φ g)

/-- The coloured graph. -/
abbrev coloured : ColouredCutGraph (Crossing.structure' (k := k) hγ.anchor cr) φ :=
  ⟨W, h.cutGraph, g, u⟩

variable (p : ∀ r (hi lo : R.Label), ℕ → (u.colour r ⟶ slitObj R hi lo))
  (q : ∀ r (hi lo : R.Label), ℕ → (slitObj R hi lo ⟶ u.colour r))
  (hq : ∀ r {hi lo : R.Label} {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
    (hb₁ : γ.component 1 (R'.obj b)) n,
    letI := D.pairingOf ha; letI := D.pairingOf hb
    rightMate (R'.obj a) (R.obj hi) (R'.obj b ⊗ (u.colour r).1) (((u.colour r).1ᘁ : C) ⊗ R.obj lo)
      (vec k (R'.obj a) ((u.colour r).1 ⊗ R'.obj b) n ≫ ((u.colour r).2.β (R'.obj b) hb₁).hom) =
        FurtherTheorems.GraphHQFT.slitCovector R (q r hi lo n) ((u.colour r).1ᘁ : C))
  (hp : ∀ r {hi lo : R.Label} {a b : R'.Label} (ha : D.label a = hi) (hb : D.label b = lo)
    (hb₁ : γ.component 1 (R'.obj b)) n,
    letI := D.pairingOf ha; letI := D.pairingOf hb
    rightMate (R'.obj b ⊗ (u.colour r).1) (((u.colour r).1ᘁ : C) ⊗ R.obj lo) (R'.obj a) (R.obj hi)
      (((u.colour r).2.β (R'.obj b) hb₁).inv ≫
        covec k (R'.obj a) ((u.colour r).1 ⊗ R'.obj b) n) =
        FurtherTheorems.GraphHQFT.slitVector R hγ (p r hi lo n) ((u.colour r).1ᘁ : C))
  (χ : W.W → R'.Label) (s : W.W → ℕ)
  (hlo : ∀ r : h.cutGraph.Strand,
    γ.component 1 (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))))
  (n : h.cutGraph.Strand → ℕ)

include hB hB' hq hp in
open scoped Classical in
/-- **The weight of a page** is the trace through the rows of cells on the legs of its coupon. -/
theorem pageWeight_eq_trace (c : Fin Γ.coupons) :
    pageWeight hγ cr ((h.coloured hγ u).middleSlit p q (D.label ∘ χ) n) (u.hom c)
        (h.cutGraph.size_pos c) (fun b => (D.label ∘ χ) ∘ h.cutGraph.sheet c b)
        (fun b => s ∘ h.cutGraph.sheet c b) =
      scalarTraceForm k (R'.obj (h.sides χ c false 0)) (rowVector (Crossing.structure' hγ.anchor cr)
          u.colour R'.obj
          (strandVector cr (fun a b c n => vec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
            (fun _ _ _ n => covec k _ _ n)
            fun r => vec k (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 true)))
              ((u.colour r).1 ⊗ R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))) (n r) ≫
                ((u.colour r).2.β _ (hlo r)).hom)
          (h.sides χ c false (Fin.last _)) _ (h.sides χ c false 0)
          (List.ofFn fun j => h.legCell χ s ⟨c, false, j⟩) ≫
        (u.hom c).f ▷ _ ≫ rowCovector (Crossing.structure' hγ.anchor cr) u.colour R'.obj
          (strandCovector cr (fun a b c n => vec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n)
            (fun _ _ _ n => covec k _ _ n)
            fun r => ((u.colour r).2.β _ (hlo r)).inv ≫
              covec k (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 true)))
                ((u.colour r).1 ⊗ R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))) (n r))
          (h.sides χ c false (Fin.last _)) _ (h.sides χ c false 0)
          (List.ofFn fun j : Fin (Γ.legs c false).length =>
            h.legCell χ s ⟨c, true, j.cast (h.2 c).1.symm⟩)) := by
  have key := FurtherTheorems.GraphHQFT.pageWeight_eq_trace D hγ cr
    ((h.coloured hγ u).middleSlit p q (D.label ∘ χ) n)
    (h := fun r => χ (h.cutGraph.slitSide r.1.1 r.1.2 true))
    (l := fun r => χ (h.cutGraph.slitSide r.1.1 r.1.2 false)) (fun _ => rfl) (fun _ => rfl)
    (fun r => vec k (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 true)))
      ((u.colour r).1 ⊗ R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))) (n r) ≫
        ((u.colour r).2.β _ (hlo r)).hom)
    (fun r => ((u.colour r).2.β _ (hlo r)).inv ≫
      covec k (R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 true)))
        ((u.colour r).1 ⊗ R'.obj (χ (h.cutGraph.slitSide r.1.1 r.1.2 false))) (n r))
    (fun r => hq r rfl rfl (hlo r) (n r)) (fun r => hp r rfl rfl (hlo r) (n r)) (u.hom c)
    (h.cutGraph.size_pos c) (fun b => χ ∘ h.cutGraph.sheet c b) fun b => s ∘ h.cutGraph.sheet c b
  rw [hB, hB'] at key
  refine key.trans ?_
  have hΨ : ∀ (Ψ : R'.Label → R'.Label → List (Cell R'.Label ℕ) → List (Cell R'.Label ℕ) → k)
      {a a' b b' l₁ l₁' l₂ l₂'}, a = a' → b = b' → l₁ = l₁' → l₂ = l₂' →
        Ψ a b l₁ l₂ = Ψ a' b' l₁' l₂' := by
    rintro Ψ _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  have hn := h.cutGraph.size_pos c
  have hl : Fin.last (h.cutGraph.size c) =
      (⟨h.cutGraph.size c - 1, Nat.sub_one_lt hn.ne'⟩ : Fin _).succ :=
    Fin.ext (Nat.succ_pred_eq_of_pos hn).symm
  have hs : ∀ j m, χ (h.cutGraph.sheet c false (pageSide hn j m 0 2)) =
      χ (h.cutGraph.cellFace ⟨c, false, j, m⟩ (sideMiddlePoint 1)) := fun j m =>
    congrArg (fun q => χ (h.cutGraph.cellFace ⟨c, false, j, m⟩ q)) (edgeMiddle_succAbove 1)
  refine hΨ (fun a b l₁ l₂ => scalarTraceForm k (R'.obj a)
    (rowVector (Crossing.structure' hγ.anchor cr) u.colour R'.obj _ b _ a l₁ ≫ (u.hom c).f ▷ _ ≫
      rowCovector (Crossing.structure' hγ.anchor cr) u.colour R'.obj _ b _ a l₂))
    (hs _ _) ((hs _ _).trans ?_)
    (h.cutGraph.pageCells_sheet χ s c false) (h.cutGraph.pageCells_sheet χ s c true)
  exact (congrArg (h.cutGraph.pageSides χ c false) hl).symm

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end

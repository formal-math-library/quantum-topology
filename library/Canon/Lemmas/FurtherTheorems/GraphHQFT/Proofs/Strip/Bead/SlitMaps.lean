/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.MiddleMaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PageTrace
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Algebra
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Ring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard

/-!
# A coupon with the identity between two slits

Two halves of arcs meet at a coupon with the identity.  For suitable maps at the slits, the weight
of a coupon with one slot is the trace of the composite of the vectors of both halves.

## Main results

* `FurtherTheorems.GraphHQFT.cellsWeight_eq_trace`: the weight of a coupon with one slot as a trace.
* `FurtherTheory.GraphHQFT.exists_slitMaps`: the maps at the slits.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.Semisimple CenterInduction Pivotal FurtherProofs.HQFTComparison
open FieldTheoryResults.CouponRows (Cell endTo fromSide)
open _root_.StateSum (scalarTraceForm)

universe w w' v u

noncomputable section

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R R' : Reps k γ} (D : R.Dual R')
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] [IsIdempotentComplete C]

namespace FurtherTheorems.GraphHQFT

variable {ι : Type} [Finite ι] (hγ : γ.IsGFusion k) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {V : ι → γ.GCentre}

open scoped Classical in
/-- **The weight of a coupon with one slot** as a trace. -/
theorem cellsWeight_eq_trace (m : ∀ a, SlitMap R (V a)) {h l : ι → R'.Label}
    (hh : ∀ a, D.label (h a) = (m a).hi) (hl : ∀ a, D.label (l a) = (m a).lo)
    (y : ∀ a, R'.obj (h a) ⟶ R'.obj (l a) ⊗ (V a).1)
    (y' : ∀ a, R'.obj (l a) ⊗ (V a).1 ⟶ R'.obj (h a))
    (hy : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (h a)) (R.obj (m a).hi) (R'.obj (l a) ⊗ (V a).1)
        (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (y a) = slitCovector R (m a).q ((V a).1ᘁ : C))
    (hy' : ∀ a, letI := D.pairingOf (hh a); letI := D.pairingOf (hl a)
      rightMate (R'.obj (l a) ⊗ (V a).1) (((V a).1ᘁ : C) ⊗ R.obj (m a).lo) (R'.obj (h a))
        (R.obj (m a).hi) (y' a) = slitVector R hγ (m a).p ((V a).1ᘁ : C))
    {a b : G × ι} (f : ((Crossing.structure' hγ.anchor cr).action.F a.1).obj (V a.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F b.1).obj (V b.2)) (v : R'.Label)
    {z z' : Cell R'.Label ℕ} (hz : z.side = z'.side) :
    cellsWeight hγ cr (placeHom _ _ [] (strandSlit hγ cr m f) []) (D.label v) (D.label z.side)
        [z'.map D.label] [z.map D.label] =
      scalarTraceForm k (R'.obj v) (strandVector cr R'.B R'.B' y a v z ≫ f.f ▷ R'.obj z.side ≫
        _ ◁ eqToHom (congrArg R'.obj hz) ≫ strandCovector cr R'.B R'.B' y' b v z') := by
  have h₀ : ([z].map fun z => R'.weight z.cut).prod ≠ 0 := by
    simpa using weight_ne_zero R' hγ z.cut
  have h₁ : (([z].map (Cell.map D.label)).map fun z => R.weight z.cut) =
      [z].map fun z => R'.weight z.cut := by
    rw [List.map_map]
    exact List.map_congr_left fun z _ => D.weight_label _
  rw [← slitHom_placeHom]
  refine (congrArg₂ (fun a l => a * (List.prod l)⁻¹) (couponWeight_eq_trace D hγ cr m hh hl y y' hy
    hy' (placeHom (Crossing.structure' hγ.anchor cr) V [] f []) v z.side [z'] [z]) h₁).trans ?_
  rw [mul_comm, inv_mul_cancel_left₀ h₀]
  refine congrArg _ ?_
  have key : ∀ {A A' P Q Q' : C} (X : P ⟶ A ⊗ Q) (f : A ⟶ A') (e : Q ⟶ Q') (Y : A' ⊗ Q' ⟶ P),
      (X ≫ A ◁ ((𝟙 Q) ≫ (λ_ Q).inv) ≫ (α_ A (𝟙_ C) Q).inv) ≫ (f ▷ 𝟙_ C) ▷ Q ≫
        (α_ A' (𝟙_ C) Q).hom ≫ A' ◁ ((λ_ Q).hom ≫ e) ≫ Y = X ≫ f ▷ Q ≫ A' ◁ e ≫ Y := by
    intro A A' P Q Q' X f e Y
    simp
  have h₂ : endTo R'.obj z.side z.side = 𝟙 _ := by simp [endTo]
  have h₃ : fromSide R'.obj z.side z'.side = eqToHom (congrArg R'.obj hz) := by
    simp [fromSide, hz]
  refine Eq.trans ?_ (key (strandVector cr R'.B R'.B' y a v z) f.f (eqToHom (congrArg R'.obj hz))
    (strandCovector cr R'.B R'.B' y' b v z'))
  exact congrArg₂ (fun (e : R'.obj z.side ⟶ R'.obj z.side) (e' : R'.obj z.side ⟶ R'.obj z'.side) =>
    (strandVector cr R'.B R'.B' y a v z ≫ _ ◁ (e ≫ (λ_ _).inv) ≫ (α_ _ _ _).inv) ≫
      (f.f ▷ 𝟙_ C) ▷ R'.obj z.side ≫ (α_ _ _ _).hom ≫ _ ◁ ((λ_ _).hom ≫ e') ≫
        strandCovector cr R'.B R'.B' y' b v z') h₂ h₃

end FurtherTheorems.GraphHQFT

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT (SlitMap cellsWeight cellsWeight_eq_trace exists_middleMaps placeHom
  strandSlit)

variable [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {hS : IsGCentreConstruction γ S} (hR : IsStandard hS R')

include hR

open scoped Classical in
/-- **The maps at the slits** of two halves of arcs that meet at a coupon with the identity, and the
weight of the coupon. -/
theorem exists_slitMaps (g : G) (V : γ.GCentre) {hi lo : Bool → R'.Label}
    (hlo : ∀ e, γ.component 1 (R'.obj (lo e))) :
    ∃ m : (Bool → ℕ) → ∀ _ : Bool, SlitMap R V,
      (∀ n e, (m n e).hi = D.label (hi e) ∧ (m n e).lo = D.label (lo e)) ∧
      ∀ n (v : R'.Label) (z z' : Cell R'.Label ℕ) (hz : z.side = z'.side),
        cellsWeight hR.isGFusion (hS.crossing hR.isGFusion)
          (placeHom _ _ [] (strandSlit hR.isGFusion (hS.crossing hR.isGFusion) (V := fun _ => V)
            (x := (g, true)) (y := (g, false)) (m n) (𝟙 _)) [])
          (D.label v) (D.label z.side) [z'.map D.label] [z.map D.label] =
        StateSum.sphericalTrace k (R'.obj v)
          (beadVector V (hi true) (lo true) (n true) hS hR.isGFusion g v z ≫
            _ ◁ eqToHom (congrArg R'.obj hz) ≫
              beadCovector V (hi false) (lo false) (n false) hS hR.isGFusion g v z') := by
  choose p q h₁ h₂ h₃ h₄ using fun e => exists_middleMaps D hR.isGFusion V
    (hi := D.label (hi e)) (lo := D.label (lo e)) rfl rfl (hlo e)
  refine ⟨fun n e => ⟨D.label (hi e), D.label (lo e), p e (n e), q e (n e)⟩, fun n e => ⟨rfl, rfl⟩,
    fun n v z z' hz => ?_⟩
  have key := cellsWeight_eq_trace D hR.isGFusion (hS.crossing hR.isGFusion) (V := fun _ => V)
    (fun e : Bool => ⟨D.label (hi e), D.label (lo e), p e (n e), q e (n e)⟩) (h := hi) (l := lo)
    (fun _ => rfl) (fun _ => rfl) (fun e => midVector V (hi e) (lo e) (n e))
    (fun e => midCovector V (hi e) (lo e) (n e)) (fun e => ?_) (fun e => ?_) (a := (g, true))
    (b := (g, false)) (𝟙 _) v hz
  · rw [StateSum.sphericalTrace_eq_scalarTraceForm]
    have hB : R'.B = fun a b c n => vec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n := by
      funext a b c n
      exact hR.B_eq a b c n
    have hB' : R'.B' = fun a b c n => covec k (R'.obj b) (R'.obj a ⊗ R'.obj c) n := by
      funext a b c n
      exact hR.B'_eq a b c n
    rw [hB, hB'] at key
    exact key.trans (congrArg _ (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans
      (Category.id_comp _))))
  · have h := h₁ e (n e)
    rwa [midVector, dif_pos (hlo e)]
  · have h := h₂ e (n e)
    rwa [midCovector, dif_pos (hlo e)]

end FurtherTheory.GraphHQFT

end

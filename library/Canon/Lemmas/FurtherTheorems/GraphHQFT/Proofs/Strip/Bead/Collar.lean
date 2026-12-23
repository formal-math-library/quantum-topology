/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.CellKernel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Colourings
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Complete
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.SlitMaps

/-!
# The state sum of the collar at a coupon inserted in an arc

A coupon with the identity is inserted in one half of an arc.  Three halves of arcs take the place
of this half, with three annuli of triangles around them in place of one.  Between the four annuli
is the collar of a slot.  With the annulus of the old half frozen, the state sum of the collar makes
its weight of those of the three new ones and of the coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.beadWeight`: the weight of the three new halves and of the coupon.

## Main results

* `FurtherTheory.GraphHQFT.collarKernel_beadWeight`: the collar on this weight.
* `FurtherTheory.GraphHQFT.norm_mul_systemSumWith_bead`: the state sum of the collar.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem TensorCat.Grading TensorCat.Grading.GCentre
open CategoryTheory.Semisimple CenterInduction FieldTheoryResults.CutExterior FieldTheoryResults.DeltaSurface
open FieldTheoryResults.PinchCollar FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT
open FurtherTheorems.GraphHQFT (IsRing annulusCell collarKernel_eq_sum_cells colourDeg_bottom
  colourDeg_slotFace_one eq_slotLabel norm_mul_systemSumWith_frozen ringCell ringSide ringSideAt
  ring_sideMiddlePoint_eq_iff slotDegree slotFace slotFace_slit slotLabel slotPattern
  slotSide_eq_iff slotTri sum_slotColouring_dual)
open FieldTheoryResults.CouponRows (Cell)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {hS : IsGCentreConstruction γ S} {R R' : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R')
  (D : R.Dual R') {g : G} {V U : γ.GCentre} {θ : U ≅ (S.action.F g).obj V}
  {κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A} (hκ : PassesBehind hS g θ κ)
  {ρ : PathDegree slotPattern.Space G}

/-- **The weight of three halves of arcs around a new coupon** with the identity, by the labels `μ`
and the states `r` on the ends of the collar.  The annuli `(true, true)` and `(true, false)` are
around the halves at the coupon, and `(false, false)` is around the half from the middle of the
second piece to the old end. -/
def beadWeight (κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A) (m₁ n₃ : ℕ)
    (μ : slotPattern.Space → R.Label) (r : slotPattern.Space → ℕ) : k :=
  let l o e m i := D.label.symm (μ (slotFace o e m (sideMiddlePoint i)))
  let s o e m := r (slotFace o e m stdSimplex.barycenter)
  ∑ᶠ (m₂ : ℕ) (n₁ : ℕ) (n₂ : ℕ), ringArc κ true (l true true) (s true true) m₁ n₁ *
    ringArc κ false (l true false) (s true false) m₂ n₂ *
    ringArc κ true (l false false) (s false false) m₂ n₃ *
    StateSum.sphericalTrace k (R'.obj (l true true 0 1))
      (vec k _ (U.1 ⊗ R'.obj (l true true 3 1)) n₁ ≫
        asOutput (GCentre.forget γ) U false (vec k _ _ n₂))

include hR hκ

/-- **The collar on the weight of three halves of arcs**, with the colouring `c` on the inner
end. -/
theorem collarKernel_beadWeight (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (c : FurtherTheorems.GraphHQFT.Colouring slotTri (slotDegree ρ) R)
    (hlo : ∀ e, slotDegree ρ (e, 2) 0 = 1) (m₁ n₃ : ℕ) {L₀ : Fin 4 → Fin 3 → R'.Label}
    (hL₀ : ∀ m i, c.label (true, m) i = D.label (L₀ m i)) {st₀ : Fin 4 → ℕ}
    (hst₀ : ∀ m, c.state (true, m) = st₀ m) :
    let L m i := D.label.symm (c.label (false, m) i)
    let z : Cell R'.Label ℕ := ⟨L 0 0, L 0 2, L 3 0, L 3 2, L₀ 3 1, fun m => c.state (false, m)⟩
    collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
        (fun a b c => Finset.range (R.rank a b c)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (beadWeight D κ m₁ n₃) c.labelAt c.stateAt =
      ∑ n ∈ Finset.range (Module.finrank k (R'.obj (L 1 2) ⟶ V.1 ⊗ R'.obj (L 2 0))),
        StateSum.sphericalTrace k (R'.obj (L₀ 0 1)) (beadVector V (L 1 2) (L 2 0) n hS
            hR.isGFusion g (L₀ 0 1) z ≫ θ.inv.f ▷ R'.obj (L₀ 3 1) ≫ covec k _ _ n₃) *
          StateSum.sphericalTrace k (R'.obj (L₀ 0 1)) (beadVector V (L₀ 1 2) (L₀ 2 0) m₁ hS
            hR.isGFusion g (L₀ 0 1) (ringCell L₀ st₀) ≫
              beadCovector V (L 1 2) (L 2 0) n hS hR.isGFusion g (L₀ 0 1) z) := by
  obtain rfl : L₀ = fun m i => D.label.symm (c.label (true, m) i) :=
    funext₂ fun m i => D.label.eq_symm_apply.2 (hL₀ m i).symm
  obtain rfl : (fun m => c.state (true, m)) = st₀ := funext hst₀
  let L e m i := D.label.symm (c.label (e, m) i)
  let v := L true 0 1
  let s := L true 3 1
  let z e : Cell R'.Label ℕ := ⟨L e 0 0, L e 0 2, L e 3 0, L e 3 2, s, fun m => c.state (e, m)⟩
  have hv : D.label v = c.label (true, 0) 1 := D.label.apply_symm_apply _
  have hs : D.label s = c.label (true, 3) 1 := D.label.apply_symm_apply _
  have hγ := hR.isGFusion
  have := hγ.isIdempotentComplete
  have : ∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V) := fun g V => by
    have := hγ.hasFiniteBiproducts
    infer_instance
  have hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := by
    rw [D.categoryDim_eq]
    exact hR.categoryDim_ne_zero
  have hcomp : ∀ e, γ.component 1 (R'.obj (L e 2 0)) := fun e => by
    rw [R'.component_obj_iff, ← inv_inv (L e 2 0).1, ← D.label_fst, Equiv.apply_symm_apply,
      R.mem_labelsOfDegree.1 (c.label_mem (e, 2) 0), hlo, inv_one]
  obtain ⟨M, hM, hW⟩ := exists_slitMaps D hR g V (hi := fun e => L e 1 2) (lo := fun e => L e 2 0)
    hcomp
  let N := Module.finrank k (R'.obj (L false 1 2) ⟶ V.1 ⊗ R'.obj (L false 2 0))
  have hslit : ∀ e n, c.label (e, 1) 2 = (M n e).hi ∧ c.label (e, 2) 0 = (M n e).lo := fun e n =>
    ⟨((hM n e).1.trans (D.label.apply_symm_apply _)).symm,
      ((hM n e).2.trans (D.label.apply_symm_apply _)).symm⟩
  have hshared : ∀ m, m = 0 ∨ m = 3 → c.label (false, m) 1 = c.label (true, m) 1 := fun m hm =>
    c.label_eq _ _ _ _ (slotSide_eq_iff.2 ⟨rfl, .inr (by
      rcases hm with rfl | rfl <;> simp [ringSide])⟩)
  have hL₀ : L false = fun t i => slotLabel v (z false).side (L false 1 2) (L false 2 0) (z false)
      (ringSide t i) := by
    have hv' : L false 0 1 = v := (D.label.symm_apply_eq).2 ((hshared 0 (.inl rfl)).trans hv.symm)
    have hs' : L false 3 1 = s := (D.label.symm_apply_eq).2 ((hshared 3 (.inr rfl)).trans hs.symm)
    refine (eq_slotLabel (l := L false) (fun m => c.state (false, m)) fun {m i m' i'} h =>
      congrArg D.label.symm
      (c.label_eq (false, m) i (false, m') i' (slotSide_eq_iff.2 ⟨h, .inl rfl⟩))).trans ?_
    rw [hv', ringCell, hs']
  have hA : ∀ n, ringArc κ true (L false) (fun m => c.state (false, m)) n n₃ =
      StateSum.sphericalTrace k (R'.obj v) (beadVector V (L false 1 2) (L false 2 0) n hS hγ g v
        (z false) ≫ θ.inv.f ▷ R'.obj s ≫ covec k _ _ n₃) := fun n => by
    rw [hL₀]
    exact ringArc_true hγ n v (z false) hκ (hcomp false) n₃
  refine (collarKernel_eq_sum_cells hγ (hS.crossing hγ) (V := fun _ => V) (x := (g, true))
    (y := (g, false)) (𝟙 _) (fun n : Fin N => M fun e => cond e m₁ n) hq hρ c
    (fun n => ringArc κ true (L false) (fun m => c.state (false, m)) n n₃)
    (fun n _ => hslit true _) (fun n _ => hslit false _) fun μ r hμ hr => ?_).trans ?_
  · let l o e m i := D.label.symm (μ (slotFace o e m (sideMiddlePoint i)))
    let st o e m := r (slotFace o e m stdSimplex.barycenter)
    have hl : l false false = L false := funext₂ fun m i => congrArg D.label.symm (hμ false m i)
    have hst : st false false = fun m => c.state (false, m) := funext (hr false)
    have h₀ : ∀ e {m i m' i'}, ringSide m i = ringSide m' i' → l true e m i = l true e m' i' :=
      fun e _ _ _ _ h => congrArg (D.label.symm ∘ μ) (slotSide_eq_iff.2 ⟨h, .inl rfl⟩)
    have h₁ : ∀ e, l true e 1 2 = L e 1 2 := fun e =>
      (congrArg (D.label.symm ∘ μ) (slotFace_slit e).1).trans (congrArg D.label.symm (hμ e 1 2))
    have h₂ : ∀ e, l true e 2 0 = L e 2 0 := fun e =>
      (congrArg (D.label.symm ∘ μ) (slotFace_slit e).2).trans (congrArg D.label.symm (hμ e 2 0))
    have h₃ : ∀ m, m = 0 ∨ m = 3 → l true false m 1 = l true true m 1 := fun m hm =>
      congrArg (D.label.symm ∘ μ) (slotSide_eq_iff.2 ⟨rfl, .inr (by
        rcases hm with rfl | rfl <;> simp [ringSide])⟩)
    let Z e := ringCell (l true e) (st true e)
    have hz : (Z true).side = (Z false).side := (h₃ 3 (.inr rfl)).symm
    have hL : ∀ e, l true e = fun t i => slotLabel (l true true 0 1) (Z e).side (L e 1 2) (L e 2 0)
        (Z e) (ringSide t i) := fun e => by
      refine (eq_slotLabel (st true e) (h₀ e)).trans ?_
      rw [h₁, h₂]
      cases e
      · rw [h₃ 0 (.inl rfl)]
        rfl
      · rfl
    have hcell : ∀ e, (Z e).map D.label = annulusCell μ r true e := fun e => by
      simp [Z, ringCell, annulusCell, Cell.map, l, st]
    have key := fun n => finsum_ringArc hγ (hi := L true 1 2) m₁ (l true true 0 1) (Z true) hκ
      (hcomp true) (hR.isPivotal_action g) (hi' := L false 1 2) (hcomp false) n (Z false) hz
      (ringArc κ true (l false false) (st false false) n n₃)
    rw [← hL, ← hL] at key
    unfold beadWeight
    refine (finsum_congr key).trans ?_
    rw [hl, hst]
    refine (finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn => ?_).trans ?_
    · refine Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hn ?_))
      dsimp only
      rw [hA, beadVector_eq_zero hS hγ g _ _ h, Limits.zero_comp, map_zero, zero_mul]
    · rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun n _ => congrArg (_ * ·) ?_
      refine (hW (fun e => cond e m₁ n) (l true true 0 1) (Z true) (Z false) hz).symm.trans ?_
      have e₁ : D.label (l true true 0 1) = μ (slotFace true true 0 (sideMiddlePoint 1)) :=
        D.label.apply_symm_apply _
      have e₂ : D.label (Z true).side = μ (slotFace true true 3 (sideMiddlePoint 1)) :=
        D.label.apply_symm_apply _
      rw [hcell, hcell, e₁, e₂]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun n _ => congrArg₂ (· * ·) (hA n) ?_
    have hcell : ∀ e, (z e).map D.label =
        ringCell (fun t => c.label (e, t)) fun t => c.state (e, t) := fun e => by
      have hs' : D.label s = c.label (e, 3) 1 := by
        cases e
        exacts [hs.trans (hshared 3 (.inr rfl)).symm, hs]
      simp [z, L, ringCell, Cell.map, hs']
    have key := hW (fun e => cond e m₁ n) v (z true) (z false) rfl
    rw [hcell, hcell, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, hv,
      show D.label (z true).side = _ from hs] at key
    exact key

open scoped Classical in
/-- **The state sum of the collar at an inserted coupon.**  The annulus `(false, true)` is around
the old half of the arc. -/
theorem norm_mul_systemSumWith_bead {a : G} (hV : γ.component a V.1) {Y : Type} [TopologicalSpace Y]
    {tri : Fin 4 → C(stdSimplex ℝ (Fin 3), Y)} (htri : IsRing tri) {d : Fin 4 → Fin 3 → G}
    (hd : ∀ o e m l, colourDeg ρ (slotPattern.collarSystem id)
      (slotFace o e m (sideMiddlePoint l)) = d m l)
    (hlo : d 2 0 = 1) (hg : d 2 2 = g⁻¹) (c : FurtherTheorems.GraphHQFT.Colouring tri d R)
    (m₁ n₃ : ℕ) :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false true m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false true m stdSimplex.barycenter) = c.state m then 1 else 0) *
            beadWeight D κ m₁ n₃ μ r) =
      ringArc κ true (fun m i => D.label.symm (c.label m i)) c.state m₁ n₃ := by
  have hγ := hR.isGFusion
  have hq : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := by
    rw [D.categoryDim_eq]
    exact hR.categoryDim_ne_zero
  have hρ := colourDeg_bottom ρ ((hd true true 2 2).trans (hd false true 2 2).symm)
  refine (norm_mul_systemSumWith_frozen ρ hq (weight_ne_zero R hγ) htri c true
    (beadWeight D κ m₁ n₃)).trans ?_
  let L₀ m i := D.label.symm (c.label m i)
  let v := L₀ 0 1
  let s := L₀ 3 1
  let u : R'.obj v ⟶ ((S.action.F g).obj V).1 ⊗ R'.obj s :=
    beadVector V (L₀ 1 2) (L₀ 2 0) m₁ hS hγ g v (ringCell L₀ c.state)
  let X (l h b e a d : R'.Label) (st : Fin 4 → ℕ) : k :=
    R'.weight l * R'.weight h * R'.weight b * R'.weight e * R'.weight a * R'.weight d *
      ∑ n ∈ Finset.range (Module.finrank k (R'.obj h ⟶ V.1 ⊗ R'.obj l)),
        StateSum.sphericalTrace k (R'.obj v) (beadVector V h l n hS hγ g v ⟨d, a, b, e, s, st⟩ ≫
          θ.inv.f ▷ R'.obj s ≫ covec k _ _ n₃) *
        StateSum.sphericalTrace k (R'.obj v) (u ≫ beadCovector V h l n hS hγ g v
          ⟨d, a, b, e, s, st⟩)
  have hX := sum_slotColouring_dual htri c true (hd false true) D (v := v) (s := s)
    (D.label.apply_symm_apply _) (D.label.apply_symm_apply _) X
  have hX' : ∀ c' : FurtherTheorems.GraphHQFT.Colouring slotTri (slotDegree ρ) R,
      ((∀ m l, c'.label (true, m) l = c.label m l) ∧ ∀ m, c'.state (true, m) = c.state m) →
      (∏ i ∈ {0, 2, 3, 4, 5, 6}, R.weight (c'.label (!true, (ringSideAt i).1) (ringSideAt i).2)) *
        collarKernel (slotPattern.collarSystem id) {z | z.1.2 = 0} ρ R.gp R.gn
          R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) (beadWeight D κ m₁ n₃) c'.labelAt c'.stateAt =
      let L m i := D.label.symm (c'.label (!true, m) i)
      X (L 2 0) (L 1 2) (L 3 0) (L 3 2) (L 0 2) (L 0 0) fun m => c'.state (!true, m) := by
    intro c' hc'
    refine congrArg₂ (· * ·) ?_ (collarKernel_beadWeight hR D hκ hρ c'
      (fun e => (hd false e 2 0).trans hlo) m₁ n₃ (L₀ := L₀)
      (fun m i => (hc'.1 m i).trans (D.label.apply_symm_apply _).symm) hc'.2)
    have hw : ∀ j, R.weight j = R'.weight (D.label.symm j) := fun j => by
      rw [← D.weight_label, Equiv.apply_symm_apply]
    simp only [hw]
    simp [ringSideAt]
    ring
  refine (congrArg (_ * ·) ((Finset.sum_congr rfl fun c' _ => ite_congr rfl (hX' c')
    fun _ => rfl).trans hX)).trans ?_
  have hdeg : ∀ m i, (L₀ m i).1 = (d m i)⁻¹ := fun m i => by
    rw [← inv_inv (L₀ m i).1, ← D.label_fst, Equiv.apply_symm_apply,
      R.mem_labelsOfDegree.1 (c.label_mem m i)]
  have hside : ∀ {m i m' i'}, ringSide m i = ringSide m' i' → L₀ m i = L₀ m' i' := fun h =>
    congrArg D.label.symm (c.label_eq _ _ _ _ ((htri _ _ _ _).2 (ring_sideMiddlePoint_eq_iff.2 h)))
  have hA : ringArc κ true L₀ c.state m₁ n₃ = StateSum.sphericalTrace k (R'.obj v)
      (u ≫ θ.inv.f ▷ R'.obj s ≫ covec k _ _ n₃) :=
    (congrArg (ringArc κ true · c.state m₁ n₃) (eq_slotLabel c.state hside)).trans
      (ringArc_true hγ m₁ v (ringCell L₀ c.state) hκ
        (R'.component_obj_iff.2 ((hdeg 2 0).trans (by rw [hlo, inv_one]))) n₃)
  rw [hA]
  have hd₁ : ∀ m, d m 1 = d m 0 * d m 2 := fun m => by
    rw [← hd false true, ← hd false true, ← hd false true]
    exact colourDeg_slotFace_one ρ false true m
  have hdside : ∀ {m i m' i'}, ringSide m i = ringSide m' i' → d m i = d m' i' := fun h =>
    inv_injective ((hdeg _ _).symm.trans ((congrArg Sigma.fst (hside h)).trans (hdeg _ _)))
  have h₃₂ : d 3 2 = g⁻¹ := (hdside (m := 3) (i := 2) (m' := 2) (i' := 1) rfl).trans
    (by rw [hd₁, hlo, hg, one_mul])
  have h₀₂ : d 0 2 = g⁻¹ := (hdside (m := 0) (i := 2) (m' := 2) (i' := 2) rfl).trans hg
  have h₀₀ : d 0 0 = d 3 0 * d 1 2 := (hdside (m := 0) (i := 0) (m' := 1) (i' := 1) rfl).trans (by
    rw [hd₁, hdside (m := 1) (i := 0) (m' := 3) (i' := 0) rfl])
  have hs : g * (d 3 0)⁻¹ = s.1 := by
    rw [hdeg, hd₁, h₃₂, mul_inv_rev, inv_inv]
  simp only [slotDegree, slotTri, hd, hlo, h₃₂, h₀₂, h₀₀, inv_one, inv_inv, mul_inv_rev]
  by_cases ha : (d 1 2)⁻¹ = a
  · rw [ha]
    let φ := (StateSum.sphericalTrace k (R'.obj v)).comp
      (Linear.rightComp k (R'.obj v) (θ.inv.f ▷ R'.obj s ≫ covec k (R'.obj v) (U.1 ⊗ R'.obj s) n₃))
    have key := congrArg φ (sum_beadVector hR hV hs u)
    rw [map_smul, ← D.categoryDim_eq, smul_eq_mul] at key
    rw [inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero 2 hq)]
    refine Eq.trans ?_ key
    iterate 10
      refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (map_sum φ _ _).symm
    refine (Finset.mul_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun _ _ => ?_)
      (map_sum φ _ _).symm)
    exact ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)).trans (map_smul φ _ _).symm
  · have hu : u = 0 := by
      have h₁ := γ.tensor_mem hV (R'.component_obj_iff.2 (hdeg 2 0))
      rw [hlo, inv_one, mul_one] at h₁
      have h₀ := γ.eq_zero_of_ne ha (R'.component_obj_iff.2 (hdeg 1 2)) h₁
      have : Subsingleton (R'.obj (L₀ 1 2) ⟶ V.1 ⊗ R'.obj (L₀ 2 0)) :=
        ⟨fun f f' => (h₀ f).trans (h₀ f').symm⟩
      exact beadVector_eq_zero hS hγ g _ _
        (Module.finrank_zero_of_subsingleton.trans_le (Nat.zero_le _))
    simp only [X, hu, Limits.zero_comp, map_zero, mul_zero, Finset.sum_const_zero]

end FurtherTheory.GraphHQFT

end

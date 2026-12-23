/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressBehind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressBehindArc
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeSum

/-!
# Loops behind a stratum

When a loop is added to the path behind an arc or a coupon, the state sum of a coloured cobordism
stays.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.sum_loop_behind`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum Function
open _root_.FurtherTheorems.GraphHQFT (Region SeesOnly coneSum)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R) (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b) (d : P.Choice a b) (hd : d.strips = .refl P.graph)

include hR hP ha hb hd

/-- **A loop behind a stratum** does not change the state sum. -/
theorem sum_loop_behind {e : P.graph.Stratum} (he : d.IsClear e false)
    (η : ∀ q, Path (d.map.1.1 q) x) {ℓ : P.space.W → Path x x}
    (hℓ : ∀ q : P.space.W, q ≠ P.graph.thick e (1 / 2, 1 / 2, -1) → ℓ q = .refl x)
    (n : M.marks ⊕ N.marks → ℕ) {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (hΦ : SeesOnly (P.frameTri a b) Φ) :
    (d.region.withMap P.graph.support d.map.1.1 fun q => (η q).trans (ℓ q.1)).sum
        T.fundamentalGroupEquiv R (fun χ s => Φ χ s * (d.dress hS).weight d.rises
          (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s) =
      (d.region.withMap P.graph.support d.map.1.1 η).sum T.fundamentalGroupEquiv R fun χ s =>
        Φ χ s * (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true) n R d.sheet
          χ s := by
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  have hreg := d.isRegular_region hP ha hb
  let Q : Region X x := d.region.withMap P.graph.support d.map.1.1 η
  have hQ : Q.IsRegular := hreg.withMap hreg.graph_inter_subset hreg.vertex_notMem
  have hW := d.isWeight_dress (d.dress hS) η n hΦ
  cases e with
  | inl r =>
    let K : Q.Star (P.graph.thick (.inl r) (1 / 2, 1 / 2, -1)) 1 (Bool × Bool) Bool Bool :=
      (backStar (RibbonGraph.isAround_arc r) he).withMap P.graph.support d.map.1.1 η
    obtain ⟨m, hm⟩ := exists_component_mid hS d r
    refine (K.sum_loop hQ hR.isGFusion hR.categoryDim_ne_zero
      (hasSigns_backStar hd (RibbonGraph.isAround_arc r) he η) true hℓ hW).trans
        (congrArg (Q.sum _ R) (funext₂ fun χ s => ?_))
    have ht : ∀ t, .inr t ∉ range K.tri := by
      rintro t ⟨i, hi⟩
      cases hi
    have hsign : (fun i : Bool × Bool => (!i.2) == (true == ((1 : Fin 3) == 1))) =
        fun i => !i.2 := funext fun i => by cases i.2 <;> rfl
    have key := Dress.coneSum_weight_behind_arc R (P := Q) (Γ := P.graph) hQ d.strips d.rises
      (tri := .inl) (fun _ => rfl) Sum.inl_injective K (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (d.dress hS) (Sum.elim (fun _ => false) fun _ => true) n χ s hR.isGFusion P.bijective_endOf
      (fun e o => he (r, e) rfl o) hR.categoryDim_ne_zero (fun _ _ _ _ => hR.B_eq _ _ _ _)
      (fun _ _ _ _ => hR.B'_eq _ _ _ _)
      (g := (T.fundamentalGroupEquiv (.mk (ℓ (P.graph.thick (.inl r) (1 / 2, 1 / 2, -1)))))⁻¹) hm Φ
      fun μ r => hΦ (fun t => K.extend_mid_of_notMem hQ _ _ (ht t)) fun t =>
        K.extend_centre_of_notMem hQ _ _ (ht t)
    exact (congrArg (fun f => coneSum R 1 true f K.fst K.snd _ _ _ _ _ _) hsign).trans key
  | inr c =>
    let K : Q.Star (P.graph.thick (.inr c) (1 / 2, 1 / 2, -1)) 0
        (Port (fun top => (P.graph.legs c top).length) × Bool)
        (Port fun top => (P.graph.legs c top).length)
        (Port fun top => (P.graph.legs c top).length) :=
      (backStar (RibbonGraph.isAround_coupon c) he).withMap P.graph.support d.map.1.1 η
    obtain ⟨top, hn⟩ := hP c
    have hn : Nonempty (Port fun top => (P.graph.legs c top).length) :=
      ⟨⟨top, 0, List.length_pos_iff.2 hn⟩⟩
    refine (K.sum_loop hQ hR.isGFusion hR.categoryDim_ne_zero
      (hasSigns_backStar hd (RibbonGraph.isAround_coupon c) he η) false hℓ hW).trans
        (congrArg (Q.sum _ R) (funext₂ fun χ s => ?_))
    have ht : ∀ t, .inr t ∉ range K.tri := by
      rintro t ⟨i, hi⟩
      cases hi
    have hsign : (fun i : Port (fun top => (P.graph.legs c top).length) × Bool =>
        (!i.2) == (false == ((0 : Fin 3) == 1))) = fun i => !i.2 := funext fun i => by
      cases i.2 <;> rfl
    have key := Dress.coneSum_weight_behind_coupon hR.isGFusion (P := Q) (Γ := P.graph) R
      P.bijective_endOf (Sum.elim (fun _ => false) fun _ => true) n hQ d.strips d.rises
      (tri := fun c => .inl c) (fun _ => rfl) Sum.inl_injective (c := c) K (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun p o => he _ ⟨_, rfl, rfl⟩ o) hn hR.categoryDim_ne_zero
      (fun _ _ _ _ => hR.B_eq _ _ _ _) (fun _ _ _ _ => hR.B'_eq _ _ _ _) (d.dress hS) Φ χ s
      (g := T.fundamentalGroupEquiv (.mk (ℓ (P.graph.thick (.inr c) (1 / 2, 1 / 2, -1)))))
      fun μ r => hΦ (fun t => K.extend_mid_of_notMem hQ _ _ (ht t)) fun t =>
        K.extend_centre_of_notMem hQ _ _ (ht t)
    exact (congrArg (fun f => coneSum R 0 false f K.fst K.snd _ _ _ _ _ _) hsign).trans key

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end

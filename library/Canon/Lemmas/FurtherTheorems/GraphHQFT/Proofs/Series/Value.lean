/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Insertion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Weights

/-!
# The sum of the collar at a squeezed coupon

A coupon with one slot is squeezed into its port.  The triangles there are those of the graph
without the coupon, with three annuli in place of one.  The weight of a coloured graph becomes that
of the graph without the coupon, if this holds for the strand and the two coupons there.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.weight_squeezed`: the weight as a sum over the summands
  of the colours.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.norm_mul_local`: the sum of the collar.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ) {D : Fin P.graph.coupons}
  {e : Bool} (h : P.graph.IsErasable D e) (K : P.graph.Squeeze D) {g : C(↥h.erase.supportᶜ, X)}
  (u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g)
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (g q) x}
  {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W} {N : (P.erased h f η).Model}
  (F : (P.insertion K h η hf).Filling N)

section Local

variable {μ : slotPattern.Space → R.Label} {r : slotPattern.Space → ℕ} {χ : P.space.W → R.Label}
  {s : P.space.W → ℕ} (hE : (P.erased h f η).IsRegular)
  (hμ : ∀ m l, μ (slotFace false e m (sideMiddlePoint l)) =
    χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)))

include hE hμ

theorem farWeight_extend {m₁ : ∀ r, SlitMap R (u.colour r)} :
    P.farWeight h u m₁ (extend F.place μ χ) (extend F.place r s) = P.farWeight h u m₁ χ s := by
  obtain ⟨S, -⟩ := hE.exists_system φ
  refine P.farWeight_congr h u (fun x l hx => ?_) fun x hx => ?_
  · exact F.extend_side hE.isProper S hμ (i := .inl x) fun i hi => .inl (hx i (Sum.inl.inj hi))
  · refine F.extend_middle hE.isProper S (i := .inl x) ?_
    rintro ⟨i, hi⟩
    exact hx ⟨i, Sum.inl.inj hi⟩

omit [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
theorem seesOnly_extend {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    Φ (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1) = Φ χ s := by
  obtain ⟨S, -⟩ := hE.exists_system φ
  have hi : ∀ t, (.inr t : h.erase.Cell ⊕ T) ∉ range (P.insertion K h η hf).index := by
    rintro t ⟨m, hm⟩
    cases hm
  refine hΦ (fun t l => ?_) fun t => ?_
  · refine (congrArg (extend F.place μ χ) (K.map_boundary 1 (hf t _))).trans ?_
    exact F.extend_side hE.isProper S hμ (i := .inr t) fun m hm => (hi t ⟨m, hm⟩).elim
  · refine (congrArg (extend F.place r s) (K.map_boundary 1 (hf t _))).trans ?_
    exact F.extend_middle hE.isProper S (hi t)

end Local

variable (hV : (fun r => P.colouring.colour (h.oldStrand r)) = u.colour)
  (hk : ∀ c ≠ h.slot.1,
    P.colouring.inputs (P.graph.keep D c) = (u.inputs c).map (Prod.map id h.oldStrand) ∧
      P.colouring.outputs (P.graph.keep D c) = (u.outputs c).map (Prod.map id h.oldStrand) ∧
        P.colouring.hom (P.graph.keep D c) ≍ u.hom c)
  {Q : P.Splits R} {Q₁ : (P.without h u).Splits R} {n : P.CutSlits R}
  {n₁ : (P.without h u).CutSlits R}
  {J : Type} [Fintype J] {M : (∀ r, (Q₁ r).ι) → J → ∀ r, SlitMap R (P.colouring.colour r)}
  (hM : ∀ κ₁ κ r, M κ₁ κ (h.oldStrand r) ≍ (P.without h u).slits Q₁ n₁ κ₁ r)

open scoped Classical in
include hV hk hM in
theorem weight_squeezed
    (hM' : ∀ F : (∀ r, SlitMap R (P.colouring.colour r)) → k,
      ∑ κ, F (P.slits Q n κ) = ∑ κ₁, ∑ κ, F (M κ₁ κ)) (χ : P.space.W → R.Label)
    (s : P.space.W → ℕ) : P.weight Q n (χ ∘ K.map 1) (s ∘ K.map 1) =
      ∑ κ₁, P.farWeight h u ((P.without h u).slits Q₁ n₁ κ₁) χ s *
        ∑ κ, P.nearWeight h (M κ₁ κ) (χ ∘ K.map 1) (s ∘ K.map 1) := by
  refine (hM' fun m => P.slitWeight m (χ ∘ K.map 1) (s ∘ K.map 1)).trans ?_
  refine Finset.sum_congr rfl fun κ₁ _ => (Finset.sum_congr rfl fun κ _ => ?_).trans
    (Finset.mul_sum _ _ _).symm
  exact P.slitWeight_squeezed h K u χ s hV (hM κ₁ κ) hk

open scoped Classical in
include hV hk hM in
theorem norm_mul_local [Nonempty R.Label]
    (hM' : ∀ F : (∀ r, SlitMap R (P.colouring.colour r)) → k,
      ∑ κ, F (P.slits Q n κ) = ∑ κ₁, ∑ κ, F (M κ₁ κ)) (hE : (P.erased h f η).IsRegular)
    {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) {d : Fin 4 → Fin 3 → G}
    (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R) {χ : P.space.W → R.Label}
    {s : P.space.W → ℕ}
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    (ρ : PathDegree slotPattern.Space G)
    (hnear : ∀ κ₁, (∀ r, (P.without h u).strandWeight ((P.without h u).slits Q₁ n₁ κ₁) χ r ≠ 0) →
      c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false e m stdSimplex.barycenter) = c.state m then 1 else 0) *
            ∑ κ, P.nearWeight h (M κ₁ κ) (extend F.place μ χ ∘ K.map 1)
              (extend F.place r s ∘ K.map 1)) =
        (P.without h u).sheetWeight ((P.without h u).slits Q₁ n₁ κ₁) χ s h.slot.1) :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false e m stdSimplex.barycenter) = c.state m then 1 else 0) *
            (Φ (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1) *
              P.weight Q n (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1))) =
      Φ χ s * (P.without h u).weight Q₁ n₁ χ s := by
  have key : ∀ (μ : slotPattern.Space → R.Label) (r : slotPattern.Space → ℕ),
      (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label m l) ∧
          ∀ m, r (slotFace false e m stdSimplex.barycenter) = c.state m then (1 : k) else 0) *
        (Φ (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1) *
          P.weight Q n (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1)) =
      ∑ κ₁, (Φ χ s * P.farWeight h u ((P.without h u).slits Q₁ n₁ κ₁) χ s) *
        ((if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label m l) ∧
            ∀ m, r (slotFace false e m stdSimplex.barycenter) = c.state m then 1 else 0) *
          ∑ κ, P.nearWeight h (M κ₁ κ) (extend F.place μ χ ∘ K.map 1)
            (extend F.place r s ∘ K.map 1)) := fun μ r => by
    split_ifs with H
    · have hμ := fun m l => (H.1 m l).trans (hχ m l).symm
      refine (congrArg₂ (fun a b => 1 * (a * b)) (P.seesOnly_extend h K F hE hμ hΦ)
        (P.weight_squeezed h K u hV hk hM hM' _ _)).trans ?_
      rw [one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun κ₁ _ => ?_
      rw [one_mul, mul_assoc]
      exact congrArg (fun a => Φ χ s * (a * _)) (P.farWeight_extend h K u F hE hμ)
    · exact (zero_mul _).trans (Finset.sum_eq_zero fun _ _ =>
        (congrArg _ (zero_mul _)).trans (mul_zero _)).symm
  refine (congrArg (c.norm * ·) ((congrArg (systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn
    R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)))
      (funext₂ key)).trans (systemSumWith_sum_mul _ _ _ _ _ _ _ _ _ _))).trans ?_
  refine (Finset.mul_sum _ _ _).trans (Eq.trans ?_ (Finset.mul_sum _ _ _).symm)
  refine Finset.sum_congr rfl fun κ₁ _ => ?_
  rw [P.slitWeight_without h u χ s, mul_left_comm, mul_assoc]
  refine congrArg (Φ χ s * ·) ?_
  by_cases hz : ∀ r, (P.without h u).strandWeight ((P.without h u).slits Q₁ n₁ κ₁) χ r ≠ 0
  · exact congrArg (_ * ·) (hnear κ₁ hz)
  · obtain ⟨r, hr⟩ := not_forall_not.1 hz
    have : P.farWeight h u ((P.without h u).slits Q₁ n₁ κ₁) χ s = 0 :=
      mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ r) hr) _
    rw [this, zero_mul, zero_mul]

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end

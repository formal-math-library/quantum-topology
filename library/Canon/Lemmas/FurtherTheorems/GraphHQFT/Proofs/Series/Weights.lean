/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Series
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Rename
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Slits
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Splits

/-!
# The weight of a graph with a squeezed coupon

A coupon with one slot is squeezed into its port.  The labels and states on the sheets have the
weight that they have for the graph without the coupon, but for the strand and the two coupons at
the port.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.without`: the coloured graph without the coupon.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sheetWeight`: the weight of the sheets of a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.slitWeight_squeezed`: the weight for slits at all
  strands.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.exists_slits_eq`: the sum over the summands of the
  colours.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

/-- A coloured graph with cut arcs without one coupon. -/
abbrev ColouredCutGraph.without {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
    [MonoidalCategory B] {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
    (P : ColouredCutGraph S φ) {D : Fin P.graph.coupons} {e : Bool} (h : P.graph.IsErasable D e)
    {g : C(↥h.erase.supportᶜ, X)} (u : h.erase.Colouring S φ g) : ColouredCutGraph S φ :=
  ⟨P.space, h.erase, g, u⟩

attribute [local instance] leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCutGraph

variable (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ) {D : Fin P.graph.coupons}
  {e : Bool} (h : P.graph.IsErasable D e) (K : P.graph.Squeeze D) {g : C(↥h.erase.supportᶜ, X)}
  (u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g)
  {m : ∀ r, SlitMap R (P.colouring.colour r)} {m₁ : ∀ r, SlitMap R (u.colour r)}
  (χ : P.space.W → R.Label) (s : P.space.W → ℕ)

/-- The weight of an old strand. -/
theorem strandWeight_oldStrand (r : h.erase.Strand) (hi : (m (h.oldStrand r)).hi = (m₁ r).hi)
    (lo : (m (h.oldStrand r)).lo = (m₁ r).lo) :
    P.strandWeight m (χ ∘ K.map 1) (h.oldStrand r) = (P.without h u).strandWeight m₁ χ r := by
  have hs : ∀ d, (χ ∘ K.map 1) (P.graph.slitSide (h.oldStrand r).1.1 (h.oldStrand r).1.2 d) =
      χ (h.erase.slitSide r.1.1 r.1.2 d) := fun d => by
    rw [comp_apply, h.oldStrand_fst, h.oldStrand_snd, h.map_slitSide K]
  rw [strandWeight, strandWeight, hs, hs, hi, lo, h.oldStrand_snd]

variable (m) in
/-- The weight of the sheets of a coupon. -/
def sheetWeight (c : Fin P.graph.coupons) : k :=
  pageWeight hγ cr m (P.colouring.hom c) (P.graph.size_pos c) (fun b => χ ∘ P.graph.sheet c b)
    fun b => s ∘ P.graph.sheet c b

variable (m) in
/-- The weight of the strand at an erased coupon that is not one of the new graph, and of the two
coupons there. -/
def nearWeight : k :=
  P.strandWeight m χ (P.graph.legStrand e (P.graph.first D)) * P.sheetWeight m χ s D *
    P.sheetWeight m χ s (P.graph.keep D h.slot.1)

variable (m₁) in
open scoped Classical in
/-- The weight of the new graph but for the coupon next to the erased one. -/
def farWeight : k :=
  (∏ r, (P.without h u).strandWeight m₁ χ r) *
    ∏ c ∈ Finset.univ.erase h.slot.1, (P.without h u).sheetWeight m₁ χ s c

theorem slitWeight_without : (P.without h u).slitWeight m₁ χ s =
    P.farWeight h u m₁ χ s * (P.without h u).sheetWeight m₁ χ s h.slot.1 := by
  classical
  rw [farWeight, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  rfl

/-- The weight sees the labels and states at the triangles that do not change, and the labels on the
boundary of the changed annulus. -/
theorem farWeight_congr {χ χ' : P.space.W → R.Label} {s s' : P.space.W → ℕ}
    (hχ : ∀ x l, (∀ i, h.changed i = x → ringHeight i (sideMiddlePoint l) = 0) →
      χ (h.erase.cellFace x (sideMiddlePoint l)) = χ' (h.erase.cellFace x (sideMiddlePoint l)))
    (hs : ∀ x ∉ range h.changed, s (h.erase.cellMiddle x) = s' (h.erase.cellMiddle x)) :
    P.farWeight h u m₁ χ s = P.farWeight h u m₁ χ' s' := by
  classical
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ => ?_)
    (Finset.prod_congr rfl fun c hc => ?_)
  · have key : ∀ d, χ (h.erase.slitSide r.1.1 r.1.2 d) = χ' (h.erase.slitSide r.1.1 r.1.2 d) :=
      fun d => by
        rw [CutGraph.slitSide_eq]
        refine hχ _ _ fun i hi => ?_
        obtain rfl : i = cond d 1 2 := congrArg (fun x : h.erase.Cell => x.2.2.2) hi
        exact CutGraph.ringHeight_slit d
    rw [strandWeight, strandWeight, key, key]
  · have hc := Finset.ne_of_mem_erase hc
    refine pageWeight_congr hγ cr m₁ (u.hom c) (h.erase.size_pos c) (fun b j i l l' hl => ?_)
      fun b j i => hs ⟨c, b, j, i⟩ (h.notMem_changed_of_ne hc)
    obtain ⟨n, hn⟩ := exists_sideMiddlePoint_eq hl
    have := hχ ⟨c, b, j, i⟩ n fun i' hi => (h.notMem_changed_of_ne hc ⟨i', hi⟩).elim
    rwa [hn] at this

variable (hV : (fun r => P.colouring.colour (h.oldStrand r)) = u.colour)
  (hm : ∀ r, m (h.oldStrand r) ≍ m₁ r)

include hV hm

/-- The weight of a coupon that is not next to the erased one. -/
theorem sheetWeight_keep {c : Fin h.erase.coupons} (hc : c ≠ h.slot.1)
    (hi : P.colouring.inputs (P.graph.keep D c) = (u.inputs c).map (Prod.map id h.oldStrand))
    (ho : P.colouring.outputs (P.graph.keep D c) = (u.outputs c).map (Prod.map id h.oldStrand))
    (hh : P.colouring.hom (P.graph.keep D c) ≍ u.hom c) :
    P.sheetWeight m (χ ∘ K.map 1) (s ∘ K.map 1) (P.graph.keep D c) =
      (P.without h u).sheetWeight m₁ χ s c := by
  refine (pageWeight_rename hγ cr h.oldStrand hV hm hi ho hh _ _ _).trans ?_
  exact pageWeight_congr hγ cr m₁ (u.hom c) (h.erase.size_pos c)
    (fun b j i l l' _ => congrArg χ (h.map_oldCell K (x := ⟨c, b, j, i⟩)
      (.inl (h.notMem_changed_of_ne hc))))
    fun b j i => congrArg s (h.map_oldCell K (x := ⟨c, b, j, i⟩)
      (.inl (h.notMem_changed_of_ne hc)))

theorem slit_eq (r : h.erase.Strand) :
    (m (h.oldStrand r)).hi = (m₁ r).hi ∧ (m (h.oldStrand r)).lo = (m₁ r).lo := by
  have key : ∀ {A A' : γ.GCentre} (_ : A = A') (n : SlitMap R A) (n' : SlitMap R A') (_ : n ≍ n'),
      n.hi = n'.hi ∧ n.lo = n'.lo := by
    rintro A _ rfl n _ rfl
    exact ⟨rfl, rfl⟩
  exact key (congrFun hV r) _ _ (hm r)

open scoped Classical in
/-- **The weight of the squeezed sheets**: that of the graph without the coupon but for the coupon
next to it, times that of the strand and the coupons at the squeezed one. -/
theorem slitWeight_squeezed (hk : ∀ c ≠ h.slot.1,
      P.colouring.inputs (P.graph.keep D c) = (u.inputs c).map (Prod.map id h.oldStrand) ∧
        P.colouring.outputs (P.graph.keep D c) = (u.outputs c).map (Prod.map id h.oldStrand) ∧
          P.colouring.hom (P.graph.keep D c) ≍ u.hom c) :
    P.slitWeight m (χ ∘ K.map 1) (s ∘ K.map 1) =
      P.farWeight h u m₁ χ s * P.nearWeight h m (χ ∘ K.map 1) (s ∘ K.map 1) := by
  have h₁ := Fintype.prod_eq_mul_prod_compl D (P.sheetWeight m (χ ∘ K.map 1) (s ∘ K.map 1))
  rw [Finset.prod_subtype {D}ᶜ (p := (· ≠ D)) (by simp), ← (P.graph.keep D).prod_comp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ h.slot.1)] at h₁
  have h₂ := h.prod_strand fun r => P.strandWeight m (χ ∘ K.map 1) r
  refine (congrArg₂ (· * ·) h₂ h₁).trans ?_
  have h₃ : ∏ r, P.strandWeight m (χ ∘ K.map 1) (h.oldStrand r) =
      ∏ r, (P.without h u).strandWeight m₁ χ r := Finset.prod_congr rfl fun r _ =>
    P.strandWeight_oldStrand h K u χ r (P.slit_eq h u hV hm r).1 (P.slit_eq h u hV hm r).2
  have h₄ : ∏ c ∈ Finset.univ.erase h.slot.1, P.sheetWeight m (χ ∘ K.map 1) (s ∘ K.map 1)
      (P.graph.keep D c) = ∏ c ∈ Finset.univ.erase h.slot.1, (P.without h u).sheetWeight m₁ χ s c :=
    Finset.prod_congr rfl fun c hc => by
      have hc := Finset.ne_of_mem_erase hc
      exact P.sheetWeight_keep h K u χ s hV hm hc (hk c hc).1 (hk c hc).2.1 (hk c hc).2.2
  rw [h₃, h₄, farWeight, nearWeight]
  ring

omit hm in
open scoped Classical in
/-- **The sum over the summands of the colours**: one over those of the graph without the coupon,
and one over those of the strand at the squeezed one. -/
theorem exists_slits_eq {Q : P.Splits R} {Q₁ : (P.without h u).Splits R}
    (hd : (fun r => P.colouring.degree (h.oldStrand r)) = u.degree)
    (hQ : ∀ r hr hr', Q ⟨h.oldStrand r, hr⟩ ≍ Q₁ ⟨r, hr'⟩) {n : P.CutSlits R}
    {n₁ : (P.without h u).CutSlits R} (hn : ∀ r hr hr', n (h.oldStrand r) hr ≍ n₁ r hr') :
    ∃ M : (∀ r, (Q₁ r).ι) → (Q ⟨_, h.legStrand_first_notMem_cut⟩).ι →
        ∀ r, SlitMap R (P.colouring.colour r),
      (∀ κ₁ κ r, M κ₁ κ (h.oldStrand r) ≍ (P.without h u).slits Q₁ n₁ κ₁ r) ∧
        (∀ κ₁ κ, M κ₁ κ _ = splitMap (Q ⟨_, h.legStrand_first_notMem_cut⟩) κ) ∧
          ∀ F : (∀ r, SlitMap R (P.colouring.colour r)) → k,
            ∑ κ, F (P.slits Q n κ) = ∑ κ₁, ∑ κ, F (M κ₁ κ) := by
  let σ (r : {r : h.erase.Strand // r.1.1 ∉ h.erase.cut}) :
      {r : P.graph.Strand // r.1.1 ∉ P.graph.cut} :=
    ⟨h.oldStrand r.1, (h.oldStrand_mem_cut_iff r.1).not.2 r.2⟩
  have hσ : Function.Injective σ := fun r r' hr =>
    Subtype.ext (h.injective_oldStrand (congrArg Subtype.val hr :))
  have hx : range σ = {⟨_, h.legStrand_first_notMem_cut⟩}ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun r hr => h.oldStrand_ne r.1
      (congrArg Subtype.val hr)) fun r hr => ?_
    obtain ⟨r₁, hr₁⟩ := h.range_oldStrand.ge fun hr' => hr (Subtype.ext hr')
    exact ⟨⟨r₁, (h.oldStrand_mem_cut_iff r₁).not.1 (hr₁ ▸ r.2)⟩, Subtype.ext hr₁⟩
  obtain ⟨E, hE⟩ := exists_summands hσ hx (V := fun r => P.colouring.colour r.1)
    (V₁ := fun r => u.colour r.1) (funext fun r => congrFun hV r.1)
    (d := fun r => P.colouring.degree r.1) (d₁ := fun r => u.degree r.1)
    (funext fun r => congrFun hd r.1) Q Q₁ fun r => hQ _ _ _
  refine ⟨fun κ₁ κ => P.slits Q n (E.symm (κ, κ₁)), fun κ₁ κ r => ?_, fun κ₁ κ => ?_, fun F => ?_⟩
  · have key := hE (E.symm (κ, κ₁))
    rw [E.apply_symm_apply] at key
    show P.slits Q n _ _ ≍ _
    by_cases hr : r.1.1 ∈ h.erase.cut
    · rw [slits, slits, dif_pos ((h.oldStrand_mem_cut_iff r).2 hr), dif_pos hr]
      exact hn r _ _
    · rw [slits, slits, dif_neg (mt (h.oldStrand_mem_cut_iff r).1 hr), dif_neg hr]
      exact key.2 ⟨r, hr⟩
  · have key := (hE (E.symm (κ, κ₁))).1
    rw [E.apply_symm_apply] at key
    exact (dif_neg h.legStrand_first_notMem_cut).trans (congrArg _ key.symm)
  · rw [← E.symm.sum_comp, Fintype.sum_prod_type_right]

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end

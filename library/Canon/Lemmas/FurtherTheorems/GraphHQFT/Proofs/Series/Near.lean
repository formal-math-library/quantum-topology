/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Series
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Algebra
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.NearCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Cover

/-!
# The sum of the collar at the coupon next to a squeezed one

A coupon with one slot is squeezed into its port, next to another coupon.  The state sum of the
collar there makes the weight of the other coupon in the graph without the squeezed one of the
weights of the strand between the two and of the two coupons.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.norm_mul_nearWeight`: this sum.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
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

section Labels

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredCutGraph S φ}
  {D : Fin P.graph.coupons} {K : P.graph.Squeeze D} {e : Bool} {h : P.graph.IsErasable D e}
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {g : C(↥h.erase.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W}
  {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)
  {A : Type*} {μ : slotPattern.Space → A} {χ : P.space.W → A}

theorem notMem_changed_of_not {b : Bool} {i : Fin (h.erase.size h.slot.1)}
    (hb : ¬(b = !e ∧ i = h.slot.2)) (m : Fin 4) :
    (⟨h.slot.1, b, i, m⟩ : h.erase.Cell) ∉ range h.changed :=
  h.notMem_changed.2 (or_iff_not_imp_left.2 fun hb' hs => hb ⟨Bool.eq_not_of_ne hb',
      eq_of_heq (Sigma.mk.inj_iff.1 hs).2⟩)

/-- Labels on the squeezed sheets at the slots that do not change. -/
theorem extend_sheet_side (hE : (P.erased h f η).IsRegular) {b : Bool}
    {i : Fin (h.erase.size h.slot.1)} {m : Fin 4}
    (hx : (⟨h.slot.1, b, i, m⟩ : h.erase.Cell) ∉ range h.changed)
    (hμ : ∀ m l, μ (slotFace false e m (sideMiddlePoint l)) =
      χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l))) (l : Fin 3) :
    extend F.place μ χ (K.map 1 (P.graph.sheet (P.graph.keep D h.slot.1) b
      (stdFace (h.erase.size_pos _) (cellTriangle i m) (sideMiddlePoint l)))) =
        χ (h.erase.sheet h.slot.1 b
          (stdFace (h.erase.size_pos _) (cellTriangle i m) (sideMiddlePoint l))) := by
  obtain ⟨S, -⟩ := hE.exists_system φ
  exact (congrArg (extend F.place μ χ) (h.map_oldCell K (.inl hx))).trans
    (F.extend_side hE.isProper S hμ (i := .inl _) fun m' hm => (hx ⟨m', Sum.inl.inj hm⟩).elim)

/-- States on the squeezed sheets at the slots that do not change. -/
theorem extend_sheet_middle (hE : (P.erased h f η).IsRegular) {b : Bool}
    {i : Fin (h.erase.size h.slot.1)} {m : Fin 4}
    (hx : (⟨h.slot.1, b, i, m⟩ : h.erase.Cell) ∉ range h.changed) :
    extend F.place μ χ (K.map 1 (P.graph.sheet (P.graph.keep D h.slot.1) b
      (stdFace (h.erase.size_pos _) (cellTriangle i m) stdSimplex.barycenter))) =
        χ (h.erase.sheet h.slot.1 b
          (stdFace (h.erase.size_pos _) (cellTriangle i m) stdSimplex.barycenter)) := by
  obtain ⟨S, -⟩ := hE.exists_system φ
  refine (congrArg (extend F.place μ χ) (h.map_oldCell K (.inl hx))).trans
    (F.extend_middle hE.isProper S (i := .inl _) ?_)
  rintro ⟨m', hm⟩
  exact hx ⟨m', Sum.inl.inj hm⟩

/-- Labels at the changed slot. -/
theorem extend_sheet_slot (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    extend F.place μ χ (K.map 1 (P.graph.sheet (P.graph.keep D h.slot.1) (!e)
      (stdFace (h.erase.size_pos _) (cellTriangle h.slot.2 m) q))) =
        μ (slotFace false (!e) m q) :=
  extend_nearCell F (o := false) (b := e) (by cases e <;> simp) m q

/-- Labels at the squeezed coupon. -/
theorem extend_sheet_first (b : Bool) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    extend F.place μ χ (K.map 1 (P.graph.sheet D b
      (stdFace (P.graph.size_pos D) (cellTriangle (P.graph.first D).2 m) q))) =
        μ (slotFace true (!b) m q) :=
  extend_nearCell F (o := true) (b := b) (by simp) m q

end Labels

variable {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The weight of a coupon, for another name of its morphism. -/
theorem _root_.FurtherTheorems.GraphHQFT.pageWeight_eq_of_heq {ι : Type} [Finite ι]
    {V : ι → γ.GCentre} (m : ∀ a, SlitMap R (V a)) {r r' q q' : List (G × ι)} (hr : r = q)
    (hr' : r' = q') {f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r'}
    {f' : rowObj (Crossing.structure' hγ.anchor cr) V q ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V q'} (hf : f ≍ f') {n : ℕ} (hn : 0 < n)
    (χ : Bool → couponPage n → R.Label) (s : Bool → couponPage n → ℕ) :
    pageWeight hγ cr m f hn χ s = pageWeight hγ cr m f' hn χ s := by
  subst hr hr'
  rw [eq_of_heq hf]

section Near

variable {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {D : Fin P.graph.coupons}
  {K : P.graph.Squeeze D} {e : Bool} {h : P.graph.IsErasable D e} {T : Type}
  {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {g : C(↥h.erase.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W}
  {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)
  {μ : slotPattern.Space → R.Label} {ν : slotPattern.Space → ℕ} {χ : P.space.W → R.Label}
  {s : P.space.W → ℕ}

open scoped Classical in
/-- **The weight at a squeezed coupon** by the labels and states of the collar. -/
theorem nearWeight_extend (m : ∀ r, SlitMap R (P.colouring.colour r)) {a b : G × P.graph.Strand}
    {θ : ((Crossing.structure' hγ.anchor cr).action.F a.1).obj (P.colouring.colour a.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F b.1).obj (P.colouring.colour b.2)}
    (hD : P.colouring.inputs D = [a] ∧ P.colouring.outputs D = [b] ∧
      placeHom _ P.colouring.colour [] θ [] ≍ P.colouring.hom D)
    {r r' : List (G × P.graph.Strand)}
    (hr : P.colouring.inputs (P.graph.keep D h.slot.1) = r)
    (hr' : P.colouring.outputs (P.graph.keep D h.slot.1) = r')
    {f' : rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour r'}
    (hf' : f' ≍ P.colouring.hom (P.graph.keep D h.slot.1)) :
    P.nearWeight h m (extend F.place μ χ ∘ K.map 1) (extend F.place ν s ∘ K.map 1) =
      (if μ (slotFace false (!e) 1 (sideMiddlePoint 2)) =
            (m (P.graph.legStrand e (P.graph.first D))).hi ∧
          μ (slotFace false (!e) 2 (sideMiddlePoint 0)) =
            (m (P.graph.legStrand e (P.graph.first D))).lo then
        categoryDim k (R.S 1) ^ 2 *
          (R.weight (m (P.graph.legStrand e (P.graph.first D))).hi *
            R.weight (m (P.graph.legStrand e (P.graph.first D))).lo)⁻¹ else 0) *
        pageWeight hγ cr m (placeHom (Crossing.structure' hγ.anchor cr) P.colouring.colour [] θ [])
          (P.graph.size_pos D) (fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet D b)
          (fun b => (extend F.place ν s ∘ K.map 1) ∘ P.graph.sheet D b) *
        pageWeight hγ cr m f' (P.graph.size_pos (P.graph.keep D h.slot.1))
          (fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) b)
          (fun b => (extend F.place ν s ∘ K.map 1) ∘
            P.graph.sheet (P.graph.keep D h.slot.1) b) := by
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · have h₁ : (P.graph.legStrand e (P.graph.first D)).1.2 = false := Bool.eq_false_iff.2 fun h' =>
      h.legStrand_first_notMem_cut ((P.graph.legStrand e (P.graph.first D)).2 h')
    have hs : ∀ d, (extend F.place μ χ ∘ K.map 1) (P.graph.slitSide
        (P.graph.legStrand e (P.graph.first D)).1.1 (P.graph.legStrand e (P.graph.first D)).1.2 d) =
          μ (slotFace false (!e) (cond d 1 2) (sideMiddlePoint (cond d 2 0))) := fun d =>
      (congrArg (extend F.place μ χ ∘ K.map 1) (h.slitSide_first d)).trans
        (extend_nearCell F (o := false) (b := e) (by simp) _ _)
    rw [strandWeight, hs, hs, h₁]
    rfl
  · exact pageWeight_eq_of_heq m hD.1 hD.2.1 hD.2.2.symm _ _ _
  · exact pageWeight_eq_of_heq m hr hr' hf'.symm _ _ _

end Near

section Slit

variable {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {D : Fin P.graph.coupons}
  {e : Bool} {h : P.graph.IsErasable D e} {g : C(↥h.erase.supportᶜ, X)}
  {u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g} {χ : P.space.W → R.Label}
  {d : Fin 4 → Fin 3 → G}

open scoped Classical in
/-- The labels at the slit of the strand through the place of the squeezed coupon. -/
theorem label_changed (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R)
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    {m₁ : ∀ r, SlitMap R (u.colour r)}
    (hz : (P.without h u).strandWeight m₁ χ (h.erase.legStrand (!e) h.slot) ≠ 0) :
    c.label 1 2 = (m₁ (h.erase.legStrand (!e) h.slot)).hi ∧
      c.label 2 0 = (m₁ (h.erase.legStrand (!e) h.slot)).lo := by
  have h₁ : h.erase.legStrand (!e) h.slot =
      h.erase.strand (h.erase.sideArc h.slot.1 (!e) h.slot.2) !e := by
    cases e <;> rfl
  have h₂ := (ite_ne_right_iff.1 hz).1
  have h₃ : ∀ d, h.erase.slitSide (h.erase.legStrand (!e) h.slot).1.1
      (h.erase.legStrand (!e) h.slot).1.2 d =
        h.erase.cellFace (h.changed (cond d 1 2)) (sideMiddlePoint (cond d 2 0)) := fun d => by
    rw [h₁, h.erase.slitSide_strand, CutGraph.slitSide_eq, h.erase.foot_sideArc]
    rfl
  rw [h₃, h₃] at h₂
  exact ⟨(hχ 1 2).symm.trans h₂.1, (hχ 2 0).symm.trans h₂.2⟩

/-- The labels at the slit of the old strand at the other end of the squeezed coupon. -/
theorem label_changed_old (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R)
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    (hV : (fun r => P.colouring.colour (h.oldStrand r)) = u.colour)
    {m : ∀ r, SlitMap R (P.colouring.colour r)} {m₁ : ∀ r, SlitMap R (u.colour r)}
    (hm : ∀ r, m (h.oldStrand r) ≍ m₁ r)
    (hz : (P.without h u).strandWeight m₁ χ (h.erase.legStrand (!e) h.slot) ≠ 0) :
    c.label 1 2 = (m (P.graph.legStrand (!e) (P.graph.first D))).hi ∧
      c.label 2 0 = (m (P.graph.legStrand (!e) (P.graph.first D))).lo := by
  have h₁ := label_changed c hχ hz
  have h₂ := P.slit_eq h u hV hm (h.erase.legStrand (!e) h.slot)
  have h₃ : h.oldStrand (h.erase.legStrand (!e) h.slot) =
      P.graph.legStrand (!e) (P.graph.first D) := h.oldStrand_joined h.legStrand_slot
  rw [h₃] at h₂
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩

end Slit

section Sum

variable {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} {D : Fin P.graph.coupons}
  {K : P.graph.Squeeze D} {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
  {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W} {χ : P.space.W → R.Label}
  {s : P.space.W → ℕ} {J : Type} [Fintype J] {M : J → ∀ r, SlitMap R (P.colouring.colour r)}
  {ρ : PathDegree slotPattern.Space G} {d : Fin 4 → Fin 3 → G}
  {V : HQFT.Cobordism.{0} 2} {Δ : UprightGraph V} {j : V.W → P.space.W}
  {E : P.graph.toUpright.Refinement Δ j} {hD : D ∉ range E.coupon} {g₀ : C(↥Δ.supportᶜ, X)}
  {hg₀ : UprightGraph.Refinement.Agree j (P.graph.uprightMap P.map) g₀}
  {u₀ : Δ.Colouring φ g₀ (Crossing.structure' hγ.anchor cr)}
  {κ : E.ColouringIso hg₀ P.colouring.toUpright u₀}

section Lower

variable {h : P.graph.IsErasable D false} {g : C(↥h.erase.supportᶜ, X)}
  {u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g}
  {η : ∀ q, Path (g q) x} {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)
  (hE : (P.erased h f η).IsRegular)
  {hg : UprightGraph.Refinement.Agree id (P.graph.uprightMap P.map) (h.erase.uprightMap g)}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g) g₀}
  (hu : u.toUpright = h.colouring hg E hD hg₁ κ)

open scoped Classical in
include hE hu in
/-- The sum of the collar above a coupon. -/
theorem norm_mul_nearWeight_lower [Nonempty R.Label] (hq : categoryDim k (R.S 1) ≠ 0)
    (he : P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2 =
      P.colouring.inElem D ⟨0, P.graph.size_pos D⟩)
    {m₁ : ∀ r, SlitMap R (u.colour r)} (hM : ∀ κ r, M κ (h.oldStrand r) ≍ m₁ r)
    (hM₁ : ∑ κ, (M κ (P.graph.legStrand false (P.graph.first D))).p ≫
      (M κ (P.graph.legStrand false (P.graph.first D))).q = 𝟙 _)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R)
    (hd : ∀ i l, slotDegree ρ (false, i) l = d i l)
    (hhi : ∀ κ, (M κ (P.graph.legStrand false (P.graph.first D))).hi.1 =
      slotDegree ρ (true, 1) 2)
    (hcut : slotDegree ρ (true, 3) 2 = (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩)⁻¹)
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    (hs : ∀ m, s (h.erase.cellFace (h.changed m) stdSimplex.barycenter) = c.state m)
    (hz : ∀ r, (P.without h u).strandWeight m₁ χ r ≠ 0) :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false false m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false false m stdSimplex.barycenter) = c.state m then 1 else 0) *
            ∑ κ, P.nearWeight h (M κ) (extend F.place μ χ ∘ K.map 1)
              (extend F.place r s ∘ K.map 1)) =
        (P.without h u).sheetWeight m₁ χ s h.slot.1 := by
  obtain ⟨a, b, r₁, r₂, θ, hD', ⟨hin, hout, hout', hlen⟩, hcomp⟩ :=
    CutGraph.IsErasable.exists_comp_heq hu h.legStrand_slot he
  obtain ⟨m, -, hm⟩ := exists_slits h.injective_oldStrand h.range_oldStrand
    (CutGraph.IsErasable.colour_eq hu) m₁
    ⟨Classical.arbitrary R.Label, Classical.arbitrary R.Label, 0, 0⟩
  have ha : (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩,
      P.graph.legStrand false (P.graph.first D)) = a :=
    List.mem_singleton.1 (hD'.1 ▸ List.mem_ofFn.2 ⟨⟨0, P.graph.size_pos D⟩, rfl⟩)
  have hb : (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩,
      P.graph.legStrand true (P.graph.first D)) = b :=
    List.mem_singleton.1 (hD'.2.1 ▸ List.mem_ofFn.2 ⟨⟨0, P.graph.size_pos D⟩, rfl⟩)
  subst ha hb
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
      (P.colouring.inputs (P.graph.keep D h.slot.1)) ⟶ rowObj _ P.colouring.colour (r₁ ++ _ :: r₂),
      f₀ ≍ P.colouring.hom (P.graph.keep D h.slot.1) := by
    rw [← hout]
    exact ⟨_, HEq.rfl⟩
  have hm' : ∀ κ a, a ≠ P.graph.legStrand false (P.graph.first D) → M κ a = m a := fun κ a ha => by
    obtain ⟨r, rfl⟩ := h.range_oldStrand.ge ha
    exact eq_of_heq ((hM κ r).trans (hm r).symm)
  have hslit := label_changed_old c hχ (CutGraph.IsErasable.colour_eq hu) hm (hz _)
  have hμ : ∀ {μ : slotPattern.Space → R.Label},
      (∀ i l, μ (slotFace false false i (sideMiddlePoint l)) = c.label i l) → ∀ i l,
        μ (slotFace false false i (sideMiddlePoint l)) =
          χ (h.erase.cellFace (h.changed i) (sideMiddlePoint l)) :=
    fun hμ i l => (hμ i l).trans (hχ i l).symm
  refine (norm_mul_systemSumWith_comp hγ cr θ M m (h.erase.size_pos h.slot.1)
    h.slot.2 hlen (P.graph.size_pos D) h.size_eq (P.graph.first D).2 hq hρ
    h.erase.isRing_cellFace c (fun b => χ ∘ h.erase.sheet h.slot.1 b)
    (fun b => s ∘ h.erase.sheet h.slot.1 b) (fun μ r => ∑ κ, P.nearWeight h (M κ)
      (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1)) hm' hM₁ ?_ f₀ hd
    hhi hcut hslit hχ hs ?_ ?_).trans ?_
  · intro a ha
    rw [hin, ← hout', ← List.map_append] at ha
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    exact h.oldStrand_ne a.2
  · exact congrArg χ (h.erase.sheet_first h.slot.1 true)
  · intro μ r hμ' hr'
    refine ⟨fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) b,
      fun b => (extend F.place r s ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) b,
      fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet D b,
      fun b => (extend F.place r s ∘ K.map 1) ∘ P.graph.sheet D b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun b i m l hb => extend_sheet_side F hE (notMem_changed_of_not hb m) (hμ hμ') l
    · exact fun b i m hb => extend_sheet_middle F hE (notMem_changed_of_not hb m)
    · exact fun m l => extend_sheet_slot F m _
    · exact fun m => extend_sheet_slot F m _
    · exact fun b m l => extend_sheet_first F b m _
    · exact fun b m => extend_sheet_first F b m _
    · exact Finset.sum_congr rfl fun κ _ => nearWeight_extend F (M κ) hD' rfl hout hf₀
  · exact pageWeight_rename hγ cr h.oldStrand (CutGraph.IsErasable.colour_eq hu) hm hin hout'.symm
      (hcomp f₀ hf₀) _ _ _

end Lower

section Upper

variable {h : P.graph.IsErasable D true} {g : C(↥h.erase.supportᶜ, X)}
  {u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g}
  {η : ∀ q, Path (g q) x} {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)
  (hE : (P.erased h f η).IsRegular)
  {hg : UprightGraph.Refinement.Agree id (P.graph.uprightMap P.map) (h.erase.uprightMap g)}
  {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g) g₀}
  (hu : u.toUpright = h.colouring hg E hD hg₁ κ)

open scoped Classical in
include hE hu in
/-- The sum of the collar below a coupon. -/
theorem norm_mul_nearWeight_upper [Nonempty R.Label] (hq : categoryDim k (R.S 1) ≠ 0)
    (he : P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2 =
      P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)
    {m₁ : ∀ r, SlitMap R (u.colour r)} (hM : ∀ κ r, M κ (h.oldStrand r) ≍ m₁ r)
    (hM₁ : ∑ κ, (M κ (P.graph.legStrand true (P.graph.first D))).p ≫
      (M κ (P.graph.legStrand true (P.graph.first D))).q = 𝟙 _)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R)
    (hd : ∀ i l, slotDegree ρ (true, i) l = d i l)
    (hhi : ∀ κ, (M κ (P.graph.legStrand true (P.graph.first D))).hi.1 =
      slotDegree ρ (false, 1) 2)
    (hcut : slotDegree ρ (false, 3) 2 = (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)⁻¹)
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    (hs : ∀ m, s (h.erase.cellFace (h.changed m) stdSimplex.barycenter) = c.state m)
    (hz : ∀ r, (P.without h u).strandWeight m₁ χ r ≠ 0) :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false true m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false true m stdSimplex.barycenter) = c.state m then 1 else 0) *
            ∑ κ, P.nearWeight h (M κ) (extend F.place μ χ ∘ K.map 1)
              (extend F.place r s ∘ K.map 1)) =
        (P.without h u).sheetWeight m₁ χ s h.slot.1 := by
  obtain ⟨a, b, r₁, r₂, θ, hD', ⟨hin, hin', hout, hlen⟩, hcomp⟩ :=
    CutGraph.IsErasable.exists_heq_comp hu h.legStrand_slot he
  obtain ⟨m, -, hm⟩ := exists_slits h.injective_oldStrand h.range_oldStrand
    (CutGraph.IsErasable.colour_eq hu) m₁
    ⟨Classical.arbitrary R.Label, Classical.arbitrary R.Label, 0, 0⟩
  have ha : (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩,
      P.graph.legStrand false (P.graph.first D)) = a :=
    List.mem_singleton.1 (hD'.1 ▸ List.mem_ofFn.2 ⟨⟨0, P.graph.size_pos D⟩, rfl⟩)
  have hb : (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩,
      P.graph.legStrand true (P.graph.first D)) = b :=
    List.mem_singleton.1 (hD'.2.1 ▸ List.mem_ofFn.2 ⟨⟨0, P.graph.size_pos D⟩, rfl⟩)
  subst ha hb
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
      (r₁ ++ _ :: r₂) ⟶ rowObj _ P.colouring.colour
        (P.colouring.outputs (P.graph.keep D h.slot.1)),
      f₀ ≍ P.colouring.hom (P.graph.keep D h.slot.1) := by
    rw [← hin]
    exact ⟨_, HEq.rfl⟩
  have hm' : ∀ κ a, a ≠ P.graph.legStrand true (P.graph.first D) → M κ a = m a := fun κ a ha => by
    obtain ⟨r, rfl⟩ := h.range_oldStrand.ge ha
    exact eq_of_heq ((hM κ r).trans (hm r).symm)
  have hslit := label_changed_old c hχ (CutGraph.IsErasable.colour_eq hu) hm (hz _)
  have hμ : ∀ {μ : slotPattern.Space → R.Label},
      (∀ i l, μ (slotFace false true i (sideMiddlePoint l)) = c.label i l) → ∀ i l,
        μ (slotFace false true i (sideMiddlePoint l)) =
          χ (h.erase.cellFace (h.changed i) (sideMiddlePoint l)) :=
    fun hμ i l => (hμ i l).trans (hχ i l).symm
  refine (norm_mul_systemSumWith_placeHom hγ cr θ M m (h.erase.size_pos h.slot.1)
    h.slot.2 hlen (P.graph.size_pos D) h.size_eq (P.graph.first D).2 hq hρ
    h.erase.isRing_cellFace c (fun b => χ ∘ h.erase.sheet h.slot.1 b)
    (fun b => s ∘ h.erase.sheet h.slot.1 b) (fun μ r => ∑ κ, P.nearWeight h (M κ)
      (extend F.place μ χ ∘ K.map 1) (extend F.place r s ∘ K.map 1)) hm' hM₁ ?_ f₀ hd
    hhi hcut hslit hχ hs ?_).trans ?_
  · intro a ha
    rw [← hin', hout, ← List.map_append] at ha
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    exact h.oldStrand_ne a.2
  · intro μ r hμ' hr'
    refine ⟨fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) b,
      fun b => (extend F.place r s ∘ K.map 1) ∘ P.graph.sheet (P.graph.keep D h.slot.1) b,
      fun b => (extend F.place μ χ ∘ K.map 1) ∘ P.graph.sheet D b,
      fun b => (extend F.place r s ∘ K.map 1) ∘ P.graph.sheet D b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun b i m l hb => extend_sheet_side F hE (notMem_changed_of_not hb m) (hμ hμ') l
    · exact fun b i m hb => extend_sheet_middle F hE (notMem_changed_of_not hb m)
    · exact fun m l => extend_sheet_slot F m _
    · exact fun m => extend_sheet_slot F m _
    · exact fun b m l => extend_sheet_first F b m _
    · exact fun b m => extend_sheet_first F b m _
    · exact Finset.sum_congr rfl fun κ _ => nearWeight_extend F (M κ) hD' hin rfl hf₀
  · exact pageWeight_rename hγ cr h.oldStrand (CutGraph.IsErasable.colour_eq hu) hm hin'.symm hout
      (hcomp f₀ hf₀) _ _ _

end Upper

open scoped Classical in
/-- **The sum of the collar at the coupon next to a squeezed one** is the weight of this coupon in
the graph without the squeezed one. -/
theorem norm_mul_nearWeight [Nonempty R.Label] {e : Bool} {h : P.graph.IsErasable D e}
    {g : C(↥h.erase.supportᶜ, X)} {u : h.erase.Colouring (Crossing.structure' hγ.anchor cr) φ g}
    {η : ∀ q, Path (g q) x} {N : (P.erased h f η).Model} (F : (P.insertion K h η hf).Filling N)
    (hE : (P.erased h f η).IsRegular)
    {hg : UprightGraph.Refinement.Agree id (P.graph.uprightMap P.map) (h.erase.uprightMap g)}
    {hg₁ : UprightGraph.Refinement.Agree j (h.erase.uprightMap g) g₀}
    (hu : u.toUpright = h.colouring hg E hD hg₁ κ) (hq : categoryDim k (R.S 1) ≠ 0)
    (he : cond e (P.colouring.inElem (P.graph.keep D h.slot.1) h.slot.2)
        (P.colouring.outElem (P.graph.keep D h.slot.1) h.slot.2) =
      cond e (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)
        (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩))
    {m₁ : ∀ r, SlitMap R (u.colour r)} (hM : ∀ κ r, M κ (h.oldStrand r) ≍ m₁ r)
    (hM₁ : ∑ κ, (M κ (P.graph.legStrand e (P.graph.first D))).p ≫
      (M κ (P.graph.legStrand e (P.graph.first D))).q = 𝟙 _)
    (hρ : colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1)
    (c : Colouring (fun m => h.erase.cellFace (h.changed m)) d R)
    (hd : ∀ i l, slotDegree ρ (e, i) l = d i l)
    (hhi : ∀ κ, (M κ (P.graph.legStrand e (P.graph.first D))).hi.1 = slotDegree ρ (!e, 1) 2)
    (hcut : slotDegree ρ (!e, 3) 2 = (cond e (P.colouring.outElem D ⟨0, P.graph.size_pos D⟩)
      (P.colouring.inElem D ⟨0, P.graph.size_pos D⟩))⁻¹)
    (hχ : ∀ m l, χ (h.erase.cellFace (h.changed m) (sideMiddlePoint l)) = c.label m l)
    (hs : ∀ m, s (h.erase.cellFace (h.changed m) stdSimplex.barycenter) = c.state m)
    (hz : ∀ r, (P.without h u).strandWeight m₁ χ r ≠ 0) :
    c.norm * systemSumWith ρ (slotPattern.collarSystem id) R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) (fun μ r =>
          (if (∀ m l, μ (slotFace false e m (sideMiddlePoint l)) = c.label m l) ∧
              ∀ m, r (slotFace false e m stdSimplex.barycenter) = c.state m then 1 else 0) *
            ∑ κ, P.nearWeight h (M κ) (extend F.place μ χ ∘ K.map 1)
              (extend F.place r s ∘ K.map 1)) =
        (P.without h u).sheetWeight m₁ χ s h.slot.1 := by
  cases e
  · exact norm_mul_nearWeight_lower F hE hu hq he hM hM₁ hρ c hd hhi hcut hχ hs hz
  · exact norm_mul_nearWeight_upper F hE hu hq he hM hM₁ hρ c hd hhi hcut hχ hs hz

end Sum

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end

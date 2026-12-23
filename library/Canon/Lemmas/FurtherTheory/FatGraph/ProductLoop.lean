import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.FurtherTheory.FatGraph.Plaquette
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A simple product of two loops

On two annuli, one after the other, the loop round the first band and on round the second passes
under the vertex, so it is simple and avoids the cilium.

## Main results

* `FurtherTheory.FatGraph.isSimpleLoopWord_annuli`: `a b` is simple from the boundary.
-/

namespace FurtherTheory.FatGraph

open scoped unitInterval
open Set Function FactorizationHomology
open DefectTQFT.AGS
open FundamentalGroup (Concat)

noncomputable section

/-- The point with the coordinates `x`, `y`. -/
abbrev planeCoord (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- Two injective paths with only the junction in common make an injective path. -/
theorem injective_trans_of_inter {X : Type*} [TopologicalSpace X] {a b c : X} {p : Path a b}
    {q : Path b c} (hp : Injective p) (hq : Injective q) (h : range p ∩ range q ⊆ {b}) :
    Injective (p.trans q) := by
  intro s t e
  rw [Path.trans_apply, Path.trans_apply] at e
  split_ifs at e with hs ht ht
  · exact Subtype.ext (by have := congrArg Subtype.val (hp e); simp at this; linarith)
  · have hb : p _ = b := h ⟨mem_range_self _, ⟨_, e.symm⟩⟩
    have e1 := congrArg Subtype.val (hp (hb.trans p.target.symm))
    have e2 := congrArg Subtype.val (hq ((e.symm.trans hb).trans q.source.symm))
    simp at e1 e2
    exact Subtype.ext (by linarith)
  · have hb : q _ = b := h ⟨⟨_, e.symm⟩, mem_range_self _⟩
    have e1 := congrArg Subtype.val (hq (hb.trans q.source.symm))
    have e2 := congrArg Subtype.val (hp ((e.symm.trans hb).trans p.target.symm))
    simp at e1 e2
    exact Subtype.ext (by linarith)
  · exact Subtype.ext (by have := congrArg Subtype.val (hq e); simp at this; linarith)

/-- Two injective paths with only their ends in common make a simple closed path. -/
theorem injOn_trans_of_inter {X : Type*} [TopologicalSpace X] {a b : X} {p : Path a b}
    {q : Path b a}
    (hp : Injective p) (hq : Injective q) (h : range p ∩ range q ⊆ {a, b}) :
    InjOn (p.trans q) (Ico 0 1) := by
  have key : ∀ s t : I, p s = q t → (s : ℝ) = 1 ∧ (t : ℝ) = 0 ∨ (t : ℝ) = 1 ∧ (s : ℝ) = 0 := by
    intro s t e
    rcases h ⟨mem_range_self s, e ▸ mem_range_self t⟩ with ha | hb
    · exact Or.inr ⟨congrArg Subtype.val (hq ((e.symm.trans ha).trans q.target.symm)),
        congrArg Subtype.val (hp (ha.trans p.source.symm))⟩
    · exact Or.inl ⟨congrArg Subtype.val (hp (hb.trans p.target.symm)),
        congrArg Subtype.val (hq ((e.symm.trans hb).trans q.source.symm))⟩
  intro s hs t ht e
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [Path.trans_apply, Path.trans_apply] at e
  split_ifs at e with hs' ht' ht'
  · exact Subtype.ext (by have := congrArg Subtype.val (hp e); simp at this; linarith)
  · refine Subtype.ext ?_
    rcases key _ _ e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;> linarith
  · refine Subtype.ext ?_
    rcases key _ _ e.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;> linarith
  · exact Subtype.ext (by have := congrArg Subtype.val (hq e); simp at this; linarith)

/-- Round the first band and on round the second, below the vertex, in the plane. -/
def productPolygon : Path baseVec baseVec :=
  ((((((((Path.segment baseVec (planeCoord (1 / 2) (1 / 4))).trans
    (Path.segment (planeCoord (1 / 2) (1 / 4)) (planeCoord (1 / 2) (-3 / 2)))).trans
    (Path.segment (planeCoord (1 / 2) (-3 / 2)) (planeCoord (3 / 2) (-3 / 2)))).trans
    (Path.segment (planeCoord (3 / 2) (-3 / 2)) (planeCoord (3 / 2) (1 / 4)))).trans
    (Path.segment (planeCoord (3 / 2) (1 / 4)) (planeCoord (5 / 2) (1 / 4)))).trans
    (Path.segment (planeCoord (5 / 2) (1 / 4)) (planeCoord (5 / 2) (-3 / 2)))).trans
    (Path.segment (planeCoord (5 / 2) (-3 / 2)) (planeCoord (7 / 2) (-3 / 2)))).trans
    (Path.segment (planeCoord (7 / 2) (-3 / 2)) (planeCoord (7 / 2) (1 / 4)))).trans
    (Path.segment (planeCoord (7 / 2) (1 / 4)) baseVec)

theorem productPolygon_injOn : InjOn productPolygon (Ico 0 1) := by
  unfold productPolygon
  have inj : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b → Injective (Path.segment a b) :=
      fun a b hab s t e => by
    rw [Path.segment_apply, Path.segment_apply] at e
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hab e)
  have mem : ∀ {a b : EuclideanSpace ℝ (Fin 2)} {m}, m ∈ range (Path.segment a b) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, m j = a j + t * (b j - a j) := by
    rintro a b _ ⟨t, rfl⟩
    refine ⟨t, t.2.1, t.2.2, fun j => ?_⟩
    simp [Path.segment_apply, AffineMap.lineMap_apply_module']
    ring
  have ne : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 ≠ b 0 ∨ a 1 ≠ b 1 → a ≠ b := by
    rintro a b h rfl
    simp at h
  have ext2 : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 = b 0 → a 1 = b 1 → a = b := fun h0 h1 =>
    PiLp.ext fun j => by fin_cases j <;> assumption
  refine injOn_trans_of_inter (injective_trans_of_inter (injective_trans_of_inter
    (injective_trans_of_inter (injective_trans_of_inter (injective_trans_of_inter
    (injective_trans_of_inter (injective_trans_of_inter
      (inj _ _ ?_) (inj _ _ ?_) ?_) (inj _ _ ?_) ?_) (inj _ _ ?_) ?_) (inj _ _ ?_) ?_)
        (inj _ _ ?_) ?_) (inj _ _ ?_) ?_) (inj _ _ ?_) ?_)
          (inj _ _ ?_) ?_
  all_goals first
    | (refine ne (Or.inl ?_); norm_num [baseVec]; done)
    | (refine ne (Or.inr ?_); norm_num [baseVec])
    | skip
  all_goals
    rintro m ⟨h1, h2⟩
    obtain ⟨u, hu0, hu1, hu⟩ := mem h2
    have f0 := hu 0
    have f1 := hu 1
    simp [baseVec] at f0 f1
    revert h1
    simp only [Path.trans_range, Set.mem_union, or_imp]
    repeat' apply And.intro
  all_goals
    intro h1
    obtain ⟨s, hs0, hs1, hs⟩ := mem h1
    have e0 := hs 0
    have e1 := hs 1
    simp [baseVec] at e0 e1
    first
      | (exfalso; linarith)
      | (refine ext2 ?_ ?_ <;> simp <;>
          linarith)
      | (refine Or.inl (ext2 ?_ ?_) <;> simp [baseVec] <;> linarith)
      | (refine Or.inr (ext2 ?_ ?_) <;> simp <;> linarith)

/-- The polygon reaches the line of the cilium at its ends only. -/
theorem productPolygon_cilium (t : I) (ht : productPolygon t 0 = 0) : t = 0 ∨ t = 1 := by
  have hb : productPolygon t = baseVec := by
    have hm : productPolygon t ∈ range productPolygon := mem_range_self t
    generalize productPolygon t = m at ht hm ⊢
    simp only [productPolygon, Path.trans_range, Set.mem_union] at hm
    have ext2 : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 = b 0 → a 1 = b 1 → a = b := fun h0 h1 =>
      PiLp.ext fun j => by fin_cases j <;> assumption
    have mem : ∀ {a b : EuclideanSpace ℝ (Fin 2)} {m}, m ∈ range (Path.segment a b) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, m j = a j + t * (b j - a j) := by
      rintro a b _ ⟨t, rfl⟩
      refine ⟨t, t.2.1, t.2.2, fun j => ?_⟩
      simp [Path.segment_apply, AffineMap.lineMap_apply_module']
      ring
    rcases hm with ((((((( h | h) | h) | h) | h) | h) | h) | h) | h <;>
      obtain ⟨s, hs0, hs1, hs⟩ := mem h <;> have e0 := hs 0 <;> have e1 := hs 1 <;>
      simp [baseVec] at e0 e1 <;> refine ext2 ?_ ?_ <;> simp [baseVec] <;> nlinarith
  by_contra hne
  rw [not_or] at hne
  exact hne.1 (productPolygon_injOn ⟨t.2.1, lt_of_le_of_ne t.2.2 hne.2⟩ ⟨le_rfl, zero_lt_one⟩
    (hb.trans productPolygon.source.symm))

/-- **A product of the loops of two annuli is simple from the boundary**: round the first band and
on round the second, under the vertex, without meeting the cilium. -/
theorem isSimpleLoopWord_annuli :
    IsSimpleLoopWord (standardPattern 0 2)
      (FreeGroup.of (0 : Fin (2 * 0 + 2)) * FreeGroup.of 1) := by
  let P := standardPattern 0 2
  have hp : ((P.toEquiv (.inl (0 : Fin (2 * 0 + 2))) : ℕ) = 0 ∧
      (P.toEquiv (.inr (0 : Fin (2 * 0 + 2))) : ℕ) = 1) ∧
      (P.toEquiv (.inl (1 : Fin (2 * 0 + 2))) : ℕ) = 2 ∧
      (P.toEquiv (.inr (1 : Fin (2 * 0 + 2))) : ℕ) = 3 := by decide
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hp
  let U : Set Plane := sheetSet P (0 : Fin (2 * 0 + 2)) ∪ sheetSet P (1 : Fin (2 * 0 + 2))
  -- the height above a point
  let z : Plane → ℝ := fun q => (1 + max 0 (min 1 (2 * q 0 - 7 / 2))) * min (q 1) 0
  have hz : ∀ i : Fin (2 * 0 + 2), ∀ q ∈ sheetSet P i, z q = ((i : ℕ) + 1 : ℝ) * min (q 1) 0 := by
    intro i q hq
    rcases hq with h | h
    · simp [z, min_eq_right h.1.le]
    match i with
    | 0 =>
      have hx : q 0 < 7 / 4 := by
        have h' := h.2
        rw [a0, a1] at h'
        norm_num at h'
        rcases h' with ⟨-, h | h⟩ | ⟨-, h⟩ <;> linarith [h.2]
      simp only [z, min_eq_right (show 2 * q 0 - 7 / 2 ≤ 1 by linarith)]
      rw [max_eq_left (by linarith)]
      norm_num
    | 1 =>
      have hx : 9 / 4 < q 0 := by
        have h' := h.2
        rw [b0, b1] at h'
        norm_num at h'
        rcases h' with ⟨-, h | h⟩ | ⟨-, h⟩ <;> linarith [h.1]
      simp only [z, min_eq_left (show 1 ≤ 2 * q 0 - 7 / 2 by linarith)]
      norm_num
  have hmem : ∀ q ∈ U, (q, z q) ∈ GluingPattern.points P := fun q hq => by
    rcases hq with h | h <;> rw [hz _ q h] <;> exact sheet_mem P _ ⟨q, h⟩
  let ψ : C(U, GluingPattern.Carrier.{0} P) :=
    ⟨fun q => ULift.up ⟨(q.1, z q.1), hmem q.1 q.2⟩,
      continuous_uliftUp.comp <| Continuous.subtype_mk (by fun_prop) _⟩
  have hψ : Injective ψ := fun q q' h =>
    Subtype.ext (congrArg (fun m : GluingPattern.Carrier.{0} P => m.down.1.1) h)
  -- convex parts of the plane of the bands
  let strip : Set Plane := {q | 0 < q 1 ∧ q 1 < 1}
  let box (lo hi top : ℝ) : Set Plane := {q | lo < q 0 ∧ q 0 < hi ∧ -2 < q 1 ∧ q 1 < top}
  have hlin : ∀ j : Fin 2, IsLinearMap ℝ fun q : Plane => q j := fun j =>
    IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)
  have hstripc : Convex ℝ strip :=
    (convex_halfSpace_gt (hlin 1) 0).inter (convex_halfSpace_lt (hlin 1) 1)
  have hboxc : ∀ lo hi top, Convex ℝ (box lo hi top) := fun lo hi top =>
    (convex_halfSpace_gt (hlin 0) lo).inter ((convex_halfSpace_lt (hlin 0) hi).inter
      ((convex_halfSpace_gt (hlin 1) (-2)).inter (convex_halfSpace_lt (hlin 1) top)))
  have hstrip : strip ⊆ U := fun q hq => Or.inl (Or.inl hq)
  have hA : box (1 / 4) (3 / 4) 1 ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inl (Or.inr ⟨h2, Or.inl ⟨h3, Or.inl (by rw [a0]; norm_num; exact ⟨h, h'⟩)⟩⟩)
  have hA' : box (5 / 4) (7 / 4) 1 ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inl (Or.inr ⟨h2, Or.inl ⟨h3, Or.inr (by rw [a1]; norm_num; exact ⟨h, h'⟩)⟩⟩)
  have hAb : box (1 / 4) (7 / 4) (-1) ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inl (Or.inr ⟨h2, Or.inr ⟨h3, by rw [a0, a1]; norm_num; exact ⟨h, h'⟩⟩⟩)
  have hB : box (9 / 4) (11 / 4) 1 ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inr (Or.inr ⟨h2, Or.inl ⟨h3, Or.inl (by rw [b0]; norm_num; exact ⟨h, h'⟩)⟩⟩)
  have hB' : box (13 / 4) (15 / 4) 1 ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inr (Or.inr ⟨h2, Or.inl ⟨h3, Or.inr (by rw [b1]; norm_num; exact ⟨h, h'⟩)⟩⟩)
  have hBb : box (9 / 4) (15 / 4) (-1) ⊆ U := fun q ⟨h, h', h2, h3⟩ =>
    Or.inr (Or.inr ⟨h2, Or.inr ⟨h3, by rw [b0, b1]; norm_num; exact ⟨h, h'⟩⟩⟩)
  -- the vertices of the two loops
  let B : U := ⟨baseVec, hstrip (by norm_num [strip, baseVec])⟩
  let F2 : U := ⟨planeCoord (5 / 2) (1 / 2), hstrip (by norm_num [strip])⟩
  let D2 : U := ⟨planeCoord (5 / 2) (-3 / 2), hBb (by norm_num [box])⟩
  let D3 : U := ⟨planeCoord (7 / 2) (-3 / 2), hBb (by norm_num [box])⟩
  let F3 : U := ⟨planeCoord (7 / 2) (1 / 2), hstrip (by norm_num [strip])⟩
  let E0 : U := ⟨planeCoord (1 / 2) (1 / 4), hstrip (by norm_num [strip])⟩
  let E2 : U := ⟨planeCoord (5 / 2) (1 / 4), hstrip (by norm_num [strip])⟩
  let E3 : U := ⟨planeCoord (7 / 2) (1 / 4), hstrip (by norm_num [strip])⟩
  let F0 : U := ⟨planeCoord (1 / 2) (1 / 2), hstrip (by norm_num [strip])⟩
  let D0 : U := ⟨planeCoord (1 / 2) (-3 / 2), hAb (by norm_num [box])⟩
  let D1 : U := ⟨planeCoord (3 / 2) (-3 / 2), hAb (by norm_num [box])⟩
  let E1 : U := ⟨planeCoord (3 / 2) (1 / 4), hstrip (by norm_num [strip])⟩
  let F1 : U := ⟨planeCoord (3 / 2) (1 / 2), hstrip (by norm_num [strip])⟩
  let line (K : Set Plane) (hc : Convex ℝ K) (hK : K ⊆ U) (a b : U) (ha : a.1 ∈ K) (hb : b.1 ∈ K) :
      Path a b :=
    { toFun := fun t => ⟨Path.segment a.1 b.1 t, hK (hc.segment_subset ha hb
        (by rw [← Path.range_segment]; exact mem_range_self t))⟩
      continuous_toFun := (Path.segment a.1 b.1).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment a.1 b.1).source
      target' := Subtype.ext (Path.segment a.1 b.1).target }
  let ls (a b : U) (ha : a.1 ∈ strip) (hb : b.1 ∈ strip) := line strip hstripc hstrip a b ha hb
  -- in a convex part the two ways round a triangle are homotopic
  have tri : ∀ (K : Set Plane) (hc : Convex ℝ K) (hK : K ⊆ U) (a b c : U) (ha : a.1 ∈ K)
      (hb : b.1 ∈ K) (hd : c.1 ∈ K), Path.Homotopic.Quotient.mk (line K hc hK a c ha hd) =
        (Path.Homotopic.Quotient.mk (line K hc hK a b ha hb)).trans
          (Path.Homotopic.Quotient.mk (line K hc hK b c hb hd)) := by
    intro K hc hK a b c ha hb hd
    have : ContractibleSpace K := hc.contractibleSpace ⟨a.1, ha⟩
    let lk (u v : K) : Path u v :=
      { toFun := fun t => ⟨Path.segment u.1 v.1 t, hc.segment_subset u.2 v.2
          (by rw [← Path.range_segment]; exact mem_range_self t)⟩
        continuous_toFun := (Path.segment u.1 v.1).continuous.subtype_mk _
        source' := Subtype.ext (Path.segment u.1 v.1).source
        target' := Subtype.ext (Path.segment u.1 v.1).target }
    let ι : C(K, U) := ⟨fun q => ⟨q.1, hK q.2⟩, by fun_prop⟩
    have h := (SimplyConnectedSpace.paths_homotopic (lk ⟨a.1, ha⟩ ⟨c.1, hd⟩)
      ((lk ⟨a.1, ha⟩ ⟨b.1, hb⟩).trans (lk ⟨b.1, hb⟩ ⟨c.1, hd⟩))).map ι
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 ?_
    rw [Path.map_trans] at h
    exact h
  have sB : B.1 ∈ strip := by norm_num [strip, B, baseVec]
  have sF2 : F2.1 ∈ strip := by norm_num [strip, F2]
  have sF3 : F3.1 ∈ strip := by norm_num [strip, F3]
  have sE2 : E2.1 ∈ strip := by norm_num [strip, E2]
  have sE3 : E3.1 ∈ strip := by norm_num [strip, E3]
  have sE0 : E0.1 ∈ strip := by norm_num [strip, E0]
  have sF0 : F0.1 ∈ strip := by norm_num [strip, F0]
  have sE1 : E1.1 ∈ strip := by norm_num [strip, E1]
  have sF1 : F1.1 ∈ strip := by norm_num [strip, F1]
  let colA := line (box (1 / 4) (3 / 4) 1) (hboxc _ _ _) hA
  let colA' := line (box (5 / 4) (7 / 4) 1) (hboxc _ _ _) hA'
  let colB := line (box (9 / 4) (11 / 4) 1) (hboxc _ _ _) hB
  let colB' := line (box (13 / 4) (15 / 4) 1) (hboxc _ _ _) hB'
  let bB := line (box (9 / 4) (15 / 4) (-1)) (hboxc _ _ _) hBb D2 D3 (by norm_num [box, D2])
    (by norm_num [box, D3])
  let bA := line (box (1 / 4) (7 / 4) (-1)) (hboxc _ _ _) hAb D0 D1 (by norm_num [box, D0])
    (by norm_num [box, D1])
  have kE0 : E0.1 ∈ box (1 / 4) (3 / 4) 1 := by norm_num [box, E0]
  have kF0 : F0.1 ∈ box (1 / 4) (3 / 4) 1 := by norm_num [box, F0]
  have kD0 : D0.1 ∈ box (1 / 4) (3 / 4) 1 := by norm_num [box, D0]
  have kE1 : E1.1 ∈ box (5 / 4) (7 / 4) 1 := by norm_num [box, E1]
  have kF1 : F1.1 ∈ box (5 / 4) (7 / 4) 1 := by norm_num [box, F1]
  have kD1 : D1.1 ∈ box (5 / 4) (7 / 4) 1 := by norm_num [box, D1]
  have kE2 : E2.1 ∈ box (9 / 4) (11 / 4) 1 := by norm_num [box, E2]
  have kF2 : F2.1 ∈ box (9 / 4) (11 / 4) 1 := by norm_num [box, F2]
  have kD2 : D2.1 ∈ box (9 / 4) (11 / 4) 1 := by norm_num [box, D2]
  have kE3 : E3.1 ∈ box (13 / 4) (15 / 4) 1 := by norm_num [box, E3]
  have kF3 : F3.1 ∈ box (13 / 4) (15 / 4) 1 := by norm_num [box, F3]
  have kD3 : D3.1 ∈ box (13 / 4) (15 / 4) 1 := by norm_num [box, D3]
  let γ : Path B B := ((((((((ls B E0 sB sE0).trans (colA E0 D0 kE0 kD0)).trans bA).trans
    (colA' D1 E1 kD1 kE1)).trans (ls E1 E2 sE1 sE2)).trans (colB E2 D2 kE2 kD2)).trans bB).trans
    (colB' D3 E3 kD3 kE3)).trans (ls E3 B sE3 sB)
  let la : Path B B := ((((ls B F0 sB sF0).trans (colA F0 D0 kF0 kD0)).trans bA).trans
    (colA' D1 F1 kD1 kF1)).trans (ls F1 B sF1 sB)
  let lb : Path B B := ((((ls B F2 sB sF2).trans (colB F2 D2 kF2 kD2)).trans bB).trans
    (colB' D3 F3 kD3 kF3)).trans (ls F3 B sF3 sB)
  -- the loop is homotopic to the product
  have hhom : γ.Homotopic (la.trans lb) := by
    refine Path.Homotopic.Quotient.eq.1 ?_
    have e1 := tri strip hstripc hstrip B F0 E0 sB sF0 sE0
    have e2 := tri strip hstripc hstrip E1 F1 E2 sE1 sF1 sE2
    have e3 := tri strip hstripc hstrip F1 B E2 sF1 sB sE2
    have e4 := tri strip hstripc hstrip B F2 E2 sB sF2 sE2
    have e5 := tri strip hstripc hstrip E3 F3 B sE3 sF3 sB
    have f0 := tri _ (hboxc _ _ _) hA F0 E0 D0 kF0 kE0 kD0
    have f1 := tri _ (hboxc _ _ _) hA' D1 E1 F1 kD1 kE1 kF1
    have f2 := tri _ (hboxc _ _ _) hB F2 E2 D2 kF2 kE2 kD2
    have f3 := tri _ (hboxc _ _ _) hB' D3 E3 F3 kD3 kE3 kF3
    have g0 : ls F0 E0 sF0 sE0 = colA F0 E0 kF0 kE0 := rfl
    have g1 : ls E1 F1 sE1 sF1 = colA' E1 F1 kE1 kF1 := rfl
    have g2 : ls F2 E2 sF2 sE2 = colB F2 E2 kF2 kE2 := rfl
    have g3 : ls E3 F3 sE3 sF3 = colB' E3 F3 kE3 kF3 := rfl
    simp only [γ, la, lb, ls, colA, colA', colB, colB'] at e1 e2 e3 e4 e5 f0 f1 f2 f3 g0 g1 g2 g3 ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, e1, e2, e3, e4, e5, f0, f1, f2, f3, g0, g1, g2, g3,
      Path.Homotopic.Quotient.trans_assoc]
  have hb : ψ B = basePoint P := by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
    show z baseVec = (0 : ℝ)
    norm_num [z, baseVec]
  let Γ : Path (basePoint P) (basePoint P) := (γ.map ψ.continuous).cast hb.symm hb.symm
  refine ⟨Γ, ?_, ?_⟩
  · -- its class
    have hl : ∀ (i : Fin (2 * 0 + 2)) (l : Path B B), (∀ t, (l t).1 = planeLoop P i t) →
        handleLoop P i = (l.map ψ.continuous).cast hb.symm hb.symm := fun i l hli => by
      refine Path.ext (funext fun t => ULift.ext _ _ (Subtype.ext (Prod.ext (hli t).symm ?_)))
      show _ * min (planeLoop P i t 1) 0 = z (l t).1
      rw [hli t, hz i _ (planeLoop_mem P i t)]
    have h1 := hl 1 lb fun t => by
      unfold planeLoop footVec
      rw [b0, b1]
      simp only [lb, Path.trans_apply]
      split_ifs <;> simp [ls, colB, colB', bB, line, B, F2, D2, D3, F3, planeCoord] <;> norm_num
    have h0 := hl 0 la fun t => by
      unfold planeLoop footVec
      rw [a0, a1]
      simp only [la, Path.trans_apply]
      split_ifs <;> simp [ls, colA, colA', bA, line, B, F0, D0, D1, F1, planeCoord] <;> norm_num
    rw [map_mul, graphClassHom, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, h0, h1,
      Concat.mk_mul_mk]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 ?_))
    have key : ∀ {a b : GluingPattern.Carrier.{0} P} (p q r : Path a a) (hab : b = a),
        p.Homotopic (q.trans r) →
          (p.cast hab hab).Homotopic ((q.cast hab hab).trans (r.cast hab hab)) := by
      rintro a b p q r rfl h
      simpa using h
    refine key _ _ _ hb.symm ?_
    rw [← Path.map_trans]
    exact hhom.map ψ
  -- it is simple
  have hv : ∀ {a b c : U} {p : Path a b} {q : Path b c} {p' : Path a.1 b.1} {q' : Path b.1 c.1},
      (∀ t, (p t).1 = p' t) → (∀ t, (q t).1 = q' t) → ∀ t, (p.trans q t).1 = p'.trans q' t := by
    intro a b c p q p' q' hp hq t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]
  have hQ : ∀ t, (γ t).1 = productPolygon t := by
    refine hv (hv (hv (hv (hv (hv (hv (hv ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact fun t => rfl
  refine ⟨fun s hs t ht e => productPolygon_injOn hs ht ?_, fun t ht => productPolygon_cilium t ?_⟩
  · rw [← hQ, ← hQ]
    exact congrArg Subtype.val (hψ e)
  · rw [← hQ]
    exact ht.2

end

end FurtherTheory.FatGraph

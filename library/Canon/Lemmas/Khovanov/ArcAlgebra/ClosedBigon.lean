/-
A bigon of a tangle code in the cubes of its closings.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedCurl
import Canon.Lemmas.Khovanov.BigonDiagram

/-!
# Bigons in the cubes of closed tangle codes

Pushing one strand of a tangle code over another gives a bigon of the cubes of all its closings,
and the cubes of the closings of the smaller code are faces of them.  The crossings of the bigon,
the points of the small circle, the extension of states and the map of points do not depend on
the pairing that closes the code: a strand that closes up lies at the two crossings of the bigon,
so it does so in every closing.

## Main results

* `TangleB.RawPD.exists_closeWith_representatives`: the strands that close up, numbered alike for
  every closing.
* `TangleB.RawPD.exists_isBigon_closedCircle`: the bigon and the face.
-/

open Equiv TemperleyLiebB Function

namespace TangleB

namespace RawPD

variable {a b : ℕ} {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} {D D' : RawPD a b}

/-- A dart joined in the tangle code by the arcs and by passing straight through the crossings is
so joined in every closing. -/
theorem linked_closedDart (hκ : IsDiagram κ) (hD : D.IsPlanar) {x y : D.Dart}
    (h : Diagram.Linked D.edge (Sum.map D.opp id) x y) :
    Diagram.Linked (D.closeWith hκ hD).edge (D.closeWith hκ hD).opp
      (D.closedDart hκ (Sum.inl x)) (D.closedDart hκ (Sum.inl y)) := by
  refine Diagram.Linked.rec_on
    (r := fun u v => Diagram.Linked (D.closeWith hκ hD).edge (D.closeWith hκ hD).opp
      (D.closedDart hκ (Sum.inl u)) (D.closedDart hκ (Sum.inl v)))
    ⟨fun u => Diagram.Linked.refl _ _ _, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun u => ?_) (fun u => ?_) h
  · have h1 := Diagram.linked_left (D.closeWith hκ hD).edge (D.closeWith hκ hD).opp
      (D.closedDart hκ (Sum.inl u))
    rwa [show (D.closeWith hκ hD).edge = D.closedEdge hκ from rfl,
      D.closedEdge_closedDart hκ, Sum.map_inl] at h1
  · rcases u with u | p
    · exact Diagram.linked_right (D.closeWith hκ hD).edge (D.closeWith hκ hD).opp
        (D.closedDart hκ (Sum.inl (Sum.inl u)))
    · exact Diagram.Linked.refl _ _ _

/-- If every dart joined to `x` in the tangle code by the arcs and by passing straight through
lies at a crossing, the darts joined so to it in a closing are their images. -/
theorem linked_of_closedDart (hκ : IsDiagram κ) (hD : D.IsPlanar) {x : D.Dart}
    (hx : ∀ y, Diagram.Linked D.edge (Sum.map D.opp id) x y → ∃ v, y = Sum.inl v)
    {w : (D.closeWith hκ hD).Dart}
    (hw : Diagram.Linked (D.closeWith hκ hD).edge (D.closeWith hκ hD).opp
      (D.closedDart hκ (Sum.inl x)) w) :
    ∃ y, w = D.closedDart hκ (Sum.inl y) ∧ Diagram.Linked D.edge (Sum.map D.opp id) x y := by
  have he : ∀ w, (∃ y, w = D.closedDart hκ (Sum.inl y) ∧
      Diagram.Linked D.edge (Sum.map D.opp id) x y) →
      ∃ y, (D.closeWith hκ hD).edge w = D.closedDart hκ (Sum.inl y) ∧
        Diagram.Linked D.edge (Sum.map D.opp id) x y := by
    rintro w ⟨y, rfl, hy⟩
    refine ⟨D.edge y, ?_, hy.trans (Diagram.linked_left _ _ y)⟩
    rw [show (D.closeWith hκ hD).edge = D.closedEdge hκ from rfl,
      D.closedEdge_closedDart hκ, Sum.map_inl]
  have ho : ∀ w, (∃ y, w = D.closedDart hκ (Sum.inl y) ∧
      Diagram.Linked D.edge (Sum.map D.opp id) x y) →
      ∃ y, (D.closeWith hκ hD).opp w = D.closedDart hκ (Sum.inl y) ∧
        Diagram.Linked D.edge (Sum.map D.opp id) x y := by
    rintro w ⟨y, rfl, hy⟩
    obtain ⟨v, rfl⟩ := hx y hy
    exact ⟨Sum.inl (D.opp v), rfl, hy.trans (Diagram.linked_right _ _ _)⟩
  have key := Diagram.Linked.rec_on
    (r := fun u v => (∃ y, u = D.closedDart hκ (Sum.inl y) ∧
        Diagram.Linked D.edge (Sum.map D.opp id) x y) ↔
      ∃ y, v = D.closedDart hκ (Sum.inl y) ∧ Diagram.Linked D.edge (Sum.map D.opp id) x y)
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩
    (fun u => ⟨he u, fun h => by
      have := he _ h
      rwa [(D.closeWith hκ hD).edge_edge] at this⟩)
    (fun u => ⟨ho u, fun h => by
      have := ho _ h
      rwa [show (D.closeWith hκ hD).opp ((D.closeWith hκ hD).opp u) = u from
        (D.closeWith hκ hD).opp_opp u] at this⟩) hw
  exact key.1 ⟨x, rfl, Diagram.Linked.refl _ _ _⟩

/-- **The strands that close up, for every closing at once.**  If `D` is the code `D'` with
crossings erased, one family of ends at crossings of `D'` numbers, in every closing, the strands
that close up when they are pulled straight. -/
theorem exists_closeWith_representatives (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {cs : List D'.Crossing} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D'.ErasesVia cs D f r) (hcs : cs.Nodup) (hne : cs ≠ []) :
    ∃ z : Fin (D'.closedStrands cs) → D'.Crossing × ZMod 4,
      ∀ (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (hκ : IsDiagram κ)
        (s : (D'.closeWith hκ hD').State),
      let rep : Fin ((D'.closeWith hκ hD').closedStrands (cs.map (Fin.castAdd _))) →
          (D'.closeWith hκ hD').Dart := fun i => D'.closedDart hκ
            (Sum.inl (Sum.inl (z (Fin.cast (closedStrands_closeWith hκ hD' cs) i))))
      (∀ i w, Diagram.Linked (D'.closeWith hκ hD').edge
          ((D'.closeWith hκ hD').passThrough (cs.map (Fin.castAdd _))
            ((D'.closeWith hκ hD').smooth s)) (rep i) w → w.1 ∈ cs.map (Fin.castAdd _)) ∧
      (∀ i i', Diagram.Linked (D'.closeWith hκ hD').edge
          ((D'.closeWith hκ hD').passThrough (cs.map (Fin.castAdd _))
            ((D'.closeWith hκ hD').smooth s)) (rep i) (rep i') → i = i') ∧
      ∀ u, (∀ w, Diagram.Linked (D'.closeWith hκ hD').edge
          ((D'.closeWith hκ hD').passThrough (cs.map (Fin.castAdd _))
            ((D'.closeWith hκ hD').smooth s)) u w → w.1 ∈ cs.map (Fin.castAdd _)) →
        ∃ i, Diagram.Linked (D'.closeWith hκ hD').edge
          ((D'.closeWith hκ hD').passThrough (cs.map (Fin.castAdd _))
            ((D'.closeWith hκ hD').smooth s)) u (rep i) := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
  by_cases hex : ∃ κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b, IsDiagram κ
  swap
  · exact ⟨fun _ => (c, 0), fun κ hκ => absurd ⟨κ, hκ⟩ hex⟩
  obtain ⟨κ₀, hκ₀⟩ := hex
  have hnd : ∀ κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b,
      (cs.map (Fin.castAdd (capCount κ))).Nodup :=
    fun κ => hcs.map (Fin.castAdd_injective _ _)
  obtain ⟨rep, hcl, hinj⟩ :=
    (h.closeWith hκ₀ hD hD').exists_component_representatives (hnd κ₀)
  -- the representatives of the reference closing come from ends at erased crossings
  have hz : ∀ i, ∃ z : D'.Crossing × ZMod 4,
      rep i = D'.closedDart hκ₀ (Sum.inl (Sum.inl z)) := by
    intro i
    obtain ⟨y, -, hy⟩ := List.mem_map.1 (hcl i _ (Diagram.Linked.refl _ _ _))
    exact ⟨(y, (rep i).2), Prod.ext hy.symm rfl⟩
  choose z hz using hz
  refine ⟨fun i => z (Fin.cast (closedStrands_closeWith hκ₀ hD' cs).symm i), fun κ hκ s => ?_⟩
  have hclosed : ∀ i w, Diagram.Linked D'.edge (Sum.map D'.opp id) (Sum.inl (z i)) w →
      ∃ v : D'.Crossing × ZMod 4, w = Sum.inl v ∧ v.1 ∈ cs := by
    intro i w hw
    have h1 := hcl i (D'.closedDart hκ₀ (Sum.inl w))
      (by rw [hz]; exact linked_closedDart hκ₀ hD' hw)
    obtain ⟨y, hy, hy'⟩ := List.mem_map.1 h1
    rcases w with v | p
    · refine ⟨v, rfl, ?_⟩
      rw [closedDart_inl_inl] at hy'
      rwa [← Fin.castAdd_injective _ _ hy']
    · rw [closedDart_inl_inr, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hy'
      exact absurd hy' (by have := y.isLt; omega)
  have hcl' : ∀ i w, Diagram.Linked (D'.closeWith hκ hD').edge (D'.closeWith hκ hD').opp
      (D'.closedDart hκ (Sum.inl (Sum.inl (z i)))) w →
      ∃ v : D'.Crossing × ZMod 4, w = D'.closedDart hκ (Sum.inl (Sum.inl v)) ∧ v.1 ∈ cs ∧
        Diagram.Linked D'.edge (Sum.map D'.opp id) (Sum.inl (z i)) (Sum.inl v) := by
    intro i w hw
    obtain ⟨y, rfl, hy⟩ := linked_of_closedDart hκ hD'
      (fun y hy => (hclosed i y hy).imp fun v hv => hv.1) hw
    obtain ⟨v, rfl, hv⟩ := hclosed i y hy
    exact ⟨v, rfl, hv, hy⟩
  refine (h.closeWith hκ hD hD').closed_representatives (hnd κ) _ (fun i w hw => ?_)
    (fun i i' hw => ?_) s
  · obtain ⟨v, rfl, hv, -⟩ := hcl' _ w hw
    exact List.mem_map_of_mem hv
  · obtain ⟨v, hv, -, hl⟩ := hcl' _ _ hw
    have hv' := Sum.inl_injective (Sum.inl_injective ((D'.closedDart hκ).injective hv))
    have h1 := linked_closedDart hκ₀ hD' hl
    rw [← hv', ← hz, ← hz] at h1
    have h2 := hinj _ _ h1
    rw [Fin.ext_iff] at h2
    exact Fin.ext h2

/-- The points of the small circle of a bigon with corners at the ends `p` and `q`. -/
def bigonPoints (D : RawPD a b) (p q : D.Crossing × ZMod 4) : Set D.Point :=
  {Sum.inl (Sum.inl p), Sum.inl (Sum.inl (D.rot p)), Sum.inl (Sum.inl q),
    Sum.inl (Sum.inl (D.rot q))}

/-- The states of the larger code in which the first crossing of a bigon is resolved by `0` and
the second by `1`. -/
def bigonState (D : RawPD a b) (p : D.Crossing × ZMod 4) : D.State :=
  fun c => !decide (c = p.1)

/-- A bigon is a bigon of the cube of every closing. -/
theorem isBigon_closedCircle (hκ : IsDiagram κ) (hD : D.IsPlanar) {p q : D.Crossing × ZMod 4}
    (hne : p.1 ≠ q.1) (hab : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (hba : D.edge (Sum.inl (D.rot q)) = Sum.inl p) (hop : D.isOver p = true)
    (hoq : D.isOver q = false) :
    ReidemeisterII.IsBigon (D.closedCircle hκ hD) D.markFirst D.markSecond p.1 q.1
      (D.bigonPoints p q) (D.curlMark p) (D.curlMark q) := by
  have hkey : ∀ i : ZMod 4,
      (((0 : ZMod 4) = i ∨ (0 : ZMod 4) = i + 1) ∧
        (if i = 0 ∨ i = 3 then 2 else 0) = (2 : ZMod 4)) ∨
      (((2 : ZMod 4) = i ∨ (2 : ZMod 4) = i + 1) ∧
        (if i = 0 ∨ i = 3 then 2 else 0) = (0 : ZMod 4)) :=
    by decide
  have hZ : ∀ i : ZMod 4, (if i = 0 ∨ i = 3 then 2 else 0) ≠ i ∧
      (if i = 0 ∨ i = 3 then (2 : ZMod 4) else 0) ≠ i + 1 := by decide
  have hmem : ∀ (x : D.Crossing × ZMod 4), Sum.inl (Sum.inl x) ∈ D.bigonPoints p q →
      (x.1 = p.1 ∧ (x.2 = p.2 ∨ x.2 = p.2 + 1)) ∨ (x.1 = q.1 ∧ (x.2 = q.2 ∨ x.2 = q.2 + 1)) := by
    intro x hx
    simp only [bigonPoints, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [RawPD.rot]
  refine ReidemeisterII.isBigon_of_small (fun s => D.closedCircle_surjective hκ hD s) hne
    ⟨_, Or.inl rfl⟩ ?_ ?_ (fun s c hs => D.mergeOrSplit_closedCircle hκ hD s c hs)
    (fun s hsp hsq x hx y => ?_) (fun c hcp hcq => ⟨?_, ?_⟩) ?_ ?_
  · intro h
    rcases hmem _ h with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1.elim (hZ p.2).1 (hZ p.2).2
    · exact hne h1
  · intro h
    rcases hmem _ h with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hne h1.symm
    · exact h1.elim (hZ q.2).1 (hZ q.2).2
  · have hp : (D.closedState κ s) (D.closedDart hκ (Sum.inl (Sum.inl p))).1 = true := by
      simpa [closedState, closedDart_inl_inl] using hsp
    have hq : (D.closedState κ s) (D.closedDart hκ (Sum.inl (Sum.inl q))).1 = false := by
      simpa [closedState, closedDart_inl_inl] using hsq
    have hiff := fun d => ReidemeisterII.dartCircle_bigon_iff (D := D.closeWith hκ hD)
      (edge_rot_closeWith hκ hD hab) (edge_rot_closeWith hκ hD hba)
      ((D.isOver_closeWith hκ hD p).trans hop) ((D.isOver_closeWith hκ hD q).trans hoq) hp hq
      (D.closedDart hκ d)
    have hW : ∀ d : D.Dart, (D.closedDart hκ (Sum.inl d) = D.closedDart hκ (Sum.inl (Sum.inl p)) ∨
        D.closedDart hκ (Sum.inl d) =
          (D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl p))) ∨
        D.closedDart hκ (Sum.inl d) = D.closedDart hκ (Sum.inl (Sum.inl q)) ∨
        D.closedDart hκ (Sum.inl d) =
          (D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl q)))) ↔
        Sum.inl d ∈ D.bigonPoints p q := by
      intro d
      rw [show (D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl p))) =
          D.closedDart hκ (Sum.inl (Sum.inl (D.rot p))) from rfl,
        show (D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl q))) =
          D.closedDart hκ (Sum.inl (Sum.inl (D.rot q))) from rfl]
      simp only [(D.closedDart hκ).injective.eq_iff, bigonPoints, Set.mem_insert_iff,
        Set.mem_singleton_iff, Sum.inl.injEq]
    obtain ⟨d, rfl⟩ : ∃ d, x = Sum.inl d := by
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    have hxp := (hiff (Sum.inl d)).2 ((hW d).2 hx)
    rw [show D.closedCircle hκ hD s (Sum.inl d) = _ from hxp.symm]
    rcases y with y | l
    · exact (hiff (Sum.inl y)).trans (hW y)
    · refine iff_of_false (Diagram.PD.dartCircle_ne_loopCircle _ _ _ _) ?_
      simp [bigonPoints]
  · intro h
    rcases hmem _ h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hcp h1
    · exact hcq h1
  · intro h
    rcases hmem _ h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hcp h1
    · exact hcq h1
  · rcases hkey p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, by simp only [markSecond, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inl (congrArg (fun i => Sum.inl (Sum.inl (p.1, i))) h1)
      · exact Or.inr (Or.inl (congrArg (fun i => Sum.inl (Sum.inl (p.1, i))) h1))
    · refine Or.inr ⟨?_, by simp only [markFirst, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inl (congrArg (fun i => Sum.inl (Sum.inl (p.1, i))) h1)
      · exact Or.inr (Or.inl (congrArg (fun i => Sum.inl (Sum.inl (p.1, i))) h1))
  · rcases hkey q.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, by simp only [markSecond, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun i => Sum.inl (Sum.inl (q.1, i))) h1)))
      · exact Or.inr (Or.inr (Or.inr (congrArg (fun i => Sum.inl (Sum.inl (q.1, i))) h1)))
    · refine Or.inr ⟨?_, by simp only [markFirst, curlMark, h2]⟩
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (congrArg (fun i => Sum.inl (Sum.inl (q.1, i))) h1)))
      · exact Or.inr (Or.inr (Or.inr (congrArg (fun i => Sum.inl (Sum.inl (q.1, i))) h1)))

open KhovanovB.CubeFace in
/-- **A bigon of tangle codes** gives bigons of the cubes of all their closings with the cubes of
the smaller code as faces, with the same crossings, points, states and map of points for every
closing. -/
theorem exists_isBigon_closedCircle (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} {p q : D'.Crossing × ZMod 4}
    (hne : p.1 ≠ q.1) (hab : D'.edge (Sum.inl (D'.rot p)) = Sum.inl q)
    (hba : D'.edge (Sum.inl (D'.rot q)) = Sum.inl p) (hop : D'.isOver p = true)
    (hoq : D'.isOver q = false) (h : D'.ErasesVia [p.1, q.1] D f r) :
    ∃ z : Fin D.loops → D'.Crossing × ZMod 4,
      ∀ (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (hκ : IsDiagram κ),
        ReidemeisterII.IsBigon (D'.closedCircle hκ hD') D'.markFirst D'.markSecond p.1 q.1
            (D'.bigonPoints p q) (D'.curlMark p) (D'.curlMark q) ∧
          IsFace (D.closedCircle hκ hD) D.markFirst D.markSecond (D'.closedCircle hκ hD')
            D'.markFirst D'.markSecond f (extendState f (D'.bigonState p)) (pointMap f r z) ∅ := by
  have hnd : [p.1, q.1].Nodup := List.nodup_cons.2 ⟨by simpa using hne, List.nodup_singleton _⟩
  obtain ⟨z, hz⟩ := exists_closeWith_representatives hD hD' h hnd (List.cons_ne_nil _ _)
  have hl : D.loops = D'.loops + D'.closedStrands [p.1, q.1] := h.1
  let π : Equiv.Perm (D'.Crossing × ZMod 4) :=
    Equiv.swap p (D'.rot p) * Equiv.swap q (D'.rot q)
  refine ⟨fun l => if hlt : l.val - D'.loops < D'.closedStrands [p.1, q.1] then
      π (z ⟨l.val - D'.loops, hlt⟩) else p,
    fun κ hκ => ⟨isBigon_closedCircle hκ hD' hne hab hba hop hoq, ?_⟩⟩
  obtain ⟨ext, φ, hF, hFa, hFb, -, hφd, hφl, hφc, -⟩ :=
    Diagram.PD.exists_isFace_of_bigon_relabelDart (D' := D'.closeWith hκ hD')
      (a := D'.closedDart hκ (Sum.inl (Sum.inl p))) (b := D'.closedDart hκ (Sum.inl (Sum.inl q)))
      (fun e => hne (Fin.castAdd_injective _ _ e)) (edge_rot_closeWith hκ hD' hab)
      (edge_rot_closeWith hκ hD' hba) (h.closeWith hκ hD hD') _ (hz κ hκ)
  refine isFace_closedCircle_of_closeWith hκ hD hD' hF h.2.1 (fun t => funext fun c => ?_) _
    fun t x => ?_
  · induction c using Fin.addCases with
    | left c =>
      by_cases hx : ∃ x, f x = c
      · obtain ⟨x, rfl⟩ := hx
        have h1 := hF.ext_apply (D.closedState κ t) (Fin.castAdd _ x)
        rw [show closedCrossing κ f (Fin.castAdd _ x) = Fin.castAdd _ (f x) by
          simp [closedCrossing]] at h1
        rw [h1]
        simp [closedState, extendState, h.2.1.extend_apply]
      · have hc : c = p.1 ∨ c = q.1 := by
          simpa using (h.2.2.1 c).2 fun x e => hx ⟨x, e⟩
        simp only [closedState, Fin.addCases_left, extendState, extend_apply' _ _ _ hx]
        rcases hc with rfl | rfl
        · refine (hFa _).trans ?_
          rw [isOver_closeWith, hop]
          simp [bigonState]
        · refine (hFb _).trans ?_
          rw [isOver_closeWith, hoq]
          simp [bigonState, Ne.symm hne]
    | right c =>
      have h1 := hF.ext_apply (D.closedState κ t) (Fin.natAdd _ c)
      rw [show closedCrossing κ f (Fin.natAdd _ c) = Fin.natAdd _ c by simp [closedCrossing]] at h1
      rw [h1]
      simp [closedState]
  · rcases x with d | l
    · rw [closedPoint_pointMap_inl hκ hD hD']
      exact hφd _ _
    · by_cases hlt : l.val < D'.loops
      · refine congrArg ((D'.closeWith hκ hD').circleOf _) ((hφl l hlt).trans ?_)
        rw [pointMap, Sum.elim_inr, dif_pos hlt]
        rfl
      · have hlt' : l.val - D'.loops < D'.closedStrands [p.1, q.1] := by
          have := l.isLt
          omega
        refine (hφc l hlt (by rw [← closedStrands_closeWith hκ hD'] at hlt'; exact hlt') _).trans
          ?_
        simp only [closedPoint, pointMap, Sum.elim_inr, dif_neg hlt, dif_pos hlt']
        refine congrArg ((D'.closeWith hκ hD').dartCircle _) ?_
        show (Equiv.swap (D'.closedDart hκ (Sum.inl (Sum.inl p)))
            (D'.closedDart hκ (Sum.inl (Sum.inl (D'.rot p)))) *
          Equiv.swap (D'.closedDart hκ (Sum.inl (Sum.inl q)))
            (D'.closedDart hκ (Sum.inl (Sum.inl (D'.rot q))))) _ = _
        have hinj : Injective fun u : D'.Crossing × ZMod 4 =>
            D'.closedDart hκ (Sum.inl (Sum.inl u)) :=
          (D'.closedDart hκ).injective.comp (Sum.inl_injective.comp Sum.inl_injective)
        rw [Equiv.Perm.mul_apply]
        exact (congrArg (Equiv.swap _ _) (hinj.swap_apply q (D'.rot q) _)).trans
          (hinj.swap_apply p (D'.rot p) _)

end RawPD

end TangleB

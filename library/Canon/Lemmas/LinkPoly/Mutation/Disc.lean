/-
A circle that cuts a diagram code in four arcs, and smoothings away from the circle.
-/
import Canon.Lemmas.Khovanov.Mutation.TurnedCode
import Canon.Lemmas.Diagram.ResolveOriented
import Canon.Lemmas.Diagram.ResolveInduced
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# A disc with four ends in a diagram code

A closed disc in the plane whose boundary circle crosses a diagram in four points, none at a
crossing, is recorded in the code by the crossings inside and by the two ends of each of the four
arcs through the circle (`Diagram.PD.CutDisc`).  Smoothing a crossing that is none of the eight
ends keeps such a disc, and so does it keep a turn of the disc
(`Diagram.PD.DiscMutation.resolve`).

The circle itself is not a part of the code.  Two neighbouring points of it border one face as
long as they lie in one piece of the diagram, and this is inherited by smoothings
(`Diagram.PD.sameCycle_resolve_of_pieceSetoid`).

## Main definitions

* `Diagram.PD.CutDisc D`: a disc with four ends, `Diagram.PD.CutDisc.compl` its outside.
* `Diagram.PD.CutDisc.IsEnd`, `Diagram.PD.IsCurlAt`, `Diagram.PD.CutDisc.IsCurled`: the ends, and
  the condition that they are curls.
* `Diagram.PD.CutDisc.resolve`, `Diagram.PD.DiscMutation.resolve`: smoothings away from the ends.
-/

namespace Diagram

namespace PD

variable {D D' : PD}

/-- A curl at the crossing `c`: an arc joins two neighbouring darts of `c`. -/
def IsCurlAt (D : PD) (c : D.Crossing) : Prop :=
  ∃ j : ZMod 4, D.edge (c, j) = (c, j + 1)

/-- A disc that a diagram code meets in four ends: the crossings inside, and the inner and the
outer end of each of the four arcs through the circle. -/
structure CutDisc (D : PD) where
  /-- Whether a crossing lies inside the disc. -/
  inside : D.Crossing → Bool
  /-- The inner end of each of the four arcs through the circle. -/
  innerEnd : ZMod 4 → D.Dart
  /-- The outer end of each of the four arcs through the circle. -/
  outerEnd : ZMod 4 → D.Dart
  /-- The four inner ends are different darts. -/
  innerEnd_injective : Function.Injective innerEnd
  /-- The inner ends lie inside. -/
  inside_innerEnd : ∀ k, inside (innerEnd k).1 = true
  /-- The outer ends lie outside. -/
  inside_outerEnd : ∀ k, inside (outerEnd k).1 = false
  /-- The inner and the outer end are the two ends of one arc. -/
  edge_innerEnd : ∀ k, D.edge (innerEnd k) = outerEnd k
  /-- No other arc crosses the circle. -/
  edge_crossing : ∀ d, inside (D.edge d).1 ≠ inside d.1 → ∃ k, d = innerEnd k ∨ d = outerEnd k

/-- The disc that is turned over. -/
@[reducible]
def DiscMutation.cutDisc (M : DiscMutation D D') : CutDisc D :=
  ⟨M.inside, M.innerEnd, M.outerEnd, M.innerEnd_injective, M.inside_innerEnd, M.inside_outerEnd,
    M.edge_innerEnd, M.edge_crossing⟩

namespace CutDisc

variable (Δ : CutDisc D)

/-- The other end of an outer end is the inner end. -/
theorem edge_outerEnd (k : ZMod 4) : D.edge (Δ.outerEnd k) = Δ.innerEnd k := by
  rw [← Δ.edge_innerEnd, D.edge_edge]

/-- The outer ends are different darts. -/
theorem outerEnd_injective : Function.Injective Δ.outerEnd := fun j k h =>
  Δ.innerEnd_injective (by rw [← Δ.edge_outerEnd, h, Δ.edge_outerEnd])

/-- The outside of a disc, as a disc on the sphere. -/
@[reducible]
def compl : CutDisc D where
  inside c := !Δ.inside c
  innerEnd := Δ.outerEnd
  outerEnd := Δ.innerEnd
  innerEnd_injective := Δ.outerEnd_injective
  inside_innerEnd k := by simp [Δ.inside_outerEnd k]
  inside_outerEnd k := by simp [Δ.inside_innerEnd k]
  edge_innerEnd := Δ.edge_outerEnd
  edge_crossing d h := by
    obtain ⟨k, e⟩ := Δ.edge_crossing d fun e => h (by rw [e])
    exact ⟨k, e.symm⟩

/-- An arc with no end among the eight ends stays on one side of the circle. -/
theorem inside_edge {d : D.Dart} (h : ∀ k, d ≠ Δ.innerEnd k ∧ d ≠ Δ.outerEnd k) :
    Δ.inside (D.edge d).1 = Δ.inside d.1 := by
  by_contra hne
  obtain ⟨k, e | e⟩ := Δ.edge_crossing d hne
  · exact (h k).1 e
  · exact (h k).2 e

/-- The crossing `c` carries one of the eight ends. -/
def IsEnd (c : D.Crossing) : Prop :=
  ∃ k, (Δ.innerEnd k).1 = c ∨ (Δ.outerEnd k).1 = c

instance (c : D.Crossing) : Decidable (Δ.IsEnd c) := by
  unfold IsEnd; infer_instance

/-- All eight ends lie at curls. -/
def IsCurled : Prop :=
  ∀ c, Δ.IsEnd c → D.IsCurlAt c

/-- A dart at a crossing that is no end is none of the eight ends. -/
theorem ne_ends_of_not_isEnd {d : D.Dart} (h : ¬ Δ.IsEnd d.1) (k : ZMod 4) :
    d ≠ Δ.innerEnd k ∧ d ≠ Δ.outerEnd k :=
  ⟨fun e => h ⟨k, Or.inl (by rw [e])⟩, fun e => h ⟨k, Or.inr (by rw [e])⟩⟩

variable {c : D.Crossing}

/-- In a smoothing at a crossing that is no end, an arc from an end ends where it did. -/
theorem resolveEdge_innerEnd (hc : ¬ Δ.IsEnd c) (b : Bool) (k : ZMod 4) :
    D.resolveEdge c b (Δ.innerEnd k) = Δ.outerEnd k := by
  rw [D.resolveEdge_of_ne c b _ (fun e => hc ⟨k, Or.inl e⟩)
    (by rw [Δ.edge_innerEnd]; exact fun e => hc ⟨k, Or.inr e⟩), Δ.edge_innerEnd]

/-- In a smoothing at a crossing that is no end, an arc that has no end stays on one side. -/
theorem inside_resolveEdge (hc : ¬ Δ.IsEnd c) (b : Bool) {d : D.Dart} (hd : d.1 ≠ c)
    (h : ∀ k, d ≠ Δ.innerEnd k ∧ d ≠ Δ.outerEnd k) :
    Δ.inside (D.resolveEdge c b d).1 = Δ.inside d.1 := by
  have step : ∀ x : D.Dart, x.1 = c → Δ.inside (D.edge x).1 = Δ.inside c := fun x hx => by
    rw [Δ.inside_edge (Δ.ne_ends_of_not_isEnd (hx ▸ hc)), hx]
  have hs : ∀ x : D.Dart, (D.smooth (fun _ => b) x).1 = x.1 := fun x => D.smooth_fst _ x
  unfold resolveEdge
  rw [if_neg hd]
  split_ifs with h1 h2
  · exact Δ.inside_edge h
  · rw [step _ ((hs _).trans (not_not.1 h1)), ← not_not.1 h1, Δ.inside_edge h]
  · rw [step _ ((hs _).trans (not_not.1 h2)), ← not_not.1 h1, Δ.inside_edge h]

/-- The dart of a smoothing that comes from the dart `d` away from the smoothed crossing. -/
def keptDart (b : Bool) (d : D.Dart) (h : d.1 ≠ c) : (D.resolve c b).Dart :=
  (unskip c d.1 h, d.2)

/-- The dart of the smoothing comes from `d`. -/
theorem resolveDart_keptDart (b : Bool) (d : D.Dart) (h : d.1 ≠ c) :
    D.resolveDart c b (keptDart b d h) = d :=
  Prod.ext (skip_unskip c d.1 h) rfl

/-- **A smoothing away from the ends keeps the disc.** -/
@[reducible]
def resolve (hc : ¬ Δ.IsEnd c) (b : Bool) : CutDisc (D.resolve c b) where
  inside x := Δ.inside (skip c x)
  innerEnd k := keptDart b (Δ.innerEnd k) fun e => hc ⟨k, Or.inl e⟩
  outerEnd k := keptDart b (Δ.outerEnd k) fun e => hc ⟨k, Or.inr e⟩
  innerEnd_injective j k h := Δ.innerEnd_injective <| by
    have e := congrArg (D.resolveDart c b) h
    rwa [resolveDart_keptDart, resolveDart_keptDart] at e
  inside_innerEnd k := by
    simp only [keptDart, skip_unskip]
    exact Δ.inside_innerEnd k
  inside_outerEnd k := by
    simp only [keptDart, skip_unskip]
    exact Δ.inside_outerEnd k
  edge_innerEnd k := D.resolveDart_injective c b <| by
    rw [D.resolveDart_edge, resolveDart_keptDart, resolveDart_keptDart,
      Δ.resolveEdge_innerEnd hc]
  edge_crossing x hx := by
    by_contra hne
    push Not at hne
    refine hx ?_
    have hfree : ∀ k, D.resolveDart c b x ≠ Δ.innerEnd k ∧ D.resolveDart c b x ≠ Δ.outerEnd k :=
      fun k => ⟨fun e => (hne k).1 (D.resolveDart_injective c b
        (by rw [e, resolveDart_keptDart])), fun e => (hne k).2 (D.resolveDart_injective c b
        (by rw [e, resolveDart_keptDart]))⟩
    have key := Δ.inside_resolveEdge hc b (D.resolveDart_fst_ne c b x) hfree
    rwa [← D.resolveDart_edge] at key

/-- A crossing of the smoothing is an end exactly if the crossing it comes from is one. -/
theorem isEnd_resolve_iff (hc : ¬ Δ.IsEnd c) (b : Bool) (x : (D.resolve c b).Crossing) :
    (Δ.resolve hc b).IsEnd x ↔ Δ.IsEnd (skip c x) := by
  constructor
  · rintro ⟨k, h | h⟩ <;> refine ⟨k, ?_⟩ <;> rw [← h]
    · exact Or.inl (skip_unskip c (Δ.innerEnd k).1 fun e => hc ⟨k, Or.inl e⟩).symm
    · exact Or.inr (skip_unskip c (Δ.outerEnd k).1 fun e => hc ⟨k, Or.inr e⟩).symm
  · rintro ⟨k, h | h⟩ <;> refine ⟨k, ?_⟩
    · exact Or.inl (skip_injective c
        ((skip_unskip c (Δ.innerEnd k).1 fun e => hc ⟨k, Or.inl e⟩).trans h))
    · exact Or.inr (skip_injective c
        ((skip_unskip c (Δ.outerEnd k).1 fun e => hc ⟨k, Or.inr e⟩).trans h))

/-- A smoothing away from the ends keeps the curls at the ends. -/
theorem IsCurled.resolve {Δ : CutDisc D} (h : Δ.IsCurled) (hc : ¬ Δ.IsEnd c) (b : Bool) :
    (Δ.resolve hc b).IsCurled := by
  intro x hx
  obtain ⟨j, hj⟩ := h _ ((Δ.isEnd_resolve_iff hc b x).1 hx)
  refine ⟨j, D.resolveDart_injective c b ?_⟩
  rw [D.resolveDart_edge]
  show D.resolveEdge c b (skip c x, j) = (skip c x, j + 1)
  rw [D.resolveEdge_of_ne c b _ (skip_ne c x) (by rw [hj]; exact skip_ne c x), hj]

end CutDisc

/-- A smoothing joins two crossings in one piece only if the diagram does. -/
theorem pieceSetoid_skip_of_resolve {c : D.Crossing} {b : Bool} {x y : (D.resolve c b).Crossing}
    (h : (D.resolve c b).pieceSetoid x y) : D.pieceSetoid (skip c x) (skip c y) := by
  have adj : ∀ d : D.Dart, D.pieceSetoid d.1 (D.edge d).1 := fun d =>
    Relation.ReflTransGen.single ⟨d.2, rfl⟩
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    obtain ⟨i, hi⟩ := hyz
    refine Setoid.trans' D.pieceSetoid ih ?_
    have e : (D.resolveEdge c b (skip c y, i)).1 = skip c z := by
      rw [← hi, show ((skip c y, i) : D.Dart) = D.resolveDart c b (y, i) from rfl,
        ← D.resolveDart_edge]
      rfl
    rw [← e]
    unfold resolveEdge
    rw [if_neg (skip_ne c y)]
    split_ifs with h1 h2
    · exact adj (skip c y, i)
    · refine Setoid.trans' D.pieceSetoid (adj (skip c y, i)) ?_
      have := adj (D.smooth (fun _ => b) (D.edge (skip c y, i)))
      rwa [D.smooth_fst] at this
    · refine Setoid.trans' D.pieceSetoid (adj (skip c y, i)) (Setoid.trans' D.pieceSetoid
        (y := (D.edge (D.smooth (fun _ => b) (D.edge (skip c y, i)))).1) ?_ ?_)
      · have := adj (D.smooth (fun _ => b) (D.edge (skip c y, i)))
        rwa [D.smooth_fst] at this
      · have := adj (D.smooth (fun _ => b)
          (D.edge (D.smooth (fun _ => b) (D.edge (skip c y, i)))))
        rwa [D.smooth_fst] at this

/-- **Faces after a smoothing.**  Two darts on one face keep one face in a smoothing as long as
they keep one piece: a function constant on the faces of the smoothing is, up to a constant on
every piece, the restriction of a function constant on the faces of the diagram. -/
theorem sameCycle_resolve_of_pieceSetoid {c : D.Crossing} {b : Bool}
    {x y : (D.resolve c b).Dart}
    (h : (D.rotPerm * D.edgePerm).SameCycle (D.resolveDart c b x) (D.resolveDart c b y))
    (hp : (D.resolve c b).pieceSetoid x.1 y.1) :
    ((D.resolve c b).rotPerm * (D.resolve c b).edgePerm).SameCycle x y := by
  classical
  let u : (D.resolve c b).Dart → ℤ := fun d =>
    if ((D.resolve c b).rotPerm * (D.resolve c b).edgePerm).SameCycle x d then 1 else 0
  have hu : ∀ d, u ((D.resolve c b).rot ((D.resolve c b).edge d)) = u d := fun d => by
    show (if ((D.resolve c b).rotPerm * (D.resolve c b).edgePerm).SameCycle x
      (((D.resolve c b).rotPerm * (D.resolve c b).edgePerm) d) then (1 : ℤ) else 0) = _
    exact if_congr Equiv.Perm.sameCycle_apply_right rfl rfl
  have hrot : ∀ d, u ((D.resolve c b).rot d) = u ((D.resolve c b).edge d) := fun d => by
    rw [← hu ((D.resolve c b).edge d), (D.resolve c b).edge_edge]
  let z' : (D.resolve c b).Dart → ℤ := fun d => u d - u ((D.resolve c b).edge d)
  have hz' : ∀ d, z' ((D.resolve c b).edge d) = -z' d := fun d => by
    simp only [z', (D.resolve c b).edge_edge, neg_sub]
  have hc' : ∀ v, ∑ i : ZMod 4, z' (v, i) = 0 := fun v => by
    have e : ∀ i, z' (v, i) = u (v, i) - u (v, i + 1) := fun i => by
      simp only [z', ← hrot]
      rfl
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => u (v, i)).symm
  let zE : D.Dart → ℤ := fun d => if hd : d.1 = c then 0 else z' (CutDisc.keptDart b d hd)
  have hzE : ∀ d, zE (D.resolveDart c b d) = z' d := fun d => by
    show (if hd : _ then 0 else z' _) = z' d
    rw [dif_neg (D.resolveDart_fst_ne c b d)]
    exact congrArg z' (D.resolveDart_injective c b (CutDisc.resolveDart_keptDart b _ _))
  have hedge : ∀ d, D.resolveDart c b ((D.resolve c b).edge d) =
      detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2)) (D.resolveDart c b d) := fun d => by
    rw [D.resolveDart_edge, D.resolveEdge_eq_detach]
  have hzE_edge : ∀ d, zE (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
      (D.smooth (fun _ => b) (c, 2)) d) = -zE d := by
    intro d
    by_cases hd : d.1 = c
    · have h' := D.detach_smooth_fst_eq (fun _ => b) c d.2
      rw [show ((c, d.2) : D.Dart) = d from Prod.ext hd.symm rfl] at h'
      simp [zE, hd, h']
    · obtain ⟨v, rfl⟩ : ∃ v, D.resolveDart c b v = d := ⟨_, CutDisc.resolveDart_keptDart b d hd⟩
      rw [← hedge, hzE, hzE, hz']
  obtain ⟨z, hz, hzaway, hzS⟩ := D.exists_flow_of_detach_smooth (fun _ => b) c zE hzE_edge
  have hk : ∀ c', ∑ i : ZMod 4, z (c', i) = 0 := by
    intro c'
    by_cases hcc : c' = c
    · rw [hcc]
      have h0 := hzS (c, 0) rfl
      have h2 := hzS (c, 2) rfl
      have hsum : ∑ i : ZMod 4, z (c, i) = z (c, 0) + z (c, 1) + z (c, 2) + z (c, 3) :=
        Fin.sum_univ_four fun i : ZMod 4 => z (c, i)
      rw [hsum]
      rcases D.smooth_zero_two (fun _ => b) c with ⟨e0, e2⟩ | ⟨e0, e2⟩
      · rw [e0] at h0
        rw [e2] at h2
        linarith
      · rw [e0] at h0
        rw [e2] at h2
        linarith
    · rw [← hc' (unskip c c' hcc)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hzaway (c', i) hcc, ← hzE]
      exact congrArg zE (Prod.ext (skip_unskip c c' hcc).symm rfl)
  obtain ⟨g, hface, hpot⟩ : ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (D.edge d) :=
    exists_flow_potential D.edge D.edge_edge D.edge_ne
      ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) z hz hk
  have hgrot : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by
    have h' := hface (D.edge d)
    rw [D.edge_edge] at h'
    exact h'
  have hres := D.potential_detach_smooth_eq hface hpot (fun _ => b) c hzS
  let w : (D.resolve c b).Dart → ℚ := fun d => g (D.resolveDart c b d) - u d
  have hw1 : ∀ d, w ((D.resolve c b).edge d) = w d := fun d => by
    have h1 : (z' d : ℚ) = g (D.resolveDart c b d) - g (D.resolveDart c b ((D.resolve c b).edge d)) := by
      rw [hedge, hres _ (D.resolveDart_fst_ne c b d), ← hpot,
        hzaway _ (D.resolveDart_fst_ne c b d), hzE]
    simp only [w, z'] at h1 ⊢
    push_cast at h1
    linarith
  have hw2 : ∀ d, w ((D.resolve c b).rot d) = w d := fun d => by
    rw [← hw1 d]
    show g (D.rot (D.resolveDart c b d)) - u ((D.resolve c b).rot d) =
      g (D.resolveDart c b ((D.resolve c b).edge d)) - u ((D.resolve c b).edge d)
    rw [hrot, hgrot, hedge, hres _ (D.resolveDart_fst_ne c b d)]
  have hcross : ∀ v i, w (v, i) = w (v, 0) := by
    intro v i
    have s : ∀ i : ZMod 4, w (v, i + 1) = w (v, i) := fun i => hw2 (v, i)
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 0 + 1 ∨ i = 0 + 1 + 1 ∨ i = 0 + 1 + 1 + 1 := by decide
    rcases hi i with rfl | rfl | rfl | rfl <;> simp only [s]
  have hxy : w y = w x := by
    have key : ∀ v, (D.resolve c b).pieceSetoid x.1 v → w (v, 0) = w (x.1, 0) := by
      intro v hv
      induction hv with
      | refl => rfl
      | tail _ hvv ih =>
        obtain ⟨i, rfl⟩ := hvv
        rw [← ih, ← hcross _ ((D.resolve c b).edge _).2, ← hcross _ i]
        exact hw1 _
    rw [show w y = w (y.1, 0) from hcross y.1 y.2, key y.1 hp]
    exact (hcross x.1 x.2).symm
  have hg : g (D.resolveDart c b x) = g (D.resolveDart c b y) := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      exact (hface _).symm
  simp only [w] at hxy
  rw [hg] at hxy
  have huu : (u y : ℚ) = (u x : ℚ) := by linarith
  have hux : u x = 1 := if_pos (Equiv.Perm.SameCycle.refl _ _)
  rw [hux] at huu
  by_contra hcon
  rw [show u y = 0 from if_neg hcon] at huu
  norm_num at huu

namespace DiscMutation

variable (M : DiscMutation D D') {c : D.Crossing}

/-- The crossings that are no ends correspond. -/
theorem isEnd_symm_iff (c : D.Crossing) :
    M.symm.cutDisc.IsEnd (M.crossing c) ↔ M.cutDisc.IsEnd c := by
  have inv := M.perm_perm
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨M.perm k, Or.inl (M.crossing.injective ((M.dart_fst _).symm.trans h))⟩
    · exact ⟨k, Or.inr (M.crossing.injective ((M.dart_fst _).symm.trans h))⟩
  · rintro ⟨k, h | h⟩
    · refine ⟨M.perm k, Or.inl ?_⟩
      show (M.dart (M.innerEnd (M.perm (M.perm k)))).1 = _
      rw [inv, M.dart_fst, h]
    · exact ⟨k, Or.inr ((M.dart_fst _).trans (congrArg _ h))⟩

/-- A turn carries the smoothing of a crossing to the same smoothing. -/
theorem smooth_const_dart (b : Bool) (d : D.Dart) :
    D'.smooth (fun _ => b) (M.dart d) = M.dart (D.smooth (fun _ => b) d) :=
  M.smooth_dart (fun _ => b) d

/-- At a crossing that is no end the turn carries arcs to arcs. -/
theorem edge_dart_of_not_isEnd {x : D.Dart} (h : ¬ M.cutDisc.IsEnd x.1) :
    D'.edge (M.dart x) = M.dart (D.edge x) :=
  M.edge_dart x (M.cutDisc.inside_edge (M.cutDisc.ne_ends_of_not_isEnd h))

/-- The arcs of smoothings at corresponding crossings that are no ends correspond away from the
ends. -/
theorem resolveEdge_dart (hc : ¬ M.cutDisc.IsEnd c) (b : Bool) {d : D.Dart} (hd : d.1 ≠ c)
    (h : ∀ k, d ≠ M.innerEnd k ∧ d ≠ M.outerEnd k) :
    D'.resolveEdge (M.crossing c) b (M.dart d) = M.dart (D.resolveEdge c b d) := by
  have hfst : ∀ x : D.Dart, (M.dart x).1 = M.crossing c ↔ x.1 = c := fun x => by
    rw [M.dart_fst]
    exact M.crossing.apply_eq_iff_eq
  have e1 : D'.edge (M.dart d) = M.dart (D.edge d) := M.edge_dart d (M.cutDisc.inside_edge h)
  have e2 : ∀ x : D.Dart, x.1 = c → D'.edge (M.dart x) = M.dart (D.edge x) := fun x hx =>
    M.edge_dart_of_not_isEnd (hx ▸ hc)
  have hs : ∀ x : D.Dart, x.1 = c → (D.smooth (fun _ => b) x).1 = c := fun x hx =>
    (D.smooth_fst _ x).trans hx
  have hd' : ¬ (M.dart d).1 = M.crossing c := fun e => hd ((hfst d).1 e)
  simp only [resolveEdge, ne_eq, if_neg hd, e1, hfst]
  by_cases h1 : (D.edge d).1 = c
  · simp only [h1, not_true, if_false, M.smooth_const_dart, e2 _ (hs _ h1), hfst]
    by_cases h2 : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 = c
    · simp only [h2, not_true, if_false, e2 _ (hs _ h2)]
    · simp only [h2, not_false_eq_true, if_true]
  · simp only [h1, not_false_eq_true, if_true]

/-- The circles closed up by smoothings at corresponding crossings that are no ends. -/
theorem resolveLoops_dart (hc : ¬ M.cutDisc.IsEnd c) (b : Bool) :
    D'.resolveLoops (M.crossing c) b = D.resolveLoops c b := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have e0 := M.edge_dart_of_not_isEnd (x := (c, 0)) hc
  have e2 := M.edge_dart_of_not_isEnd (x := (c, 2)) hc
  have es0 := M.edge_dart_of_not_isEnd (x := D.smooth (fun _ => b) (c, 0))
    (by rw [D.smooth_fst]; exact hc)
  rw [D.resolveLoops_eq c b (c, 0) (c, 2) rfl rfl n2.symm n4.symm,
    D'.resolveLoops_eq (M.crossing c) b (M.dart (c, 0)) (M.dart (c, 2)) (M.dart_fst _)
      (M.dart_fst _) (fun e => n2.symm (M.dart.injective e))
      (by rw [M.smooth_const_dart]; exact fun e => n4.symm (M.dart.injective e))]
  simp only [M.smooth_const_dart, e0, e2, es0, M.dart.injective.eq_iff]

/-- The crossings of smoothings at corresponding crossings correspond. -/
def resolveCrossing (c : D.Crossing) (b : Bool) :
    (D.resolve c b).Crossing ≃ (D'.resolve (M.crossing c) b).Crossing :=
  skipEquiv M.crossing c

/-- The darts of smoothings at corresponding crossings correspond. -/
def resolveDartEquiv (c : D.Crossing) (b : Bool) :
    (D.resolve c b).Dart ≃ (D'.resolve (M.crossing c) b).Dart where
  toFun x := CutDisc.keptDart b (M.dart (D.resolveDart c b x)) fun e =>
    D.resolveDart_fst_ne c b x (M.crossing.injective ((M.dart_fst _).symm.trans e))
  invFun y := CutDisc.keptDart b (M.dart.symm (D'.resolveDart (M.crossing c) b y)) fun e =>
    D'.resolveDart_fst_ne (M.crossing c) b y (by
      rw [← M.dart.apply_symm_apply (D'.resolveDart (M.crossing c) b y), M.dart_fst, e])
  left_inv x := D.resolveDart_injective c b <| by
    rw [CutDisc.resolveDart_keptDart, CutDisc.resolveDart_keptDart, Equiv.symm_apply_apply]
  right_inv y := D'.resolveDart_injective (M.crossing c) b <| by
    rw [CutDisc.resolveDart_keptDart, CutDisc.resolveDart_keptDart, Equiv.apply_symm_apply]

/-- The dart of the turned smoothing comes from the turned dart. -/
theorem resolveDart_resolveDartEquiv (c : D.Crossing) (b : Bool) (x : (D.resolve c b).Dart) :
    D'.resolveDart (M.crossing c) b (M.resolveDartEquiv c b x) = M.dart (D.resolveDart c b x) :=
  CutDisc.resolveDart_keptDart b _ _

/-- Neighbouring points border one face in a smoothing, unless they lie in different pieces. -/
theorem sameFace_resolve (hc : ¬ M.cutDisc.IsEnd c) (b : Bool) (k : ZMod 4) :
    ((D.resolve c b).rotPerm * (D.resolve c b).edgePerm).SameCycle
        ((M.cutDisc.resolve hc b).outerEnd k) ((M.cutDisc.resolve hc b).innerEnd (k + 1)) ∨
      ¬(D.resolve c b).pieceSetoid ((M.cutDisc.resolve hc b).innerEnd k).1
        ((M.cutDisc.resolve hc b).innerEnd (k + 1)).1 := by
  refine or_iff_not_imp_right.2 fun h => ?_
  rw [not_not] at h
  have adj : (D.resolve c b).pieceSetoid ((M.cutDisc.resolve hc b).outerEnd k).1
      ((M.cutDisc.resolve hc b).innerEnd k).1 :=
    Relation.ReflTransGen.single ⟨((M.cutDisc.resolve hc b).outerEnd k).2,
      congrArg Prod.fst ((M.cutDisc.resolve hc b).edge_outerEnd k)⟩
  have hD := pieceSetoid_skip_of_resolve h
  simp only [CutDisc.keptDart, skip_unskip] at hD
  refine sameCycle_resolve_of_pieceSetoid ?_ (Setoid.trans' _ adj h)
  simp only [CutDisc.resolveDart_keptDart]
  exact (M.sameFace k).resolve_right fun hn => hn hD

/-- The same in the turned smoothing. -/
theorem sameFace_dart_resolve (hc : ¬ M.cutDisc.IsEnd c) (b : Bool) (k : ZMod 4) :
    ((D'.resolve (M.crossing c) b).rotPerm * (D'.resolve (M.crossing c) b).edgePerm).SameCycle
        (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd k))
        (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).innerEnd (M.perm (k + 1)))) ∨
      ¬(D'.resolve (M.crossing c) b).pieceSetoid
        (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd k)).1
        (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd (k + 1))).1 := by
  refine or_iff_not_imp_right.2 fun h => ?_
  rw [not_not] at h
  have hD := pieceSetoid_skip_of_resolve h
  have e : ∀ x, skip (M.crossing c) (M.resolveDartEquiv c b x).1 =
      (M.dart (D.resolveDart c b x)).1 :=
    fun x => congrArg Prod.fst (M.resolveDart_resolveDartEquiv c b x)
  rw [e, e] at hD
  simp only [CutDisc.resolveDart_keptDart] at hD
  have adj : (D'.resolve (M.crossing c) b).pieceSetoid
      (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd (k + 1))).1
      (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).innerEnd (M.perm (k + 1)))).1 := by
    refine Relation.ReflTransGen.single
      ⟨(M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd (k + 1))).2, ?_⟩
    refine skip_injective (M.crossing c) ?_
    have e' := congrArg Prod.fst (D'.resolveDart_edge (M.crossing c) b
      (M.resolveDartEquiv c b ((M.cutDisc.resolve hc b).outerEnd (k + 1))))
    rw [M.resolveDart_resolveDartEquiv, CutDisc.resolveDart_keptDart] at e'
    refine e'.trans ?_
    rw [e, CutDisc.resolveDart_keptDart]
    have h1 : D'.edge (M.dart (M.outerEnd (k + 1))) = M.dart (M.innerEnd (M.perm (k + 1))) := by
      have := M.edge_dart_innerEnd (M.perm (k + 1))
      rw [M.perm_perm] at this
      rw [← this, D'.edge_edge]
    rw [D'.resolveEdge_of_ne _ b _ (fun he => hc ⟨k + 1, Or.inr
        (M.crossing.injective ((M.dart_fst _).symm.trans he))⟩)
      (by rw [h1, M.dart_fst]; exact fun he => hc ⟨M.perm (k + 1), Or.inl
        (M.crossing.injective he)⟩), h1]
  refine sameCycle_resolve_of_pieceSetoid ?_ (Setoid.trans' _ h adj)
  simp only [M.resolveDart_resolveDartEquiv, CutDisc.resolveDart_keptDart]
  exact (M.sameFace_dart k).resolve_right fun hn => hn hD

/-- **A smoothing away from the ends keeps a turn of the disc.** -/
@[reducible]
def resolve (hc : ¬ M.cutDisc.IsEnd c) (b : Bool) :
    DiscMutation (D.resolve c b) (D'.resolve (M.crossing c) b) where
  crossing := M.resolveCrossing c b
  dart := M.resolveDartEquiv c b
  inside x := M.inside (skip c x)
  innerEnd := (M.cutDisc.resolve hc b).innerEnd
  outerEnd := (M.cutDisc.resolve hc b).outerEnd
  perm := M.perm
  reverses := M.reverses
  axis := M.axis
  dart_fst x := skip_injective (M.crossing c) <|
    ((congrArg Prod.fst (M.resolveDart_resolveDartEquiv c b x)).trans (M.dart_fst _)).trans
      (skip_skipEquiv M.crossing c x.1).symm
  dart_rot x := D'.resolveDart_injective (M.crossing c) b <| by
    rw [M.resolveDart_resolveDartEquiv]
    show M.dart (D.rot (D.resolveDart c b x)) = _
    rw [M.dart_rot]
    have e := M.resolveDart_resolveDartEquiv c b x
    split_ifs with h1 h2 <;> rw [← e] <;> first | rfl | (exfalso; simp_all [resolveDart])
  isOver_dart x := by
    show D'.isOver (D'.resolveDart (M.crossing c) b (M.resolveDartEquiv c b x)) = _
    rw [M.resolveDart_resolveDartEquiv, M.isOver_dart]
    rfl
  innerEnd_injective := (M.cutDisc.resolve hc b).innerEnd_injective
  inside_innerEnd := (M.cutDisc.resolve hc b).inside_innerEnd
  inside_outerEnd := (M.cutDisc.resolve hc b).inside_outerEnd
  edge_innerEnd := (M.cutDisc.resolve hc b).edge_innerEnd
  edge_crossing := (M.cutDisc.resolve hc b).edge_crossing
  edge_dart_innerEnd k := D'.resolveDart_injective (M.crossing c) b <| by
    rw [D'.resolveDart_edge, M.resolveDart_resolveDartEquiv, M.resolveDart_resolveDartEquiv,
      CutDisc.resolveDart_keptDart, CutDisc.resolveDart_keptDart]
    have h1 : (M.dart (M.innerEnd k)).1 ≠ M.crossing c := fun e =>
      hc ⟨k, Or.inl (M.crossing.injective ((M.dart_fst _).symm.trans e))⟩
    rw [D'.resolveEdge_of_ne _ b _ h1 (by
      rw [M.edge_dart_innerEnd, M.dart_fst]
      exact fun e => hc ⟨M.perm k, Or.inr (M.crossing.injective e)⟩), M.edge_dart_innerEnd]
  edge_dart x hx := D'.resolveDart_injective (M.crossing c) b <| by
    rw [D'.resolveDart_edge, M.resolveDart_resolveDartEquiv, M.resolveDart_resolveDartEquiv,
      D.resolveDart_edge]
    refine M.resolveEdge_dart hc b (D.resolveDart_fst_ne c b x) fun k => ⟨fun e => ?_, fun e => ?_⟩
    all_goals
      have e1 := congrArg (fun y : D.Dart => M.inside y.1) (D.resolveDart_edge c b x)
      have hx' : M.inside (D.resolveDart c b ((D.resolve c b).edge x)).1 =
          M.inside (D.resolveDart c b x).1 := hx
    · rw [e, M.cutDisc.resolveEdge_innerEnd hc] at e1
      rw [hx', e] at e1
      rw [M.inside_innerEnd, M.inside_outerEnd] at e1
      exact absurd e1 (by decide)
    · rw [e] at e1 hx'
      rw [D.resolveEdge_of_ne c b _ (fun e => hc ⟨k, Or.inr e⟩)
        (by rw [M.cutDisc.edge_outerEnd]; exact fun e => hc ⟨k, Or.inl e⟩),
        M.cutDisc.edge_outerEnd] at e1
      rw [hx', M.inside_innerEnd, M.inside_outerEnd] at e1
      exact absurd e1 (by decide)
  exists_colouring := by
    obtain ⟨χ, h1, h2, h3⟩ := M.exists_colouring
    have hr : ∀ d, χ (D.rot d) = χ (D.edge d) := fun d => by
      rw [colour_rot h1 h2, h2]
    have key : ∀ d : D.Dart, d.1 ≠ c → χ (D.resolveEdge c b d) = !χ d := by
      intro d hd
      unfold resolveEdge
      rw [if_neg hd]
      split_ifs
      · exact h2 d
      · rw [h2, colour_smooth h1 h2, h2, Bool.not_not]
      · rw [h2, colour_smooth h1 h2, h2, colour_smooth h1 h2, h2, Bool.not_not, Bool.not_not]
    refine ⟨fun x => χ (D.resolveDart c b x), fun x => ?_, fun x => ?_, fun k => ?_⟩
    · show χ (D.rot (D.resolveDart c b ((D.resolve c b).edge x))) = _
      rw [hr, h2, D.resolveDart_edge, key _ (D.resolveDart_fst_ne c b x), Bool.not_not]
    · show χ (D.resolveDart c b ((D.resolve c b).edge x)) = _
      rw [D.resolveDart_edge, key _ (D.resolveDart_fst_ne c b x)]
    · simp only [CutDisc.resolveDart_keptDart]
      exact h3 k
  sameFace k := M.sameFace_resolve hc b k
  sameFace_dart k := M.sameFace_dart_resolve hc b k
  loops_eq := by
    show D'.loops + D'.resolveLoops (M.crossing c) b = D.loops + D.resolveLoops c b
    rw [M.resolveLoops_dart hc, M.loops_eq]

end DiscMutation

end PD

end Diagram

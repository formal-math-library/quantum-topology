import Canon.Published3.Khovanov.BigonMap

/-!
# The directions of a diagram without its bigon

The chain map of the second Reidemeister move uses directions of the diagram without the two
crossings of the move.  They come from the directions of the larger diagram.  Where the two sides of
the bigon are directed oppositely, the directions along the sides are reversed.

## Main results

* `Published3.Links.BigonDirections.exists_orientation`: the other crossings keep their signs.
-/

namespace Published3.Links.BigonDirections

open Diagram Diagram.PD

/-- Directions that change along the arcs of a code and along a smoothing change along the arcs of
the smoothed code. -/
theorem flip_edge_resolve {P : PD} {c : P.Crossing} {b : Bool} {f : P.Dart → Bool}
    (he : ∀ d, f (P.edge d) = !f d) (hs : ∀ i, f (P.smooth (fun _ => b) (c, i)) = !f (c, i))
    (x : (P.resolve c b).Dart) :
    f (P.resolveDart c b ((P.resolve c b).edge x)) = !f (P.resolveDart c b x) := by
  have hx : P.resolveDart c b ((P.resolve c b).edge x) =
      P.resolveEdge c b (P.resolveDart c b x) :=
    Prod.ext (PD.skip_unskip _ _ (P.resolveEdge_fst_ne c b _ (skip_ne c x.1))) rfl
  have hs' : ∀ d : P.Dart, d.1 = c → f (P.smooth (fun _ => b) d) = !f d := by
    rintro ⟨_, i⟩ rfl
    exact hs i
  rw [hx, resolveEdge]
  split_ifs with h1 h2 h3
  · exact hs' _ h1
  · exact he _
  · rw [he, hs' _ (not_not.1 h2), he, Bool.not_not]
  · rw [he, hs' _ (not_not.1 h3), he, hs' _ (not_not.1 h2), he, Bool.not_not, Bool.not_not]

/-- Directions at a crossing, reversed at the sides of a corner if these are not parallel, change
along the smoothing that cuts the corner off. -/
theorem flip_smooth_corner {P : PD} {d : P.Dart} {b : Bool} (hd : P.isOver d = !b)
    {g f : P.Dart → Bool} (hg : ∀ x, g (P.opp x) = !g x)
    (hf : ∀ i, f (d.1, i) = if (i = d.2 ∨ i = d.2 + 1) ∧ g d ≠ g (P.rot d) then !g (d.1, i)
      else g (d.1, i)) (i : ZMod 4) :
    f (P.smooth (fun _ => b) (d.1, i)) = !f (d.1, i) := by
  obtain ⟨c, j⟩ := d
  have key : ∀ (x y v : Bool) (b : Bool) (j i : ZMod 4), (decide (j = 1 ∨ j = 3) == v) = !b →
      ∀ G : ZMod 4 → Bool, G = (fun k => if k = 0 then x else if k = 1 then y else
        if k = 2 then !x else !y) →
      ∀ F : ZMod 4 → Bool, F = (fun i => if (i = j ∨ i = j + 1) ∧ G j ≠ G (j + 1) then !G i
        else G i) →
      F (if (decide (i = 1 ∨ i = 3) == v) = b then i + 1 else i - 1) = !F i := by
    intro x y v b j i h G hG F hF
    subst hG hF
    revert x y v b j i
    decide
  have hsm : P.smooth (fun _ => b) (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == P.oddOver c) = b then i + 1 else i - 1) := by
    unfold smooth
    rw [P.isOver_eq]
    split_ifs <;> rfl
  rw [hsm]
  rw [P.isOver_eq] at hd
  refine key (g (c, 0)) (g (c, 1)) (P.oddOver c) b j i hd (fun k => g (c, k)) (funext fun k => ?_)
    (fun k => f (c, k)) (funext hf)
  have h2 : g (c, 2) = !g (c, 0) := hg (c, 0)
  have h3 : g (c, 3) = !g (c, 1) := hg (c, 1)
  have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases h4 k with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact h2
  · exact h3

variable {P : PD} {a b : P.Dart} {a' : (P.resolve b.1 true).Crossing}

/-- **Directions without the bigon.**  The diagram in which the two crossings of a second
Reidemeister move are undone has directions for which every other crossing keeps its sign. -/
theorem exists_orientation (h : Published3.Khovanov.IsBigon P a b a') (o : P.Orientation) :
    ∃ o' : ((P.resolve b.1 true).resolve a' false).Orientation, ∀ k,
      ((P.resolve b.1 true).resolve a' false).sign o' k =
        P.sign o (PD.skip b.1 (PD.skip a' k)) := by
  classical
  have hab : a.1 ≠ b.1 := fun e => by
    have := congrArg Fin.val e
    rw [h.val_left, h.val_right] at this
    exact one_ne_zero this
  have ha' : PD.skip b.1 a' = a.1 := Fin.ext ((PD.skip_val b.1 a').trans (by
    rw [h.val_right, if_neg (Nat.not_lt_zero _), h.val_left]
    exact congrArg (· + 1) h.val_resolve))
  -- the directions, reversed along the bigon if its sides are not parallel
  let f : P.Dart → Bool := fun d => if (d = a ∨ d = P.rot a ∨ d = b ∨ d = P.rot b) ∧
    o.out a ≠ o.out (P.rot a) then !o.out d else o.out d
  have hrb : P.edge b = P.rot a := by rw [← h.edge_rot_left, P.edge_edge]
  have hra : P.edge a = P.rot b := by rw [← h.edge_rot_right, P.edge_edge]
  have he : ∀ d, f (P.edge d) = !f d := fun d => by
    have hin : (P.edge d = a ∨ P.edge d = P.rot a ∨ P.edge d = b ∨ P.edge d = P.rot b) ↔
        (d = a ∨ d = P.rot a ∨ d = b ∨ d = P.rot b) := by
      have hflip : ∀ x y : P.Dart, P.edge x = y ↔ x = P.edge y := fun x y =>
        ⟨fun e => by rw [← e, P.edge_edge], fun e => by rw [e, P.edge_edge]⟩
      rw [hflip, hflip, hflip, hflip, hrb, hra, h.edge_rot_left, h.edge_rot_right]
      tauto
    simp only [f, hin, o.out_edge]
    split_ifs <;> rfl
  have hfa : ∀ i, f (a.1, i) = if (i = a.2 ∨ i = a.2 + 1) ∧ o.out a ≠ o.out (P.rot a) then
      !o.out (a.1, i) else o.out (a.1, i) := fun i => by
    refine if_congr (and_congr_left' ?_) rfl rfl
    have h1 : (a.1, i) = a ↔ i = a.2 := ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩
    have h2 : (a.1, i) = P.rot a ↔ i = a.2 + 1 :=
      ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩
    have h3 : (a.1, i) ≠ b := fun e => hab (congrArg Prod.fst e :)
    have h4 : (a.1, i) ≠ P.rot b := fun e => hab (congrArg Prod.fst e :)
    tauto
  have hfb : ∀ i, f (b.1, i) = if (i = b.2 ∨ i = b.2 + 1) ∧ o.out b ≠ o.out (P.rot b) then
      !o.out (b.1, i) else o.out (b.1, i) := fun i => by
    have h1 : (b.1, i) = b ↔ i = b.2 := ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩
    have h2 : (b.1, i) = P.rot b ↔ i = b.2 + 1 :=
      ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext rfl e⟩
    have h3 : (b.1, i) ≠ a := fun e => hab (congrArg Prod.fst e :).symm
    have h4 : (b.1, i) ≠ P.rot a := fun e => hab (congrArg Prod.fst e :).symm
    have h5 : o.out a ≠ o.out (P.rot a) ↔ o.out b ≠ o.out (P.rot b) := by
      rw [← hra, ← hrb, o.out_edge, o.out_edge]
      cases o.out a <;> cases o.out b <;> simp
    refine if_congr (and_congr ?_ h5) rfl rfl
    tauto
  -- the directions on the code with one crossing smoothed, and with both smoothed
  have h1 := flip_edge_resolve he (flip_smooth_corner (b := true) h.isOver_right o.out_opp hfb)
  have h2 : ∀ i, f (P.resolveDart b.1 true ((P.resolve b.1 true).smooth (fun _ => false) (a', i))) =
      !f (P.resolveDart b.1 true (a', i)) := fun i => by
    have hs := flip_smooth_corner (b := false) h.isOver_left o.out_opp hfa i
    rw [← ha'] at hs
    exact Eq.trans (congrArg f (apply_ite (P.resolveDart b.1 true) _ _ _)) hs
  have h3 := flip_edge_resolve (f := fun x => f (P.resolveDart b.1 true x)) h1 h2
  have hf : ∀ (k : ((P.resolve b.1 true).resolve a' false).Crossing) (i : ZMod 4),
      f (PD.skip b.1 (PD.skip a' k), i) = o.out (PD.skip b.1 (PD.skip a' k), i) := fun k i => by
    have hb : PD.skip b.1 (PD.skip a' k) ≠ b.1 := PD.skip_ne _ _
    have ha : PD.skip b.1 (PD.skip a' k) ≠ a.1 := fun e =>
      PD.skip_ne a' k (PD.skip_injective b.1 (e.trans ha'.symm))
    refine if_neg fun e => ?_
    rcases e.1 with e | e | e | e
    exacts [ha (congrArg Prod.fst e :), ha (congrArg Prod.fst e :), hb (congrArg Prod.fst e :),
      hb (congrArg Prod.fst e :)]
  refine ⟨⟨fun x => f (P.resolveDart b.1 true ((P.resolve b.1 true).resolveDart a' false x)), h3,
    fun x => ?_, fun _ => true⟩, fun k => ?_⟩
  · exact (hf x.1 (x.2 + 2)).trans ((o.out_opp _).trans (congrArg (!·) (hf x.1 x.2).symm))
  · exact if_congr (iff_of_eq (congrArg (fun v => (v != P.oddOver _) = true)
      (congrArg₂ (· == ·) (hf k 0) (hf k 1)))) rfl rfl

end Published3.Links.BigonDirections

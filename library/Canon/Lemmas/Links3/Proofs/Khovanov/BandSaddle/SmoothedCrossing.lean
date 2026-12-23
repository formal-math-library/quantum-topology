import Canon.Lemmas.Links3.Proofs.Diagram.SaddleMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.BandSaddle.Chains

/-!
# A band in place of a crossing

An official saddle passes from one smoothing of a crossing to the other one, with the same
directions of the strands away from the crossing.  This file gives the band along which it is a
saddle of the proofs: between two edges if all four strands at the crossing lead away from it, at a
curl if one arc returns to the crossing, and at one or two circles if the crossing is that of a
figure eight.

## Main result

* `Published3.Links.SmoothedCrossing.exists_isBand`: every crossing is a band.
-/

open Diagram Diagram.PD

namespace Published3.Links.SmoothedCrossing

section Code

variable {P : PD} {o : P.Orientation} (h : ∀ k, P.underInPos o k = 0)

include h

/-- If the lower strands run into the crossings at the places `0`, the slots are the places. -/
theorem slotDart_eq (x : Fin P.numCrossings × Fin 4) : P.slotDart o x = x :=
  Prod.ext rfl ((congrArg (· + (ZMod.finEquiv 4) x.2) (h x.1)).trans (zero_add _))

/-- The edges of the code of the proofs are then the arcs. -/
theorem edge_eq (x : Fin P.numCrossings × Fin 4) : (P.toLinkDiagram o).edge x = P.edge x :=
  (slotDart_eq h _).symm.trans
    ((P.slotDart_toLinkDiagram_edge o x).trans (congrArg P.edge (slotDart_eq h x)))

/-- The over strands are then on the odd slots. -/
theorem isOver_eq (d : P.Dart) : P.isOver d = decide (d.2 = 1 ∨ d.2 = 3) :=
  (congrArg P.isOver (slotDart_eq h d)).symm.trans (P.isOver_slotDart o d)

/-- The diagram is then read as the code of the proofs. -/
def reading : CodeReading P (P.toLinkDiagram o).toUnorientedDiagram :=
  ⟨Equiv.refl _, Equiv.refl _, edge_eq h, isOver_eq h⟩

end Code

variable {Q : PD} {c : Q.Crossing}

/-- The places that the smoothing of a crossing joins. -/
theorem smooth_eq (s : Q.State) (c : Q.Crossing) (i : ZMod 4) : Q.smooth s (c, i) =
    (c, if (decide (i = 1 ∨ i = 3) == Q.oddOver c) = s c then i + 1 else i - 1) := by
  rw [smooth, Q.isOver_eq, apply_ite (Prod.mk c)]

/-- If an arc joins neighbouring darts of a crossing, then one of the smoothings closes up every arc
that returns to the crossing. -/
theorem edge_eq_smooth {i : ZMod 4} (hi : Q.edge (c, i) = Q.rot (c, i)) {j : ZMod 4}
    (hj : (Q.edge (c, j)).1 = c) :
    Q.edge (c, j) = Q.smooth (fun _ => Q.isOver (c, i)) (c, j) := by
  have hi' : Q.edge (c, i + 1) = (c, i) := (congrArg Q.edge hi.symm).trans (Q.edge_edge _)
  have hσ : Q.smooth (fun _ => Q.isOver (c, i)) (c, j) =
      (c, if (decide (j = 1 ∨ j = 3) == decide (i = 1 ∨ i = 3)) then j + 1 else j - 1) := by
    have key : ∀ a b o : Bool, ((a == o) = (b == o)) ↔ (a == b) = true := by decide
    rw [smooth_eq, Q.isOver_eq]
    exact congrArg _ (if_congr (key _ _ _) rfl rfl)
  have key : ∀ i j : ZMod 4,
      (j + 1 = i → i + 1 ≠ j) ∧ (j - 1 = i + 1 → i ≠ j) ∧
      ((decide (j = 1 ∨ j = 3) == decide (i = 1 ∨ i = 3)) = true ∨ j + 1 = i ∨ j = i + 1) ∧
      ((decide (j = 1 ∨ j = 3) == decide (i = 1 ∨ i = 3)) = false ∨ j - 1 = i + 1 ∨ j = i) := by
    decide
  obtain ⟨k₁, k₂, k₃, k₄⟩ := key i j
  rcases SaddleMoves.edge_eq_of_fst_eq hj with h | h
  · rw [hσ, h]
    rcases k₃ with k | k | k
    · rw [if_pos k]
    · rw [k] at h
      exact (k₁ k (congrArg Prod.snd
        (hi.symm.trans ((congrArg Q.edge h.symm).trans (Q.edge_edge _))))).elim
    · rw [k, hi'] at h
      exact absurd (congrArg Prod.snd h) ((by decide : ∀ i : ZMod 4, i ≠ i + 1 + 1) i)
  · rw [hσ, h]
    rcases k₄ with k | k | k
    · rw [if_neg (by rw [k]; exact Bool.false_ne_true)]
    · rw [k] at h
      exact (k₂ k (congrArg Prod.snd
        (hi'.symm.trans ((congrArg Q.edge h.symm).trans (Q.edge_edge _))))).elim
    · rw [k, hi] at h
      exact absurd (congrArg Prod.snd h) ((by decide : ∀ i : ZMod 4, i + 1 ≠ i - 1) i)

/-- The circles through the darts `0` and `2` of a crossing are those through any two opposite
darts. -/
theorem apply_dartCircle {α : Type*} {s : Q.State} (F : Q.Circle s → α) {i : ZMod 4} {a b : α}
    (ha : F (Q.dartCircle s (c, i)) = a) (hb : F (Q.dartCircle s (c, i + 2)) = b) :
    (F (Q.dartCircle s (c, 0)) = a ∧ F (Q.dartCircle s (c, 2)) = b) ∨
      (F (Q.dartCircle s (c, 0)) = b ∧ F (Q.dartCircle s (c, 2)) = a) := by
  subst ha hb
  have hm := fun i => congrArg F (Q.dartCircle_smooth s (c, i)).symm
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · rcases Q.smooth_zero_two s c with ⟨h₀, h₂⟩ | ⟨h₀, h₂⟩
    · exact .inl ⟨h₀ ▸ hm 0, h₂ ▸ hm 2⟩
    · exact .inr ⟨h₀ ▸ hm 0, h₂ ▸ hm 2⟩
  · exact .inr ⟨rfl, rfl⟩
  · rcases Q.smooth_zero_two s c with ⟨h₀, h₂⟩ | ⟨h₀, h₂⟩
    · exact .inr ⟨h₀ ▸ hm 0, h₂ ▸ hm 2⟩
    · exact .inl ⟨h₀ ▸ hm 0, h₂ ▸ hm 2⟩

/-- If one smoothing closes up an arc at a crossing, then the other one joins the four darts of the
crossing to one circle. -/
theorem dartCircle_add_two {s : Q.State} {e : Bool} (he : s c = !e) {k : ZMod 4}
    (h : Q.edge (c, k + 2) = Q.smooth (fun _ => e) (c, k + 2)) :
    Q.dartCircle s (c, k + 2) = Q.dartCircle s (c, k) := by
  let f : Bool → Bool → ZMod 4 → ZMod 4 := fun o t i =>
    if (decide (i = 1 ∨ i = 3) == o) = t then i + 1 else i - 1
  have hσ : Q.smooth s (Q.smooth (fun _ => e) (c, k + 2)) = (c, k) := by
    rw [smooth_eq, smooth_eq, he]
    exact congrArg _ ((by decide : ∀ o e k, f o (!e) (f o e (k + 2)) = k) _ _ _)
  rw [← hσ, Q.dartCircle_smooth, ← h, Q.dartCircle_edge]

section Through

variable {b : Bool} {V : Canon.UnorientedDiagram} (ρ : CodeReading (Q.resolve c b) V)
  {s : Q.State} (hs : s c = b)

/-- The circle through an end of the crossing whose arc leads away from it. -/
theorem throughEquiv_of_edge_eq {k : ZMod 4} {x : (Q.resolve c b).Dart}
    (h : Q.resolveDart c b x = Q.edge (c, k)) :
    ρ.throughEquiv hs (Q.dartCircle s (c, k)) = V.circleThrough _ (ρ.slot x) := by
  rw [← Q.dartCircle_edge, ← h]
  exact ρ.throughEquiv_resolveDart hs x

/-- The only arc that returns to the crossing closes up to the last circle. -/
theorem throughEquiv_of_closed {k : ZMod 4} (hk : k = 0 ∨ k = 2) (h : (Q.edge (c, k)).1 ≠ c)
    (h' : Q.edge (c, k + 2) = Q.smooth (fun _ => b) (c, k + 2)) {l : Fin (Q.resolve c b).loops}
    (hl : (l : ℕ) = Q.loops) :
    ρ.throughEquiv hs (Q.dartCircle s (c, k + 2)) = .inr (ρ.loop l) := by
  refine Eq.trans (congrArg (ρ.throughEquiv hs) ?_) (ρ.throughEquiv_closed hs l hl.not_lt)
  rcases hk with rfl | rfl
  · exact (if_neg fun H => h ((congrArg Prod.fst H.2).trans (Q.smooth_fst _ _))).symm
  · exact (if_pos ⟨hl, h'⟩).symm

end Through

section Band

variable {o₀ : (Q.resolve c false).Orientation}
  (h₀ : ∀ k, (Q.resolve c false).underInPos o₀ k = 0)

/-- The passage from the first smoothing to the second one is the saddle along the band `b`. -/
def IsBand (b : ((Q.resolve c false).toLinkDiagram o₀).SaddleBand) : Prop :=
  ∃ ρ₁ : CodeReading (Q.resolve c true)
    (((Q.resolve c false).toLinkDiagram o₀).saddle b).toUnorientedDiagram,
    IsBandCrossing b c (reading h₀) ρ₁

/-- The second smoothing, read as the diagram after the saddle. -/
def saddleReading (b : ((Q.resolve c false).toLinkDiagram o₀).SaddleBand)
    (he : ∀ x : Fin (Q.numCrossings - 1) × Fin 4,
      (((Q.resolve c false).toLinkDiagram o₀).saddle b).edge x = (Q.resolve c true).edge x)
    (hl : (Q.resolve c true).loops = b.numFreeCircles) :
    CodeReading (Q.resolve c true)
      (((Q.resolve c false).toLinkDiagram o₀).saddle b).toUnorientedDiagram :=
  ⟨Equiv.refl _, finCongr hl, he, fun d => (isOver_eq (P := Q.resolve c false) h₀ d :)⟩

/-- **Four strands that lead away from the crossing** are joined by a band between two edges. -/
theorem exists_isBand_of_forall_ne (h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c)
    {o₁ : (Q.resolve c true).Orientation} (ho : o₁.out = o₀.out) : ∃ b, IsBand h₀ b := by
  have h₁ : ∀ k, (Q.resolve c true).underInPos o₁ k = 0 := fun k => by
    refine Eq.trans ?_ (h₀ k)
    exact congrArg₂ (fun u v => bif Q.oddOver (skip c k) then (bif u then (2 : ZMod 4) else 0) else
      (bif v then 3 else 1)) (congrFun ho (k, 0)) (congrFun ho (k, 1))
  obtain ⟨i, x, u, hx, hu, ne, hf, hxi, hui, he⟩ := SaddleMoves.exists_betweenEdges h ho
  replace hxi := (congrArg (Q.resolveDart c false) (slotDart_eq h₀ x)).symm.trans hxi
  replace hui := (congrArg (Q.resolveDart c false) (slotDart_eq h₀ u)).symm.trans hui
  let ρ₁ := saddleReading h₀ (.betweenEdges x u hx hu ne hf)
    (fun z => (he z).trans (edge_eq h₁ z)) (congrArg (Q.loops + ·)
      ((SaddleMoves.resolveLoops_of_forall_ne h true).trans
        (SaddleMoves.resolveLoops_of_forall_ne h false).symm))
  exact ⟨_, ρ₁, fun _ => rfl, fun l => rfl,
    fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq (reading h₀) hs hxi)
      (throughEquiv_of_edge_eq (reading h₀) hs hui),
    fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq ρ₁ hs hxi)
      (throughEquiv_of_edge_eq ρ₁ hs hui)⟩

variable {e : Bool} (hcl : ∀ j, (Q.edge (c, j)).1 = c →
    Q.edge (c, j) = Q.smooth (fun _ => e) (c, j))
  (hloops : Q.resolveLoops c e = Q.resolveLoops c (!e) + 1)
  (hedge : ∀ x : Fin (Q.numCrossings - 1) × Fin 4,
    ((Q.resolve c false).toLinkDiagram o₀).edge x = (Q.resolve c true).edge x)

include hcl

/-- The circles that close up in the smoothing that closes up every arc that returns. -/
theorem resolveLoops_eq : Q.resolveLoops c e =
    (if (Q.edge (c, 0)).1 = c then 1 else 0) + if (Q.edge (c, 2)).1 = c then 1 else 0 := by
  have h' : ∀ j, Q.edge (c, j) = Q.smooth (fun _ => e) (c, j) ↔ (Q.edge (c, j)).1 = c := fun j =>
    ⟨fun hj => hj ▸ Q.smooth_fst _ _, hcl j⟩
  rw [resolveLoops, if_congr (h' 0) rfl rfl, if_congr (h' 2) rfl rfl]
  exact (congrArg (_ + ·) (if_neg (c := _ ∧ _ ∧ _ ≠ _) fun H => H.2.2 (hcl 0 H.1))).trans
    (add_zero _)

include hloops hedge

/-- **A curl** is a band between an edge and a circle, or from an edge to itself. -/
theorem exists_isBand_curl {k : ZMod 4} (hk : k = 0 ∨ k = 2) (ha : (Q.edge (c, k)).1 ≠ c)
    (hr : (Q.edge (c, k + 2)).1 = c) : ∃ b, IsBand h₀ b := by
  obtain ⟨y, hy⟩ := Q.exists_resolveDart_eq c false ha
  have hcount : Q.resolveLoops c e = 1 := by
    rw [resolveLoops_eq hcl]
    rcases hk with rfl | rfl
    · exact congrArg₂ (· + ·) (if_neg ha) (if_pos hr)
    · exact congrArg₂ (· + ·) (if_pos hr) (if_neg ha)
  have hcount' : Q.resolveLoops c (!e) = 0 := Nat.succ.inj (hloops.symm.trans hcount)
  have hlt : Q.loops < Q.loops + Q.resolveLoops c e := Nat.lt_add_of_pos_right (hcount ▸ one_pos)
  have one : ∀ {V : Canon.UnorientedDiagram} (ρ : CodeReading (Q.resolve c !e) V) {s : Q.State}
      (hs : s c = !e), ρ.throughEquiv hs (Q.dartCircle s (c, k + 2)) =
        V.circleThrough _ (ρ.slot y) := fun ρ s hs =>
    (congrArg _ (dartCircle_add_two hs (hcl _ hr))).trans (throughEquiv_of_edge_eq ρ hs hy)
  cases e
  · let ρ₁ := saddleReading h₀ (.edgeCircle y ⟨Q.loops, hlt⟩) hedge
      (congrArg (Q.loops + · - 1) hloops.symm)
    exact ⟨_, ρ₁, fun _ => rfl,
      fun j => (dif_neg (fun h => j.2.ne (congrArg Fin.val h))).trans
        (congrArg Sum.inr (Fin.ext (if_pos j.2))),
      fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq (reading h₀) hs hy)
        (throughEquiv_of_closed (reading h₀) hs hk ha (hcl _ hr) rfl),
      fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq ρ₁ hs hy) (one ρ₁ hs)⟩
  · let ρ₁ := saddleReading h₀ (.onEdge y) hedge (congrArg (Q.loops + ·) hloops)
    exact ⟨_, ρ₁, fun _ => rfl, fun l => congrArg Sum.inr (Fin.ext rfl),
      fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq (reading h₀) hs hy)
        (one (reading h₀) hs),
      fun s hs => apply_dartCircle _ (throughEquiv_of_edge_eq ρ₁ hs hy)
        ((throughEquiv_of_closed ρ₁ hs hk ha (hcl _ hr) (l := ⟨Q.loops, hlt⟩) rfl).trans
          (congrArg Sum.inr (Fin.ext (congrArg (Q.loops + ·) hcount'.symm))))⟩

/-- **A figure eight** is a band between two circles, or from a circle to itself. -/
theorem exists_isBand_figureEight (r₀ : (Q.edge (c, 0)).1 = c) (r₂ : (Q.edge (c, 2)).1 = c) :
    ∃ b, IsBand h₀ b := by
  have hcount : Q.resolveLoops c e = 2 :=
    (resolveLoops_eq hcl).trans (congrArg₂ (· + ·) (if_pos r₀) (if_pos r₂))
  have hcount' : Q.resolveLoops c (!e) = 1 := Nat.succ.inj (hloops.symm.trans hcount)
  have two : ∀ {V : Canon.UnorientedDiagram} (ρ : CodeReading (Q.resolve c e) V) {s : Q.State}
      (hs : s c = e) {l l' : Fin (Q.resolve c e).loops}, (l : ℕ) = Q.loops →
        (l' : ℕ) = Q.loops + 1 →
      ρ.throughEquiv hs (Q.dartCircle s (c, 0)) = .inr (ρ.loop l) ∧
        ρ.throughEquiv hs (Q.dartCircle s (c, 2)) = .inr (ρ.loop l') :=
    fun ρ s hs l l' hl hl' =>
      ⟨(congrArg _ (if_pos ⟨hl, hcl 0 r₀⟩).symm).trans (ρ.throughEquiv_closed hs l hl.not_lt),
        (congrArg _ (if_neg fun H => by omega).symm).trans
          (ρ.throughEquiv_closed hs l' (by omega))⟩
  have one : ∀ {V : Canon.UnorientedDiagram} (ρ : CodeReading (Q.resolve c !e) V) {s : Q.State}
      (hs : s c = !e) {l : Fin (Q.resolve c !e).loops}, (l : ℕ) = Q.loops →
      ρ.throughEquiv hs (Q.dartCircle s (c, 0)) = .inr (ρ.loop l) ∧
        ρ.throughEquiv hs (Q.dartCircle s (c, 2)) = .inr (ρ.loop l) := by
    intro V ρ s hs l hl
    have hc : Q.dartCircle s (c, 0) = Q.dartCircle s (c, 2) :=
      dartCircle_add_two (k := 2) hs (hcl 0 r₀)
    have h := ρ.throughEquiv_closed hs l hl.not_lt
    rw [hc, ite_self] at h
    exact ⟨(congrArg _ hc).trans h, h⟩
  have hlt : Q.loops < Q.loops + Q.resolveLoops c e := by omega
  have hlt' : Q.loops < Q.loops + Q.resolveLoops c !e := by omega
  have hlt₂ : Q.loops + 1 < Q.loops + Q.resolveLoops c e := by omega
  cases e
  · let j : Fin ((Q.resolve c false).toLinkDiagram o₀).numFreeCircles := ⟨Q.loops + 1, hlt₂⟩
    have ne : ⟨Q.loops, hlt⟩ ≠ j := fun h => (Nat.lt_succ_self _).ne (congrArg Fin.val h)
    let ρ₁ := saddleReading h₀ (.betweenCircles _ _ ne) hedge
      (congrArg (Q.loops + · - 1) hloops.symm)
    have h : ρ₁.loop ⟨Q.loops, hlt'⟩ = Canon.skipEquiv j ⟨_, ne⟩ :=
      Fin.ext (if_pos (Nat.lt_succ_self _)).symm
    refine ⟨_, ρ₁, fun _ => rfl, fun l => congrArg Sum.inr ((dif_neg fun h =>
        (l.2.trans (Nat.lt_succ_self _)).ne (congrArg Fin.val h)).trans
          (Fin.ext (if_pos (l.2.trans (Nat.lt_succ_self _))))),
      fun s hs => .inl (two (reading h₀) hs rfl rfl), fun s hs => .inl ?_⟩
    have h' := one ρ₁ hs (l := ⟨Q.loops, hlt'⟩) rfl
    rwa [h] at h'
  · let ρ₁ := saddleReading h₀ (.onCircle ⟨Q.loops, hlt'⟩) hedge (congrArg (Q.loops + ·) hloops)
    refine ⟨_, ρ₁, fun _ => rfl, fun l => congrArg Sum.inr (Fin.ext rfl),
      fun s hs => .inl (one (reading h₀) hs rfl), fun s hs => ?_⟩
    have h := two ρ₁ hs (l := ⟨Q.loops, hlt⟩) (l' := ⟨Q.loops + 1, hlt₂⟩) rfl rfl
    exact .inl ⟨h.1, h.2.trans (congrArg Sum.inr (Fin.ext (congrArg (Q.loops + ·) hcount'.symm)))⟩

omit hcl hloops hedge

/-- **A crossing is a band.**  If the two smoothings of a crossing have the same directions away
from it, then the passage from the one to the other is a saddle along a band. -/
theorem exists_isBand {o₁ : (Q.resolve c true).Orientation} (ho : o₁.out = o₀.out) :
    ∃ b, IsBand h₀ b := by
  by_cases h : ∀ d : Q.Dart, d.1 = c → (Q.edge d).1 ≠ c
  · exact exists_isBand_of_forall_ne h₀ h ho
  obtain ⟨i, hi⟩ := SaddleMoves.exists_curl h
  have hcl := fun j => edge_eq_smooth hi (j := j)
  have hloops : Q.resolveLoops c (Q.isOver (c, i)) = Q.resolveLoops c (!Q.isOver (c, i)) + 1 :=
    (Q.resolveLoops_of_curl hi).1.trans (congrArg (· + 1) (Q.resolveLoops_of_curl hi).2.symm)
  have hedge : ∀ x : Fin (Q.numCrossings - 1) × Fin 4,
      ((Q.resolve c false).toLinkDiagram o₀).edge x = (Q.resolve c true).edge x := fun x => by
    refine (edge_eq h₀ x).trans (Q.resolveDart_injective c false ?_)
    refine (Q.resolveDart_edge c false x).trans (Eq.trans ?_ (Q.resolveDart_edge c true x).symm)
    exact (Q.resolveEdge_eq_straightened_of_curl hi _ (Q.resolveDart_fst_ne c false x)).trans
      (Q.resolveEdge_eq_straightened_of_curl hi _ (Q.resolveDart_fst_ne c true x)).symm
  have hi' : Q.edge (c, i + 1) = (c, i) := (congrArg Q.edge hi.symm).trans (Q.edge_edge _)
  obtain ⟨k, hk, hr⟩ : ∃ k : ZMod 4, (k = 0 ∨ k = 2) ∧ (Q.edge (c, k + 2)).1 = c := by
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    exacts [⟨2, .inr rfl, congrArg Prod.fst hi⟩, ⟨0, .inl rfl, congrArg Prod.fst hi'⟩,
      ⟨0, .inl rfl, congrArg Prod.fst hi⟩, ⟨2, .inr rfl, congrArg Prod.fst hi'⟩]
  by_cases ha : (Q.edge (c, k)).1 = c
  · rcases hk with rfl | rfl
    exacts [exists_isBand_figureEight h₀ hcl hloops hedge ha hr,
      exists_isBand_figureEight h₀ hcl hloops hedge hr ha]
  · exact exists_isBand_curl h₀ hcl hloops hedge hk ha hr

end Band

end Published3.Links.SmoothedCrossing

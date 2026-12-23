import Canon.Lemmas.BarNatan.SubtangleCut
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso

/-!
# Codes of tangle diagrams with ends

In the proofs a tangle diagram is a code, `Canon.VirtualTangleDiagram`: an involution joins the
slots of the crossings and the numbered ends in pairs, the lower strand runs into every crossing at
the slot `0`, and every crossing has a sign. Officially an oriented tangle diagram in a based disk
is `BarNatan.OrientedTangleDiagram`, a wiring diagram with over strands, directions and the regions
of the disk. An official diagram has a code, the planar codes are the codes that occur, and the
signs of the crossings agree.

## Main definitions and results

* `wireCode`, `isPlanar_wireCode`: the code of a wiring diagram, planar exactly when the wiring
  diagram can be drawn in the disk.
* `tangleCode`, `exists_tangleCode_eq_iff`: the code of an oriented tangle diagram, and which codes
  occur.
* `isIso_tangleCode_iff`: two diagrams have isomorphic codes exactly when they differ by a
  relabelling and by the place of the pieces that are not joined to the rest.
* `sign_tangleCode`: the signs of the crossings agree.
-/

namespace Published2.Links.TangleCode

open BarNatan CombinatorialMapB

/-! ### Planarity -/

/-- The classes of the points under two permutations are the orbits of the group that these
generate. -/
theorem numClassesUnder_eq_numOrbits {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    Canon.numClassesUnder σ τ = numOrbits ({σ, τ} : Set (Equiv.Perm α)) := by
  have key : ∀ (ρ : Equiv.Perm α), (∀ z, Canon.generatedSetoid σ τ z (ρ z)) →
      ∀ {x y}, ρ.SameCycle x y → Canon.generatedSetoid σ τ x y := by
    rintro ρ h x _ ⟨i, rfl⟩
    have hpow : ∀ (m : ℕ) (z : α), Canon.generatedSetoid σ τ z ((ρ ^ m) z) := fun m z => by
      induction m with
      | zero => exact .refl _
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact .trans _ _ _ ih (h _)
    rcases i with m | m
    · exact hpow m x
    · have h1 := hpow (m + 1) ((ρ ^ Int.negSucc m) x)
      rw [← Equiv.Perm.mul_apply, zpow_negSucc, mul_inv_cancel, Equiv.Perm.one_apply] at h1
      exact .symm _ _ h1
  rw [Canon.numClassesUnder_eq_card_quotient σ.injective τ.injective, numOrbits_pair]
  have h : Canon.generatedSetoid σ τ =
      Equiv.Perm.SameCycle.setoid σ ⊔ Equiv.Perm.SameCycle.setoid τ := by
    refine le_antisymm (Setoid.eqvGen_le fun x y hxy => ?_) (sup_le ?_ ?_)
    · rcases hxy with rfl | rfl
      · exact (le_sup_left : Equiv.Perm.SameCycle.setoid σ ≤ _) ⟨1, rfl⟩
      · exact (le_sup_right : Equiv.Perm.SameCycle.setoid τ ≤ _) ⟨1, rfl⟩
    · exact fun x y h => key σ (fun z => .rel _ _ (Or.inl rfl)) h
    · exact fun x y h => key τ (fun z => .rel _ _ (Or.inr rfl)) h
  rw [h]

variable {n b : ℕ}

/-- The marked points of a wiring diagram with four points on every hole, named by slots and ends:
the slot `0` of the hole `c` is its marked point `r c`. -/
def place (r : Fin n → Fin 4) : (Fin n × Fin 4) ⊕ Fin b ≃ ArcEnd (Fin n) (fun _ => 4) b where
  toFun := Sum.elim (fun x => Sum.inr ⟨x.1, r x.1 + x.2⟩) Sum.inl
  invFun := Sum.elim Sum.inr fun y => Sum.inl (y.1, y.2 - r y.1)
  left_inv := by rintro (⟨c, i⟩ | q) <;> simp
  right_inv := by rintro (q | ⟨c, i⟩) <;> simp

/-- The code of a wiring diagram with four points on every hole: the holes are the crossings, and
the slot `0` of the crossing `c` is its marked point `r c`. -/
def wireCode (A : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4) :
    Canon.UnorientedVirtualTangleDiagram b where
  numCrossings := n
  numFreeCircles := A.loops
  edge := (place r).trans (A.pairPerm.trans (place r).symm)
  edge_edge x := by
    show (place r).symm (A.pair (place r ((place r).symm (A.pair (place r x))))) = x
    rw [Equiv.apply_symm_apply, A.pair_pair, Equiv.symm_apply_apply]
  edge_ne x h := A.pair_ne (place r x) ((place r).symm_apply_eq.1 h)

/-- The edges of the code are the arcs of the wiring diagram. -/
theorem place_edge_wireCode (A : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4)
    (x : (Fin n × Fin 4) ⊕ Fin b) :
    place r ((wireCode A r).edge x) = A.pairPerm (place r x) :=
  (place r).apply_symm_apply _

/-- The step to the next slot or end is the step to the next marked point of the same circle. -/
theorem place_turn (A : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4)
    (x : (Fin n × Fin 4) ⊕ Fin b) :
    place r ((wireCode A r).turn x) = ArcDiagram.rotPerm (Fin n) (fun _ => 4) b (place r x) := by
  rcases x with ⟨c, i⟩ | q
  · have key : ∀ k i : Fin 4, k + (i + 1) = finRotate 4 (k + i) := by decide
    exact congrArg (fun j => (Sum.inr ⟨c, j⟩ : ArcEnd (Fin n) (fun _ => 4) b)) (key (r c) i)
  · refine congrArg Sum.inl ?_
    rw [Equiv.eq_symm_apply]
    obtain _ | b := b
    · exact q.elim0
    · refine (finRotate_apply _).trans (Fin.ext ?_)
      rw [Fin.val_add, Fin.val_one']
      have hq := q.isLt
      show ((q + (b + 1 - 1)) % (b + 1) + 1 % (b + 1)) % (b + 1) = q
      rw [← Nat.add_mod, Nat.add_sub_cancel, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

/-- The code of a wiring diagram is planar exactly when the wiring diagram can be drawn in the
disk. -/
theorem isPlanar_wireCode (A : ArcDiagram (Fin n) (fun _ => 4) b) (r : Fin n → Fin 4) :
    (wireCode A r).IsPlanar ↔ A.IsDrawable := by
  have hf : (wireCode A r).numFaces = A.numFaces := by
    refine (Canon.numClassesUnder_congr (place r)
      (f' := ArcDiagram.rotPerm (Fin n) (fun _ => 4) b * A.pairPerm)
      (g' := (1 : Equiv.Perm (ArcEnd (Fin n) (fun _ => 4) b)))
      (fun x => (place_turn A r _).trans (congrArg _ (place_edge_wireCode A r x)))
      fun x => rfl).trans ?_
    · rw [numClassesUnder_eq_numOrbits, ArcDiagram.numFaces, Diagram.numCycles_eq_numOrbits,
        Set.pair_comm, numOrbits, Subgroup.closure_insert_one]
      rfl
  have hp : Canon.numClassesUnder (wireCode A r).edge (wireCode A r).turn = A.numPieces := by
    rw [A.numPieces_eq_numOrbits, Set.pair_comm, ← numClassesUnder_eq_numOrbits]
    exact Canon.numClassesUnder_congr (place r) (place_edge_wireCode A r) (place_turn A r)
  have hc := A.two_mul_numCycles_pairPerm
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hc
  unfold Canon.UnorientedVirtualTangleDiagram.IsPlanar ArcDiagram.IsDrawable
  rw [hf, hp]
  show 2 * A.numFaces + _ = 2 * n + b + 4 * A.numPieces ↔ _
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [ArcDiagram.numCycles_rotPerm_of_zero rfl fun _ => Nat.succ_pos 3, Fintype.card_fin,
      if_pos rfl]
    omega
  · rw [ArcDiagram.numCycles_rotPerm_of_pos hb fun _ => Nat.succ_pos 3, Fintype.card_fin,
      if_neg hb.ne']
    omega

/-! ### Oriented tangle diagrams -/

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The dart of a crossing at which the lower strand runs into it. -/
def underIn (c : Fin T.numCrossings) : Fin 4 :=
  bif T.oddOver c then (bif T.start (Sum.inr ⟨c, 0⟩) then 2 else 0)
  else (bif T.start (Sum.inr ⟨c, 1⟩) then 3 else 1)

/-- Whether a crossing of an oriented tangle diagram is positive. -/
def isPositiveAt (c : Fin T.numCrossings) : Bool :=
  (T.start (Sum.inr ⟨c, 0⟩) == T.start (Sum.inr ⟨c, 1⟩)) != T.oddOver c

/-- The directions at the slots of a crossing, numbered from the dart at which the lower strand
runs into it, and at the ends. -/
theorem start_place (x : (Fin T.numCrossings × Fin 4) ⊕ Fin s.length) :
    T.start (place (underIn T) x) = Sum.elim (fun y : Fin T.numCrossings × Fin 4 =>
      ![false, isPositiveAt T y.1, true, !isPositiveAt T y.1] y.2) (fun q => s.get q) x := by
  rcases x with ⟨c, i⟩ | q
  · have h2 := T.start_opp c 0
    have h3 := T.start_opp c 1
    have key : ∀ (o : Bool) (f : Fin 4 → Bool) (i : Fin 4), f (0 + 2) = !f 0 → f (1 + 2) = !f 1 →
        f ((bif o then (bif f 0 then 2 else 0) else (bif f 1 then 3 else 1)) + i) =
          ![false, (f 0 == f 1) != o, true, !((f 0 == f 1) != o)] i := by decide
    exact key (T.oddOver c) (fun j => T.start (Sum.inr ⟨c, j⟩)) i h2 h3
  · exact T.start_outer q

/-- The code of an oriented tangle diagram: the same crossings and arcs, the slots of a crossing
being numbered counterclockwise from the dart at which the lower strand runs into it. -/
def tangleCode : Canon.VirtualTangleDiagram s.length where
  toUnorientedVirtualTangleDiagram := wireCode T.arcs (underIn T)
  isPositive := isPositiveAt T
  isInward q := s.get q
  edge_outgoing x := by
    refine (start_place T _).symm.trans (Eq.trans ?_ (congrArg not (start_place T x)))
    exact (congrArg T.start (place_edge_wireCode T.arcs (underIn T) x)).trans (T.start_pair _)

/-- **Signs agree**: the sign of a crossing of the code of an oriented tangle diagram is the
official sign of the crossing. By `exists_tangleCode_eq_iff` this covers all planar codes. -/
theorem sign_tangleCode (c : Fin T.numCrossings) : (tangleCode T).sign c = T.sign c := rfl

/-- Codes with the same crossings, free circles and edges are equal. -/
private theorem unoriented_eq_of_heq {D D' : Canon.UnorientedVirtualTangleDiagram b}
    (hn : D.numCrossings = D'.numCrossings) (hk : D.numFreeCircles = D'.numFreeCircles)
    (he : HEq D.edge D'.edge) : D = D' := by
  obtain ⟨n, k, e, _, _⟩ := D
  obtain ⟨n', k', e', _, _⟩ := D'
  simp only at hn hk he
  subst hn hk
  obtain rfl := _root_.eq_of_heq he
  rfl

/-- Oriented codes with the same crossings, free circles, edges, signs and directions at the ends
are equal. -/
private theorem eq_of_heq {D D' : Canon.VirtualTangleDiagram b}
    (hu : D.toUnorientedVirtualTangleDiagram = D'.toUnorientedVirtualTangleDiagram)
    (hp : HEq D.isPositive D'.isPositive) (hi : D.isInward = D'.isInward) : D = D' := by
  obtain ⟨D, p, i, _⟩ := D
  obtain ⟨D', p', i', _⟩ := D'
  simp only at hu hp hi
  subst hu hi
  obtain rfl := _root_.eq_of_heq hp
  rfl

/-- The wiring diagram of a code, the dart `0` of a crossing being its slot `0`. -/
def wiring (D : Canon.UnorientedVirtualTangleDiagram b) :
    ArcDiagram (Fin D.numCrossings) (fun _ => 4) b where
  pair x := place (fun _ => 0) (D.edge ((place fun _ => 0).symm x))
  pair_pair x := by rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
  pair_ne x hx := D.edge_ne ((place fun _ => 0).symm x) ((Equiv.eq_symm_apply _).2 hx)
  loops := D.numFreeCircles

/-- The code of the wiring diagram of a code is the code. -/
theorem wireCode_wiring (D : Canon.UnorientedVirtualTangleDiagram b) :
    wireCode (wiring D) (fun _ => 0) = D := by
  refine unoriented_eq_of_heq rfl rfl (heq_of_eq (Equiv.ext fun x => ?_))
  exact (place fun _ => 0).injective ((place_edge_wireCode _ _ x).trans
    (congrArg (fun y => place (fun _ => 0) (D.edge y)) ((place fun _ => 0).symm_apply_apply x)))

/-- The codes of the oriented tangle diagrams whose ends are directed by `s` are the planar codes
with these directions. -/
theorem exists_tangleCode_eq_iff {D : Canon.VirtualTangleDiagram s.length} :
    (∃ T : OrientedTangleDiagram s, tangleCode T = D) ↔ D.IsPlanar ∧ D.isInward = s.get := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨(isPlanar_wireCode _ _).2 T.isRegions.1, rfl⟩
  · rintro ⟨h, hi⟩
    rw [← wireCode_wiring D.toUnorientedVirtualTangleDiagram, isPlanar_wireCode] at h
    obtain ⟨m, region, base, sides, hr⟩ := h.exists_isRegions
    let out : ArcEnd (Fin D.numCrossings) (fun _ => 4) s.length → Bool := Sum.elim D.isInward
      fun y => (![false, D.isPositive y.1, true, !D.isPositive y.1] : Fin 4 → Bool) y.2
    have hout : ∀ x : (Fin D.numCrossings × Fin 4) ⊕ Fin s.length, out (place (fun _ => 0) x) =
        Sum.elim (fun y => ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2)
          D.isInward x := by
      rintro (⟨c, i⟩ | q)
      · exact congrArg (![false, D.isPositive c, true, !D.isPositive c] : Fin 4 → Bool) (zero_add i)
      · rfl
    let T : OrientedTangleDiagram s :=
      { numCrossings := D.numCrossings
        arcs := wiring D.toUnorientedVirtualTangleDiagram
        oddOver := fun _ => true
        regions := m
        region := region
        base := base
        sides := sides
        isRegions := hr
        start := out
        start_pair := fun x => by
          obtain ⟨x, rfl⟩ := (place fun _ => 0).surjective x
          refine (congrArg (fun y => out (place (fun _ => 0) (D.edge y)))
            ((place fun _ => 0).symm_apply_apply x)).trans ?_
          rw [hout, hout]
          exact D.edge_outgoing x
        start_opp := fun c p => by
          have key : ∀ (b : Bool) (p : Fin 4), (![false, b, true, !b] : Fin 4 → Bool) (p + 2) =
            !(![false, b, true, !b] : Fin 4 → Bool) p := by decide
          exact key (D.isPositive c) p
        start_outer := fun q => congrFun hi q
        left := fun l => (sides l).out.1
        left_mem := fun l => (sides l).out_fst_mem }
    refine ⟨T, eq_of_heq (wireCode_wiring D.toUnorientedVirtualTangleDiagram)
      (heq_of_eq (funext fun c => ?_)) hi.symm⟩
    show ((false == D.isPositive c) != true) = D.isPositive c
    cases D.isPositive c <;> rfl

variable {T} {T' : OrientedTangleDiagram s}

/-- A relabelling that sends the incoming darts of the lower strands to each other keeps the
slots. -/
theorem relabel_place {e : Fin T.numCrossings ≃ Fin T'.numCrossings}
    {r : Fin T.numCrossings → Fin 4} (h : ∀ c, underIn T' (e c) = underIn T c + r c)
    (x : (Fin T.numCrossings × Fin 4) ⊕ Fin s.length) :
    TangleDiagram.relabel e r (place (underIn T) x) =
      place (underIn T') (Sum.map (Prod.map e id) id x) := by
  rcases x with ⟨c, i⟩ | q
  · have h1 : underIn T c + i + r c = underIn T' (e c) + i := by
      rw [h c]
      exact add_right_comm _ _ _
    exact congrArg (fun j => (Sum.inr ⟨e c, j⟩ :
      ArcEnd (Fin T'.numCrossings) (fun _ => 4) s.length)) h1
  · rfl

/-- The codes of two oriented tangle diagrams are isomorphic exactly when the diagrams have, up to a
relabelling, the same crossings, arcs, over strands, directions and number of closed curves without
crossings. -/
theorem isIso_tangleCode_iff : (tangleCode T).IsIso (tangleCode T') ↔ T.CodeIso T' := by
  have hedge : ∀ {e : Fin T.numCrossings ≃ Fin T'.numCrossings} {r : Fin T.numCrossings → Fin 4},
      (∀ c, underIn T' (e c) = underIn T c + r c) →
      ((∀ x : (Fin T.numCrossings × Fin 4) ⊕ Fin s.length,
        Sum.map (Prod.map e id) id ((tangleCode T).edge x) =
          (tangleCode T').edge (Sum.map (Prod.map e id) id x)) ↔
        ∀ x, T'.arcs.pair (TangleDiagram.relabel e r x) =
          TangleDiagram.relabel e r (T.arcs.pair x)) := fun {e r} h => by
    refine (place (underIn T)).forall_congr fun x => ?_
    have h1 := (relabel_place h _).symm.trans (congrArg (TangleDiagram.relabel e r)
      (place_edge_wireCode T.arcs (underIn T) x))
    have h2 := place_edge_wireCode T'.arcs (underIn T') (Sum.map (Prod.map e id) id x)
    rw [relabel_place h]
    exact ⟨fun h3 => h2.symm.trans ((congrArg (place (underIn T')) h3.symm).trans h1),
      fun h3 => (place (underIn T')).injective (h1.trans (h3.symm.trans h2.symm))⟩
  constructor
  · intro h
    obtain ⟨hl, -, e, hp, he⟩ : T.arcs.loops = T'.arcs.loops ∧ s.get = s.get ∧
        ∃ e : Fin T.numCrossings ≃ Fin T'.numCrossings,
          (∀ c, isPositiveAt T' (e c) = isPositiveAt T c) ∧
          ∀ x : (Fin T.numCrossings × Fin 4) ⊕ Fin s.length,
            Sum.map (Prod.map e id) id ((tangleCode T).edge x) =
              (tangleCode T').edge (Sum.map (Prod.map e id) id x) := h
    have hr : ∀ c, underIn T' (e c) = underIn T c + (underIn T' (e c) - underIn T c) :=
      fun c => (add_sub_cancel _ _).symm
    refine ⟨hl, e, _, (hedge hr).1 he, fun c => ?_, fun x => ?_⟩
    · have key : ∀ o a b o' a' b' : Bool, o' = (o != decide
          ((bif o' then (bif a' then (2 : Fin 4) else 0) else (bif b' then 3 else 1)) -
            (bif o then (bif a then (2 : Fin 4) else 0) else (bif b then 3 else 1)) = 1 ∨
          (bif o' then (bif a' then (2 : Fin 4) else 0) else (bif b' then 3 else 1)) -
            (bif o then (bif a then (2 : Fin 4) else 0) else (bif b then 3 else 1)) = 3)) := by
        decide
      exact key _ _ _ _ _ _
    · obtain ⟨x, rfl⟩ := (place (underIn T)).surjective x
      rw [relabel_place hr, start_place, start_place]
      rcases x with ⟨c, i⟩ | q
      · exact congrArg (fun b : Bool => (![false, b, true, !b] : Fin 4 → Bool) i) (hp c)
      · rfl
  · rintro ⟨hl, e, r, he, ho, hs⟩
    have key : ∀ (o : Bool) (r : Fin 4) (f f' : Fin 4 → Bool), (∀ p, f (p + 2) = !f p) →
        (∀ p, f' (p + r) = f p) →
        (bif (o != decide (r = 1 ∨ r = 3)) then (bif f' 0 then (2 : Fin 4) else 0)
          else (bif f' 1 then 3 else 1)) =
          (bif o then (bif f 0 then 2 else 0) else (bif f 1 then 3 else 1)) + r ∧
        ((f' 0 == f' 1) != (o != decide (r = 1 ∨ r = 3))) = ((f 0 == f 1) != o) := by decide
    have hr := fun c => key (T.oddOver c) (r c) (fun p => T.start (Sum.inr ⟨c, p⟩))
      (fun p => T'.start (Sum.inr ⟨e c, p⟩)) (T.start_opp c) fun p => hs (Sum.inr ⟨c, p⟩)
    simp only [← ho] at hr
    exact ⟨hl, rfl, e, fun c => (hr c).2, (hedge fun c => (hr c).1).2 he⟩

end Published2.Links.TangleCode

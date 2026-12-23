/-
Lemmas only: a copy of the development in Detection/Lattice/SutureFan
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.FreeParity
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.QuickFan
import Canon.Lemmas.FloerLinks.Detection.Lattice.ZoneSteps

/-!
# Fans at the sutures

Where tongues pass between two faces of one sign only from the lone square of a crease, a face that
meets the suture at a vertex only might be fed from nowhere.  Where sheets end on flat spots of
lower ones this does not happen: at a vertex every face of an open sector that sees both signs is
reached by passes across edges there, between faces of the sector that show its sign, from a face
on the curve or from one that gets a pass from a square off the faces of the region.  The local
case is read off the check of all stars.

## Main results

* `FurtherTheory.GrigsbyNi.IsSampledAt.exists_fan`
-/

open Grid.Cubical Relation

namespace FurtherTheory.GrigsbyNi.Star

open FloerLinks FloerLinks.Detection

/-- Entries of one edge, and the numbered squares: their sides and planes. -/
theorem entries_spec : ∀ r ∈ rounds,
    (∀ e ∈ entries r, e.1 < 12 ∧ ∀ f ∈ entries r, e.1 = f.1 → e = f) ∧
      ∀ x ∈ facing r, x.1 ∈ entries r ∧
        ∀ z ∈ entries r, planeOf z.1 = planeOf x.1.1 → z = x.1 ∨ z = x.2 := by
  decide +kernel

/-- Each number is that of one pair of sides. -/
theorem sides_spec : ∀ s ∈ sides, s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 ∧
    (octant s.2.2 = (octant s.2.1).flip (planeOf s.1)) ∧ sides.getD s.1 (0, 0, 0) = s ∧
      (octant s.2.1).side (planeOf s.1) = false ∧ ∀ s' ∈ sides, s'.1 = s.1 → s' = s := by
  decide +kernel

/-- The numbered edges are among the six. -/
theorem getD_mem_rounds : ∀ k < 6,
    rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)) ∈ rounds := by
  intro k hk
  interval_cases k <;> simp [rounds]

/-- No square is twice at an edge. -/
theorem nodup_entries : ∀ r ∈ rounds, (entries r).Nodup := by
  decide +kernel

/-- Every number below twelve is that of a square. -/
theorem exists_sides_of_lt : ∀ i < 12, ∃ s ∈ sides, s.1 = i := by
  decide +kernel

/-- Signs are not zero. -/
theorem sign_mul_ne_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (b : Bool) :
    ε * (if b then 1 else -1) ≠ 0 := by
  rcases hε with rfl | rfl <;> cases b <;> simp

/-- The operations on truth values, written usually. -/
theorem boolOps_spec :
    (∀ a b, boolOps.either a b = (a || b)) ∧ (∀ a b, boolOps.both a b = (a && b)) ∧
      (∀ a, boolOps.neg a = !a) ∧ boolOps.bot = false ∧
        ∀ a b, boolOps.same a b = true → a = b := by
  decide

/-- A square is lone when the others turn against it. -/
theorem loneValue_iff {pres : ℕ} {u : ℕ → Bool} {r : Round} {e : ℕ × Bool × ℕ} :
    boolOps.loneValue pres u r e = true ↔ ∀ f ∈ Ops.presentList pres r, f.1 ≠ e.1 →
      boolOps.turnValue u e ≠ boolOps.turnValue u f := by
  have hd : ∀ a b, boolOps.differ a b = true ↔ a ≠ b := by decide
  rw [Ops.loneValue, every_eq_true]
  simp only [List.mem_map, List.mem_filter, bne_iff_ne, forall_exists_index, and_imp]
  exact ⟨fun h f hf hne => (hd _ _).1 (h _ f hf hne rfl),
    fun h b f hf hne e => e ▸ (hd _ _).2 (h f hf hne)⟩

/-- A lone square is off the curve. -/
theorem curveValue_eq_false {pres : ℕ} {u : ℕ → Bool} {r : Round} {e f : ℕ × Bool × ℕ}
    (he : e ∈ Ops.presentList pres r) (hf : f ∈ Ops.presentList pres r) (hne : f.1 ≠ e.1)
    (h : boolOps.turnValue u e ≠ boolOps.turnValue u f) : boolOps.curveValue pres u r = false := by
  simp only [Ops.curveValue]
  generalize Ops.presentList pres r = l at he hf
  match l with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he hf
    have hk : ∀ x y : Bool, x ≠ y → boolOps.same x y = false := by decide
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    exacts [absurd rfl hne, hk _ _ h, hk _ _ h.symm, absurd rfl hne]
  | _ :: _ :: _ :: _ => rfl

/-- The plane of a numbered square. -/
theorem plane_starSquare (v : Vertex) (i : ℕ) : (starSquare v i).plane = planeOf i := by
  rw [starSquare]
  cases planeOf i <;> rfl

/-- The value of the check read at one state is its value there. -/
theorem IsReading.fanValue {α : Type} {A : Ops α} {h : α → Bool} (hh : IsReading A h) (pres : ℕ)
    (u : ℕ → α) : h (A.fanValue pres u) = boolOps.fanValue pres (h ∘ u) := by
  have bot : h A.bot = boolOps.bot := by simp only [Ops.bot, hh.differ, hh.full]
  have neg : ∀ a, h (A.neg a) = boolOps.neg (h a) := fun a => by
    simp only [Ops.neg, hh.differ, hh.full]
  have either : ∀ a b, h (A.either a b) = boolOps.either (h a) (h b) := fun a b => by
    simp only [Ops.either, hh.differ, hh.both]
  have same : ∀ a b, h (A.same a b) = boolOps.same (h a) (h b) := fun a b => by
    simp only [Ops.same, neg, hh.differ]
  have every : ∀ l, h (A.every l) = boolOps.every (l.map h) := fun l => by
    induction l with
    | nil => exact hh.full
    | cons a l ih => simp only [Ops.every, List.map_cons, hh.both, ih]
  have some' : ∀ l, h (A.some' l) = boolOps.some' (l.map h) := fun l => by
    induction l with
    | nil => exact bot
    | cons a l ih => simp only [Ops.some', List.map_cons, either, ih]
  have turn : ∀ e, h (A.turnValue u e) = boolOps.turnValue (h ∘ u) e := fun e => by
    simp only [Ops.turnValue]
    split_ifs <;> simp only [neg, Function.comp_apply]
  have valid : ∀ r, h (A.validValue pres u r) = boolOps.validValue pres (h ∘ u) r := fun r => by
    simp only [Ops.validValue]
    split <;> simp only [neg, hh.both, same, turn, hh.full]
  have curve : ∀ r, h (A.curveValue pres u r) = boolOps.curveValue pres (h ∘ u) r := fun r => by
    simp only [Ops.curveValue]
    split <;> simp only [same, turn, bot]
  have one : ∀ R, h (A.oneValue pres u R) = boolOps.oneValue pres (h ∘ u) R := fun R => by
    simp only [Ops.oneValue, Ops.shownValue, hh.differ, some', List.map_flatMap,
      apply_ite (List.map h), List.map_append, List.map_cons, List.map_nil, apply_ite h, neg,
      Function.comp_apply]
  have lone : ∀ r e, h (A.loneValue pres u r e) = boolOps.loneValue pres (h ∘ u) r e :=
    fun r e => by
    simp only [Ops.loneValue, every, List.map_map, Function.comp_def, hh.differ, turn]
  have sign : ∀ R i, h (A.signValue u R i) = boolOps.signValue (h ∘ u) R i := fun R i => by
    simp only [Ops.signValue, apply_ite h, neg, Function.comp_apply]
  have entry : ∀ R i, h (A.entryValue pres u R i) = boolOps.entryValue pres (h ∘ u) R i :=
    fun R i => by
      simp only [Ops.entryValue, some', List.map_map, Function.comp_def, apply_ite h, either, curve,
        lone, bot]
  have pass : ∀ R (F : ℕ → α) i, h (A.passValue pres u R F i) =
      boolOps.passValue pres (h ∘ u) R (fun j => h (F j)) i := fun R F i => by
    simp only [Ops.passValue, some', List.map_map, Function.comp_def, apply_ite h, hh.both, same,
      sign, lone, bot]
  have fed : ∀ R i, h (A.fedValue pres u R i) = boolOps.fedValue pres (h ∘ u) R i := fun R i => by
    simp only [Ops.fedValue, either, entry, pass]
  simp only [Ops.fanValue, Ops.fanPremise, either, neg, hh.both, every, some', List.map_map,
    List.map_cons, List.map_nil, Function.comp_def, valid, curve, one, lone, fed]

/-- One state of the check of fans. -/
theorem fanValue_of_hasValence (f g : ℕ → Bool) (hval : hasValence (maskBelow 12 f) = true) :
    boolOps.fanValue (maskBelow 12 f) (maskBelow 12 g).testBit = true := by
  have hjlt : maskBelow 12 g < 2 ^ 12 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp [testBit_maskBelow, show ¬i < 12 by omega]
  have hpass : fanPasses (maskBelow 12 f) = true := by
    suffices key : ∀ k n, k + n = 12 → allFansPass k n (maskBelow n f) = true →
        fanPasses (maskBelow 12 f) = true from key 12 0 rfl fanTable_eq_true
    intro k
    induction k with
    | zero =>
      intro n hn h
      obtain rfl : n = 12 := by omega
      exact h
    | succ k ih =>
      intro n hn h
      refine ih (n + 1) (by omega) ?_
      simp only [allFansPass, Bool.and_eq_true] at h
      cases hf : f n <;> simp only [maskBelow, hf, Bool.false_eq_true, if_false, if_true]
      exacts [h.1, h.2]
  rw [fanPasses, hval, Bool.not_true, Bool.false_or] at hpass
  have e := congrArg (fun a => Nat.testBit a (maskBelow 12 g)) (eq_of_beq hpass)
  rw [testBit_allBits, decide_eq_true hjlt, (isReading_tableOps hjlt).fanValue] at e
  rwa [show (fun a => a.testBit (maskBelow 12 g)) ∘ column 12 = (maskBelow 12 g).testBit from
    funext fun i => by
      rcases Nat.lt_or_ge i 12 with hi | hi
      · exact testBit_column hi hjlt
      · simp [column_eq_zero hi, testBit_maskBelow, show ¬i < 12 by omega]] at e

end FurtherTheory.GrigsbyNi.Star

open FloerLinks.Detection (SeesOneSign edgeSign)
open FurtherTheory.GrigsbyNi.Star

namespace FurtherTheory.GrigsbyNi.Layout

open FloerLinks FloerLinks.Lattice FloerLinks.Lattice.Layout

variable {L : Layout} {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- A pass across an edge at the vertex. -/
def PassesAt (L : Layout) (S : Finset Vertex) (next : Equiv.Perm Vertex) (v : Vertex)
    (a b : L.squares) : Prop :=
  ∃ w, curveChain S next v w = 0 ∧ L.edgeValue a v w ≠ 0 ∧
    L.edgeValue b v w = -L.edgeValue a v w ∧ ∀ r, L.edgeValue r v w = L.edgeValue a v w → r = a

/-- A face at the vertex of the sector of an octant that shows it a sign. -/
def ShowsAt (L : Layout) (v : Vertex) (o : Lattice.Octant) (b : Bool) (t : L.squares) : Prop :=
  ∃ o' p, SameSector L.sheets v o o' ∧ (t : Square) = octantFace v o' p ∧
    (L.neg t == o'.side p) = b

open Classical in
/-- **The faces of an open mixed sector are fed round the vertex.** -/
theorem IsSampledAt.exists_fan (h : L.IsSampledAt K S next) {v : Vertex} {o : Lattice.Octant}
    (hc : octantCube v o ∉ K)
    (hmixed : ¬SeesOneSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) v o)
    {t : L.squares} {o₁ : Lattice.Octant} {q : Plane} (ho : SameSector L.sheets v o o₁)
    (ht : (t : Square) = octantFace v o₁ q) :
    ∃ g : L.squares, ((∃ w, curveChain S next v w ≠ 0 ∧ L.edgeValue g v w ≠ 0) ∨
        ∃ x, (Layout.PassesAt L) S next v x g ∧ ¬L.Faces (octantCube v o) x) ∧
      (Layout.ShowsAt L) v o (L.neg t == o₁.side q) g ∧
      ReflTransGen (fun a b => (Layout.PassesAt L) S next v a b ∧
        (Layout.ShowsAt L) v o (L.neg t == o₁.side q) b) g t := by
  let sq : L.squares → Square := fun s => s
  let τ : L.squares → ℤˣ := fun s => L.orientation s
  have hrange : Set.range sq = L.sheets := Subtype.range_coe
  have hinj : Function.Injective sq := Subtype.val_injective
  have hX : ∀ s, s ∈ L.squares ↔ s ∈ Set.range sq := fun s => by rw [hrange]; rfl
  have hneg : ∀ s, L.neg (sq s) = (sq s).negSide (τ s) := fun s => (L.negSide_orientation _).symm
  set pres := presentAt L.squares v with hpres
  set u := (upperAt L.squares L.neg v).testBit with hu
  have hround := fun k (hk : k < 6) => FurtherTheory.GrigsbyNi.roundValues_of_edges (sq := sq)
    (τ := τ) hinj h.knot h.edges hX hneg v hk
  have hget : ∀ rd ∈ rounds, ∃ k < 6,
      rounds.getD k ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0)) = rd := by
    intro rd hrd
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hrd
    exact ⟨k, hk, (List.getD_eq_getElem _ _ hk)⟩
  have hmemrd := getD_mem_rounds
  have hval : hasValence pres = true := by
    simp only [hasValence, List.all_eq_true, decide_eq_true_eq]
    intro rd hrd
    obtain ⟨k, hk, rfl⟩ := hget rd hrd
    exact ⟨(hround k hk).1, (hround k hk).2.1⟩
  -- the present numbers are squares
  have hbit : ∀ i, i < 12 → (pres.testBit i = true ↔ starSquare v i ∈ L.squares) := fun i hi => by
    simp [hpres, presentAt, testBit_maskBelow, hi]
  have hlt : ∀ i, pres.testBit i = true → i < 12 := fun i hi => by
    simp only [hpres, presentAt, testBit_maskBelow, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1
  let at' : ∀ i, pres.testBit i = true → L.squares := fun i hi =>
    ⟨starSquare v i, (hbit i (hlt i hi)).1 hi⟩
  have hu' : ∀ i (hi : pres.testBit i = true), u i = L.neg (starSquare v i) := fun i hi => by
    simp [hu, upperAt, testBit_maskBelow, hlt i hi, (hbit i (hlt i hi)).1 hi]
  -- an edge: its entries, their values and the squares there
  have hedge : ∀ rd ∈ rounds, ∃ w : Vertex, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (boolOps.curveValue pres u rd = true ↔ curveChain S next v w ≠ 0) ∧
      (∀ e ∈ Ops.presentList pres rd, e ∈ entries rd ∧ ∃ he : pres.testBit e.1 = true,
        L.edgeValue (at' e.1 he) v w = ε * if boolOps.turnValue u e then 1 else -1) ∧
      ∀ r : L.squares, L.edgeValue r v w ≠ 0 →
        ∃ e ∈ Ops.presentList pres rd, ∃ he : pres.testBit e.1 = true, r = at' e.1 he := by
    intro rd hrd
    obtain ⟨k, hk, rfl⟩ := hget rd hrd
    refine ⟨(roundEnd k v).1, (roundEnd k v).2, ?_, (hround k hk).2.2.2, fun e he => ?_,
      fun r hr => ?_⟩
    · simp only [roundEnd]; split_ifs <;> simp
    · obtain ⟨hent, hp⟩ : e ∈ entries (rounds.getD k _) ∧ pres.testBit e.1 = true :=
        List.mem_filter.1 he
      refine ⟨hent, hp, ?_⟩
      have hb := boundary_roundEnd v (τ (at' e.1 hp)) hk hent
      rw [edgeValue, edgeSign]
      change (τ (at' e.1 hp) : ℤ) * (starSquare v e.1).boundary v _ = _
      rw [hb, L.negSide_orientation]
      simp only [Ops.turnValue, hu' e.1 hp, Ops.neg, boolOps]
      cases e.2.1 <;> cases L.neg (starSquare v e.1) <;> simp
    · obtain ⟨e, he, hsq⟩ := exists_entry_of_boundary_ne_zero hk (right_ne_zero_of_mul hr)
      have hlt' : e.1 < 12 := ((entries_spec _ (hmemrd k hk)).1 e he).1
      have hp : pres.testBit e.1 = true := (hbit _ hlt').2 (by rw [hsq]; exact r.2)
      exact ⟨e, List.mem_filter.2 ⟨he, hp⟩, hp, Subtype.ext hsq.symm⟩
  obtain ⟨heither, hboth, hnot, hbot, hsame⟩ := boolOps_spec
  have hat : ∀ {i j : ℕ} (hi : pres.testBit i = true) (hj : pres.testBit j = true),
      at' i hi = at' j hj → i = j := fun hi hj e =>
    FurtherTheory.GrigsbyNi.starSquare_injective v (hlt _ hi) (hlt _ hj) (congrArg Subtype.val e)
  -- tongues pass from lone squares
  have hlone : ∀ rd ∈ rounds, boolOps.curveValue pres u rd = false →
      ∀ e ∈ Ops.presentList pres rd, ∀ f ∈ Ops.presentList pres rd,
      ∀ (he : pres.testBit e.1 = true) (hf : pres.testBit f.1 = true), f.1 ≠ e.1 →
        boolOps.loneValue pres u rd e = true →
          (Layout.PassesAt L) S next v (at' e.1 he) (at' f.1 hf) := by
    intro rd hrd hcv e he f hf hep hfp hne hl
    obtain ⟨w, ε, hε, hciff, hvals, hcomp⟩ := hedge rd hrd
    rw [loneValue_iff] at hl
    have hE : L.edgeValue (at' e.1 hep) v w = ε * if boolOps.turnValue u e then 1 else -1 :=
      (hvals e he).2.2
    have hother : ∀ g ∈ Ops.presentList pres rd, g.1 ≠ e.1 → ∀ hg : pres.testBit g.1 = true,
        L.edgeValue (at' g.1 hg) v w = -L.edgeValue (at' e.1 hep) v w := fun g hg hge hgp => by
      have hd := hl g hg hge
      rw [(hvals g hg).2.2, hE]
      cases h₁ : boolOps.turnValue u e <;> cases h₂ : boolOps.turnValue u g <;>
        simp [h₁, h₂] at hd ⊢
    have hne0 : L.edgeValue (at' e.1 hep) v w ≠ 0 := by
      rw [hE]; exact sign_mul_ne_zero hε _
    refine ⟨w, ?_, hne0, hother f hf hne hfp, fun r hr => ?_⟩
    · by_contra hcw
      rw [hciff.2 hcw] at hcv
      exact absurd hcv (by decide)
    · obtain ⟨g, hg, hgp, rfl⟩ := hcomp r (hr.trans_ne hne0)
      by_contra hge
      have hge' : g.1 ≠ e.1 := fun e' => hge (Subtype.ext (congrArg (starSquare v) e'))
      rw [hother g hg hge' hgp] at hr
      omega
  -- the premise of the check
  have hsector : ∀ {a i : ℕ}, a < 8 → ((FurtherTheory.GrigsbyNi.Star.sector pres a).testBit i = true ↔
      i < 8 ∧ SameSector L.sheets v (octant a) (octant i)) := fun {a i} ha => by
    rw [← hrange]
    exact FurtherTheory.GrigsbyNi.testBit_sector_iff hX hval ha
  have hone : ∀ {a : ℕ}, a < 8 → (boolOps.oneValue pres u (FurtherTheory.GrigsbyNi.Star.sector pres a) = true ↔
      SeesOneSign sq τ v (octant a) ∧
        ∃ o' p, SameSector (Set.range sq) v (octant a) o' ∧ IsExposed (Set.range sq) v o' p) :=
    fun ha => FurtherTheory.GrigsbyNi.oneValue_iff hX hneg hval ha
  have hpremise : boolOps.fanPremise pres u = true := by
    simp only [Ops.fanPremise, every_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun rd hrd => ?_, fun rd hrd e he => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := hget rd hrd
      exact (hround k hk).2.2.1
    · -- flat: the third square is not lone and not at the curve
      simp only [fins] at he
      split_ifs at he with h3
      swap
      · simp at he
      simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at he h3
      obtain ⟨x, ⟨hxf, hxp, hxq⟩, rfl⟩ := he
      obtain ⟨w, ε, hε, hciff, hvals, hcomp⟩ := hedge rd hrd
      obtain ⟨hx1, hxz⟩ := (entries_spec rd hrd).2 x hxf
      have hxl : x.1 ∈ Ops.presentList pres rd := List.mem_filter.2 ⟨hx1, hxp⟩
      have hc0 : boolOps.curveValue pres u rd = false := by
        simp only [Ops.curveValue]
        generalize Ops.presentList pres rd = l at h3
        match l, h3 with
        | [_, _, _], _ => rfl
      have hw0 : curveChain S next v w = 0 := by
        by_contra hcw
        rw [hciff.2 hcw] at hc0
        exact absurd hc0 (by decide)
      have hxne : L.edgeValue (at' x.1.1 hxp) v w ≠ 0 := by
        rw [(hvals x.1 hxl).2.2]; exact sign_mul_ne_zero hε _
      obtain ⟨r, r', hlev, hr, hrr, hrest⟩ := h.edges v w _ hw0 hxne
      have hr' : L.edgeValue r' v w ≠ 0 := hrr.trans_ne (neg_ne_zero.2 hr)
      obtain ⟨er, her, herp, rfl⟩ := hcomp r hr
      obtain ⟨er', her', herp', rfl⟩ := hcomp r' hr'
      have hrr' : at' er.1 herp ≠ at' er'.1 herp' := fun e => by
        rw [e] at hrr hr
        omega
      -- one of the pair is straight across from the other
      have hplane : planeOf er.1 = planeOf er'.1 := by
        by_cases hthree : ∃ g ∈ Ops.presentList pres rd, g.1 ≠ er.1 ∧ g.1 ≠ er'.1
        · obtain ⟨g, hg, hg1, hg2⟩ := hthree
          have := h.flat v w _ _ (at' g.1 (hvals g hg).2.1) hw0 hr hrr hlev
            (by rw [(hvals g hg).2.2]; exact sign_mul_ne_zero hε _)
            (fun e => hg1 (hat (hvals g hg).2.1 herp e))
            (fun e => hg2 (hat (hvals g hg).2.1 herp' e))
          simpa [at', plane_starSquare] using this
        · exfalso
          push Not at hthree
          have hsub : Ops.presentList pres rd ⊆ [er, er'] := fun g hg => by
            have hinj' := ((entries_spec rd hrd).1 g (hvals g hg).1).2
            by_cases h₁ : g.1 = er.1
            · simp [hinj' er (hvals er her).1 h₁]
            · simp [hinj' er' (hvals er' her').1 (hthree g hg h₁)]
          have hnd : (Ops.presentList pres rd).Nodup := List.Nodup.filter _
            (nodup_entries rd hrd)
          have := (hnd.subperm hsub).length_le
          simp only [List.length_cons, List.length_nil] at this
          omega
      have hxr : x.1 ≠ er ∧ x.1 ≠ er' := by
        refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e
        · rcases hxz er' (hvals er' her').1 hplane.symm with e' | e'
          · exact hrr' (Subtype.ext (by simp only [at', e']))
          · rw [← e', herp'] at hxq; exact absurd hxq (by decide)
        · rcases hxz er (hvals er her).1 hplane with e' | e'
          · exact hrr' (Subtype.ext (by simp only [at', e']))
          · rw [← e', herp] at hxq; exact absurd hxq (by decide)
      have hinj' := fun g (hg : g ∈ Ops.presentList pres rd) =>
        ((entries_spec rd hrd).1 x.1 hx1).2 g (hvals g hg).1
      have hlev2 : 1 < L.level (at' x.1.1 hxp) :=
        lt_of_le_of_lt (le_max_right _ _) (hrest _ hxne
          (fun e => hxr.1 (hinj' er her (hat hxp herp e)))
          (fun e => hxr.2 (hinj' er' her' (hat hxp herp' e)))).1
      simp only [hboth, hnot, Bool.and_eq_true, Bool.not_eq_true', every_eq_true, List.mem_map,
        List.mem_filter, forall_exists_index, and_imp, List.any_eq_true, beq_iff_eq]
      refine ⟨?_, fun _ rd' hrd' f hf hfx hb => ?_⟩
      · rw [Bool.eq_false_iff, ne_eq, loneValue_iff]
        intro hall
        have h₁ := hall er her (fun e => hxr.1 (hinj' er her e.symm))
        have h₂ := hall er' her' (fun e => hxr.2 (hinj' er' her' e.symm))
        have hneq : boolOps.turnValue u er ≠ boolOps.turnValue u er' := fun e => by
          rw [(hvals er' her').2.2, ← e, ← (hvals er her).2.2] at hrr
          omega
        revert h₁ h₂ hneq
        generalize boolOps.turnValue u er = a
        generalize boolOps.turnValue u er' = b
        generalize boolOps.turnValue u x.1 = c
        revert a b c
        decide
      · subst hb
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro hcurve
        obtain ⟨w', ε', hε', hciff', hvals', hcomp'⟩ := hedge rd' hrd'
        obtain ⟨t₀, t₁, hl0, hl1, -, -, hall⟩ := h.knot v w' (hciff'.1 hcurve)
        have hfv : L.edgeValue (at' f.1 (hvals' f hf).2.1) v w' ≠ 0 := by
          rw [(hvals' f hf).2.2]; exact sign_mul_ne_zero hε' _
        have hlevf : L.level (at' f.1 (hvals' f hf).2.1) = L.level (at' x.1.1 hxp) := by
          simp only [at', hfx]
        rcases hall _ hfv with e | e <;> rw [e] at hlevf <;> omega
    · -- free, or on the curve
      have hwS : ∀ w, curveChain S next v w ≠ 0 → v ∈ S := fun w hw => by
        by_contra hv
        unfold curveChain at hw
        split_ifs at hw with h₁ h₂ h₃ <;> try omega
        all_goals first
          | exact hv h₁.1
          | exact hv ((h.curve.mem w).1 h₂.1 |> fun m => h₂.2 ▸ m)
          | exact hv ((h.curve.mem w).1 h₃.1 |> fun m => h₃.2 ▸ m)
      simp only [heither, hboth, hnot]
      by_cases hv : v ∈ S
      · have hsome : boolOps.some' (rounds.map (boolOps.curveValue pres u)) = true := by
          rw [some'_eq_true]
          obtain ⟨k, hk, hkw⟩ := exists_roundEnd_of_adjacent (h.curve.adjacent v hv)
          refine ⟨_, List.mem_map_of_mem (hmemrd k hk), (hround k hk).2.2.2.2 ?_⟩
          simp only [curveChain, hkw, hv, true_and, if_true]
          rw [if_neg fun h' => h.curve.not_back v hv h'.2]
          norm_num
        have hall : boolOps.every ((leastOctants pres).map fun a =>
            boolOps.neg (boolOps.oneValue pres u (FurtherTheory.GrigsbyNi.Star.sector pres a))) = true := by
          rw [every_eq_true]
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          intro a ha
          have ha8 : a < 8 := List.mem_range.1 (List.mem_filter.1 ha).1
          cases hv1 : boolOps.oneValue pres u (FurtherTheory.GrigsbyNi.Star.sector pres a) with
          | false => rfl
          | true =>
            obtain ⟨hsee, o', p, hs, he⟩ := (hone ha8).1 hv1
            rw [hrange] at he
            refine absurd ?_ (h.onCurve v hv o' p he)
            obtain ⟨b, hb⟩ := hsee
            exact ⟨b, fun o'' p' t' hs' ht' => hb o'' p' t' (hs.trans hs') ht'⟩
        simp only [hnot] at hall
        simp [hsome, hall]
      · have hnone : boolOps.some' (rounds.map (boolOps.curveValue pres u)) = false := by
          rw [Bool.eq_false_iff, ne_eq, some'_eq_true]
          simp only [List.mem_map, exists_exists_and_eq_and]
          rintro ⟨rd, hrd, hcv⟩
          obtain ⟨w, -, -, hciff, -⟩ := hedge rd hrd
          exact hv (hwS w (hciff.1 hcv))
        have htv : v ∈ FloerLinks.Detection.squareVertices (t : Square) := by
          rw [ht, FloerLinks.Detection.mem_squareVertices]
          exact vertex_octantFace v o₁ q
        obtain ⟨r, of, p, hsq, h₁, h₂, -⟩ := h.free t v htv hv
        obtain ⟨s, hs, hsq', hflip, hlow, hos⟩ := exists_side_octantFace v of p
        obtain ⟨hs12, hl1, hl2, -, -, -, -⟩ := sides_spec s hs
        have hps : pres.testBit s.1 = true := (hbit _ hs12).2 (by rw [hsq', ← hsq]; exact r.2)
        have hsome : boolOps.some' ((sides.filter fun s => pres.testBit s.1).map fun s =>
            boolOps.both (boolOps.oneValue pres u (FurtherTheory.GrigsbyNi.Star.sector pres s.2.1))
              (boolOps.oneValue pres u (FurtherTheory.GrigsbyNi.Star.sector pres s.2.2))) = true := by
          rw [some'_eq_true]
          refine ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hs, hps⟩), ?_⟩
          have hexp : IsExposed (Set.range sq) v of p := ⟨r, hsq⟩
          have hexp' : IsExposed (Set.range sq) v (of.flip p) p := isExposed_flip_iff.2 hexp
          rw [hboth, Bool.and_eq_true, hone hl1, hone hl2]
          cases hside : of.side p <;> rw [hside] at hos
          · simp only [Bool.false_eq_true, if_false] at hos
            subst hos
            exact ⟨⟨h₁, _, p, .refl, hexp⟩, hflip ▸ ⟨h₂, _, p, .refl, hexp'⟩⟩
          · simp only [if_true] at hos
            subst hos
            rw [hflip, Lattice.Octant.flip_flip] at h₂ hexp'
            exact ⟨⟨h₂, _, p, .refl, hexp'⟩, ⟨h₁, _, p, .refl, hexp⟩⟩
        simp only [hboth] at hsome
        simp [hnone, hsome]
  -- the sector and its least octant
  obtain ⟨hoct, ho8⟩ := octant_octantNum o
  obtain ⟨m, hm⟩ : ∃ m, m ∈ leastOctants pres ∧
      SameSector L.sheets v o (octant m) := by
    have hex : ∃ m, (FurtherTheory.GrigsbyNi.Star.sector pres (octantNum o)).testBit m = true :=
      ⟨_, testBit_sector_self pres _⟩
    obtain ⟨hm8, hms⟩ := (hsector ho8).1 (Nat.find_spec hex)
    rw [hoct] at hms
    refine ⟨Nat.find hex, List.mem_filter.2 ⟨List.mem_range.2 hm8, ?_⟩, hms⟩
    rw [beq_iff_eq]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hi : i < Nat.find hex
    · refine .inr (Bool.eq_false_iff.2 fun hb => Nat.find_min hex hi ?_)
      obtain ⟨hi8, his⟩ := (hsector hm8).1 hb
      exact (hsector ho8).2 ⟨hi8, by rw [hoct]; exact hms.trans his⟩
    · exact .inl hi
  have hm8 : m < 8 := List.mem_range.1 (List.mem_filter.1 hm.1).1
  set R := FurtherTheory.GrigsbyNi.Star.sector pres m with hR
  have hR' : ∀ i, R.testBit i = true ↔ i < 8 ∧ SameSector L.sheets v o (octant i) := fun i => by
    rw [hR, hsector hm8]
    exact and_congr_right fun _ => ⟨hm.2.trans, hm.2.symm.trans⟩
  have hcube : ∀ i, R.testBit i = true → SameRegion L.sheets (octantCube v o) (starCube v i) :=
    fun i hi => ((hR' i).1 hi).2.sameRegion
  have hsides : ∀ s ∈ sides, ∀ hp : pres.testBit s.1 = true,
      ¬(R.testBit s.2.1 = true ∧ R.testBit s.2.2 = true) ∧
      (R.testBit s.2.1 = true → starCube v s.2.2 ∈ K) ∧
      (R.testBit s.2.2 = true → starCube v s.2.1 ∈ K) := by
    intro s hs hp
    obtain ⟨e₁, e₂⟩ := cubeOn_starSquare v s hs
    obtain ⟨up, hup⟩ := h.side (at' s.1 hp)
    have hno : ∀ i, R.testBit i = true → starCube v i ∉ K := fun i hi hk =>
      hc (h.regions _ _ (hcube i hi).symm hk)
    cases up
    · change (starSquare v s.1).cubeOn false ∈ K at hup
      rw [e₁] at hup
      exact ⟨fun hh => hno _ hh.1 hup, fun h₁ => absurd hup (hno _ h₁), fun _ => hup⟩
    · change (starSquare v s.1).cubeOn true ∈ K at hup
      rw [e₂] at hup
      exact ⟨fun hh => hno _ hh.2 hup, fun _ => hup, fun h₁ => absurd hup (hno _ h₁)⟩
  have hmix : boolOps.oneValue pres u R = false := by
    rw [Bool.eq_false_iff, ne_eq, hone hm8]
    rintro ⟨⟨b, hb⟩, -⟩
    refine hmixed ⟨b, fun o' p t' hs' ht' => hb o' p t' ?_ ht'⟩
    rw [hrange] at hs' ⊢
    exact hm.2.symm.trans hs'
  -- the square is a fed face
  obtain ⟨s, hs, hsq, hflip, hlow, hos⟩ := exists_side_octantFace v o₁ q
  obtain ⟨hs12, hl1, hl2, -, -, -, huniq⟩ := sides_spec s hs
  have hps : pres.testBit s.1 = true := (hbit _ hs12).2 (by rw [hsq, ← ht]; exact t.2)
  have hto : R.testBit (if o₁.side q then s.2.2 else s.2.1) = true := by
    rw [hR']
    cases hside : o₁.side q <;> rw [hside] at hos <;>
      simp only [Bool.false_eq_true, if_false, if_true] at hos ⊢
    exacts [⟨hl1, hos ▸ ho⟩, ⟨hl2, hos ▸ ho⟩]
  have hone' : R.testBit s.2.1 != R.testBit s.2.2 := by
    have := (hsides s hs hps).1
    revert hto this
    cases o₁.side q <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      cases R.testBit s.2.1 <;> cases R.testBit s.2.2 <;> simp
  have hface : isFaceIn pres R s.1 = true :=
    List.any_eq_true.2 ⟨s, hs, by simp [hps, hone']⟩
  have hfed : boolOps.fedValue pres u R s.1 = true := by
    have hfan := fanValue_of_hasValence (fun i => decide (starSquare v i ∈ L.squares))
      (fun i => decide (starSquare v i ∈ L.squares) && L.neg (starSquare v i)) hval
    change boolOps.fanValue pres u = true at hfan
    rw [Ops.fanValue, heither, hpremise, hnot] at hfan
    simp only [Bool.not_true, Bool.false_or, every_eq_true] at hfan
    have := hfan _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hm.1, ?_⟩))
    rotate_left
    · refine List.all_eq_true.2 fun s' hs' => ?_
      cases hb : pres.testBit s'.1 with
      | false => rfl
      | true =>
        have := (hsides s' hs' hb).1
        revert this
        rw [← hR]
        cases R.testBit s'.2.1 <;> cases R.testBit s'.2.2 <;> simp
    rw [heither, ← hR, hmix, Bool.false_or, every_eq_true] at this
    exact this _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hs12, hface⟩))
  -- read it
  have hshows : ∀ i (hi : pres.testBit i = true), isFaceIn pres R i = true →
      (Layout.ShowsAt L) v o (!boolOps.signValue u R i) (at' i hi) := by
    intro i hi hfi
    obtain ⟨s', hs', hb⟩ := List.any_eq_true.1 hfi
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
    obtain ⟨⟨rfl, -⟩, hne⟩ := hb
    obtain ⟨-, hl1', hl2', hflip', hget', hlow', huniq'⟩ := sides_spec s' hs'
    have hany : (sides.any fun x => x.1 == s'.1 && R.testBit x.2.1) = R.testBit s'.2.1 := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      exact ⟨fun ⟨x, hx, hb⟩ => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact huniq' x hx hb.1 ▸ hb.2, fun hb => ⟨s', hs', by simp [hb]⟩⟩
    have hfaceEq : starSquare v s'.1 = octantFace v (octant s'.2.1) (planeOf s'.1) := by
      rw [starSquare, hget']
    simp only [Ops.signValue, hany, hu' _ hi]
    cases h₁ : R.testBit s'.2.1
    · have h₂ : R.testBit s'.2.2 = true := by
        cases h₂ : R.testBit s'.2.2
        exacts [absurd (h₁.trans h₂.symm) hne, rfl]
      refine ⟨octant s'.2.2, planeOf s'.1, ((hR' _).1 h₂).2, ?_, ?_⟩
      · rw [hflip', octantFace_flip]; exact hfaceEq
      · rw [hflip', Lattice.Octant.side_flip_self, hlow']
        cases L.neg (starSquare v s'.1) <;> simp [hnot]
    · refine ⟨octant s'.2.1, planeOf s'.1, ((hR' _).1 h₁).2, hfaceEq, ?_⟩
      rw [hlow']
      cases L.neg (starSquare v s'.1) <;> simp
  have hsign : (!boolOps.signValue u R s.1) = (L.neg t == o₁.side q) := by
    have hany : (sides.any fun x => x.1 == s.1 && R.testBit x.2.1) = R.testBit s.2.1 := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      exact ⟨fun ⟨x, hx, hb⟩ => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact huniq x hx hb.1 ▸ hb.2, fun hb => ⟨s, hs, by simp [hb]⟩⟩
    simp only [Ops.signValue, hany, hu' _ hps, hsq, ← ht]
    revert hto hone'
    cases o₁.side q <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      cases R.testBit s.2.1 <;> cases R.testBit s.2.2 <;> cases L.neg t <;>
      simp [hnot]
  have hentry : ∀ i (hi : pres.testBit i = true), boolOps.entryValue pres u R i = true →
      (∃ w, curveChain S next v w ≠ 0 ∧ L.edgeValue (at' i hi) v w ≠ 0) ∨
        ∃ x, (Layout.PassesAt L) S next v x (at' i hi) ∧ ¬L.Faces (octantCube v o) x := by
    intro i hi hv
    simp only [Ops.entryValue, some'_eq_true, List.mem_map] at hv
    obtain ⟨_, ⟨rd, hrd, rfl⟩, hv⟩ := hv
    split_ifs at hv with hany
    swap
    · simp [hbot] at hv
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨f, hf, rfl⟩ := hany
    obtain ⟨w, ε, hε, hciff, hvals, -⟩ := hedge rd hrd
    by_cases hcv : boolOps.curveValue pres u rd = true
    · refine .inl ⟨w, hciff.1 hcv, ?_⟩
      rw [(hvals f hf).2.2]; exact sign_mul_ne_zero hε _
    rw [Bool.not_eq_true] at hcv
    rw [heither, hcv, Bool.false_or, some'_eq_true] at hv
    obtain ⟨_, hmem, hl⟩ := hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at he
    obtain ⟨he, ⟨hne, -⟩, hbey⟩ := he
    have hep := (hvals e he).2.1
    refine .inr ⟨at' e.1 hep, hlone rd hrd hcv e he f hf hep hi (Ne.symm hne) hl, ?_⟩
    rintro ⟨up, hup⟩
    obtain ⟨se, hse, hse1⟩ := exists_sides_of_lt e.1 (hlt _ hep)
    obtain ⟨e₁, e₂⟩ := cubeOn_starSquare v se hse
    rw [hse1] at e₁ e₂
    have hclosed : ∀ a, a ∈ [se.2.1, se.2.2] → starCube v a ∈ K := by
      intro a ha
      have ha8 : a < 8 := by
        obtain ⟨-, h1, h2, -⟩ := sides_spec se hse
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        exacts [h1, h2]
      have hb := List.all_eq_true.1 hbey se hse
      simp only [hse1, bne_self_eq_false, Bool.false_or] at hb
      have := List.all_eq_true.1 hb a ha
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
      obtain ⟨y, hy, s', hs', hs1, hb'⟩ := this
      have hp' : pres.testBit s'.1 = true := hs1 ▸ (hvals y hy).2.1
      rcases hb' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact h.regions _ _ (((hsector ha8).1 h₂).2.sameRegion).symm ((hsides s' hs' hp').2.1 h₁)
      · exact h.regions _ _ (((hsector ha8).1 h₂).2.sameRegion).symm ((hsides s' hs' hp').2.2 h₁)
    cases up
    · change SameRegion L.sheets _ ((starSquare v e.1).cubeOn false) at hup
      rw [e₁] at hup
      exact hc (h.regions _ _ hup.symm (hclosed _ (by simp)))
    · change SameRegion L.sheets _ ((starSquare v e.1).cubeOn true) at hup
      rw [e₂] at hup
      exact hc (h.regions _ _ hup.symm (hclosed _ (by simp)))
  let Fed : ℕ → Prop := fun i => ∀ hi : pres.testBit i = true, isFaceIn pres R i = true →
    (!boolOps.signValue u R i) = (L.neg t == o₁.side q) →
    ∃ g : L.squares, ((∃ w, curveChain S next v w ≠ 0 ∧ L.edgeValue g v w ≠ 0) ∨
        ∃ x, (Layout.PassesAt L) S next v x g ∧ ¬L.Faces (octantCube v o) x) ∧
      (Layout.ShowsAt L) v o (L.neg t == o₁.side q) g ∧
      ReflTransGen (fun a b => (Layout.PassesAt L) S next v a b ∧
        (Layout.ShowsAt L) v o (L.neg t == o₁.side q) b) g (at' i hi)
  have hbase : ∀ i, boolOps.entryValue pres u R i = true → Fed i := fun i hv hi hfi hsg =>
    ⟨at' i hi, hentry i hi hv, hsg ▸ hshows i hi hfi, .refl⟩
  have hstep : ∀ (F : ℕ → Bool), (∀ j, F j = true → Fed j) → ∀ i,
      boolOps.passValue pres u R F i = true → Fed i := by
    intro F hF i hv hi hfi hsg
    simp only [Ops.passValue, some'_eq_true, List.mem_map] at hv
    obtain ⟨_, ⟨rd, hrd, rfl⟩, hv⟩ := hv
    split_ifs at hv with hany
    swap
    · simp [hbot] at hv
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨f, hf, rfl⟩ := hany
    rw [some'_eq_true] at hv
    obtain ⟨_, hmem, hv⟩ := hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hmem
    simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at he
    obtain ⟨he, hne, hfe⟩ := he
    obtain ⟨w, ε, hε, hciff, hvals, -⟩ := hedge rd hrd
    rw [hboth, hboth, Bool.and_eq_true, Bool.and_eq_true] at hv
    obtain ⟨⟨hs1, hl⟩, hFe⟩ := hv
    have hep := (hvals e he).2.1
    obtain ⟨g, hg, hgs, hpath⟩ := hF e.1 hFe hep hfe (by rw [hsame _ _ hs1]; exact hsg)
    refine ⟨g, hg, hgs, hpath.tail ⟨hlone rd hrd ?_ e he f hf hep hi (Ne.symm hne) hl,
      hsg ▸ hshows f.1 hi hfi⟩⟩
    exact curveValue_eq_false he hf (Ne.symm hne) (loneValue_iff.1 hl f hf (Ne.symm hne))
  rw [Ops.fedValue, heither, Bool.or_eq_true] at hfed
  have hfin : Fed s.1 := by
    rcases hfed with hb | hb
    · exact hbase _ hb
    refine hstep _ (fun j hj => ?_) _ hb
    rw [heither, Bool.or_eq_true] at hj
    rcases hj with hj | hj
    exacts [hbase _ hj, hstep _ hbase _ hj]
  obtain ⟨g, hg, hgs, hpath⟩ := hfin hps hface hsign
  exact ⟨g, hg, hgs, (Subtype.ext (hsq.trans ht.symm) : at' s.1 hps = t) ▸ hpath⟩

end FurtherTheory.GrigsbyNi.Layout

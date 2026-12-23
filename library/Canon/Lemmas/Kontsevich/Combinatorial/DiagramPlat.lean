/-
The combinatorial integral of a diagram as the value of a plat.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramValue
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsMarks
import Canon.Lemmas.StrandChord.ClosuresCap

/-!
# A diagram as a plat

Joining the short strands of a decomposed parenthesised diagram into its components is the same
as joining those of every edge and then closing the edges as a plat.  So, without framing, the
combinatorial integral of the diagram is the value of the plat of its events.

* `Kontsevich.ParenthesizedDiagram.closures_glue_edge`: the short strands joined through the
  edges.
* `Kontsevich.ParenthesizedDiagram.toReduced_combinatorialIntegral`: the integral is the value of
  the plat of the events of the diagram.
* `Kontsevich.ParenthesizedDiagram.events_eq_slabEvents`: these events are those of the slabs of
  the diagram.
-/

open StrandChord StrandChord.SlicedPlat
open Autonomous.WordCat (Slab Gen)

namespace Kontsevich

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- The strand of the closed curve number `i` after a strand in its list. -/
theorem getElem_order_succ {n : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}
    (hf : StrandChord.Plat.IsBase τ f) (i : Fin k) (q : ℕ) (hq : q < (StrandChord.Plat.order τ f
        i).length) :
    (StrandChord.Plat.order τ f i)[(q + 1) % (StrandChord.Plat.order τ f i).length]'(Nat.mod_lt _
        (by omega)) =
      if StrandChord.Plat.isUp (StrandChord.Plat.order τ f i)[q] then StrandChord.Plat.partner
          (StrandChord.Plat.order τ f i)[q]
      else τ (StrandChord.Plat.partner (τ.symm (StrandChord.Plat.order τ f i)[q])) := by
  have hlen := StrandChord.Plat.length_order τ f i
  have hlen' := StrandChord.Plat.length_edgeOrder τ f i
  have hq' : q < (StrandChord.Plat.edgeOrder τ f i).length := by omega
  have h := List.formPerm_apply_getElem _ (hf.nodup_edgeOrder i) q hq'
  rw [hf.formPerm_edgeOrder_of_mem (List.getElem_mem hq')] at h
  rw [StrandChord.Plat.getElem_order, StrandChord.Plat.getElem_order, Equiv.symm_apply_apply,
    StrandChord.Plat.isUp_apply hf.parity]
  simp only [hlen, ← hlen']
  rw [← h, StrandChord.Plat.edgeSucc]
  by_cases hu : (StrandChord.Plat.edgeOrder τ f i)[q].val % 2 = 0
  · rw [if_pos hu, if_pos (by simp [StrandChord.Plat.isUp, hu]),
        StrandChord.Plat.apply_odd_rho hf.parity,
      StrandChord.Plat.even_slot hu]
  · rw [if_neg hu, if_neg (by simp [StrandChord.Plat.isUp, hu])]

/-- The height of a short strand among the pieces of its edge, when the turned pieces count. -/
def pieceHeight (s : D.Strand) : ℕ :=
  if D.isUp s.1 then s.1.1 else D.levels.length - s.1.1

/-- The place of a short strand on its closed curve: the number of its edge, then how far along
the edge it lies. -/
noncomputable def curveKey (p : Fin k → D.Strand) (c : Fin k) (s : D.Strand) : ℕ :=
  (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge s) *
      (D.levels.length + 1) +
    (D.levels.length - D.pieceHeight s)

/-- The place on the closed curve grows along a component, except into its first strand. -/
theorem curveKey_lt (p : Fin k → D.Strand) (hp : ∀ c,
    D.componentOf (p c) = c) {c : Fin k} {a b t : D.Strand}
    (ha : D.componentOf a = c) (ht : D.edge t = D.platPerm (StrandChord.Plat.even ((fun c =>
        D.pairBelow (p c)) c)))
    (hlow : ∀ z, D.edge z = D.edge t → z.1.1 ≤ t.1.1) (h : D.Follows a b) (hb : b ≠ t) :
    D.curveKey p c a < D.curveKey p c b := by
  have hf := D.isBase_pairBelow p hp
  have haL := (D.mem_cutPoints_iff.1 a.2).1
  have hbL := (D.mem_cutPoints_iff.1 b.2).1
  have hmem : D.edge a ∈ StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c := by
    rw [hf.mem_order_iff, D.comp_edge p hp, ha]
  have hq : (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge a) <
      (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).length :=
          List.idxOf_lt_length_of_mem hmem
  have hgo : D.edge a = (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c)[
      (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge a)] :=
          (List.getElem_idxOf hq).symm
  have hfirst : ∀ h0 : 0 < (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c))
      c).length,
      (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c)[0] = D.edge t := fun h0 =>
          by
    have hp := hf.period_pos c
    have h2 := StrandChord.Plat.getElem_edgeOrder_even D.platPerm (fun c => D.pairBelow (p c)) c 0
        hp
      (by rw [StrandChord.Plat.length_edgeOrder]; omega)
    simp only [Nat.mul_zero, Function.iterate_zero, id_eq] at h2
    rw [StrandChord.Plat.getElem_order, h2, ht]
  -- passing to the next edge of the closed curve
  have hnext : D.edge b = (if StrandChord.Plat.isUp (D.edge a) then StrandChord.Plat.partner
      (D.edge a)
        else D.platPerm (StrandChord.Plat.partner (D.platPerm.symm (D.edge a)))) →
      D.edge b ≠ D.edge t → D.curveKey p c a < D.curveKey p c b := by
    intro heb hne
    have hsucc := getElem_order_succ hf c _ hq
    rw [← hgo, ← heb] at hsucc
    have hlt : (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge a)
        + 1 <
        (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).length := by
      by_contra hge
      refine hne ?_
      rw [← hsucc, ← hfirst (by omega)]
      congr 1
      rw [show (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge a)
          + 1 =
        (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).length by omega,
            Nat.mod_self]
    simp only [Nat.mod_eq_of_lt hlt] at hsucc
    have hib : (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge b) =
        (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c).idxOf (D.edge a) + 1 :=
            by
      rw [← hsucc, (hf.nodup_order c).idxOf_getElem]
    unfold curveKey
    rw [hib, Nat.add_mul, Nat.one_mul]
    have : D.levels.length - D.pieceHeight a ≤ D.levels.length := Nat.sub_le _ _
    omega
  rcases h with ⟨he, hu, hl⟩ | ⟨hu, hd, -, he, -⟩ | ⟨hd, hu, hl, he, hlow'⟩
  · unfold curveKey pieceHeight
    rw [he, hu]
    cases hua : D.isUp a.1 <;>
      simp only [hua, if_true, Bool.false_eq_true, if_false] at hl ⊢ <;> omega
  · refine hnext (by rw [← D.isUp_eq_isUp_edge, hu, if_pos rfl, he]) fun h => ?_
    have h1 : StrandChord.Plat.isUp (D.edge t) = true := by
      rw [ht, StrandChord.Plat.isUp_apply D.platPerm_mod_two, StrandChord.Plat.isUp_even]
    rw [← h, ← D.isUp_eq_isUp_edge, hd] at h1
    exact Bool.false_ne_true h1
  · refine hnext (by rw [← D.isUp_eq_isUp_edge, hd, if_neg Bool.false_ne_true, he]) fun h => ?_
    have h1 := hlow b h
    have h2 := hlow' t (Or.inr h.symm)
    exact hb (D.edge_injective_level (by omega) h)

/-- Every component is a list of its strands along which the places on its closed curve grow. -/
theorem exists_rotated_strandsAlong (p : Fin k → D.Strand) (hp : ∀ c,
    D.componentOf (p c) = c) (c : Fin k) :
    ∃ l : List D.Strand, D.strandsAlong c ~r l ∧
      ∀ i j (hj : j < l.length) (hij : i < j),
        D.curveKey p c (l[i]'(hij.trans hj)) < D.curveKey p c l[j] := by
  have hf := D.isBase_pairBelow p hp
  obtain ⟨t, ht, hlow⟩ := D.exists_bottom (StrandChord.Plat.even (D.pairBelow (p c)))
  have htc : D.componentOf t = c := by
    rw [← D.comp_edge p hp, ht, hf.comp_apply]
    exact hf.edgeComp_eq ⟨0, by rw [StrandChord.Plat.slot_even]; rfl⟩
  have htm := (D.mem_strandsAlong_iff t c).2 htc
  have hnd := D.nodup_strandsAlong c
  set o := D.strandsAlong c with ho
  refine ⟨o.rotate (o.idxOf t), List.IsRotated.forall o _ |>.symm, fun i j hj hij => ?_⟩
  have hlen : (o.rotate (o.idxOf t)).length = o.length := List.length_rotate _ _
  have hr : o.idxOf t < o.length := List.idxOf_lt_length_of_mem htm
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hstep : D.curveKey p c ((o.rotate (o.idxOf t))[j]'(by omega)) <
        D.curveKey p c (o.rotate (o.idxOf t))[j + 1] := by
      have hmod : (j + o.idxOf t) % o.length < o.length := Nat.mod_lt _ (by omega)
      refine D.curveKey_lt p hp ?_ ht hlow ?_ fun h => ?_
      · exact (D.mem_strandsAlong_iff _ c).1 (List.mem_rotate.1 (List.getElem_mem _))
      · have h := D.follows_strandsAlong c _ (ho ▸ hmod)
        simp only [← ho] at h
        convert h using 1
        · rw [List.getElem_rotate]
        · rw [List.getElem_rotate]
          congr 1
          rw [Nat.mod_add_mod, Nat.add_right_comm]
      · have h0 : (o.rotate (o.idxOf t))[0]'(by omega) = t := by
          rw [List.getElem_rotate]
          simp only [Nat.zero_add, Nat.mod_eq_of_lt hr, List.getElem_idxOf]
        have := (List.nodup_rotate.2 hnd).getElem_inj_iff.1 (h.trans h0.symm)
        omega
    rcases Nat.lt_or_ge i j with h | h
    · exact (ih i (by omega) h).trans hstep
    · obtain rfl : i = j := by omega
      exact hstep

/-- A short strand is one piece of its edge. -/
theorem turnedPiece_injective : Function.Injective fun s => (D.edge s, D.pieceHeight s) :=
  fun a b h => by
    have he : D.edge a = D.edge b := congrArg Prod.fst h
    have hh : D.pieceHeight a = D.pieceHeight b := congrArg Prod.snd h
    have hu : D.isUp a.1 = D.isUp b.1 := by rw [D.isUp_eq_isUp_edge, D.isUp_eq_isUp_edge, he]
    have ha := (D.mem_cutPoints_iff.1 a.2).1
    have hb := (D.mem_cutPoints_iff.1 b.2).1
    refine D.edge_injective_level ?_ he
    unfold pieceHeight at hh
    rw [hu] at hh
    split_ifs at hh <;> omega

variable (R : Type*) [CommRing R]

/-- **The short strands joined through the edges.** -/
theorem closures_glue_edge (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c)
    (x : ChordAlgebra R D.Strand) :
    ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp (StrandChord.Plat.order D.platPerm (fun
        c => D.pairBelow (p c)))
        (ChordAlgebra.glue R (fun a => (a, 0)) StrandChord.Plat.isUp
          (ChordAlgebra.glue R D.edgePiece (fun _ => false) x)) =
      ChordAlgebra.closures R D.componentOf D.strandsAlong
        (ChordAlgebra.glue R (fun s => (s, 0)) (fun s => D.isUp s.1) x) := by
  have hf := D.isBase_pairBelow p hp
  choose o hrot hkey using D.exists_rotated_strandsAlong p hp
  rw [ChordAlgebra.glue_glue R D.edgePiece_injective (fun a b h => (Prod.mk.inj h).1) _ _
      D.turnedPiece_injective (t := fun s => D.isUp s.1) (fun _ => rfl) ?_ ?_,
    ChordAlgebra.closures_glue R (comp := D.componentOf) (o := o) ?_ ?_ D.turnedPiece_injective
      _ ?_ ?_,
    ChordAlgebra.closures_of_isRotated R (fun s i => D.mem_strandsAlong_iff s i)
      D.nodup_strandsAlong hrot]
  · exact fun s => (hrot _).mem_iff.1 ((D.mem_strandsAlong_iff s _).2 rfl)
  · exact fun a => (hf.mem_order_iff a _).2 rfl
  · exact fun s => D.comp_edge p hp s
  · intro a b hab hlt
    have ha : a ∈ o (D.componentOf a) :=
      (hrot _).mem_iff.1 ((D.mem_strandsAlong_iff a _).2 rfl)
    have hb : b ∈ o (D.componentOf a) :=
      (hrot _).mem_iff.1 ((D.mem_strandsAlong_iff b _).2 hab.symm)
    have h := hkey (D.componentOf a)
    have hnd := (hrot (D.componentOf a)).nodup_iff.1 (D.nodup_strandsAlong _)
    generalize o (D.componentOf a) = l at ha hb hlt h hnd
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
    rw [← hia, ← hjb] at hlt
    simp (discharger := exact hnd) only [List.Nodup.idxOf_getElem] at hlt
    have h := h i j hj hlt
    rw [hia, hjb] at h
    unfold curveKey at h
    rcases lt_trichotomy ((StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c))
        (D.componentOf a)).idxOf (D.edge a))
        ((StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) (D.componentOf a)).idxOf
            (D.edge b)) with h' | h' | h'
    · exact Or.inl h'
    · refine Or.inr ⟨(List.idxOf_inj ((hf.mem_order_iff _ _).2 (D.comp_edge p hp a))).1 h', ?_⟩
      show D.pieceHeight b < D.pieceHeight a
      have : D.pieceHeight a ≤ D.levels.length := by
        have := (D.mem_cutPoints_iff.1 a.2).1
        unfold pieceHeight
        split_ifs <;> omega
      rw [h'] at h
      omega
    · have := Nat.mul_le_mul_right (D.levels.length + 1) h'
      rw [Nat.succ_mul] at this
      have : D.levels.length - D.pieceHeight b ≤ D.levels.length := Nat.sub_le _ _
      omega
  · intro a b he hlt
    refine Or.inr ⟨he, ?_⟩
    show if StrandChord.Plat.isUp (D.edge a) then D.levels.length - b.1.1 < D.levels.length - a.1.1
      else D.levels.length - a.1.1 < D.levels.length - b.1.1
    have hu : D.isUp a.1 = D.isUp b.1 := by
      rw [D.isUp_eq_isUp_edge, D.isUp_eq_isUp_edge]
      exact congrArg _ he
    have ha := (D.mem_cutPoints_iff.1 a.2).1
    have hb := (D.mem_cutPoints_iff.1 b.2).1
    change D.pieceHeight a < D.pieceHeight b at hlt
    unfold pieceHeight at hlt
    rw [← hu] at hlt
    rw [← D.isUp_eq_isUp_edge]
    split_ifs at hlt ⊢ <;> omega
  · intro a
    rw [Bool.false_xor]
    exact D.isUp_eq_isUp_edge a

/-- **The integral without framing is the value of a plat.** -/
theorem toReduced_combinatorialIntegral [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsAssociator R Φ) (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) :
    ChordDiagram.Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
      StrandChord.Plat.comb h (eventsWord (2 * D.maxima) (Level.Shape.events D.levels D.dirs) 0 0) (fun c
          => D.pairBelow (p c)) := by
  rw [show StrandChord.Plat.comb h (eventsWord (2 * D.maxima) (Level.Shape.events D.levels D.dirs) 0 0)
      (fun c => D.pairBelow (p c)) =
      StrandChord.Plat.kappaC R (Level.Shape.steps h (2 * D.maxima) D.levels D.dirs 0).right (fun c =>
          D.pairBelow (p c))
        (Level.Shape.steps h (2 * D.maxima) D.levels D.dirs 0).left.val from
    Level.Shape.comb_eventsWord_steps h D.levels D.dirs D.chained (fun c => D.pairBelow (p c)),
    Level.Shape.right_steps_eq, ← D.glue_edgePiece_levels h]
  funext d
  apply Subtype.ext
  rw [ChordDiagram.Space.Completed.toReduced_apply, StrandChord.Plat.kappaC_apply,
    CompletedChordAlgebra.component_glue]
  change _ = StrandChord.Plat.kappa R D.platPerm (fun c => D.pairBelow (p c)) _
  rw [StrandChord.Plat.kappa_of_isBase R (D.isBase_pairBelow p hp), D.closures_glue_edge R p hp,
    ← CompletedChordAlgebra.component_glue]
  rfl

/-- The events of a diagram are those of its slabs. -/
theorem events_eq_slabEvents : Level.Shape.events D.levels D.dirs = Plat.slabEvents D.slabWord := by
  have key : ∀ (ls : List Level.Shape) (o : List (List Bool)), Level.Shape.events ls o =
      (List.range ls.length).flatMap fun j =>
        ((ls[j]?).map fun l => l.event (o.getD j []) (o.getD (j + 1) [])).getD [] := by
    intro ls
    induction ls with
    | nil => intro o; rfl
    | cons l ls ih =>
      intro o
      rw [Level.Shape.events, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
        List.flatMap_map]
      simp [Level.Shape.headI_eq_getD]
  have hrev : ∀ L : List ℕ, Plat.slabEvents (L.map D.window).reverse.flatten =
      L.flatMap fun j => Plat.slabEvents (D.window j) := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.map_cons, List.reverse_cons, List.flatten_append, List.flatMap_cons, ← ih]
      simp [Plat.slabEvents]
  rw [key, slabWord, hrev]
  refine List.flatMap_congr fun j hj' => ?_
  have hj : j < D.levels.length := List.mem_range.1 hj'
  have hw := D.length_dirs hj
  have hw'' := (Level.Shape.dirs_of_orientedRow (D.oriented hj)).2.1
  rw [Level.Shape.cutWidth_eq hj] at hw
  simp only [window, List.getElem?_eq_getElem hj, Option.bind_some, Option.map_some,
      Option.getD_some]
  generalize D.levels[j] = l at hw hw''
  cases l with
  | @crossing pos t i hp =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hp
    have hi : i < t.length := hp
    simp only [Level.Shape.event, slab, Option.toList_some, Plat.slabEvents, List.map_cons, List.map_nil,
      List.reverse_singleton, Plat.eventOfSlab, signs, List.length_take, List.length_map,
      List.cons.injEq, and_true]
    congr 1
    omega
  | @cap t i hp =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hp
    have hi : i < t.length := hp
    simp only [Level.Shape.event, slab, Option.toList_some, Plat.slabEvents, List.map_cons, List.map_nil,
      List.reverse_singleton, Plat.eventOfSlab, signs, List.length_take, List.length_map,
      List.cons.injEq, and_true, isUp]
    congr 1
    omega
  | @cup t i hp =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hp
    have hi : i < t.length := hp
    simp only [Level.Shape.event, slab, Option.toList_some, Plat.slabEvents, List.map_cons, List.map_nil,
      List.reverse_singleton, Plat.eventOfSlab, signs, List.length_take, List.length_map,
      List.cons.injEq, and_true, isUp]
    congr 1
    omega
  | @move rev t i A B C hp => rfl

end ParenthesizedDiagram

end Kontsevich

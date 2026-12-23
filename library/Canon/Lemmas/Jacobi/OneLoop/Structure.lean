/-
Connected open diagrams with no loop and with one loop.
-/
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.Jacobi.ClosedDeframe
import Canon.Lemmas.Jacobi.Turn
import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Open diagrams with few loops

Among open diagrams with one colour a diagram with a vertex that carries two legs vanishes, as
exchanging the two legs reverses the cyclic order at the vertex.  So a connected diagram with a
trivalent vertex and more legs than vertices vanishes, and one with as many legs as vertices is
zero or a sign times a wheel: every vertex then carries one leg and the other edges form a
circle.

## Main results

* `Jacobi.of_eq_zero_of_two_legs`: a vertex with two legs.
* `Jacobi.of_eq_zero_of_card_lt`: more legs than vertices.
* `Jacobi.exists_of_eq_smul_wheel`: as many legs as vertices.
* `Jacobi.wheel_eq_zero_of_odd`: wheels with an odd number of spokes vanish.
-/

noncomputable section

namespace Jacobi

open TangleDiagram TangleSpace

variable {k : Type*} [Field k] [CharZero k]


/-- Two lists of all the elements of a type without repetition are rearrangements. -/
theorem perm_of_forall_mem {α : Type*} {l l' : List α} (h : l.Nodup) (h' : l'.Nodup)
    (hl : ∀ a, a ∈ l) (hl' : ∀ a, a ∈ l') : l.Perm l' :=
  (List.perm_ext_iff_of_nodup h h').mpr fun a => ⟨fun _ => hl' a, fun _ => hl a⟩

/-- **A diagram with a vertex that carries two legs vanishes.** -/
theorem of_eq_zero_of_two_legs (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3} (hij : i ≠ j)
    {l l' : D.L} (hl : D.graph.pair (Sum.inl (v, i)) = Sum.inr l)
    (hl' : D.graph.pair (Sum.inl (v, j)) = Sum.inr l') : of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
  have hiso : Iso (fun _ : Unit => SiteKind.asterisk) D (D.swapSlots v i j) := by
    refine Iso.of_pair (Equiv.refl _) (Equiv.swap l l') (fun x => ?_) fun _ =>
      perm_of_forall_mem (D.legs_nodup _) ((D.legs_nodup _).map (Equiv.swap l l').injective)
        (fun a => D.mem_legs_unit a)
        fun a => List.mem_map.mpr ⟨Equiv.swap l l' a, D.mem_legs_unit _, Equiv.swap_apply_self _ _ _⟩
    set σ : Equiv.Perm (HalfEdge D.V D.L) := Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) with hσ
    set τ : Equiv.Perm (HalfEdge D.V D.L) := Equiv.swap (Sum.inr l) (Sum.inr l') with hτ
    have he : ∀ y, halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap l l') y = τ y := by
      rintro (⟨w, m⟩ | m)
      · exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
      · change Sum.inr (Equiv.swap l l' m) = τ (Sum.inr m)
        exact Sum.inr_injective.swap_apply l l' m |>.symm
    have key : ∀ y, σ (D.graph.pair (σ (τ y))) = τ (D.graph.pair y) := by
      have h1 : D.graph.pair (Sum.inr l) = Sum.inl (v, i) := by rw [← hl, D.graph.pair_pair]
      have h2 : D.graph.pair (Sum.inr l') = Sum.inl (v, j) := by rw [← hl', D.graph.pair_pair]
      intro y
      by_cases a : y = Sum.inl (v, i)
      · subst a
        simp [σ, τ, hl, hl', Equiv.swap_apply_def]
      by_cases b : y = Sum.inl (v, j)
      · subst b
        simp [σ, τ, hl, hl', Equiv.swap_apply_def]
      by_cases c : y = Sum.inr l
      · subst c
        simp [σ, τ, h1, h2, Equiv.swap_apply_def]
      by_cases d : y = Sum.inr l'
      · subst d
        simp [σ, τ, h1, h2, Equiv.swap_apply_def]
      rw [Equiv.swap_apply_of_ne_of_ne c d, Equiv.swap_apply_of_ne_of_ne a b,
        Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne]
      all_goals intro h
      all_goals
        first
        | exact a (D.graph.pair.injective (h.trans hl.symm))
        | exact b (D.graph.pair.injective (h.trans hl'.symm))
        | exact c (D.graph.pair.injective (h.trans h1.symm))
        | exact d (D.graph.pair.injective (h.trans h2.symm))
    change σ (D.graph.pair (σ.symm (halfEdgeEquiv _ _ x))) = halfEdgeEquiv _ _ (D.graph.pair x)
    rw [he, he, Equiv.symm_swap]
    exact key x
  have h := of_iso (k := k) hiso
  rw [of_swapSlots D v hij, neg_eq_iff_add_eq_zero, ← two_smul k] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- In a connected diagram with a trivalent vertex every leg ends at a vertex. -/
theorem exists_pair_inr_eq_inl {D : TangleDiagram Unit} (hc : D.graph.Connected) (v : D.V)
    (l : D.L) : ∃ x : D.V × Fin 3, D.graph.pair (Sum.inr l) = Sum.inl x := by
  rcases h : D.graph.pair (Sum.inr l) with x | l'
  · exact ⟨x, rfl⟩
  · exact absurd h (pair_inr_ne_inr_of_connected hc v l l')

/-- A connected diagram with a vertex and more legs than vertices vanishes. -/
theorem of_eq_zero_of_card_lt (D : TangleDiagram Unit) (hc : D.graph.Connected) (v : D.V)
    (h : Fintype.card D.V < Fintype.card D.L) : of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
  choose x hx using exists_pair_inr_eq_inl hc v
  obtain ⟨l, l', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun m => (x m).1) h
  refine of_eq_zero_of_two_legs D (x l).1 (i := (x l).2) (j := (x l').2) ?_ (l := l) (l' := l')
    ?_ ?_
  · intro e
    exact hne (Sum.inr_injective (D.graph.pair.injective
      ((hx l).trans ((congrArg Sum.inl (Prod.ext he e)).trans (hx l').symm))))
  · rw [show ((x l).1, (x l).2) = x l from rfl, ← hx l, D.graph.pair_pair]
  · rw [he, show ((x l').1, (x l').2) = x l' from rfl, ← hx l', D.graph.pair_pair]

/-- The offsets of the two slots beside the slot of the leg. -/
private def off : Bool → Fin 3
  | false => 1
  | true => 2

/-- **A connected diagram with as many legs as vertices** is zero or a multiple of a wheel. -/
theorem exists_of_eq_smul_wheel (D : TangleDiagram Unit) (hc : D.graph.Connected)
    (h : Fintype.card D.V = Fintype.card D.L) :
    ∃ c : k, of k (fun _ : Unit => SiteKind.asterisk) D = c • wheel k (Fintype.card D.V) := by
  obtain ⟨v₀⟩ : Nonempty D.V := by
    rcases hc.1 with ⟨v | l⟩
    · exact ⟨v⟩
    · exact Fintype.card_pos_iff.mp (h ▸ Fintype.card_pos_iff.mpr ⟨l⟩)
  choose x hx using exists_pair_inr_eq_inl hc v₀
  by_cases hinj : Function.Injective fun m => (x m).1
  swap
  · obtain ⟨l, l', he, hne⟩ := Function.not_injective_iff.mp hinj
    refine ⟨0, ?_⟩
    rw [zero_smul]
    refine of_eq_zero_of_two_legs D (x l).1 (i := (x l).2) (j := (x l').2) ?_ (l := l) (l' := l')
      ?_ ?_
    · intro e
      exact hne (Sum.inr_injective (D.graph.pair.injective
        ((hx l).trans ((congrArg Sum.inl (Prod.ext he e)).trans (hx l').symm))))
    · rw [show ((x l).1, (x l).2) = x l from rfl, ← hx l, D.graph.pair_pair]
    · rw [he, show ((x l').1, (x l').2) = x l' from rfl, ← hx l', D.graph.pair_pair]
  classical
  set g : D.V ≃ D.L := (Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, h.symm⟩)).symm with hg
  set a : D.V → Fin 3 := fun v => (x (g v)).2
  have hxg : ∀ v, x (g v) = (v, a v) := fun v => Prod.ext
    (Equiv.ofBijective_apply_symm_apply (fun m => (x m).1) _ v) rfl
  have hleg : ∀ v, D.graph.pair (Sum.inl (v, a v)) = Sum.inr (g v) := fun v => by
    rw [← hxg, ← hx (g v), D.graph.pair_pair]
  have hleg' : ∀ v, D.graph.pair (Sum.inr (g v)) = Sum.inl (v, a v) := fun v => by
    rw [hx, hxg]
  -- the half-edges along the circle
  set slot : D.V × Bool → HalfEdge D.V D.L := fun y => Sum.inl (y.1, a y.1 + off y.2) with hslot
  have hoff : ∀ v b, a v + off b ≠ a v := fun v b e => by
    rw [add_eq_left] at e
    cases b <;> exact absurd e (by decide)
  have hP' : ∀ y, ∃ z, D.graph.pair (slot y) = slot z := by
    intro y
    rcases hy : D.graph.pair (slot y) with ⟨w, m⟩ | l
    · have hm : m ≠ a w := by
        rintro rfl
        have := congrArg D.graph.pair hy
        rw [D.graph.pair_pair, hleg] at this
        exact Sum.inl_ne_inr this
      have h3 : ∀ s t : Fin 3, s ≠ t → s = t + 1 ∨ s = t + 2 := by decide
      rcases h3 m (a w) hm with rfl | rfl
      · exact ⟨(w, false), rfl⟩
      · exact ⟨(w, true), rfl⟩
    · have := congrArg D.graph.pair hy
      rw [D.graph.pair_pair, ← g.apply_symm_apply l, hleg'] at this
      obtain ⟨hv, hs⟩ := Prod.mk.inj (Sum.inl_injective this)
      exact absurd (hs.trans (congrArg a hv.symm)) (hoff _ _)
  choose P hP using hP'
  have hslot_inj : Function.Injective slot := by
    rintro ⟨v, b⟩ ⟨w, c⟩ e
    obtain ⟨rfl, e2⟩ := Prod.mk.inj (Sum.inl_injective e)
    refine Prod.ext rfl ?_
    have := add_left_cancel e2
    cases b <;> cases c <;> simp [off] at this ⊢
  have hPP : ∀ y, P (P y) = y := fun y => hslot_inj (by rw [← hP, ← hP, D.graph.pair_pair])
  have hPne : ∀ y, P y ≠ y := fun y e => D.graph.pair_ne (slot y) (by rw [hP, e])
  set r : D.V × Bool → D.V × Bool := fun y => (y.1, !y.2) with hr
  have hrr : ∀ y, r (r y) = y := fun y => by simp [r]
  have hrne : ∀ y, r y ≠ y := fun y e => by simpa [r] using congrArg Prod.snd e
  set T : D.V × Bool → D.V × Bool := fun y => r (P y) with hT
  have hTinj : Function.Injective T := fun y z e => by
    simpa [T, hrr, hPP] using congrArg (fun w => P (r w)) e
  have hflip : ∀ m y, T^[m] (r (T^[m] y)) = r y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply' T m,
        show T (r (T (T^[m] y))) = r (T^[m] y) by simp [T, hrr, hPP]]
      exact ih y
  have hnever : ∀ m y, T^[m] y ≠ r y := by
    intro m y e
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hh := hflip q y
      rw [← e, Function.iterate_add_apply] at hh
      exact hrne _ ((hTinj.iterate q) hh)
    · have hh := hflip q y
      rw [← e, show 2 * q + 1 = q + (q + 1) by ring, Function.iterate_add_apply,
        Function.iterate_succ_apply'] at hh
      have hh' := (hTinj.iterate q) hh
      exact hPne (T^[q] y) (by simpa [T, hrr] using congrArg r hh'.symm)
  set y₀ : D.V × Bool := (v₀, false) with hy₀
  set p := Function.minimalPeriod T y₀ with hp
  have hper : y₀ ∈ Function.periodicPts T := hTinj.mem_periodicPts y₀
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hTp : T^[p] y₀ = y₀ := Function.iterate_minimalPeriod
  have hvinj : ∀ i i', i ≤ i' → i' < p → (T^[i] y₀).1 = (T^[i'] y₀).1 → i = i' := by
    intro i i' hii hi' e
    have e' : T^[i' - i] (T^[i] y₀) = T^[i'] y₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hii]
    by_cases hb : (T^[i] y₀).2 = (T^[i'] y₀).2
    · exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.mpr (lt_of_le_of_lt hii hi'))
        (Set.mem_Iio.mpr hi') (Prod.ext e hb)
    · refine absurd ?_ (hnever (i' - i) (T^[i] y₀))
      rw [e']
      refine Prod.ext e.symm ?_
      change (T^[i'] y₀).2 = !(T^[i] y₀).2
      revert hb
      generalize (T^[i] y₀).2 = b
      generalize (T^[i'] y₀).2 = c
      cases b <;> cases c <;> simp
  set f₀ : Fin p → D.V := fun i => (T^[(i : ℕ)] y₀).1 with hf₀
  have hf₀inj : Function.Injective f₀ := by
    intro i i' e
    rcases le_total (i : ℕ) i' with hl | hl
    · exact Fin.ext (hvinj _ _ hl i'.2 e)
    · exact Fin.ext (hvinj _ _ hl i.2 e.symm).symm
  have hnext : ∀ i : Fin p, T (T^[(i : ℕ)] y₀) = T^[(finRotate p i : ℕ)] y₀ := by
    intro i
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
    rw [← Function.iterate_succ_apply' T]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.2) with he | he
    · have : (finRotate p i : ℕ) = 0 := by
        clear_value p
        subst hp'
        rw [coe_finRotate, if_pos (Fin.ext (by simp at he ⊢; omega))]
      rw [this]
      exact (congrArg (fun t => T^[t] y₀) he).trans hTp
    · have : (finRotate p i : ℕ) = i + 1 := by
        clear_value p
        subst hp'
        rw [coe_finRotate, if_neg fun h => by simp [h] at he]
      rw [this]
  have hPnext : ∀ i : Fin p, P (T^[(i : ℕ)] y₀) = r (T^[(finRotate p i : ℕ)] y₀) := fun i => by
    rw [← hnext]
    simp [T, hrr]
  have hPprev : ∀ i : Fin p, P (r (T^[(i : ℕ)] y₀)) = T^[((finRotate p).symm i : ℕ)] y₀ :=
    fun i => by
      conv_lhs => rw [← (finRotate p).apply_symm_apply i, ← hPnext, hPP]
  have hsurj : Function.Surjective f₀ := by
    let Q : D.V ⊕ D.L → Prop :=
      Sum.elim (fun v => v ∈ Set.range f₀) fun l => g.symm l ∈ Set.range f₀
    have hstep : ∀ y : HalfEdge D.V D.L, Q (Diagram.vertexOf y) →
        Q (Diagram.vertexOf (D.graph.pair y)) := by
      rintro (⟨v, m⟩ | l) hy
      · obtain ⟨i, rfl⟩ := hy
        by_cases hm : m = a (f₀ i)
        · rw [hm, hleg]
          exact ⟨i, (g.symm_apply_apply _).symm⟩
        · obtain ⟨b, rfl⟩ : ∃ b, m = a (f₀ i) + off b := by
            have h3 : ∀ s t : Fin 3, s ≠ t → s = t + 1 ∨ s = t + 2 := by decide
            rcases h3 m _ hm with e | e
            · exact ⟨false, e⟩
            · exact ⟨true, e⟩
          have hy : (f₀ i, b) = T^[(i : ℕ)] y₀ ∨ (f₀ i, b) = r (T^[(i : ℕ)] y₀) := by
            simp only [f₀, r, Prod.ext_iff, true_and]
            generalize (T^[(i : ℕ)] y₀).2 = c
            cases b <;> cases c <;> simp
          change Q (Diagram.vertexOf (D.graph.pair (slot (f₀ i, b))))
          rw [hP]
          rcases hy with e | e
          · exact ⟨finRotate p i, by rw [e, hPnext]⟩
          · exact ⟨(finRotate p).symm i, by rw [e, hPprev]⟩
      · rw [← g.apply_symm_apply l, hleg']
        exact hy
    intro v
    have : ∀ b, D.graph.Linked (Sum.inl v₀) b → Q b := fun b hlink => by
      induction hlink with
      | refl => exact ⟨⟨0, hp0⟩, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨z, hz, hz'⟩ := hbc
        exact hz' ▸ hstep z (hz ▸ ih)
    exact this _ (hc.2 _ (Sum.inl v))
  set f : Fin p ≃ D.V := Equiv.ofBijective f₀ ⟨hf₀inj, hsurj⟩
  set S : List (Fin p) := (Finset.univ.filter fun i : Fin p => (T^[(i : ℕ)] y₀).2 = true).toList
  have hS : ∀ i, i ∈ S ↔ (T^[(i : ℕ)] y₀).2 = true := fun i => by simp [S]
  let φ := (wheelDiagram p).flipPerm S
  let ψ : HalfEdge (Fin p) (Fin p) → HalfEdge D.V D.L := fun z =>
    turnMap f (f.trans g) (fun i => a (f i)) (φ z)
  have hψl : ∀ (i : Fin p) (j : Fin 3),
      ψ (Sum.inl (i, j)) =
        Sum.inl (f i, (if i ∈ S then Equiv.swap 1 2 j else j) + a (f i)) := fun i j => by
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      exact congrArg (turnMap f (f.trans g) fun i => a (f i))
        ((wheelDiagram p).flipPerm_inl (Finset.nodup_toList _) hi j)
    · rw [if_neg hi]
      exact congrArg (turnMap f (f.trans g) fun i => a (f i))
        ((wheelDiagram p).flipPerm_inl_of_notMem hi j)
  have hψ0 : ∀ i : Fin p, ψ (Sum.inl (i, 0)) = Sum.inl (f i, a (f i)) := fun i => by
    rw [hψl, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, ite_self, zero_add]
  have hψ1 : ∀ i : Fin p, ψ (Sum.inl (i, 1)) = slot (T^[(i : ℕ)] y₀) ∧
      ψ (Sum.inl (i, 2)) = slot (r (T^[(i : ℕ)] y₀)) := fun i => by
    have key : ∀ b : Bool, (T^[(i : ℕ)] y₀).2 = b → ∀ c : Bool, slot (if c then r (T^[(i : ℕ)] y₀) else
        T^[(i : ℕ)] y₀) = Sum.inl (f i, a (f i) + off (if c then !b else b)) := fun b hb c => by
      cases c <;> exact congrArg (fun t => (Sum.inl (f i, a (f i) + off t) : HalfEdge D.V D.L))
        (by simp [r, hb])
    by_cases hi : i ∈ S
    · have hb := key true ((hS i).mp hi)
      exact ⟨by rw [hψl, if_pos hi]; exact Eq.trans (by rw [add_comm]; rfl) (hb false).symm,
        by rw [hψl, if_pos hi]; exact Eq.trans (by rw [add_comm]; rfl) (hb true).symm⟩
    · have hb := key false (by simpa [hS] using hi)
      exact ⟨by rw [hψl, if_neg hi]; exact Eq.trans (by rw [add_comm]; rfl) (hb false).symm,
        by rw [hψl, if_neg hi]; exact Eq.trans (by rw [add_comm]; rfl) (hb true).symm⟩
  have hψr : ∀ i : Fin p, ψ (Sum.inr i) = Sum.inr (g (f i)) := fun i =>
    congrArg (turnMap f (f.trans g) fun i => a (f i)) ((wheelDiagram p).flipPerm_inr S i)
  have hψ : ∀ z, D.graph.pair (ψ z) = ψ ((wheelGraph p).pair z) := by
    rintro (⟨i, j⟩ | i)
    · fin_cases j
      · change D.graph.pair (ψ (Sum.inl (i, 0))) = ψ (Sum.inr i)
        rw [hψ0, hψr, hleg]
      · change D.graph.pair (ψ (Sum.inl (i, 1))) = ψ (Sum.inl (finRotate p i, 2))
        rw [(hψ1 i).1, (hψ1 _).2, hP, hPnext]
      · change D.graph.pair (ψ (Sum.inl (i, 2))) = ψ (Sum.inl ((finRotate p).symm i, 1))
        rw [(hψ1 i).2, (hψ1 _).1, hP, hPprev]
    · change D.graph.pair (ψ (Sum.inr i)) = ψ (Sum.inl (i, 0))
      rw [hψ0, hψr, hleg']
  have hof : of k (fun _ : Unit => SiteKind.asterisk) D = of k (fun _ : Unit => SiteKind.asterisk) ((wheelDiagram p).flip S) := by
    refine of_eq_of_turnMap (D := (wheelDiagram p).flip S) (E := D) f (f.trans g)
      (fun i => a (f i)) (fun y => ?_) fun _ => ?_
    · obtain ⟨z, rfl⟩ := φ.surjective y
      refine (hψ z).trans (congrArg (turnMap f (f.trans g) fun i => a (f i)) ?_)
      exact (Diagram.map_pair_apply φ (wheelDiagram p).graph z).symm
    · exact perm_of_forall_mem (D.legs_nodup _)
        (((wheelDiagram p).legs_nodup ()).map (f.trans g).injective) (fun l => D.mem_legs_unit l)
        fun l => List.mem_map.mpr ⟨(f.trans g).symm l, List.mem_finRange _,
          (f.trans g).apply_symm_apply l⟩
  have hcard : Fintype.card D.V = p := by
    rw [← Fintype.card_fin p]
    exact (Fintype.card_congr f).symm
  refine ⟨(-1) ^ S.length, ?_⟩
  rw [hcard]
  refine hof.trans ((of_flip (wheelDiagram p) S).trans ((Int.cast_smul_eq_zsmul k _ _).symm.trans ?_))
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- **A wheel with an odd number of spokes vanishes.** -/
theorem wheel_eq_zero_of_odd {n : ℕ} (hn : Odd n) : wheel k n = 0 := by
  have hw : ∀ c : Fin n → Unit, of k (fun _ : Unit => SiteKind.asterisk) (colouredWheel c) = wheel k n := fun c => by
    refine of_iso (Iso.of_pair (D := wheelDiagram n) (E := colouredWheel c) (Equiv.refl _)
      (Equiv.refl _) (fun y => ?_) fun _ => perm_of_forall_mem ((colouredWheel c).legs_nodup _)
        (((wheelDiagram n).legs_nodup _).map Function.injective_id) (fun l => mem_legs_unit _ l)
        fun l => List.mem_map.mpr ⟨l, List.mem_finRange _, rfl⟩)
    have hid : ∀ z : HalfEdge (Fin n) (Fin n),
        halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) z = z := fun z => by
      rcases z with ⟨v, i⟩ | l <;> rfl
    exact (congrArg _ (hid y)).trans (hid _).symm
  have h := of_colouredWheel_rev (k := k) (fun _ : Unit => SiteKind.asterisk) (fun _ : Fin n => ()) fun _ => Or.inl rfl
  simp only [hw] at h
  rw [hn.neg_one_pow, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul k] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

end Jacobi

end

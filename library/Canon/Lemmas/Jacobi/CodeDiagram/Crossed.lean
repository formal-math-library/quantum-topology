import Canon.Lemmas.Jacobi.CodeDiagram.Class
import Canon.Lemmas.Jacobi.ConwayWeight

/-!
# The Alexander–Conway weight system on the Jacobi diagrams on one circle

The state sum of the Alexander–Conway weight system is defined on the closed diagrams, in which
every trivalent vertex is joined to the Wilson loop by a chain of edges. A chord diagram with
support one circle may have components without univalent vertices; sending these diagrams to
zero and the others to their state sum gives a linear functional on the space of Jacobi diagrams
on one circle. It vanishes on the diagrams in which an edge joins two univalent vertices that
are neighbours on the circle, and it is `1` on the chord diagram of two crossing chords.

## Main results

* `Jacobi.ListedDiagram.conwaySum`: the state sum of a diagram on one circle.
* `Jacobi.SupportSpace.conwayFunctional`: the functional on the space of diagrams.
* `Jacobi.SupportSpace.exists_functional_crossed`: a functional that vanishes on the diagrams
  with an isolated chord between neighbours and is `1` on two crossing chords.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

namespace TangleDiagram

/-- The state sum vanishes on a closed diagram in which an edge joins two legs that follow each
other on the Wilson loop: in every state the boundary walk of the ribbon graph returns at once
to the first of the two legs, so that it does not run through all half-edges in one cycle. -/
theorem conwayState_eq_zero_of_pair_next (T : TangleDiagram Unit) {p q : T.L} {l : List T.L}
    (hl : (T.legs ()).IsRotated (p :: q :: l))
    (hpq : T.graph.pair (Sum.inr p) = Sum.inr q) : T.conwayState = 0 := by
  have hnd : (p :: q :: l).Nodup := hl.nodup_iff.mp (T.legs_nodup ())
  have hne : q ≠ p := by
    rintro rfl
    simp at hnd
  have hform : (T.legs ()).formPerm p = q := by
    rw [List.formPerm_eq_of_isRotated (T.legs_nodup ()) hl]
    exact List.formPerm_apply_head _ _ _ hnd
  have hfix : ∀ s, T.ribbonFace s (Sum.inr p) = Sum.inr p := by
    intro s
    rw [ribbonFace, Equiv.Perm.mul_apply, hpq]
    show Sum.inr (((T.legs ()).formPerm)⁻¹ q) = Sum.inr p
    rw [Equiv.Perm.inv_eq_iff_eq.mpr hform.symm]
  refine Finset.sum_eq_zero fun s _ => if_neg fun h => ?_
  obtain ⟨i, hi⟩ := h (Sum.inr p) (Sum.inr q)
  rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (hfix s)] at hi
  exact hne (Sum.inr_injective hi).symm

end TangleDiagram

namespace ListedDiagram

variable {X : Type}

/-- Every trivalent vertex of the diagram is joined to a univalent vertex by a chain of edges:
no component of the dashed graph is without univalent vertices. -/
def AllLinked (D : ListedDiagram X) : Prop :=
  ∀ v : D.V, ∃ l : D.L, D.graph.Linked (Sum.inl v) (Sum.inr l)

/-- A diagram on one circle in which every trivalent vertex is joined to a univalent vertex, as
a closed diagram on the Wilson loop. -/
def toClosedTangle (D : ListedDiagram (Fin 1)) (h : D.AllLinked) : TangleDiagram Unit where
  V := D.V
  L := D.L
  graph := D.graph
  legs := fun _ => D.legs 0
  legs_nodup := fun _ => D.legs_nodup 0
  legs_disjoint := fun s t hst => absurd (Subsingleton.elim s t) hst
  legs_cover := fun l => by
    obtain ⟨x, hx⟩ := D.legs_cover l
    exact ⟨(), by rwa [Subsingleton.elim 0 x]⟩
  linked_leg := h

open Classical in
/-- The state sum of the Alexander–Conway weight system of a diagram on one circle: the state
sum of the closed diagram if every trivalent vertex is joined to a univalent vertex, and `0` if
some component of the dashed graph has no univalent vertex. -/
def conwaySum (D : ListedDiagram (Fin 1)) : ℤ :=
  if h : D.AllLinked then (D.toClosedTangle h).conwayState else 0

theorem conwaySum_eq (D : ListedDiagram (Fin 1)) (h : D.AllLinked) :
    D.conwaySum = (D.toClosedTangle h).conwayState :=
  dif_pos h

theorem conwaySum_eq_zero (D : ListedDiagram (Fin 1)) (h : ¬ D.AllLinked) : D.conwaySum = 0 :=
  dif_neg h

/-! ### Diagrams without components free of univalent vertices -/

/-- Identified diagrams have components without univalent vertices together. -/
theorem AllLinked.of_iso {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E)
    (hD : D.AllLinked) : E.AllLinked := by
  obtain ⟨f, g, hG, -⟩ := h
  have hv : ∀ z : HalfEdge D.V D.L,
      Diagram.vertexOf (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g z) =
        Sum.map f g (Diagram.vertexOf z) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  intro w
  obtain ⟨l, hl⟩ := hD (f.symm w)
  refine ⟨g l, ?_⟩
  rw [hG]
  have key := Diagram.Linked.map
    (E := D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))
    (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)
    (fun x => Diagram.map_pair_apply _ _ x)
    (fun x y hxy => by rw [hv, hv, hxy]; exact Diagram.Linked.refl _ _)
    hl (Sum.inl (f.symm w, 0)) (Sum.inr l) rfl rfl
  rw [hv, hv] at key
  simpa [Diagram.vertexOf] using key

private theorem conj_conj_swap {V L : Type*} [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (a b : HalfEdge V L) : (G.conj (Equiv.swap a b)).conj (Equiv.swap a b) = G := by
  rw [← Diagram.conj_mul, Equiv.swap_mul_self, Diagram.conj_one]

/-- Reversing the cyclic order at a trivalent vertex does not change which vertices are joined
to univalent vertices. -/
theorem allLinked_swapSlots_iff (D : ListedDiagram X) (v : D.V) (i j : Fin 3) :
    (D.swapSlots v i j).AllLinked ↔ D.AllLinked := by
  constructor
  · intro h u
    obtain ⟨l, hl⟩ := h u
    have h2 : ((D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).conj
        (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).Linked (Sum.inl u) (Sum.inr l) :=
      Diagram.Linked.conj_swap_slots v i j hl
    rw [conj_conj_swap] at h2
    exact ⟨l, h2⟩
  · intro h u
    obtain ⟨l, hl⟩ := h u
    exact ⟨l, Diagram.Linked.conj_swap_slots v i j hl⟩

/-- The exchange of partners of an IHX relation does not change which vertices are joined to
univalent vertices. -/
theorem allLinked_conj_swap_ihx_iff (D : ListedDiagram X) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {j : Fin 3} (hj : j ≠ 0) :
    (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).AllLinked ↔ D.AllLinked := by
  have hs : ∀ u : D.V, Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, j))
      (Sum.inl (u, 0)) = Sum.inl (u, 0) := fun u =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm hj])
  have hD' : (D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0))
      = Sum.inl (w, 0) := by
    rw [Diagram.map_pair, Equiv.symm_swap, hs, hD, hs]
  constructor
  · intro h u
    obtain ⟨l, hl⟩ := h u
    have h2 : ((D.graph.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).conj
        (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).Linked (Sum.inl u) (Sum.inr l) :=
      Diagram.Linked.conj_swap_ihx hD' (by decide) hj hl
    rw [conj_conj_swap] at h2
    exact ⟨l, h2⟩
  · intro h u
    obtain ⟨l, hl⟩ := h u
    exact ⟨l, Diagram.Linked.conj_swap_ihx hD (by decide) hj hl⟩

/-- Merging two univalent vertices at a new trivalent vertex leaves every trivalent vertex
joined to a univalent vertex. -/
theorem AllLinked.fuse {D : ListedDiagram X} (h : D.AllLinked) (p q : D.L) (hpq : p ≠ q) :
    (D.fuse p q hpq).AllLinked :=
  Diagram.fuse_linked_leg D.graph p q hpq
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [D.graph.pair_ne]
      · fin_cases a <;> simp) h

/-- If every trivalent vertex is joined to a univalent vertex after two univalent vertices are
merged at a new trivalent vertex, then this was so before: a chain of edges from a vertex to a
univalent vertex of the new diagram is a chain of the old diagram up to the first time it meets
the new vertex, where it arrives at one of the two merged vertices. -/
theorem AllLinked.of_fuse {D : ListedDiagram X} {p q : D.L} {hpq : p ≠ q}
    (h : (D.fuse p q hpq).AllLinked) : D.AllLinked := by
  intro v
  by_contra hv
  have hpair : ∀ z : HalfEdge D.V D.L,
      (D.fuse p q hpq).graph.pair (Diagram.fuseEquiv p q hpq (Sum.inl z)) =
        Diagram.fuseEquiv p q hpq (Sum.inl (D.graph.pair z)) := by
    intro z
    change (Diagram.ofPerm (Diagram.fuseEquiv p q hpq) _ _ _).pair _ = _
    rw [Diagram.ofPerm_pair_apply]
    rfl
  have key : ∀ b, (D.fuse p q hpq).graph.Linked (Sum.inl (some v)) b →
      ∃ y : HalfEdge D.V D.L,
        Diagram.vertexOf (Diagram.fuseEquiv p q hpq (Sum.inl y)) = b ∧
          D.graph.Linked (Sum.inl v) (Diagram.vertexOf y) := by
    intro b hb
    induction hb with
    | refl => exact ⟨Sum.inl (v, 0), rfl, Diagram.Linked.refl _ _⟩
    | tail _ hbc ih =>
      obtain ⟨y, hy, hvy⟩ := ih
      obtain ⟨x, hx, hx'⟩ := hbc
      rcases y with ⟨u, i⟩ | l
      · have hxu : Diagram.vertexOf x = Sum.inl (some u) := hx.trans hy.symm
        obtain ⟨j, rfl⟩ : ∃ j, x = Sum.inl (some u, j) := by
          rcases x with ⟨u', j⟩ | l'
          · have hu' : u' = some u := Sum.inl_injective hxu
            subst hu'
            exact ⟨j, rfl⟩
          · exact absurd hxu (by simp [Diagram.vertexOf])
        refine ⟨D.graph.pair (Sum.inl (u, j)), ?_,
          hvy.trans (D.graph.linked_pair (Sum.inl (u, j)))⟩
        rw [← hpair]
        exact hx'
      · exact absurd ⟨l, hvy⟩ hv
  obtain ⟨l', hl'⟩ := h (some v)
  obtain ⟨y, hy, hvy⟩ := key _ hl'
  rcases y with ⟨u, i⟩ | l
  · exact absurd hy (by simp [Diagram.fuseEquiv, Diagram.vertexOf])
  · exact hv ⟨l, hvy⟩

/-! ### The state sum and the relations -/

/-- Identified diagrams on one circle have the same state sum. -/
theorem conwaySum_iso {D E : ListedDiagram (Fin 1)} (h : Iso (fun _ => true) D E) :
    E.conwaySum = D.conwaySum := by
  by_cases hD : D.AllLinked
  · have hE := hD.of_iso h
    rw [conwaySum_eq D hD, conwaySum_eq E hE]
    obtain ⟨f, g, hG, hl⟩ := h
    refine TangleDiagram.conwayState_iso ⟨f, g, hG, fun _ => ?_⟩
    have h0 := hl 0
    simp only [if_true] at h0
    exact h0
  · have hE : ¬ E.AllLinked := fun hE => hD (hE.of_iso h.symm)
    rw [conwaySum_eq_zero D hD, conwaySum_eq_zero E hE]

/-- AS: reversing the cyclic order at a trivalent vertex changes the sign of the state sum. -/
theorem conwaySum_swapSlots (D : ListedDiagram (Fin 1)) (v : D.V) {i j : Fin 3} (hij : i ≠ j) :
    (D.swapSlots v i j).conwaySum = - D.conwaySum := by
  by_cases hD : D.AllLinked
  · rw [conwaySum_eq D hD, conwaySum_eq _ ((allLinked_swapSlots_iff D v i j).2 hD)]
    exact TangleDiagram.conwayState_swapSlots (D.toClosedTangle hD) v hij
  · rw [conwaySum_eq_zero D hD,
      conwaySum_eq_zero _ (fun h => hD ((allLinked_swapSlots_iff D v i j).1 h)), neg_zero]

/-- IHX, in the form of a sum, for an edge joining slot `0` of `v` to slot `0` of `w`. -/
theorem conwaySum_ihx_add (D : ListedDiagram (Fin 1)) {v w : D.V} (hvw : v ≠ w)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    D.conwaySum = (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))).conwaySum
      + (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).conwaySum := by
  by_cases h : D.AllLinked
  · rw [conwaySum_eq D h,
      conwaySum_eq _ ((allLinked_conj_swap_ihx_iff D hD (j := 1) (by decide)).2 h),
      conwaySum_eq _ ((allLinked_conj_swap_ihx_iff D hD (j := 2) (by decide)).2 h)]
    exact TangleDiagram.conwayState_ihx (D.toClosedTangle h) v w hD hvw
  · rw [conwaySum_eq_zero D h,
      conwaySum_eq_zero _ (fun h' => h ((allLinked_conj_swap_ihx_iff D hD (by decide)).1 h')),
      conwaySum_eq_zero _ (fun h' => h ((allLinked_conj_swap_ihx_iff D hD (by decide)).1 h')),
      add_zero]

/-- STU: the state sum of the diagram in which two univalent vertices that follow each other on
the circle are merged is the state sum of the diagram minus that of the diagram in which they
have exchanged their places. -/
theorem conwaySum_fuse (D : ListedDiagram (Fin 1)) {x : Fin 1} {l₁ l₂ : List D.L} {p q : D.L}
    (hpq : p ≠ q) (hl : D.legs x = l₁ ++ p :: q :: l₂) :
    (D.fuse p q hpq).conwaySum = D.conwaySum - (D.permLegs (Equiv.swap p q)).conwaySum := by
  have hl0 : D.legs 0 = l₁ ++ p :: q :: l₂ := by rw [← hl, Subsingleton.elim x 0]
  by_cases h : D.AllLinked
  · have h2 : (D.permLegs (Equiv.swap p q)).AllLinked := h
    rw [conwaySum_eq D h, conwaySum_eq _ (h.fuse p q hpq), conwaySum_eq _ h2]
    exact TangleDiagram.conwayState_fuse (D.toClosedTangle h) l₁ l₂ p q hpq hl0
  · have h1 : ¬ (D.fuse p q hpq).AllLinked := fun h' => h h'.of_fuse
    have h2 : ¬ (D.permLegs (Equiv.swap p q)).AllLinked := h
    rw [conwaySum_eq_zero D h, conwaySum_eq_zero _ h1, conwaySum_eq_zero _ h2, sub_zero]

/-- The state sum vanishes on a diagram in which an edge joins two univalent vertices that are
neighbours on the circle. -/
theorem conwaySum_eq_zero_of_pair_next (D : ListedDiagram (Fin 1)) {x : Fin 1} {p q : D.L}
    {l : List D.L} (hl : (D.legs x).IsRotated (p :: q :: l))
    (hpq : D.graph.pair (Sum.inr p) = Sum.inr q) : D.conwaySum = 0 := by
  by_cases h : D.AllLinked
  · rw [conwaySum_eq D h]
    refine TangleDiagram.conwayState_eq_zero_of_pair_next (D.toClosedTangle h) (l := l) ?_ hpq
    rw [Subsingleton.elim x 0] at hl
    exact hl
  · exact conwaySum_eq_zero D h

/-! ### Two crossing chords -/

/-- A permutation that moves the points of a finite cyclic sequence one step along the sequence,
all points being in the sequence, has a single cycle. -/
private theorem sameCycle_of_apply_succ {α : Type*} (f : Equiv.Perm α) {n : ℕ}
    (e : Fin (n + 1) → α) (he : Function.Surjective e) (hf : ∀ i, f (e i) = e (i + 1))
    (x y : α) : f.SameCycle x y := by
  have key : ∀ i : Fin (n + 1), f.SameCycle (e 0) (e i) := by
    intro i
    induction i using Fin.induction with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ i ih =>
      have : e i.succ = f (e i.castSucc) := by
        rw [hf]
        congr 1
        simp
      rw [this]
      exact ih.apply_right
  obtain ⟨i, rfl⟩ := he x
  obtain ⟨j, rfl⟩ := he y
  exact (key i).symm.trans (key j)

/-- The state sum of the chord diagram of two crossing chords is `1`: the boundary walk goes from
each of the four end points to the next one on the circle, so it is one cycle. -/
theorem conwaySum_ofCode_crossed (hw : IsCode (![[0, 1, 0, 1]] : Fin 1 → List ℕ)) :
    (ofCode ![[0, 1, 0, 1]] hw).conwaySum = 1 := by
  have hA : (ofCode ![[0, 1, 0, 1]] hw).AllLinked := fun v => Fin.elim0 v
  rw [conwaySum_eq _ hA]
  let pl : Fin 4 → Σ c : Fin 1, Fin ((![[0, 1, 0, 1]] : Fin 1 → List ℕ) c).length :=
    fun i => ⟨0, i⟩
  let e : Fin 4 →
      HalfEdge (Fin 0) (Σ c : Fin 1, Fin ((![[0, 1, 0, 1]] : Fin 1 → List ℕ) c).length) :=
    fun i => Sum.inr (pl i)
  have he : Function.Surjective e := by
    rintro (⟨v, _⟩ | ⟨c, i⟩)
    · exact v.elim0
    · obtain rfl : c = 0 := Subsingleton.elim c 0
      exact ⟨i, rfl⟩
  have hpartner : ∀ i : Fin 4, codePartner ![[0, 1, 0, 1]] (pl i) = pl (i + 2) := by
    intro i
    refine (codePartner_spec hw _ _).mpr ⟨?_, ?_⟩
    · fin_cases i <;> decide
    · fin_cases i <;> rfl
  have hform : ∀ i : Fin 4,
      (codePlaces ![[0, 1, 0, 1]] 0).formPerm (pl (i + 1)) = pl (i + 2) := by
    intro i
    fin_cases i <;> decide
  have hface : ∀ (s : Fin 0 → Bool) (i : Fin 4),
      ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).ribbonFace s (e i) = e (i + 1) := by
    intro s i
    have h1 : ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).graph.pair (e i) = e (i + 2) :=
      congrArg Sum.inr (hpartner i)
    change ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).ribbonRot s
      (((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).graph.pair (e i)) = _
    rw [h1]
    change Sum.inr ((codePlaces ![[0, 1, 0, 1]] 0).formPerm⁻¹ (pl (i + 2))) = Sum.inr (pl (i + 1))
    rw [Equiv.Perm.inv_eq_iff_eq.mpr (hform i).symm]
  have : IsEmpty ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).V :=
    inferInstanceAs (IsEmpty (Fin 0))
  have hall : ∀ (s : ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).V → Bool)
      (x y : HalfEdge ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).V
        ((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).L),
      (((ofCode ![[0, 1, 0, 1]] hw).toClosedTangle hA).ribbonFace s).SameCycle x y :=
    fun s => sameCycle_of_apply_succ _ e he (hface s)
  rw [TangleDiagram.conwayState, Fintype.sum_unique, if_pos (hall _)]
  simp [TangleDiagram.stateSign]

end ListedDiagram

namespace SupportSpace

/-- The Alexander–Conway weight system as a linear functional on the space of Jacobi diagrams on
one circle: the class of a diagram goes to its state sum. -/
def conwayFunctional (k : Type*) [CommRing k] : SupportSpace k (fun _ : Fin 1 => true) →ₗ[k] k :=
  lift (fun D => (D.conwaySum : k))
    (fun D E h => by rw [ListedDiagram.conwaySum_iso h])
    (fun D v i j hij => by rw [ListedDiagram.conwaySum_swapSlots D v hij, Int.cast_neg])
    (fun D v w hvw hD => by
      have h1 := ListedDiagram.conwaySum_swapSlots
        ((D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))).swapSlots v 1 2) w
        (i := 1) (j := 2) (by decide)
      have h2 := ListedDiagram.conwaySum_swapSlots
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) v (i := 1) (j := 2) (by decide)
      have h3 := ListedDiagram.conwaySum_swapSlots
        (D.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) w (i := 1) (j := 2) (by decide)
      rw [ListedDiagram.ihxH, ListedDiagram.ihxX, h1, h2, h3,
        ListedDiagram.conwaySum_ihx_add D hvw hD]
      push_cast
      ring)
    (fun D x l₁ l₂ p q hpq hl => by rw [ListedDiagram.conwaySum_fuse D hpq hl, Int.cast_sub])

/-- The value of the functional on the class of a diagram is the state sum of the diagram. -/
theorem conwayFunctional_of (k : Type*) [CommRing k] (D : ListedDiagram (Fin 1)) :
    conwayFunctional k (of k _ D) = (D.conwaySum : k) :=
  lift_of _ _ _ _ _ D

/-- There is a linear functional on the space of Jacobi diagrams on one circle, with rational
coefficients, that vanishes on the class of every diagram in which an edge joins two univalent
vertices that are neighbours on the circle, and takes the value `1` on the class of the chord
diagram with two crossing chords: the Alexander–Conway weight system. -/
theorem exists_functional_crossed :
    ∃ φ : SupportSpace ℚ (fun _ : Fin 1 => true) →ₗ[ℚ] ℚ,
      (∀ (D : ListedDiagram (Fin 1)) (x : Fin 1) (p q : D.L) (l : List D.L),
        (D.legs x).IsRotated (p :: q :: l) → D.graph.pair (Sum.inr p) = Sum.inr q →
          φ (of ℚ _ D) = 0) ∧
      φ (chordClass ℚ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 1 := by
  refine ⟨conwayFunctional ℚ, fun D x p q l hl hpq => ?_, ?_⟩
  · rw [conwayFunctional_of, D.conwaySum_eq_zero_of_pair_next hl hpq, Int.cast_zero]
  · rw [chordClass_mk, conwayFunctional_of, ListedDiagram.conwaySum_ofCode_crossed,
      Int.cast_one]

end SupportSpace

end Jacobi

end

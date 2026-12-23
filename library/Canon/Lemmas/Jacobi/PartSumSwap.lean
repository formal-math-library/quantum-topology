import Canon.Lemmas.Jacobi.Restrict
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Part sums respect the AS and IHX relations

If a function `g` of diagrams takes equal values on identified diagrams and respects the AS and
IHX relations, so does each of its part sums `Jacobi.TangleDiagram.partSum g k`: the two
diagrams of an AS relation and the three of an IHX relation have the same colourings and the
same parts but the one that contains the vertices of the relation, and these parts are the
diagrams of an AS or IHX relation.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind} {R : Type*} [CommRing R] (g : TangleDiagram S → R)

section update

variable (D : TangleDiagram S)

/-- The inclusion of the half-edges of a part does not depend on the graph. -/
private theorem partIncl_update (G' : Diagram D.V D.L)
    (hl : ∀ v : D.V, ∃ l : D.L, G'.Linked (Sum.inl v) (Sum.inr l)) (P : D.V ⊕ D.L → Prop)
    (x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)}) :
    partIncl { D with graph := G', linked_leg := hl } P x = D.partIncl P x := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- The edges of the restriction of a diagram whose graph has been replaced are the edges of the
new graph. -/
private theorem partIncl_restrictGraph_update (G' : Diagram D.V D.L)
    (hl : ∀ v : D.V, ∃ l : D.L, G'.Linked (Sum.inl v) (Sum.inr l)) (P : D.V ⊕ D.L → Prop)
    (hP' : IsPart { D with graph := G', linked_leg := hl } P)
    (x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)}) :
    D.partIncl P ((restrictGraph { D with graph := G', linked_leg := hl } P hP').pair x) =
      G'.pair (D.partIncl P x) :=
  (partIncl_update D G' hl P _).symm.trans
    ((partIncl_restrictGraph_pair { D with graph := G', linked_leg := hl } P hP' x).trans
      (congrArg G'.pair (partIncl_update D G' hl P x)))

/-- Exchanging the partners of two half-edges outside a part does not change the graph
restricted to the part. -/
private theorem restrictGraph_conj_swap_of_not_mem (a b : HalfEdge D.V D.L)
    (hl : ∀ v : D.V, ∃ l : D.L,
      (D.graph.conj (Equiv.swap a b)).Linked (Sum.inl v) (Sum.inr l))
    (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P)
    (hP' : IsPart { D with graph := D.graph.conj (Equiv.swap a b), linked_leg := hl } P)
    (ha : ¬ P (Diagram.vertexOf a)) (hb : ¬ P (Diagram.vertexOf b)) :
    restrictGraph { D with graph := D.graph.conj (Equiv.swap a b), linked_leg := hl } P hP' =
      D.restrictGraph P hP := by
  refine Diagram.ext fun x => D.partIncl_injective P ?_
  have h1 : ∀ y : HalfEdge D.V D.L, P (Diagram.vertexOf y) → Equiv.swap a b y = y :=
    fun y hy => Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hy)) (fun h => hb (h ▸ hy))
  have hx : P (Diagram.vertexOf (D.partIncl P x)) := by
    rw [vertexOf_partIncl]
    exact D.partNode_mem P _
  rw [partIncl_restrictGraph_update, partIncl_restrictGraph_pair, Diagram.map_pair,
    Equiv.symm_swap, h1 _ hx, h1 _ ((hP _).2 hx)]

/-- Exchanging the partners of two half-edges of a part commutes with restricting the graph to
the part. -/
private theorem restrictGraph_conj_swap_of_mem (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P)
    (a b : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)})
    (hl : ∀ v : D.V, ∃ l : D.L,
      (D.graph.conj (Equiv.swap (D.partIncl P a) (D.partIncl P b))).Linked (Sum.inl v)
        (Sum.inr l))
    (hP' : IsPart { D with
      graph := D.graph.conj (Equiv.swap (D.partIncl P a) (D.partIncl P b)),
      linked_leg := hl } P) :
    restrictGraph { D with
      graph := D.graph.conj (Equiv.swap (D.partIncl P a) (D.partIncl P b)),
      linked_leg := hl } P hP' = (D.restrictGraph P hP).conj (Equiv.swap a b) := by
  refine Diagram.ext fun x => D.partIncl_injective P ?_
  have hsw : ∀ y, D.partIncl P (Equiv.swap a b y) =
      Equiv.swap (D.partIncl P a) (D.partIncl P b) (D.partIncl P y) :=
    fun y => ((D.partIncl_injective P).swap_apply a b y).symm
  rw [partIncl_restrictGraph_update, Diagram.map_pair, Diagram.map_pair, Equiv.symm_swap,
    Equiv.symm_swap, hsw, partIncl_restrictGraph_pair, hsw]

/-- A colouring that a permutation of the half-edges does not change is constant along the
edges of a graph exactly if it is constant along the edges of the graph moved by the
permutation. -/
private theorem isNodeColoring_conj_iff (τ : Equiv.Perm (HalfEdge D.V D.L))
    (hl : ∀ v : D.V, ∃ l : D.L, (D.graph.conj τ).Linked (Sum.inl v) (Sum.inr l))
    {ι : Type*} (c : D.V ⊕ D.L → ι)
    (hτ : ∀ y, c (Diagram.vertexOf (τ y)) = c (Diagram.vertexOf y)) :
    IsNodeColoring { D with graph := D.graph.conj τ, linked_leg := hl } c ↔
      D.IsNodeColoring c := by
  constructor
  · intro h x
    have h1 : c (Diagram.vertexOf ((D.graph.conj τ).pair (τ x))) = c (Diagram.vertexOf (τ x)) :=
      h (τ x)
    rw [Diagram.map_pair_apply, hτ, hτ] at h1
    exact h1
  · intro h x
    change c (Diagram.vertexOf ((D.graph.conj τ).pair x)) = c (Diagram.vertexOf x)
    rw [Diagram.map_pair, hτ, h, ← hτ (τ.symm x), Equiv.apply_symm_apply]

end update

/-- Exchanging a half-edge at `v` with a half-edge at `w` changes the colour of no half-edge,
for a colouring that gives `v` and `w` the same colour. -/
private theorem apply_vertexOf_swap {V L : Type*} [DecidableEq V] [DecidableEq L] {ι : Type*}
    (c : V ⊕ L → ι) {v w : V} (hvw : c (Sum.inl v) = c (Sum.inl w)) (i j : Fin 3)
    (y : HalfEdge V L) :
    c (Diagram.vertexOf (Equiv.swap (Sum.inl (v, i) : HalfEdge V L) (Sum.inl (w, j)) y)) =
      c (Diagram.vertexOf y) := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact hvw.symm
  · rw [h2]; exact hvw
  · rfl

/-- The diagrams of an AS relation have the same colourings that are constant along the
edges. -/
theorem isNodeColoring_swapSlots_iff (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    {ι : Type*} (c : D.V ⊕ D.L → ι) :
    (D.swapSlots v i j).IsNodeColoring c ↔ D.IsNodeColoring c :=
  isNodeColoring_conj_iff D _ _ c (apply_vertexOf_swap c rfl i j)

/-- The part of the colour of the vertex `v` of the diagram with two half-edges at `v`
exchanged is the part of this colour with the two half-edges exchanged. -/
theorem iso_part_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.swapSlots v i j).IsNodeColoring c) :
    Iso κ ((D.part c h (c (Sum.inl v))).swapSlots ⟨v, rfl⟩ i j)
      ((D.swapSlots v i j).part c h' (c (Sum.inl v))) :=
  Iso.of_same
    (restrictGraph_conj_swap_of_mem D (fun a => c a = c (Sum.inl v)) (h.isPart _)
      (Sum.inl (⟨v, rfl⟩, i)) (Sum.inl (⟨v, rfl⟩, j)) _ (h'.isPart _))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- A part of another colour than the vertex `v` is not changed when two half-edges at `v` are
exchanged. -/
theorem iso_part_swapSlots_of_ne (D : TangleDiagram S) (v : D.V) (i j : Fin 3)
    {ι : Type*} [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.swapSlots v i j).IsNodeColoring c) {i' : ι} (hi' : i' ≠ c (Sum.inl v)) :
    Iso κ (D.part c h i') ((D.swapSlots v i j).part c h' i') :=
  Iso.of_same
    (restrictGraph_conj_swap_of_not_mem D (Sum.inl (v, i)) (Sum.inl (v, j)) _
      (fun a => c a = i') (h.isPart _) (h'.isPart _) (fun e => hi' e.symm) (fun e => hi' e.symm))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- Part sums respect the AS relation. -/
theorem partSum_swapSlots (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j →
      g (D.swapSlots v i j) = - g D)
    (k : ℕ) (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    partSum g k (D.swapSlots v i j) = - partSum g k D := by
  have key : ∀ c : D.V ⊕ D.L → Fin k,
      (fun c' : (D.swapSlots v i j).V ⊕ (D.swapSlots v i j).L → Fin k =>
        if h : (D.swapSlots v i j).IsNodeColoring c' then
          ∏ i', g ((D.swapSlots v i j).part c' h i') else 0) c =
      -(if h : D.IsNodeColoring c then ∏ i', g (D.part c h i') else 0) := by
    intro c
    beta_reduce
    by_cases h : D.IsNodeColoring c
    · have h' : (D.swapSlots v i j).IsNodeColoring c :=
        (isNodeColoring_swapSlots_iff D v i j c).2 h
      have e0 : g ((D.swapSlots v i j).part c h' (c (Sum.inl v))) =
          - g (D.part c h (c (Sum.inl v))) :=
        (hiso _ _ (iso_part_swapSlots D v i j c h h')).trans (has _ _ i j hij)
      rw [dif_pos h', dif_pos h,
        ← Finset.mul_prod_erase Finset.univ (fun i' => g ((D.swapSlots v i j).part c h' i'))
          (Finset.mem_univ (c (Sum.inl v))),
        ← Finset.mul_prod_erase Finset.univ (fun i' => g (D.part c h i'))
          (Finset.mem_univ (c (Sum.inl v))), e0, neg_mul]
      congr 2
      refine Finset.prod_congr rfl fun i' hi' => ?_
      exact hiso _ _ (iso_part_swapSlots_of_ne D v i j c h h' (Finset.ne_of_mem_erase hi'))
    · have h' : ¬ (D.swapSlots v i j).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_swapSlots_iff D v i j c).1 h')
      rw [dif_neg h', dif_neg h, neg_zero]
  calc partSum g k (D.swapSlots v i j)
      = ∑ c : D.V ⊕ D.L → Fin k,
          -(if h : D.IsNodeColoring c then ∏ i', g (D.part c h i') else 0) :=
        Finset.sum_congr rfl fun c _ => key c
    _ = - partSum g k D := Finset.sum_neg_distrib _

/-- A colouring that is constant along the edges gives the two ends of the edge of an IHX
relation the same colour. -/
theorem IsNodeColoring.apply_eq_of_pair {D : TangleDiagram S} {ι : Type*}
    {c : D.V ⊕ D.L → ι} (h : D.IsNodeColoring c) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) : c (Sum.inl v) = c (Sum.inl w) := by
  have h1 := h (Sum.inl (v, 0))
  rw [hD] at h1
  exact h1.symm

/-- The edge of an IHX relation is an edge of the other two diagrams of the relation. -/
private theorem ihxSwap_pair_zero (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) :
    (D.ihxSwap v w j hD hj).graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0) := by
  have e1 : Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, j)) (Sum.inl (v, 0)) =
      Sum.inl (v, 0) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · simp
    · simp [Ne.symm hj]
  have e2 : Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L) (Sum.inl (w, j)) (Sum.inl (w, 0)) =
      Sum.inl (w, 0) := by
    apply Equiv.swap_apply_of_ne_of_ne
    · simp
    · simp [Ne.symm hj]
  have h1 := Diagram.map_pair_apply (Equiv.swap (Sum.inl (v, 2) : HalfEdge D.V D.L)
    (Sum.inl (w, j))) D.graph (Sum.inl (v, 0))
  rw [e1, hD, e2] at h1
  exact h1

/-- The diagrams of an IHX relation have the same colourings that are constant along the
edges. -/
theorem isNodeColoring_ihxSwap_iff (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {ι : Type*}
    (c : D.V ⊕ D.L → ι) : (D.ihxSwap v w j hD hj).IsNodeColoring c ↔ D.IsNodeColoring c := by
  constructor
  · intro h
    have hvw : c (Sum.inl v) = c (Sum.inl w) :=
      IsNodeColoring.apply_eq_of_pair (D := D.ihxSwap v w j hD hj) h
        (ihxSwap_pair_zero D v w j hD hj)
    exact (isNodeColoring_conj_iff D _ _ c (apply_vertexOf_swap c hvw 2 j)).1 h
  · intro h
    exact (isNodeColoring_conj_iff D _ _ c
      (apply_vertexOf_swap c (h.apply_eq_of_pair hD) 2 j)).2 h

/-- The edge of an IHX relation is an edge of the part that contains its ends. -/
theorem part_pair_zero (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {ι : Type*} [DecidableEq ι]
    (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c) (hcw : c (Sum.inl w) = c (Sum.inl v)) :
    (D.part c h (c (Sum.inl v))).graph.pair (Sum.inl (⟨v, rfl⟩, 0)) = Sum.inl (⟨w, hcw⟩, 0) :=
  D.partIncl_injective (fun a => c a = c (Sum.inl v))
    ((D.partIncl_restrictGraph_pair (fun a => c a = c (Sum.inl v)) (h.isPart _)
      (Sum.inl (⟨v, rfl⟩, 0))).trans hD)

/-- The part of the colour of the edge of an IHX relation, in another diagram of the relation,
is the corresponding diagram of the IHX relation of the part. -/
theorem iso_part_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.ihxSwap v w j hD hj).IsNodeColoring c) (hcw : c (Sum.inl w) = c (Sum.inl v))
    (hD' : (D.part c h (c (Sum.inl v))).graph.pair (Sum.inl (⟨v, rfl⟩, 0)) =
      Sum.inl (⟨w, hcw⟩, 0)) :
    Iso κ ((D.part c h (c (Sum.inl v))).ihxSwap ⟨v, rfl⟩ ⟨w, hcw⟩ j hD' hj)
      ((D.ihxSwap v w j hD hj).part c h' (c (Sum.inl v))) :=
  Iso.of_same
    (restrictGraph_conj_swap_of_mem D (fun a => c a = c (Sum.inl v)) (h.isPart _)
      (Sum.inl (⟨v, rfl⟩, 2)) (Sum.inl (⟨w, hcw⟩, j)) _ (h'.isPart _))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- A part of another colour than the edge of an IHX relation is the same in the three diagrams
of the relation. -/
theorem iso_part_ihxSwap_of_ne (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (h : D.IsNodeColoring c)
    (h' : (D.ihxSwap v w j hD hj).IsNodeColoring c) {i' : ι} (hv : i' ≠ c (Sum.inl v))
    (hw : i' ≠ c (Sum.inl w)) : Iso κ (D.part c h i') ((D.ihxSwap v w j hD hj).part c h' i') :=
  Iso.of_same
    (restrictGraph_conj_swap_of_not_mem D (Sum.inl (v, 2)) (Sum.inl (w, j)) _
      (fun a => c a = i') (h.isPart _) (h'.isPart _) (fun e => hv e.symm) (fun e => hw e.symm))
    (fun _ => rfl) _ _ _ _ _ _ _ _

/-- Part sums respect the IHX relation. -/
theorem partSum_ihx (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      g D = g (D.ihxSwap v w 1 hD (by decide)) + g (D.ihxSwap v w 2 hD (by decide)))
    (k : ℕ) (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    partSum g k D =
      partSum g k (D.ihxSwap v w 1 hD (by decide)) +
        partSum g k (D.ihxSwap v w 2 hD (by decide)) := by
  have key : ∀ c : D.V ⊕ D.L → Fin k,
      (if h : D.IsNodeColoring c then ∏ i', g (D.part c h i') else 0) =
        (fun c' : (D.ihxSwap v w 1 hD (by decide)).V ⊕ (D.ihxSwap v w 1 hD (by decide)).L →
            Fin k =>
          if h : (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c' then
            ∏ i', g ((D.ihxSwap v w 1 hD (by decide)).part c' h i') else 0) c +
        (fun c' : (D.ihxSwap v w 2 hD (by decide)).V ⊕ (D.ihxSwap v w 2 hD (by decide)).L →
            Fin k =>
          if h : (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c' then
            ∏ i', g ((D.ihxSwap v w 2 hD (by decide)).part c' h i') else 0) c := by
    intro c
    beta_reduce
    by_cases h : D.IsNodeColoring c
    · have hcw : c (Sum.inl w) = c (Sum.inl v) := (h.apply_eq_of_pair hD).symm
      have hD' := part_pair_zero D v w hD c h hcw
      have h₁ : (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c :=
        (isNodeColoring_ihxSwap_iff D v w 1 hD (by decide) c).2 h
      have h₂ : (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c :=
        (isNodeColoring_ihxSwap_iff D v w 2 hD (by decide) c).2 h
      have hne : (⟨v, rfl⟩ : (D.part c h (c (Sum.inl v))).V) ≠ ⟨w, hcw⟩ :=
        fun e => hvw (congrArg Subtype.val e)
      have e0 : g (D.part c h (c (Sum.inl v))) =
          g ((D.ihxSwap v w 1 hD (by decide)).part c h₁ (c (Sum.inl v))) +
            g ((D.ihxSwap v w 2 hD (by decide)).part c h₂ (c (Sum.inl v))) :=
        (hihx (D.part c h (c (Sum.inl v))) ⟨v, rfl⟩ ⟨w, hcw⟩ hD' hne).trans (congrArg₂ (· + ·)
          (hiso _ _ (iso_part_ihxSwap D v w 1 hD (by decide) c h h₁ hcw hD')).symm
          (hiso _ _ (iso_part_ihxSwap D v w 2 hD (by decide) c h h₂ hcw hD')).symm)
      have e1 : ∀ (j : Fin 3) (hj : j ≠ 0) (hj' : (D.ihxSwap v w j hD hj).IsNodeColoring c),
          ∏ i' ∈ Finset.univ.erase (c (Sum.inl v)), g ((D.ihxSwap v w j hD hj).part c hj' i') =
            ∏ i' ∈ Finset.univ.erase (c (Sum.inl v)), g (D.part c h i') :=
        fun j hj hj' => Finset.prod_congr rfl fun i' hi' =>
          hiso _ _ (iso_part_ihxSwap_of_ne D v w j hD hj c h hj' (Finset.ne_of_mem_erase hi')
            (hcw ▸ Finset.ne_of_mem_erase hi'))
      rw [dif_pos h, dif_pos h₁, dif_pos h₂,
        ← Finset.mul_prod_erase Finset.univ (fun i' => g (D.part c h i'))
          (Finset.mem_univ (c (Sum.inl v))),
        ← Finset.mul_prod_erase Finset.univ
          (fun i' => g ((D.ihxSwap v w 1 hD (by decide)).part c h₁ i'))
          (Finset.mem_univ (c (Sum.inl v))),
        ← Finset.mul_prod_erase Finset.univ
          (fun i' => g ((D.ihxSwap v w 2 hD (by decide)).part c h₂ i'))
          (Finset.mem_univ (c (Sum.inl v))), e0, e1 1 _ h₁, e1 2 _ h₂, add_mul]
    · have h₁ : ¬ (D.ihxSwap v w 1 hD (by decide)).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_ihxSwap_iff D v w 1 hD (by decide) c).1 h')
      have h₂ : ¬ (D.ihxSwap v w 2 hD (by decide)).IsNodeColoring c :=
        fun h' => h ((isNodeColoring_ihxSwap_iff D v w 2 hD (by decide) c).1 h')
      rw [dif_neg h, dif_neg h₁, dif_neg h₂, add_zero]
  exact (Finset.sum_congr rfl fun c _ => key c).trans Finset.sum_add_distrib

end TangleDiagram

end Jacobi

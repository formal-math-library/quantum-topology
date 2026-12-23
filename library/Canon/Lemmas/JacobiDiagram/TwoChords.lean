import Canon.Lemmas.JacobiDiagram.CircleTripod
import Canon.Topology.ThreeManifold.HomologySphere.Vogel

/-!
# Two chords side by side on the circle

The closed Jacobi diagram made of two disjoint chords on the Wilson loop, and a functional on the
space of Jacobi diagrams that is `1` on it and vanishes on every connected diagram.

The functional gives the weight `1` to the diagrams with four half-edges and no trivalent vertex
(two edges between univalent vertices) and the weight `0` to all the others. The relations AS and
IHX only involve diagrams with a trivalent vertex, and in an STU relation `S = T - U` the diagram
`S` has a trivalent vertex while `T` and `U` have the same half-edges up to exchanging two feet;
so the functional descends to the quotient. A connected diagram without trivalent vertex is a
single edge and has two half-edges.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

/-- The pairing of two chords side by side: the feet `0` and `1` form one chord and the feet
`2` and `3` the other. -/
def twoChordsPair : HalfEdge WilsonLoop Empty → HalfEdge WilsonLoop Empty
  | .foot j 0 => .foot j 1
  | .foot j 1 => .foot j 0
  | .foot j 2 => .foot j 3
  | .foot j 3 => .foot j 2
  | e => e

/-- Two chords side by side on the circle: the first joins the points `0` and `1` of the Wilson
loop and the second the points `2` and `3`. -/
def twoChords : JacobiDiagram WilsonLoop Empty where
  ends := {.foot WilsonLoop.circle 0, .foot WilsonLoop.circle 1, .foot WilsonLoop.circle 2,
    .foot WilsonLoop.circle 3}
  pair := twoChordsPair
  pair_pair e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩ <;> rfl
  pair_eq_self e := by
    rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, _ | _ | _ | _ | t⟩
    · simp [twoChordsPair]
    · exact y.elim
    all_goals obtain rfl := WilsonLoop.eq_circle j; simp [twoChordsPair]
  inner_mem _ _ _ h := by simp at h

/-- Two chords side by side have four half-edges. -/
theorem card_ends_twoChords : twoChords.ends.card = 4 := by
  simp [twoChords]

/-- Two chords side by side have no trivalent vertex. -/
theorem inner_notMem_ends_twoChords (v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∉ twoChords.ends := by
  simp [twoChords]

/-- Every half-edge of the two chords is a univalent vertex, so every component of this diagram
has one. -/
theorem isBoundaryConnected_twoChords : twoChords.IsBoundaryConnected := by
  intro e he
  refine ⟨e, ?_, .refl⟩
  simp only [twoChords, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

variable {X : TangleSkeleton} {Y : Type*}

/-- A renaming of the half-edges carries the half-edges in use onto the half-edges in use. -/
theorem IsRelabel.apply_mem_ends_iff {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (e : HalfEdge X Y) : σ e ∈ D'.ends ↔ e ∈ D.ends := by
  rw [← not_iff_not, ← D'.pair_eq_self, ← D.pair_eq_self, h, σ.apply_eq_iff_eq]

/-- A diagram and a renaming of it have the same number of half-edges. -/
theorem IsRelabel.card_ends_eq {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') : D'.ends.card = D.ends.card := by
  have hends : D'.ends = D.ends.map σ.toEmbedding := Finset.ext fun e => by
    rw [Finset.mem_map_equiv, ← h.apply_mem_ends_iff, Equiv.apply_symm_apply]
  rw [hends, Finset.card_map]

/-- The other half of the edge of a half-edge in use is in use. -/
theorem pair_mem_ends {D : JacobiDiagram X Y} {e : HalfEdge X Y} (he : e ∈ D.ends) :
    D.pair e ∈ D.ends := by
  by_contra hn
  have h := (D.pair_eq_self (D.pair e)).2 hn
  rw [D.pair_pair] at h
  exact (D.pair_eq_self e).1 h.symm he

/-- A connected diagram without trivalent vertex is a single edge: it has at most two
half-edges. -/
theorem card_ends_le_two_of_isConnected {D : JacobiDiagram X Y} (hD : D.IsConnected)
    (h : ∀ v k, HalfEdge.inner v k ∉ D.ends) : D.ends.card ≤ 2 := by
  classical
  obtain ⟨e, he⟩ := hD.1
  have key : ∀ b, Relation.ReflTransGen
      (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e b →
      b = e ∨ b = D.pair e := by
    intro b hb
    induction hb with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl
        · exact .inr rfl
        · exact .inl (D.pair_pair _)
      · rcases ih with h' | h'
        · exact absurd (h' ▸ he) (h v k)
        · exact absurd (h' ▸ pair_mem_ends he) (h v k)
  have hsub : D.ends ⊆ {e, D.pair e} := fun b hb => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact key b (hD.2 e he b hb)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

open Classical in
/-- The weight `1` on the diagrams with four half-edges and no trivalent vertex, the pairs of
edges between univalent vertices, and `0` on the other diagrams. -/
def edgePairWeight (D : JacobiDiagram X Y) : ℚ :=
  if D.ends.card = 4 ∧ ∀ v k, HalfEdge.inner v k ∉ D.ends then 1 else 0

/-- A diagram with a trivalent vertex has weight `0`. -/
theorem edgePairWeight_eq_zero_of_mem {D : JacobiDiagram X Y} {v : ℕ} {k : Fin 3}
    (h : HalfEdge.inner v k ∈ D.ends) : edgePairWeight D = 0 :=
  if_neg fun h' => h'.2 v k h

/-- A connected diagram has weight `0`. -/
theorem edgePairWeight_eq_zero_of_isConnected {D : JacobiDiagram X Y} (hD : D.IsConnected) :
    edgePairWeight D = 0 :=
  if_neg fun h' => by
    have := card_ends_le_two_of_isConnected hD h'.2
    omega

/-- Two chords side by side have weight `1`. -/
theorem edgePairWeight_twoChords : edgePairWeight twoChords = 1 :=
  if_pos ⟨card_ends_twoChords, inner_notMem_ends_twoChords⟩

/-- If a renaming of the half-edges carries the slots of trivalent vertices to such slots and the
renamed diagram has no trivalent vertex, then the diagram has none. -/
theorem inner_notMem_ends_of_isRelabel {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ v k, ∃ w k', σ (.inner v k) = .inner w k')
    (h' : ∀ v k, HalfEdge.inner v k ∉ D'.ends) (v : ℕ) (k : Fin 3) :
    HalfEdge.inner v k ∉ D.ends := fun hm => by
  obtain ⟨w, k', hw⟩ := hσ v k
  exact h' w k' (hw ▸ (h.apply_mem_ends_iff _).2 hm)

/-- Isomorphic diagrams have the same weight. -/
theorem edgePairWeight_eq_of_isIso {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    edgePairWeight D = edgePairWeight D' := by
  obtain ⟨τ, hτ, hv', -⟩ := isIso_equivalence.symm h
  obtain ⟨σ, hσ, hv, -⟩ := h
  have hiff : (∀ v k, HalfEdge.inner v k ∉ D.ends) ↔ ∀ v k, HalfEdge.inner v k ∉ D'.ends :=
    ⟨inner_notMem_ends_of_isRelabel hτ fun v k => (hv' v).imp fun w ⟨r, hr⟩ => ⟨k + r, hr k⟩,
      inner_notMem_ends_of_isRelabel hσ fun v k => (hv v).imp fun w ⟨r, hr⟩ => ⟨k + r, hr k⟩⟩
  unfold edgePairWeight
  rw [hσ.card_ends_eq, hiff]

/-- Exchanging two feet does not change the weight. -/
theorem edgePairWeight_eq_of_isRelabel_swap_foot {_ : DecidableEq (HalfEdge X Y)}
    {D D' : JacobiDiagram X Y} {j : Fin X.circles ⊕ Fin X.arcs} {t t' : ℕ}
    (h : IsRelabel (Equiv.swap (.foot j t) (.foot j t')) D D') :
    edgePairWeight D' = edgePairWeight D := by
  have hiff : (∀ v k, HalfEdge.inner v k ∉ D'.ends) ↔ ∀ v k, HalfEdge.inner v k ∉ D.ends := by
    refine forall₂_congr fun v k => not_congr ?_
    rw [← h.apply_mem_ends_iff, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
  unfold edgePairWeight
  rw [h.card_ends_eq, hiff]

variable (X Y) in
/-- The functional on the formal combinations of diagrams that adds up the coefficients of the
diagrams with four half-edges and no trivalent vertex. -/
def edgePairCount : (JacobiDiagram X Y →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ edgePairWeight

/-- On a single diagram the functional `edgePairCount` takes the value `edgePairWeight` of the
diagram. -/
theorem edgePairCount_single (D : JacobiDiagram X Y) :
    edgePairCount X Y (.single D 1) = edgePairWeight D := by
  simp [edgePairCount]

/-- A half-edge that differs from the other half of its edge is in use. -/
theorem mem_ends_of_pair_ne {D : JacobiDiagram X Y} {e : HalfEdge X Y} (h : D.pair e ≠ e) :
    e ∈ D.ends :=
  by_contra fun hn => h ((D.pair_eq_self e).2 hn)

/-- The functional vanishes on the relators: isomorphism, AS, IHX and STU. -/
theorem edgePairCount_relator {r : JacobiDiagram X Y →₀ ℚ} (hr : Relator ℚ true r) :
    edgePairCount X Y r = 0 := by
  classical
  rcases hr with ⟨hiso⟩ | ⟨-, ⟨v, hv, hσ⟩⟩ | ⟨-, ⟨u, w, huw, hp, h12, h23⟩⟩ |
    ⟨⟨v, j, t, t', -, hp, -, hTU, -⟩⟩
  · rw [map_sub, edgePairCount_single, edgePairCount_single, edgePairWeight_eq_of_isIso hiso,
      sub_self]
  · have hv' := (hσ.apply_mem_ends_iff (.inner v 0)).2 hv
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)] at hv'
    rw [map_add, edgePairCount_single, edgePairCount_single, edgePairWeight_eq_zero_of_mem hv,
      edgePairWeight_eq_zero_of_mem hv', add_zero]
  · have hfix : (Equiv.swap (.inner u 1) (.inner u 2) * Equiv.swap (.inner u 2) (.inner w 1) :
        Equiv.Perm (HalfEdge X Y)) (.inner u 0) = .inner u 0 := by
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (a := HalfEdge.inner u 2) (by simp) (by simp),
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    have h1 : HalfEdge.inner u 0 ∈ (_ : JacobiDiagram X Y).ends :=
      mem_ends_of_pair_ne (by rw [hp]; simp [huw.symm])
    have h2 := (h12.apply_mem_ends_iff (.inner u 0)).2 h1
    rw [hfix] at h2
    have h3 := (h23.apply_mem_ends_iff (.inner u 0)).2 h2
    rw [hfix] at h3
    rw [map_add, map_add, edgePairCount_single, edgePairCount_single, edgePairCount_single,
      edgePairWeight_eq_zero_of_mem h1, edgePairWeight_eq_zero_of_mem h2,
      edgePairWeight_eq_zero_of_mem h3, add_zero, add_zero]
  · have hS : HalfEdge.inner v 0 ∈ (_ : JacobiDiagram X Y).ends :=
      mem_ends_of_pair_ne (by rw [hp]; simp)
    rw [map_add, map_sub, edgePairCount_single, edgePairCount_single, edgePairCount_single,
      edgePairWeight_eq_zero_of_mem hS, edgePairWeight_eq_of_isRelabel_swap_foot hTU, zero_sub,
      neg_add_cancel]

/-- There is a functional on the space `A(S¹)` of Jacobi diagrams on the circle that vanishes on
the class of every connected diagram and is `1` on the class of two chords side by side. -/
theorem exists_functional_twoChords :
    ∃ φ : JacobiSpace ℚ WilsonLoop Empty →ₗ[ℚ] ℚ,
      (∀ D : JacobiDiagram WilsonLoop Empty, D.IsConnected →
        φ (Submodule.Quotient.mk (.single D 1)) = 0) ∧
      φ (Submodule.Quotient.mk (.single twoChords 1)) = 1 := by
  refine ⟨Submodule.liftQ _ (edgePairCount WilsonLoop Empty) <| Submodule.span_le.2 fun _ hr =>
    LinearMap.mem_ker.2 (edgePairCount_relator hr), fun D hD => ?_, ?_⟩
  · change edgePairCount _ _ (.single D 1) = 0
    rw [edgePairCount_single, edgePairWeight_eq_zero_of_isConnected hD]
  · change edgePairCount _ _ (.single twoChords 1) = 1
    rw [edgePairCount_single, edgePairWeight_twoChords]

end JacobiDiagram

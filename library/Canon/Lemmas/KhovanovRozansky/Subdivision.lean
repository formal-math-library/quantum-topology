import Canon.KhovanovRozansky.MarkedResolution
import Canon.Lemmas.KhovanovRozansky.ClosedGraphGrading
import Canon.Lemmas.KhovanovRozansky.ResolutionCircles

/-!
# Closed marked graphs with further marks

Placing further marks on a closed marked graph changes neither the number of circles left when
the wide edges are deleted nor the parity of the graph: both count the classes of marks for a
relation of adjacency, and the marks of a chain are adjacent to one another.  So, for `n = 2`,
the cohomology of a subdivided graph is again a tensor power of `ℚ[X]/(X²)`.

## Main statements

* `KhovanovRozansky.markedResolution.numCirclesDeletingWideEdges_subdivide`,
  `KhovanovRozansky.markedResolution.parity_subdivide`: the two numbers of circles do not change.
* `KhovanovRozansky.markedResolution.exists_cohomology_subdivide_linearEquiv_mem_iff`: the graded
  isomorphism for the cohomology of a subdivided graph.
-/

open scoped TensorProduct DirectSum

namespace KhovanovRozansky

namespace ClosedGraph

variable {M : Type} (Γ : ClosedGraph M)

/-- Two marks are adjacent for the positions `a₁`, `b₁`, `a₂`, `b₂`: an arc runs from the first
to the second, or they are the marks at the positions `a₁` and `b₁`, or at the positions `a₂` and
`b₂`, of a wide edge. -/
def Adjacent (a₁ b₁ a₂ b₂ : Fin 4) (m m' : M) : Prop :=
  (m', m) ∈ Γ.arcs ∨ ∃ t ∈ Γ.wide, (t a₁ = m ∧ t b₁ = m') ∨ (t a₂ = m ∧ t b₂ = m')

/-- The marks joined when the wide edges are deleted are the adjacent marks for the positions
`0`, `1`, `2`, `3`. -/
theorem joined_eq_adjacent : Γ.Joined = Γ.Adjacent 0 1 2 3 :=
  rfl

/-- The marks that follow one another are the adjacent marks for the positions `3`, `0`, `2`,
`1`. -/
theorem follows_eq_adjacent : Γ.Follows = Γ.Adjacent 3 0 2 1 :=
  rfl

end ClosedGraph

/-- Two graded vector spaces with isomorphisms onto one tensor power that carry their parts of
degree `j` onto the part of degree `j` of the tensor power have isomorphic parts of degree `j`. -/
theorem nonempty_linearEquiv_of_mem_iff {k : ℕ} {H H' : ℤ → Type} [∀ j, AddCommGroup (H j)]
    [∀ j, Module ℚ (H j)] [∀ j, AddCommGroup (H' j)] [∀ j, Module ℚ (H' j)]
    (e : (⨁ j : ℤ, H j) ≃ₗ[ℚ] ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)))
    (he : ∀ (j : ℤ) (t : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
      t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 k j ↔
        ∃ x : H j, e (DirectSum.of (fun j => H j) j x) = t)
    (e' : (⨁ j : ℤ, H' j) ≃ₗ[ℚ] ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)))
    (he' : ∀ (j : ℤ) (t : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
      t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 k j ↔
        ∃ x : H' j, e' (DirectSum.of (fun j => H' j) j x) = t) (j : ℤ) :
    Nonempty (H j ≃ₗ[ℚ] H' j) := by
  have key : ∀ {G : ℤ → Type} [∀ j, AddCommGroup (G j)] [∀ j, Module ℚ (G j)]
      (f : (⨁ j : ℤ, G j) ≃ₗ[ℚ] ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)))
      (_ : ∀ (j : ℤ) (t : ⨂[ℚ]^k (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
        t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2 k j ↔
          ∃ x : G j, f (DirectSum.of (fun j => G j) j x) = t),
      Nonempty (G j ≃ₗ[ℚ] CohomologyRing.tensorPowerHomogeneousSubmodule 2 k j) := by
    intro G _ _ f hf
    refine ⟨LinearEquiv.ofBijective
      ((f.toLinearMap ∘ₗ DirectSum.lof ℚ ℤ (fun j => G j) j).codRestrict _ fun x =>
        (hf j _).2 ⟨x, rfl⟩) ⟨fun x y hxy => ?_, fun t => ?_⟩⟩
    · have h1 := congrArg Subtype.val hxy
      exact DirectSum.of_injective (β := fun j => G j) j (f.injective h1)
    · obtain ⟨x, hx⟩ := (hf j t.1).1 t.2
      exact ⟨x, Subtype.ext hx⟩
  obtain ⟨a⟩ := key e he
  obtain ⟨a'⟩ := key e' he'
  exact ⟨a.trans a'.symm⟩

namespace markedResolution

variable {M : Type} (Γ : ClosedGraph M) (r : M → ℕ)

/-- A subdivided graph has as many wide edges as the graph. -/
theorem length_wide_subdivide : (subdivide Γ r).wide.length = Γ.wide.length := by
  rw [wide_subdivide, subdivideWide, List.length_map]

/-- The mark of a subdivided wide edge at a position lies in the chain of the old mark at that
position. -/
theorem exists_subdivideWide_apply (t : Fin 4 → M) (k : Fin 4) :
    ∃ c : Fin (r (t k) + 1),
      (![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last (r (t 2))⟩, ⟨t 3, Fin.last (r (t 3))⟩] :
        Fin 4 → Σ m : M, Fin (r m + 1)) k = ⟨t k, c⟩ := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨Fin.last _, rfl⟩
  · exact ⟨Fin.last _, rfl⟩

/-- Adjacent marks of a subdivided graph lie in the chains of adjacent marks of the graph, or in
one chain. -/
theorem fst_of_adjacent_subdivide {a₁ b₁ a₂ b₂ : Fin 4} {x y : Σ m : M, Fin (r m + 1)}
    (h : (subdivide Γ r).Adjacent a₁ b₁ a₂ b₂ x y) :
    Γ.Adjacent a₁ b₁ a₂ b₂ x.1 y.1 ∨ x.1 = y.1 := by
  rcases h with h | ⟨t', ht', h⟩
  · rw [arcs_subdivide, subdivideArcs, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨a, ha, hax⟩ := List.mem_map.1 h
      have h1 : a.1 = y.1 := congrArg (fun p => p.1.1) hax
      have h2 : a.2 = x.1 := congrArg (fun p => p.2.1) hax
      refine Or.inl (Or.inl ?_)
      rw [← h1, ← h2]
      exact ha
    · obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 h
      obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
      have h1 : m = y.1 := congrArg (fun p => p.1.1) hi
      have h2 : m = x.1 := congrArg (fun p => p.2.1) hi
      exact Or.inr (h2.symm.trans h1)
  · rw [wide_subdivide, subdivideWide] at ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    have key : ∀ k : Fin 4,
        ((![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last (r (t 2))⟩, ⟨t 3, Fin.last (r (t 3))⟩] :
          Fin 4 → Σ m : M, Fin (r m + 1)) k).1 = t k := fun k => by
      obtain ⟨c, hc⟩ := exists_subdivideWide_apply r t k
      rw [hc]
    refine Or.inl (Or.inr ⟨t, ht, ?_⟩)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [← h1, key], by rw [← h2, key]⟩
    · exact Or.inr ⟨by rw [← h1, key], by rw [← h2, key]⟩

/-- The marks of a chain of a subdivided graph are in one class of adjacency. -/
theorem eqvGen_adjacent_subdivide_chain (a₁ b₁ a₂ b₂ : Fin 4) (m : M) (i : Fin (r m + 1)) :
    Relation.EqvGen ((subdivide Γ r).Adjacent a₁ b₁ a₂ b₂) ⟨m, 0⟩ ⟨m, i⟩ := by
  induction i using Fin.induction with
  | zero => exact Relation.EqvGen.refl _
  | succ i ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl ?_))
    rw [arcs_subdivide, subdivideArcs]
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨m, Γ.mem_headMarks m,
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩⟩)

/-- The first marks of the chains of two adjacent marks are in one class of adjacency of the
subdivided graph. -/
theorem eqvGen_adjacent_subdivide_of_adjacent {a₁ b₁ a₂ b₂ : Fin 4} {m m' : M}
    (h : Γ.Adjacent a₁ b₁ a₂ b₂ m m') :
    Relation.EqvGen ((subdivide Γ r).Adjacent a₁ b₁ a₂ b₂) ⟨m, 0⟩ ⟨m', 0⟩ := by
  have chain := eqvGen_adjacent_subdivide_chain Γ r a₁ b₁ a₂ b₂
  rcases h with h | ⟨t, ht, h⟩
  · refine Relation.EqvGen.trans _ _ _ (chain m (Fin.last _))
      (Relation.EqvGen.rel _ _ (Or.inl ?_))
    rw [arcs_subdivide, subdivideArcs]
    exact List.mem_append_left _ (List.mem_map.2 ⟨(m', m), h, rfl⟩)
  · have ht' : (![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last (r (t 2))⟩, ⟨t 3, Fin.last (r (t 3))⟩] :
        Fin 4 → Σ m : M, Fin (r m + 1)) ∈ (subdivide Γ r).wide :=
      List.mem_map.2 ⟨t, ht, rfl⟩
    have step : ∀ a b : Fin 4,
        (subdivide Γ r).Adjacent a₁ b₁ a₂ b₂
            ((![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last (r (t 2))⟩, ⟨t 3, Fin.last (r (t 3))⟩] :
              Fin 4 → Σ m : M, Fin (r m + 1)) a)
            ((![⟨t 0, 0⟩, ⟨t 1, 0⟩, ⟨t 2, Fin.last (r (t 2))⟩, ⟨t 3, Fin.last (r (t 3))⟩] :
              Fin 4 → Σ m : M, Fin (r m + 1)) b) →
          Relation.EqvGen ((subdivide Γ r).Adjacent a₁ b₁ a₂ b₂) ⟨t a, 0⟩ ⟨t b, 0⟩ := by
      intro a b hab
      obtain ⟨ca, hca⟩ := exists_subdivideWide_apply r t a
      obtain ⟨cb, hcb⟩ := exists_subdivideWide_apply r t b
      rw [hca, hcb] at hab
      exact Relation.EqvGen.trans _ _ _ (chain (t a) ca)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hab)
          (Relation.EqvGen.symm _ _ (chain (t b) cb)))
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact step a₁ b₁ (Or.inr ⟨_, ht', Or.inl ⟨rfl, rfl⟩⟩)
    · exact step a₂ b₂ (Or.inr ⟨_, ht', Or.inr ⟨rfl, rfl⟩⟩)

/-- The classes of adjacency of a subdivided graph are those of the graph: a class of the
subdivided graph is sent to the class of the old marks of its chains. -/
noncomputable def quotAdjacentSubdivideEquiv (a₁ b₁ a₂ b₂ : Fin 4) :
    Quot ((subdivide Γ r).Adjacent a₁ b₁ a₂ b₂) ≃ Quot (Γ.Adjacent a₁ b₁ a₂ b₂) where
  toFun := Quot.lift (fun x => Quot.mk _ x.1) fun x y h => by
    rcases fst_of_adjacent_subdivide Γ r h with h | h
    · exact Quot.sound h
    · exact congrArg _ h
  invFun := Quot.lift (fun m => Quot.mk _ ⟨m, 0⟩) fun m m' h =>
    Quot.eqvGen_sound (eqvGen_adjacent_subdivide_of_adjacent Γ r h)
  left_inv := by
    rintro ⟨⟨m, i⟩⟩
    exact Quot.eqvGen_sound (eqvGen_adjacent_subdivide_chain Γ r _ _ _ _ m i)
  right_inv := by
    rintro ⟨m⟩
    rfl

/-- Placing further marks does not change the number of circles left when the wide edges are
deleted. -/
theorem numCirclesDeletingWideEdges_subdivide :
    (subdivide Γ r).numCirclesDeletingWideEdges = Γ.numCirclesDeletingWideEdges := by
  unfold ClosedGraph.numCirclesDeletingWideEdges
  rw [loops_subdivide, ClosedGraph.joined_eq_adjacent, ClosedGraph.joined_eq_adjacent,
    Nat.card_congr (quotAdjacentSubdivideEquiv Γ r 0 1 2 3)]

/-- Placing further marks does not change the parity of a closed graph. -/
theorem parity_subdivide : (subdivide Γ r).parity = Γ.parity := by
  unfold ClosedGraph.parity
  rw [loops_subdivide, ClosedGraph.follows_eq_adjacent, ClosedGraph.follows_eq_adjacent,
    Nat.card_congr (quotAdjacentSubdivideEquiv Γ r 3 0 2 1)]

/-- For `n = 2` the cohomology `H(Γ')` of the graph `Γ'` obtained by placing further marks on a
closed graph `Γ` without unmarked loops, whose parity `p(Γ)` is the parity of the number of wide
edges plus the number `k` of circles left when the wide edges are deleted, is isomorphic to the
`k`-th tensor power of `ℚ[X]/(X²)` as a graded vector space. -/
theorem exists_cohomology_subdivide_linearEquiv_mem_iff (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2)) :
    ∃ e : (⨁ j : ℤ, (subdivide Γ r).cohomology 2 j) ≃ₗ[ℚ]
        ⨂[ℚ]^((subdivide Γ r).numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)),
      ∀ (j : ℤ) (t : ⨂[ℚ]^((subdivide Γ r).numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
        t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2
            (subdivide Γ r).numCirclesDeletingWideEdges j ↔
          ∃ x : (subdivide Γ r).cohomology 2 j,
            e (DirectSum.of (fun j => (subdivide Γ r).cohomology 2 j) j x) = t :=
  (subdivide Γ r).exists_cohomology_linearEquiv_mem_iff hl (by
    rw [length_wide_subdivide, numCirclesDeletingWideEdges_subdivide, parity_subdivide]
    exact hp)

/-- For `n = 2`, placing further marks on a closed graph without unmarked loops whose parity is
the parity of the number of wide edges plus the number of circles left when the wide edges are
deleted does not change its cohomology in any degree. -/
theorem nonempty_cohomology_subdivide_linearEquiv (hl : Γ.loops = 0)
    (hp : ((Γ.wide.length + Γ.numCirclesDeletingWideEdges : ℕ) : ZMod 2) = (Γ.parity : ZMod 2))
    (j : ℤ) : Nonempty ((subdivide Γ r).cohomology 2 j ≃ₗ[ℚ] Γ.cohomology 2 j) := by
  have h := exists_cohomology_subdivide_linearEquiv_mem_iff Γ r hl hp
  rw [numCirclesDeletingWideEdges_subdivide] at h
  obtain ⟨e', he'⟩ := h
  obtain ⟨e, he⟩ := Γ.exists_cohomology_linearEquiv_mem_iff hl hp
  exact nonempty_linearEquiv_of_mem_iff (H := fun j => (subdivide Γ r).cohomology 2 j)
    (H' := fun j => Γ.cohomology 2 j) e' he' e he j

end markedResolution

/-- For `n = 2` the cohomology of a resolution of a planar oriented link diagram with any number
of further marks on its arcs is isomorphic, as a graded vector space, to the `k`-th tensor power
of `ℚ[X]/(X²)`, where `k` is the number of circles left when the wide edges are deleted: there
is an isomorphism that carries the cohomology of degree `j` onto the part of degree `j` of the
tensor power. -/
theorem exists_cohomology_markedResolution_linearEquiv_mem_iff (D : Diagram.PD)
    (o : D.Orientation) (h : D.IsPlanar) (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) :
    ∃ e : (⨁ j : ℤ, (markedResolution D o r s).cohomology 2 j) ≃ₗ[ℚ]
        ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ)),
      ∀ (j : ℤ) (t : ⨂[ℚ]^((markedResolution D o r s).numCirclesDeletingWideEdges)
          (AdjoinRoot (Polynomial.X ^ 2 : Polynomial ℚ))),
        t ∈ CohomologyRing.tensorPowerHomogeneousSubmodule 2
            (markedResolution D o r s).numCirclesDeletingWideEdges j ↔
          ∃ x : (markedResolution D o r s).cohomology 2 j,
            e (DirectSum.of (fun j => (markedResolution D o r s).cohomology 2 j) j x)
              = t :=
  markedResolution.exists_cohomology_subdivide_linearEquiv_mem_iff (resolution D o s) r rfl
    (wide_length_add_numCircles_resolution D o h s)

/-- For `n = 2` the cohomology of a resolution of a planar oriented link diagram does not depend
on the number of marks on the arcs: with any number of further marks it is isomorphic, degree by
degree, to the cohomology of the resolution with one mark on every arc. -/
theorem nonempty_cohomology_markedResolution_linearEquiv (D : Diagram.PD)
    (o : D.Orientation) (h : D.IsPlanar) (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool)
    (j : ℤ) :
    Nonempty ((markedResolution D o r s).cohomology 2 j ≃ₗ[ℚ]
      (resolution D o s).cohomology 2 j) :=
  markedResolution.nonempty_cohomology_subdivide_linearEquiv (resolution D o s) r rfl
    (wide_length_add_numCircles_resolution D o h s) j

end KhovanovRozansky

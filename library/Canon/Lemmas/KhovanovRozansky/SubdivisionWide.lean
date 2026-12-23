import Canon.Lemmas.KhovanovRozansky.SubdivisionArcs
import Canon.Lemmas.KhovanovRozansky.SubdivisionWideCalculus

/-!
# Further marks on a closed graph, for every `n`

The factorization of a closed marked graph is a tensor product of factorizations of wide edges,
of arcs and of circles.  Placed in cohomological degree `0` it is the complex of a list of such
factors, and the arc between two consecutive marks of a chain can be contracted, whatever the
other factors are.  So, for every `n` and every closed graph, placing further marks on the graph
does not change the cohomology of its factorization: the cohomology of a resolution of a link
diagram does not depend on the number of marks (Khovanov–Rozansky, Proposition 9 applied to the
marks of a graph).

## Main statements

* `KhovanovRozansky.ClosedGraph.complexEquiv_graphComplex_graphCodes`: the factorization of a
  closed graph as the complex of the list of its factors.
* `KhovanovRozansky.ClosedGraph.nonempty_cohomology_factorization_subdivide_linearEquiv`: further
  marks do not change the cohomology of the factorization, for every `n`, parity and degree.
* `KhovanovRozansky.ClosedGraph.nonempty_cohomology_subdivide_linearEquiv`: the same for the
  cohomology `Hʲ` of the graph.
* `KhovanovRozansky.nonempty_cohomology_markedResolution_linearEquiv_cohomology_resolution`: for
  every `n`, the cohomology of every resolution of a link diagram does not depend on the number
  of marks.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ M : Type} {n : ℕ}

/-- The complex of a list of factors that are the graded factorizations of a list, placed in
cohomological degree `0`, is the tensor product of the list, seen over the boundary variables
and placed in degree `0`. -/
theorem complexEquiv_graphComplex_single_tensorList (l : List (GraphCode ι))
    (pcs : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (hl : l.map (GraphCode.piece n) = pcs.map fun p => complex.Piece.ofFactorization p.2)
    (f : κ → ι) (hf : Function.Injective f) (w : MvPolynomial κ ℚ)
    (h : (pcs.map Sigma.fst).sum = MvPolynomial.rename f w) :
    ComplexEquiv (graphComplex n l f w)
      ((HomologicalComplex.single (GradedFactorization κ n w) (ComplexShape.up ℤ) 0).obj
        (((tensorList n pcs).ofEq h).restrict f hf)) := by
  have hiso : (graphPiece n l).Iso (complex.Piece.ofFactorization (tensorList n pcs)) := by
    unfold graphPiece
    rw [hl]
    exact complex.Piece.iso_tensorList_ofFactorization pcs
  obtain ⟨hw', ⟨e⟩⟩ := hiso
  have hw : (graphPiece n l).1 = MvPolynomial.rename f w := hw'.trans h
  rw [graphComplex, (graphPiece n l).restrict_of f w hf hw]
  exact (complexEquiv_restrict_ofEq hw' (ComplexEquiv.of_iso e) f hf w hw h).trans
    (ComplexEquiv.of_iso ((HomologicalComplex.singleMapHomologicalComplex
      (ofEqFunctor h ⋙ restrictFunctor f hf n w) (ComplexShape.up ℤ) 0).app (tensorList n pcs)))

namespace ClosedGraph

/-- The factors of a closed graph: its wide edges, an arc for every arc of the graph and a circle
for every loop without marks. -/
def graphCodes (Γ : ClosedGraph M) : List (GraphCode M) :=
  Γ.wide.map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++ Γ.arcCodes.map GraphCode.code

/-- The factors of a closed graph are the factorizations of its pieces, placed in cohomological
degree `0`. -/
theorem map_piece_graphCodes (Γ : ClosedGraph M) (n : ℕ) :
    Γ.graphCodes.map (GraphCode.piece n)
      = (Γ.pieces n).map fun p => complex.Piece.ofFactorization p.2 := by
  unfold graphCodes arcCodes pieces
  simp [GraphCode.piece, PieceCode.piece, Function.comp_def]

/-- The potentials of the factors of a closed graph add up to zero. -/
theorem graphPiece_graphCodes_fst (Γ : ClosedGraph M) (n : ℕ) :
    (graphPiece n Γ.graphCodes).1 = 0 := by
  unfold graphPiece
  rw [Γ.map_piece_graphCodes n, complex.Piece.tensorList_fst, List.map_map]
  exact Γ.sum_pieces n

/-- The complex of the list of factors of a closed graph is the factorization of the graph,
placed in cohomological degree `0`. -/
theorem complexEquiv_graphComplex_graphCodes (Γ : ClosedGraph M) (n : ℕ) :
    ComplexEquiv (graphComplex n Γ.graphCodes (Empty.elim : Empty → M) 0)
      ((HomologicalComplex.single (GradedFactorization Empty n 0) (ComplexShape.up ℤ) 0).obj
        (Γ.factorization n)) :=
  complexEquiv_graphComplex_single_tensorList Γ.graphCodes (Γ.pieces n)
    (Γ.map_piece_graphCodes n) Empty.elim (Function.injective_of_subsingleton _) 0
    ((Γ.sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)

open markedResolution

/-- Placing further marks on a closed graph does not change the complex of the list of its
factors: the arcs between the marks of a chain are contracted one after the other. -/
theorem complexEquiv_graphComplex_graphCodes_subdivide (Γ : ClosedGraph M) (r : M → ℕ) (n : ℕ) :
    ComplexEquiv
      (graphComplex n (subdivide Γ r).graphCodes (Empty.elim : Empty → Σ m : M, Fin (r m + 1)) 0)
      (graphComplex n Γ.graphCodes (Empty.elim : Empty → M) 0) := by
  let e : M → Σ m : M, Fin (r m + 1) := fun m => ⟨m, 0⟩
  have he : Function.Injective e := fun a b h => congrArg Sigma.fst h
  -- the marks that disappear, and the mark before each of them on its chain
  let xs : List (Σ m : M, Fin (r m + 1)) :=
    (headMarks Γ.wide Γ.arcs).flatMap fun m => (List.finRange (r m)).map fun k => ⟨m, k.succ⟩
  let p : (Σ m : M, Fin (r m + 1)) → Σ m : M, Fin (r m + 1) := fun x =>
    ⟨x.1, ⟨(x.2 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.2.isLt⟩⟩
  have hp : ∀ (m : M) (k : Fin (r m)), p ⟨m, k.succ⟩ = ⟨m, k.castSucc⟩ := fun m k =>
    Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [p])))
  let l : List (GraphCode (Σ m : M, Fin (r m + 1))) :=
    (subdivideWide Γ r).map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
      (Γ.arcs.map (fun a => GraphCode.code (PieceCode.arc ⟨a.2, Fin.last _⟩ ⟨a.1, 0⟩)) ++
        List.replicate Γ.loops (GraphCode.code PieceCode.circle))
  have hperm : (subdivide Γ r).graphCodes.Perm
      (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++ l) := by
    have h1 : (subdivide Γ r).graphCodes
        = (subdivideWide Γ r).map (fun t => GraphCode.wide (t 0) (t 1) (t 2) (t 3)) ++
          (Γ.arcs.map (fun a => GraphCode.code (PieceCode.arc ⟨a.2, Fin.last _⟩ ⟨a.1, 0⟩)) ++
            (xs.map (fun x => GraphCode.code (PieceCode.arc (p x) x)) ++
              List.replicate Γ.loops (GraphCode.code PieceCode.circle))) := by
      simp [graphCodes, ClosedGraph.arcCodes, subdivideArcs, xs, hp, List.map_flatMap,
        Function.comp_def]
    rw [h1]
    exact ((List.perm_append_comm_assoc _ _ _).append_left _).trans
      (List.perm_append_comm_assoc _ _ _)
  have hpot : (graphPiece n (subdivide Γ r).graphCodes).1
      = MvPolynomial.rename (e ∘ (Empty.elim : Empty → M)) 0 := by
    rw [(subdivide Γ r).graphPiece_graphCodes_fst n, map_zero]
  have hchain := nodup_and_mem_chainMarks r (fun _ => 0) (fun _ => Fin.succ)
    (fun _ => Fin.succ_injective _) (fun _ => Fin.succ_ne_zero)
    (fun _ i => Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i)
    Γ.nodup_headMarks Γ.nodup_headMarks Γ.mem_headMarks Γ.mem_headMarks
  have key := complexEquiv_graphComplex_multiContract (n := n) e he Sigma.fst (fun _ => rfl) xs
    (List.nodup_append.1 hchain.1).2.1 ?_ p (fun x => (x.2 : ℕ)) ?_ ?_
    (Empty.elim : Empty → M) (Function.injective_of_subsingleton _) 0 l _ hperm hpot
  · have hf : e ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun x => x.elim
    have hl : l.map (GraphCode.map Sigma.fst) = Γ.graphCodes := by
      simp [l, graphCodes, ClosedGraph.arcCodes, subdivideWide, GraphCode.map, PieceCode.map,
        Function.comp_def]
    rw [hf, hl] at key
    exact key
  · rintro ⟨m, i⟩
    constructor
    · rintro hx ⟨m', hm'⟩
      obtain ⟨m'', -, hm''⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, -, hk⟩ := List.mem_map.1 hm''
      obtain rfl : m'' = m := congrArg Sigma.fst hk
      obtain rfl : m' = m'' := congrArg Sigma.fst hm'
      have h2 : (0 : Fin (r m' + 1)) = i := eq_of_heq (Sigma.mk.inj hm').2
      have h3 : k.succ = i := eq_of_heq (Sigma.mk.inj hk).2
      exact Fin.succ_ne_zero k (h3.trans h2.symm)
    · intro hx
      induction i using Fin.cases with
      | zero => exact absurd ⟨m, rfl⟩ hx
      | succ k =>
        exact List.mem_flatMap.2 ⟨m, Γ.mem_headMarks m,
          List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩
  · intro x _
    rfl
  · intro x hx
    obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hm
    simp [p]

/-- **Further marks on a closed graph.**  For every `n`, placing further marks on a closed graph
does not change the cohomology of its factorization, in any parity and any degree. -/
theorem nonempty_cohomology_factorization_subdivide_linearEquiv (Γ : ClosedGraph M) (r : M → ℕ)
    (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Nonempty (((subdivide Γ r).factorization n).cohomology ε j ≃ₗ[ℚ]
      (Γ.factorization n).cohomology ε j) := by
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    ((subdivide Γ r).complexEquiv_graphComplex_graphCodes n) ε j
  obtain ⟨e₂⟩ := nonempty_homology_linearEquiv_of_complexEquiv
    (complexEquiv_graphComplex_graphCodes_subdivide Γ r n) ε 0 j
  obtain ⟨e₃⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    (Γ.complexEquiv_graphComplex_graphCodes n) ε j
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

/-- For every `n`, placing further marks on a closed graph does not change its cohomology `Hʲ`,
in any degree `j`. -/
theorem nonempty_cohomology_subdivide_linearEquiv (Γ : ClosedGraph M) (r : M → ℕ) (n : ℕ)
    (j : ℤ) : Nonempty ((subdivide Γ r).cohomology n j ≃ₗ[ℚ] Γ.cohomology n j) := by
  obtain ⟨e⟩ := Γ.nonempty_cohomology_factorization_subdivide_linearEquiv r n
    (Γ.parity : ZMod 2) j
  unfold ClosedGraph.cohomology
  rw [parity_subdivide]
  exact ⟨e⟩

end ClosedGraph

/-- **Independence of the marks.**  For every `n`, the cohomology of a resolution of an oriented
link diagram does not depend on the number of marks on the arcs: with any number of further
marks it is isomorphic, degree by degree, to the cohomology of the resolution with one mark on
every arc. -/
theorem nonempty_cohomology_markedResolution_linearEquiv_cohomology_resolution (D : Diagram.PD)
    (o : D.Orientation) (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) (n : ℕ) (j : ℤ) :
    Nonempty ((markedResolution D o r s).cohomology n j ≃ₗ[ℚ] (resolution D o s).cohomology n j) :=
  (resolution D o s).nonempty_cohomology_subdivide_linearEquiv r n j

end KhovanovRozansky

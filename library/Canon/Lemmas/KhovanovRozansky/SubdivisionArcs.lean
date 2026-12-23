import Canon.KhovanovRozansky.MarkedResolution
import Canon.Lemmas.KhovanovRozansky.ComplexCohomology
import Canon.Lemmas.KhovanovRozansky.MarkedCircle
import Canon.Lemmas.KhovanovRozansky.Moves.Calculus
import Canon.Lemmas.KhovanovRozansky.Moves.ContractList
import Canon.Lemmas.KhovanovRozansky.Moves.StrandArcs
import Canon.Lemmas.KhovanovRozansky.Subdivision

/-!
# Further marks on a closed graph without wide edges, for every `n`

The factorization of a closed marked graph without wide edges is a tensor product of
factorizations of arcs and of circles.  Placed in cohomological degree `0` it is the complex of
a wiring, and the arc between two consecutive marks of a chain can be contracted.  So, for every
`n`, placing further marks on such a graph does not change the cohomology of its factorization:
the cohomology does not depend on the number of marks.  In particular the circle with any number
of marks has the cohomology of `A⟨1⟩`.

## Main statements

* `KhovanovRozansky.complexEquiv_wiringComplex_single_tensorList`: the complex of a wiring whose
  factors are graded factorizations is their tensor product, placed in degree `0`.
* `KhovanovRozansky.ClosedGraph.complexEquiv_wiringComplex_arcCodes`: the factorization of a
  closed graph without wide edges as the complex of a wiring.
* `KhovanovRozansky.markedResolution.nonempty_cohomology_factorization_subdivide_linearEquiv`:
  further marks do not change the cohomology, for every `n`, parity and degree.
* `KhovanovRozansky.markedResolution.finrank_cohomology_factorization_subdivide_of_unique`: the
  cohomology of the circle with any number of marks.
* `KhovanovRozansky.nonempty_cohomology_markedResolution_linearEquiv_of_forall_eq_false`: for
  every `n` the cohomology of the oriented resolution of a link diagram does not depend on the
  number of marks.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ M : Type} {n : ℕ}

/-- The tensor product of a list of graded factorizations placed in cohomological degree `0` is
their tensor product, with the unit as last factor, placed in degree `0`. -/
theorem complex.Piece.iso_tensorList_ofFactorization :
    ∀ l : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w),
      (complex.Piece.tensorList (l.map fun p => complex.Piece.ofFactorization p.2)).Iso
        (complex.Piece.ofFactorization (KhovanovRozansky.tensorList n l))
  | [] => complex.Piece.Iso.refl _
  | p :: l => by
    have ih := complex.Piece.iso_tensorList_ofFactorization l
    have h1 := complex.Piece.tensorList_append' [complex.Piece.ofFactorization p.2]
      (l.map fun p => complex.Piece.ofFactorization p.2)
    exact (h1.trans ((complex.Piece.Iso.refl _).tensor ih)).trans
      (complex.Piece.iso_tensor_ofFactorization p.2 (KhovanovRozansky.tensorList n l))

/-- The complex of a wiring whose factors are the graded factorizations of a list, placed in
cohomological degree `0`, is the tensor product of the list, seen over the boundary variables
and placed in degree `0`. -/
theorem complexEquiv_wiringComplex_single_tensorList (l : List (PieceCode ι))
    (pcs : List (Σ w : MvPolynomial ι ℚ, GradedFactorization ι n w))
    (hl : l.map (PieceCode.piece n) = pcs.map fun p => complex.Piece.ofFactorization p.2)
    (f : κ → ι) (hf : Function.Injective f) (w : MvPolynomial κ ℚ)
    (h : (pcs.map Sigma.fst).sum = MvPolynomial.rename f w) :
    ComplexEquiv (wiringComplex n l f w)
      ((HomologicalComplex.single (GradedFactorization κ n w) (ComplexShape.up ℤ) 0).obj
        (((tensorList n pcs).ofEq h).restrict f hf)) := by
  have hiso : (wiringPiece n l).Iso (complex.Piece.ofFactorization (tensorList n pcs)) := by
    unfold wiringPiece
    rw [hl]
    exact complex.Piece.iso_tensorList_ofFactorization pcs
  obtain ⟨hw', ⟨e⟩⟩ := hiso
  have hw : (wiringPiece n l).1 = MvPolynomial.rename f w := hw'.trans h
  rw [wiringComplex_of l f w hf hw]
  exact (complexEquiv_restrict_ofEq hw' (ComplexEquiv.of_iso e) f hf w hw h).trans
    (ComplexEquiv.of_iso ((HomologicalComplex.singleMapHomologicalComplex
      (ofEqFunctor h ⋙ restrictFunctor f hf n w) (ComplexShape.up ℤ) 0).app (tensorList n pcs)))

/-- Equivalent complexes of graded factorizations give complexes of rational vector spaces with
isomorphic homology, in every parity and degree. -/
theorem nonempty_homology_linearEquiv_of_complexEquiv {w : MvPolynomial κ ℚ}
    {X Y : CochainComplex (GradedFactorization κ n w) ℤ} (h : ComplexEquiv X Y) (e : ZMod 2)
    (i j : ℤ) :
    Nonempty
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex X)).homology i ≃ₗ[ℚ]
        (((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex Y)).homology i) := by
  obtain ⟨φ⟩ := h
  obtain ⟨e₁⟩ := nonempty_complexCohomology_linearEquiv (Iso.refl _) e i j (K := hmfComplex X)
  obtain ⟨e₂⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  exact ⟨e₁.symm.trans e₂⟩

/-- A complex of graded factorizations equivalent to a graded factorization placed in
cohomological degree `0` gives a complex of rational vector spaces whose homology in degree `0`
is the cohomology of the factorization. -/
theorem nonempty_homology_linearEquiv_cohomology_of_complexEquiv {w : MvPolynomial κ ℚ}
    {X : CochainComplex (GradedFactorization κ n w) ℤ} {X₀ : GradedFactorization κ n w}
    (h : ComplexEquiv X
      ((HomologicalComplex.single (GradedFactorization κ n w) (ComplexShape.up ℤ) 0).obj X₀))
    (e : ZMod 2) (j : ℤ) :
    Nonempty
      ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (hmfComplex X)).homology 0 ≃ₗ[ℚ] X₀.cohomology e j) := by
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_of_complexEquiv h e 0 j
  obtain ⟨E⟩ := nonempty_homology_zero_map_single (toHmfAll κ n w ⋙ cohomologyFunctor e j) X₀
  have E' : ((((cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (hmfComplex ((HomologicalComplex.single (GradedFactorization κ n w)
        (ComplexShape.up ℤ) 0).obj X₀))).homology 0 : ModuleCat ℚ) ≃ₗ[ℚ] X₀.cohomology e j := E
  exact ⟨e₁.trans E'⟩

namespace ClosedGraph

/-- The wiring of a closed graph without wide edges: an arc for every arc of the graph and a
circle for every loop without marks. -/
def arcCodes (Γ : ClosedGraph M) : List (PieceCode M) :=
  Γ.arcs.map (fun a => PieceCode.arc a.2 a.1) ++ List.replicate Γ.loops PieceCode.circle

/-- The factors of the wiring of a closed graph without wide edges are the factorizations of its
pieces, placed in cohomological degree `0`. -/
theorem map_piece_arcCodes (Γ : ClosedGraph M) (hw : Γ.wide = []) (n : ℕ) :
    Γ.arcCodes.map (PieceCode.piece n)
      = (Γ.pieces n).map fun p => complex.Piece.ofFactorization p.2 := by
  unfold arcCodes pieces
  rw [hw]
  simp [PieceCode.piece, Function.comp_def]

/-- The potentials of the factors of the wiring of a closed graph without wide edges add up to
zero. -/
theorem wiringPiece_arcCodes_fst (Γ : ClosedGraph M) (hw : Γ.wide = []) (n : ℕ) :
    (wiringPiece n Γ.arcCodes).1 = 0 := by
  unfold wiringPiece
  rw [Γ.map_piece_arcCodes hw n, complex.Piece.tensorList_fst, List.map_map]
  exact Γ.sum_pieces n

/-- The complex of the wiring of a closed graph without wide edges is the factorization of the
graph, placed in cohomological degree `0`. -/
theorem complexEquiv_wiringComplex_arcCodes (Γ : ClosedGraph M) (hw : Γ.wide = []) (n : ℕ) :
    ComplexEquiv (wiringComplex n Γ.arcCodes (Empty.elim : Empty → M) 0)
      ((HomologicalComplex.single (GradedFactorization Empty n 0) (ComplexShape.up ℤ) 0).obj
        (Γ.factorization n)) :=
  complexEquiv_wiringComplex_single_tensorList Γ.arcCodes (Γ.pieces n)
    (Γ.map_piece_arcCodes hw n) Empty.elim (Function.injective_of_subsingleton _) 0
    ((Γ.sum_pieces n).trans (map_zero (MvPolynomial.rename Empty.elim)).symm)

end ClosedGraph

namespace markedResolution

/-- Placing further marks on a closed graph without wide edges does not change the complex of
its wiring: the arcs between the marks of a chain are contracted one after the other. -/
theorem complexEquiv_wiringComplex_arcCodes_subdivide (Γ : ClosedGraph M) (hw : Γ.wide = [])
    (r : M → ℕ) (n : ℕ) :
    ComplexEquiv
      (wiringComplex n (subdivide Γ r).arcCodes (Empty.elim : Empty → Σ m : M, Fin (r m + 1)) 0)
      (wiringComplex n Γ.arcCodes (Empty.elim : Empty → M) 0) := by
  have C := wiringCalculus n
  let e : M → Σ m : M, Fin (r m + 1) := fun m => ⟨m, 0⟩
  have he : Function.Injective e := fun a b h => congrArg Sigma.fst h
  let A : List ((Σ m : M, Fin (r m + 1)) × (Σ m : M, Fin (r m + 1))) :=
    (headMarks Γ.wide Γ.arcs).flatMap fun m =>
      (List.finRange (r m)).map fun k => (⟨m, k.castSucc⟩, ⟨m, k.succ⟩)
  let l : List (PieceCode (Σ m : M, Fin (r m + 1))) :=
    Γ.arcs.map (fun a => PieceCode.arc ⟨a.2, Fin.last _⟩ ⟨a.1, 0⟩) ++
      List.replicate Γ.loops PieceCode.circle
  have hperm : (subdivide Γ r).arcCodes.Perm (A.map (fun p => PieceCode.arc p.1 p.2) ++ l) := by
    have h1 : (subdivide Γ r).arcCodes
        = (Γ.arcs.map (fun a => PieceCode.arc ⟨a.2, Fin.last _⟩ ⟨a.1, 0⟩) ++
            A.map (fun p => PieceCode.arc p.1 p.2)) ++
          List.replicate Γ.loops PieceCode.circle := by
      simp [ClosedGraph.arcCodes, subdivideArcs, A, List.map_flatMap, Function.comp_def]
    rw [h1]
    exact (List.perm_append_comm.append_right _).trans
      (List.Perm.of_eq (List.append_assoc _ _ _))
  have hw' : (subdivide Γ r).wide = [] := by
    rw [wide_subdivide, subdivideWide, hw]
    rfl
  have hpot : (wiringPiece n (A.map (fun p => PieceCode.arc p.1 p.2) ++ l)).1
      = MvPolynomial.rename (e ∘ (Empty.elim : Empty → M)) 0 := by
    rw [← wiringPiece_fst_of_perm hperm, ClosedGraph.wiringPiece_arcCodes_fst _ hw' n, map_zero]
  have hrem : A.map (contractRemoved fun x => (x.2 : ℕ))
      = (headMarks Γ.wide Γ.arcs).flatMap fun m =>
          (List.finRange (r m)).map fun k => (⟨m, k.succ⟩ : Σ m : M, Fin (r m + 1)) := by
    simp [A, List.map_flatMap, contractRemoved, Function.comp_def]
  have hchain := nodup_and_mem_chainMarks r (fun _ => 0) (fun _ => Fin.succ)
    (fun _ => Fin.succ_injective _) (fun _ => Fin.succ_ne_zero)
    (fun _ i => Fin.cases (Or.inl rfl) (fun k => Or.inr ⟨k, rfl⟩) i)
    Γ.nodup_headMarks Γ.nodup_headMarks Γ.mem_headMarks Γ.mem_headMarks
  have key := C.contractList e he Sigma.fst (fun _ => rfl) A (fun x => (x.2 : ℕ)) ?_ ?_ ?_ ?_
    (Empty.elim : Empty → M) (Function.injective_of_subsingleton _) 0 l hpot
  · have hf : e ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun x => x.elim
    have hl : l.map (PieceCode.map Sigma.fst) = Γ.arcCodes := by
      simp [l, ClosedGraph.arcCodes, PieceCode.map, Function.comp_def]
    rw [hf, hl] at key
    exact (C.perm hperm Empty.elim 0).trans key
  · intro p hp
    obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hm
    simp
  · rw [hrem]
    exact (List.nodup_append.1 hchain.1).2.1
  · rw [hrem]
    rintro ⟨m, i⟩
    constructor
    · intro hx
      induction i using Fin.cases with
      | zero => exact absurd ⟨m, rfl⟩ hx
      | succ k =>
        exact List.mem_flatMap.2 ⟨m, Γ.mem_headMarks m,
          List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩⟩
    · rintro hx ⟨m', hm'⟩
      obtain ⟨m'', -, hm''⟩ := List.mem_flatMap.1 hx
      obtain ⟨k, -, hk⟩ := List.mem_map.1 hm''
      obtain rfl : m'' = m := congrArg Sigma.fst hk
      obtain rfl : m' = m'' := congrArg Sigma.fst hm'
      have h2 : (0 : Fin (r m' + 1)) = i := eq_of_heq (Sigma.mk.inj hm').2
      have h3 : k.succ = i := eq_of_heq (Sigma.mk.inj hk).2
      exact Fin.succ_ne_zero k (h3.trans h2.symm)
  · intro p hp
    obtain ⟨m, -, hm⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hm
    rfl

/-- **Further marks on a graph without wide edges.**  For every `n`, placing further marks on a
closed graph without wide edges does not change the cohomology of its factorization, in any
parity and any degree. -/
theorem nonempty_cohomology_factorization_subdivide_linearEquiv (Γ : ClosedGraph M)
    (hw : Γ.wide = []) (r : M → ℕ) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Nonempty (((subdivide Γ r).factorization n).cohomology ε j ≃ₗ[ℚ]
      (Γ.factorization n).cohomology ε j) := by
  have hw' : (subdivide Γ r).wide = [] := by
    rw [wide_subdivide, subdivideWide, hw]
    rfl
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    ((subdivide Γ r).complexEquiv_wiringComplex_arcCodes hw' n) ε j
  obtain ⟨e₂⟩ := nonempty_homology_linearEquiv_of_complexEquiv
    (complexEquiv_wiringComplex_arcCodes_subdivide Γ hw r n) ε 0 j
  obtain ⟨e₃⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    (Γ.complexEquiv_wiringComplex_arcCodes hw n) ε j
  exact ⟨e₁.symm.trans (e₂.trans e₃)⟩

/-- **The circle with several marks.**  For every `n`, the factorization of a circle with any
number of marks, obtained by placing further marks on the circle with one mark, has the
cohomology of `A⟨1⟩`: it is of dimension one in odd parity and each of the degrees
`1 - n, 3 - n, …, n - 1`, and zero elsewhere. -/
theorem finrank_cohomology_factorization_subdivide_of_unique [Unique M] (Γ : ClosedGraph M)
    (hw : Γ.wide = []) (hl : Γ.loops = 0) (r : M → ℕ) (n : ℕ) (ε : ZMod 2) (j : ℤ) :
    Module.finrank ℚ (((subdivide Γ r).factorization n).cohomology ε j)
      = if ε = 1 ∧ ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  -- the one arc of the graph
  have harcs : Γ.arcs = [(default, default)] := by
    have h1 := Γ.nodup_headMarks
    have h2 := Γ.mem_headMarks default
    rw [hw] at h1 h2
    simp only [headMarks, List.flatMap_nil, List.nil_append] at h1 h2
    rcases hΓ : Γ.arcs with _ | ⟨a, t⟩
    · rw [hΓ] at h2
      exact absurd h2 List.not_mem_nil
    · rcases t with _ | ⟨b, t⟩
      · exact congrArg (fun x => [x]) (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      · rw [hΓ] at h1
        simp only [List.map_cons, List.nodup_cons, List.mem_cons] at h1
        exact absurd (Or.inl (Subsingleton.elim _ _)) h1.1
  have hcodes : Γ.arcCodes = [PieceCode.arc default default] := by
    unfold ClosedGraph.arcCodes
    rw [harcs, hl]
    rfl
  obtain ⟨e₁⟩ := nonempty_cohomology_factorization_subdivide_linearEquiv Γ hw r n ε j
  obtain ⟨e₂⟩ := nonempty_homology_linearEquiv_cohomology_of_complexEquiv
    (Γ.complexEquiv_wiringComplex_arcCodes hw n) ε j
  have hpot : (wiringPiece n [PieceCode.arc (default : M) default]).1
      = MvPolynomial.rename (Empty.elim : Empty → M) 0 := by
    rw [← hcodes, Γ.wiringPiece_arcCodes_fst hw n, map_zero]
  have key := finite_and_finrank_homology_of_eq_singleton_arc (Empty.elim : Empty → M)
    (Function.injective_of_subsingleton _) (n := n) (w := 0) default
    [complex.Piece.ofFactorization (arcFactorizationB n (default : M) default)] rfl hpot ε j
    (((cohomologyFunctor ε j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (hmfComplex (wiringComplex n Γ.arcCodes (Empty.elim : Empty → M) 0)))
    (by
      rw [hcodes, wiringComplex_of [PieceCode.arc (default : M) default] Empty.elim 0
        (Function.injective_of_subsingleton _) hpot]
      rfl) 0
  rw [e₁.finrank_eq, ← e₂.finrank_eq, key.2]
  simp

/-- For every `n`, placing further marks on a closed graph without wide edges does not change
its cohomology `Hʲ`, in any degree `j`. -/
theorem nonempty_cohomology_subdivide_linearEquiv_of_wide_eq_nil (Γ : ClosedGraph M)
    (hw : Γ.wide = []) (r : M → ℕ) (n : ℕ) (j : ℤ) :
    Nonempty ((subdivide Γ r).cohomology n j ≃ₗ[ℚ] Γ.cohomology n j) := by
  obtain ⟨e⟩ := nonempty_cohomology_factorization_subdivide_linearEquiv Γ hw r n
    (Γ.parity : ZMod 2) j
  unfold ClosedGraph.cohomology
  rw [parity_subdivide]
  exact ⟨e⟩

/-- For every `n`, the cohomology `Hʲ` of a circle with any number of marks, obtained by placing
further marks on the circle with one mark, is that of `A⟨1⟩`: of dimension one in each of the
degrees `1 - n, 3 - n, …, n - 1`, and zero in the other degrees. -/
theorem finrank_cohomology_subdivide_of_unique [Unique M] (Γ : ClosedGraph M)
    (hw : Γ.wide = []) (hl : Γ.loops = 0) (r : M → ℕ) (n : ℕ) (j : ℤ) :
    Module.finrank ℚ ((subdivide Γ r).cohomology n j)
      = if ∃ a : ℕ, a < n ∧ j = 2 * a + 1 - n then 1 else 0 := by
  have hpar : (subdivide Γ r).parity = 1 := by
    rw [parity_subdivide, ClosedGraph.parity, hl, add_zero]
    have : Unique (Quot Γ.Follows) := ⟨⟨Quot.mk _ default⟩, fun q => by
      induction q using Quot.ind with
      | mk a => exact congrArg _ (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  unfold ClosedGraph.cohomology
  rw [hpar]
  refine (finrank_cohomology_factorization_subdivide_of_unique Γ hw hl r n _ j).trans
    (if_congr ?_ rfl rfl)
  simp

end markedResolution

/-- For every `n`, the cohomology of the resolution of an oriented link diagram that replaces
every crossing by its oriented resolution does not depend on the number of marks on the arcs:
with any number of further marks it is isomorphic, degree by degree, to the cohomology of the
resolution with one mark on every arc. -/
theorem nonempty_cohomology_markedResolution_linearEquiv_of_forall_eq_false (D : Diagram.PD)
    (o : D.Orientation) (r : D.Edge → ℕ) (s : Fin D.numCrossings → Bool) (hs : ∀ c, s c = false)
    (n : ℕ) (j : ℤ) :
    Nonempty ((markedResolution D o r s).cohomology n j ≃ₗ[ℚ] (resolution D o s).cohomology n j) :=
  markedResolution.nonempty_cohomology_subdivide_linearEquiv_of_wide_eq_nil _
    (by
      have hf : (List.finRange D.numCrossings).filter s = [] :=
        List.filter_eq_nil_iff.2 fun c _ => by simp [hs c]
      show resolutionWide D o s = []
      rw [resolutionWide, hf]
      rfl) r n j

end KhovanovRozansky

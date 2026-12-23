/-
Finite-dimensional homology of the complex of a closed marked diagram.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.KhovanovRozansky.ComplexNullHomotopy
import Canon.Lemmas.MatrixFactorization.RestrictFinite

/-!
# The link homology is finite-dimensional

The tensor product of all pieces of a marked oriented diagram is a complex of factorizations of
finite rank over the polynomial ring in all marks, with finitely many basis elements in all
cohomological degrees together.  Seen over the polynomial ring in the end points its terms have
infinite rank in general, but the `n`-th power of the variable at every other mark acts on them
by a map homotopic to zero, so their cohomology is finite-dimensional in every parity and degree
and vanishes in all but finitely many degrees.

For a link diagram this makes the complex of graded rational vector spaces a complex of
finite-dimensional spaces of which only finitely many are nonzero.  So every space `Hₙ^{i,j}(D)`
is finite-dimensional, and only finitely many of them are nonzero.

## Main results

* `KhovanovRozansky.complex.finite_sigma_gen_pieces`: finitely many basis elements in total.
* `KhovanovRozansky.complex.finite_cohomology_strict_X`: the terms of the complex of a marked
  diagram have finite-dimensional cohomology in every parity and degree.
* `KhovanovRozansky.finite_homology_linkComplex`: the homology of `linkComplex` is
  finite-dimensional.
* `KhovanovRozansky.exists_finset_subsingleton_homology_linkComplex`: it vanishes outside a
  finite set of bidegrees.
-/

open CategoryTheory MatrixFactorization

namespace MatrixFactorization.GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A zero object among the graded factorizations has an empty basis. -/
theorem gen_isEmpty_of_isZero (M : GradedFactorization ι n w) (hM : Limits.IsZero M) :
    IsEmpty M.Gen := by
  refine ⟨fun g => M.basis.ne_zero g ?_⟩
  have h : (𝟙 M : M ⟶ M) = 0 := hM.eq_of_src _ _
  exact LinearMap.congr_fun (congrArg Subtype.val h) (M.basis g)

/-- A graded factorization with an empty basis has no cohomology. -/
theorem subsingleton_cohomology_of_isEmpty (M : GradedFactorization ι n w) [IsEmpty M.Gen]
    (ε : ZMod 2) (j : ℤ) : Subsingleton (M.cohomology ε j) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := M.cohomologyClass_surjective ε j x
  obtain ⟨y, rfl⟩ := M.cohomologyClass_surjective ε j y
  exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

end MatrixFactorization.GradedFactorization

namespace KhovanovRozansky

/-- The homology of a complex of rational vector spaces is finite-dimensional in a degree in
which the complex is. -/
theorem finite_homology_of_finite_X (K : CochainComplex (ModuleCat ℚ) ℤ) (i : ℤ)
    [Module.Finite ℚ (K.X i)] : Module.Finite ℚ (K.homology i) := by
  have h1 : Module.Finite ℚ (K.cycles i) :=
    Module.Finite.of_injective (K.iCycles i).hom ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective (K.homologyπ i).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- The homology of a complex of rational vector spaces vanishes in a degree in which the
complex does. -/
theorem subsingleton_homology_of_subsingleton_X (K : CochainComplex (ModuleCat ℚ) ℤ) (i : ℤ)
    [Subsingleton (K.X i)] : Subsingleton (K.homology i) := by
  have h1 : Subsingleton (K.cycles i) :=
    ((ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance).subsingleton
  exact ((ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance).subsingleton

namespace complex

variable {a b : ℕ} {ι : Type} {n : ℕ}

/-- A complex of graded factorizations whose terms have finite bases and vanish outside a finite
set of degrees has finitely many basis elements in all degrees together. -/
theorem finite_sigma_gen_of_isZero {w : MvPolynomial ι ℚ}
    (X : CochainComplex (GradedFactorization ι n w) ℤ) (s : Finset ℤ)
    (hs : ∀ k, k ∉ s → Limits.IsZero (X.X k)) (hf : ∀ k ∈ s, Finite (X.X k).Gen) :
    Finite (Σ k : ℤ, (X.X k).Gen) := by
  have : ∀ k : s, Finite (X.X k.1).Gen := fun k => hf k.1 k.2
  refine Finite.of_surjective
    (fun x : Σ k : s, (X.X k.1).Gen => (⟨x.1.1, x.2⟩ : Σ k : ℤ, (X.X k).Gen)) ?_
  rintro ⟨k, g⟩
  by_cases hk : k ∈ s
  · exact ⟨⟨⟨k, hk⟩, g⟩, rfl⟩
  · exact ((GradedFactorization.gen_isEmpty_of_isZero _ (hs k hk)).false g).elim

/-- A factorization of finite rank placed in cohomological degree `0` has finitely many basis
elements in all degrees together. -/
theorem finite_sigma_gen_ofFactorization {w : MvPolynomial ι ℚ}
    (M : GradedFactorization ι n w) [Finite M.Gen] :
    Finite (Σ k : ℤ, ((Piece.ofFactorization M).2.X k).Gen) := by
  refine finite_sigma_gen_of_isZero _ {0}
    (fun k hk => HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simpa using hk)) ?_
  intro k hk
  obtain rfl : k = 0 := by simpa using hk
  have e : ((Piece.ofFactorization M).2.X 0) = M :=
    HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 M
  rw [e]
  infer_instance

/-- The tensor product of two complexes with finitely many basis elements in all degrees
together has finitely many basis elements in all degrees together. -/
theorem finite_sigma_gen_tensor (P Q : Piece ι n)
    [Finite (Σ k : ℤ, (P.2.X k).Gen)] [Finite (Σ k : ℤ, (Q.2.X k).Gen)] :
    Finite (Σ k : ℤ, ((P.tensor Q).2.X k).Gen) := by
  refine Finite.of_injective
    (fun x : Σ k : ℤ, ((P.tensor Q).2.X k).Gen =>
      ((⟨x.2.1.1.1, x.2.2.1⟩ : Σ k : ℤ, (P.2.X k).Gen),
        (⟨x.2.1.1.2, x.2.2.2⟩ : Σ k : ℤ, (Q.2.X k).Gen))) ?_
  rintro ⟨k, ⟨⟨i, j⟩, h⟩, g₁, g₂⟩ ⟨k', ⟨⟨i', j'⟩, h'⟩, g₁', g₂'⟩ e
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at e
  obtain ⟨⟨rfl, e₁⟩, rfl, e₂⟩ := e
  simp only at h h'
  subst h
  subst h'
  simp only [heq_eq_eq] at e₁ e₂
  subst e₁
  subst e₂
  rfl

/-- The tensor product of a list of complexes, each with finitely many basis elements in all
degrees together, has finitely many basis elements in all degrees together. -/
theorem finite_sigma_gen_tensorList : ∀ l : List (Piece ι n),
    (∀ P ∈ l, Finite (Σ k : ℤ, (P.2.X k).Gen)) →
      Finite (Σ k : ℤ, ((Piece.tensorList l).2.X k).Gen)
  | [], _ => by
    have : Finite (GradedFactorization.zeroDifferential ι n Unit (fun _ => 0) fun _ => 0).Gen :=
      inferInstanceAs (Finite Unit)
    exact finite_sigma_gen_ofFactorization _
  | [P], h => h P (by simp)
  | P :: Q :: l, h => by
    have := h P (by simp)
    have := finite_sigma_gen_tensorList (Q :: l) fun P' hP' => h P' (List.mem_cons_of_mem _ hP')
    exact finite_sigma_gen_tensor P (Piece.tensorList (Q :: l))

/-- The complex of a crossing has finitely many basis elements in all degrees together. -/
theorem finite_sigma_gen_crossingComplexB (n : ℕ) (p : Bool) (i₁ i₂ i₃ i₄ : ι) :
    Finite (Σ k : ℤ, ((crossingComplexB n p i₁ i₂ i₃ i₄).X k).Gen) := by
  have h0 : ∀ k : ℤ, Finite ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k).Gen :=
    fun _ => inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  have h1 : ∀ k : ℤ, Finite ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift k).Gen :=
    fun _ => inferInstanceAs (Finite (Fin 2 ⊕ Fin 2))
  cases p
  · refine finite_sigma_gen_of_isZero _ {-1, 0} (fun k hk => ?_) ?_
    · have hk' : k ≠ -1 ∧ k ≠ 0 := by simpa using hk
      exact HomologicalComplex.isZero_double_X (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) k hk'.1 hk'.2
    · intro k hk
      have hk' : k = -1 ∨ k = 0 := by simpa using hk
      rcases hk' with rfl | rfl
      · have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X (-1)
            = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift n := if_pos rfl
        rw [e]
        exact h1 _
      · have e : (crossingComplexB n false i₁ i₂ i₃ i₄).X 0
            = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (n - 1) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h0 _
  · refine finite_sigma_gen_of_isZero _ {0, 1} (fun k hk => ?_) ?_
    · have hk' : k ≠ 0 ∧ k ≠ 1 := by simpa using hk
      exact HomologicalComplex.isZero_double_X (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) k hk'.1 hk'.2
    · intro k hk
      have hk' : k = 0 ∨ k = 1 := by simpa using hk
      rcases hk' with rfl | rfl
      · have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 0
            = (resolutionZero n i₁ i₂ i₃ i₄).gradingShift (1 - n) := if_pos rfl
        rw [e]
        exact h0 _
      · have e : (crossingComplexB n true i₁ i₂ i₃ i₄).X 1
            = (resolutionOne n i₁ i₂ i₃ i₄).gradingShift (-n) :=
          (if_neg (by decide)).trans (if_pos rfl)
        rw [e]
        exact h1 _

/-- The tensor product of all pieces of a marked oriented diagram, over the polynomial ring in
all marks, has finitely many basis elements in all cohomological degrees together. -/
theorem finite_sigma_gen_pieces (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) :
    Finite (Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen) := by
  refine finite_sigma_gen_tensorList _ fun P hP => ?_
  unfold pieces at hP
  rw [List.mem_append, List.mem_append, List.mem_ofFn, List.mem_map, List.mem_map] at hP
  rcases hP with (⟨c, rfl⟩ | ⟨p, _, rfl⟩) | ⟨_, _, rfl⟩
  · exact finite_sigma_gen_crossingComplexB n _ _ _ _ _
  · have : Finite (arcFactorizationB n p.2 p.1).Gen := inferInstanceAs (Finite (Fin 2))
    exact finite_sigma_gen_ofFactorization _
  · have : Finite (loopFactor (m.Mark o) n).Gen := inferInstanceAs (Finite (Fin n))
    exact finite_sigma_gen_ofFactorization _

/-- Every term of the tensor product of all pieces of a marked oriented diagram has a finite
basis. -/
theorem finite_gen_pieces_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (i : ℤ) : Finite ((Piece.tensorList (pieces n D o m)).2.X i).Gen := by
  have := finite_sigma_gen_pieces n D o m
  exact Finite.of_injective
    (fun g => (⟨i, g⟩ : Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen))
    fun g g' e => by simpa using e

/-- All but finitely many terms of the tensor product of all pieces of a marked oriented
diagram have an empty basis. -/
theorem exists_finset_isEmpty_gen_pieces_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) :
    ∃ I : Finset ℤ, ∀ i, i ∉ I → IsEmpty ((Piece.tensorList (pieces n D o m)).2.X i).Gen := by
  classical
  have := finite_sigma_gen_pieces n D o m
  have := Fintype.ofFinite (Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen)
  refine ⟨(Finset.univ : Finset (Σ k : ℤ, ((Piece.tensorList (pieces n D o m)).2.X k).Gen)).image
    Sigma.fst, fun i hi => ⟨fun g => hi ?_⟩⟩
  exact Finset.mem_image.2 ⟨⟨i, g⟩, Finset.mem_univ _, rfl⟩

/-- Every term of the complex of a marked oriented tangle diagram, a factorization over the
polynomial ring in the end points, has finite-dimensional cohomology in every parity and
degree. -/
theorem finite_cohomology_strict_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (i : ℤ)
    (e : ZMod 2) (j : ℤ) :
    Module.Finite ℚ (((strict n D o m ε hε).X i).cohomology e j) := by
  have hG := finite_gen_pieces_X n D o m i
  have : Finite (((Piece.tensorList (pieces n D o m)).2.X i).ofEq
      (tensorList_pieces_fst n D o m ε hε)).Gen := hG
  exact GradedFactorization.finite_cohomology_restrict (m.boundaryMark o)
    (m.boundaryMark_injective o)
    (((Piece.tensorList (pieces n D o m)).2.X i).ofEq (tensorList_pieces_fst n D o m ε hε))
    (fun k hk => ⟨n, Submodule.mem_sup_left (isNullHomotopic_tensorList_pieces_X n D o m k hk i)⟩)
    e j

/-- The cohomology of the terms of the complex of a marked oriented tangle diagram vanishes
outside a finite set of cohomological degrees of the complex and degrees of the grading. -/
theorem exists_finset_subsingleton_cohomology_strict_X (n : ℕ) (D : TangleB.PD a b)
    (o : D.Orientation) (m : Marking D) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ∃ S : Finset (ℤ × ℤ), ∀ (i : ℤ) (e : ZMod 2) (j : ℤ), (i, j) ∉ S →
      Subsingleton (((strict n D o m ε hε).X i).cohomology e j) := by
  classical
  obtain ⟨I, hI⟩ := exists_finset_isEmpty_gen_pieces_X n D o m
  have key : ∀ i : ℤ, ∃ J : Finset ℤ, ∀ (e : ZMod 2) (j : ℤ), j ∉ J →
      Subsingleton (((strict n D o m ε hε).X i).cohomology e j) := by
    intro i
    have hG := finite_gen_pieces_X n D o m i
    have : Finite (((Piece.tensorList (pieces n D o m)).2.X i).ofEq
        (tensorList_pieces_fst n D o m ε hε)).Gen := hG
    exact GradedFactorization.exists_finset_subsingleton_cohomology_restrict (m.boundaryMark o)
      (m.boundaryMark_injective o)
      (((Piece.tensorList (pieces n D o m)).2.X i).ofEq (tensorList_pieces_fst n D o m ε hε))
      (fun k hk =>
        ⟨n, Submodule.mem_sup_left (isNullHomotopic_tensorList_pieces_X n D o m k hk i)⟩)
  choose J hJ using key
  refine ⟨I.biUnion fun i => (J i).image fun j => (i, j), fun i e j hij => ?_⟩
  by_cases hi : i ∈ I
  · refine hJ i e j fun hj => hij ?_
    exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
  · have h1 := hI i hi
    have : IsEmpty ((strict n D o m ε hε).X i).Gen :=
      inferInstanceAs (IsEmpty (((Piece.tensorList (pieces n D o m)).2.X i).Gen ×
        ({k // k ∉ Set.range (m.boundaryMark o)} →₀ ℕ)))
    exact GradedFactorization.subsingleton_cohomology_of_isEmpty _ e j

/-- The terms of the complex of a marked oriented tangle diagram, objects of the homotopy
category of graded factorizations, have finite-dimensional cohomology in every parity and
degree. -/
theorem finite_cohomologyFunctor_obj_complex_X (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation)
    (m : Marking D) (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p) (i : ℤ)
    (e : ZMod 2) (j : ℤ) :
    Module.Finite ℚ ((cohomologyFunctor e j).obj ((complex n D o m ε hε).X i)) :=
  finite_cohomology_strict_X n D o m ε hε i e j

/-- The cohomology of the terms of the complex of a marked oriented tangle diagram, objects of
the homotopy category of graded factorizations, vanishes outside a finite set of cohomological
degrees of the complex and degrees of the grading. -/
theorem exists_finset_subsingleton_cohomologyFunctor_obj_complex_X (n : ℕ) (D : TangleB.PD a b)
    (o : D.Orientation) (m : Marking D) (ε : Fin a ⊕ Fin b → Bool)
    (hε : ∀ p, o.out (Sum.inr p) = ε p) :
    ∃ S : Finset (ℤ × ℤ), ∀ (i : ℤ) (e : ZMod 2) (j : ℤ), (i, j) ∉ S →
      Subsingleton ((cohomologyFunctor e j).obj ((complex n D o m ε hε).X i)) :=
  exists_finset_subsingleton_cohomology_strict_X n D o m ε hε

end complex

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation)

/-- For every `n` the complex of graded rational vector spaces of an oriented link diagram has
finite-dimensional homology, in every parity and every bidegree. -/
theorem finite_homology_linkComplex (e : ZMod 2) (i j : ℤ) :
    Module.Finite ℚ ((linkComplex n D o e j).homology i) := by
  have : Module.Finite ℚ ((linkComplex n D o e j).X i) :=
    complex.finite_cohomologyFunctor_obj_complex_X n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0) i e j
  exact finite_homology_of_finite_X _ i

/-- For every `n` the homology of the complex of graded rational vector spaces of an oriented
link diagram vanishes outside a finite set of bidegrees, in both parities. -/
theorem exists_finset_subsingleton_homology_linkComplex :
    ∃ S : Finset (ℤ × ℤ), ∀ (e : ZMod 2) (i j : ℤ), (i, j) ∉ S →
      Subsingleton ((linkComplex n D o e j).homology i) := by
  obtain ⟨S, hS⟩ := complex.exists_finset_subsingleton_cohomologyFunctor_obj_complex_X n
    (TangleB.PD.ofLinkCode D) (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D))
    (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)
  refine ⟨S, fun e i j hij => ?_⟩
  have : Subsingleton ((linkComplex n D o e j).X i) := hS i e j hij
  exact subsingleton_homology_of_subsingleton_X _ i

end KhovanovRozansky

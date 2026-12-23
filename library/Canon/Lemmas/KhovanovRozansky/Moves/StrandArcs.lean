import Canon.Lemmas.KhovanovRozansky.Moves.BraidAttach
import Canon.Lemmas.MatrixFactorization.ExclusionComplex

/-!
# The complex of a wiring made of arcs

The factors of a wiring made of arcs only are graded factorizations placed in cohomological
degree `0`, and so is their tensor product: the complex of such a wiring is a graded
factorization of its potential over the boundary variables, placed in degree `0`.

* `KhovanovRozansky.complex.Piece.iso_tensor_ofFactorization`: the tensor product of two graded
  factorizations placed in degree `0`.
* `KhovanovRozansky.exists_complexEquiv_wiringComplex_single`: the complex of a wiring made of
  arcs is a graded factorization placed in degree `0`.
* `KhovanovRozansky.exists_complexEquiv_strandArcs₃`,
  `KhovanovRozansky.exists_complexEquiv_strandArcs₂`: the complexes of three and of two parallel
  arcs.
* `KhovanovRozansky.rename_swap_strandPotential`: the potential of `m` strands is symmetric in
  the upper ends of the strands.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

/-- The tensor product of two graded factorizations placed in degree `0` is their tensor product
placed in degree `0`. -/
theorem complex.Piece.iso_tensor_ofFactorization {w₁ w₂ : MvPolynomial ι ℚ}
    (A : GradedFactorization ι n w₁) (K : GradedFactorization ι n w₂) :
    ((complex.Piece.ofFactorization A).tensor (complex.Piece.ofFactorization K)).Iso
      (complex.Piece.ofFactorization (A.tensor K)) :=
  complex.Piece.Iso.of_iso ((tensorComplexSingleIso (singleComplex A) K).symm ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorRightFunctor w₁ K)
      (ComplexShape.up ℤ) 0).app A)

/-- The tensor product of a list of arcs is a graded factorization placed in degree `0`. -/
theorem exists_iso_ofFactorization_of_arcs : ∀ l : List (PieceCode ι),
    (∀ p ∈ l, ∃ j i, p = PieceCode.arc j i) →
    ∃ (w : MvPolynomial ι ℚ) (M : GradedFactorization ι n w),
      (wiringPiece n l).Iso (complex.Piece.ofFactorization M)
  | [], _ => ⟨_, _, complex.Piece.Iso.refl _⟩
  | [p], h => by
    obtain ⟨j, i, rfl⟩ := h p (List.mem_singleton_self p)
    exact ⟨_, _, complex.Piece.Iso.refl _⟩
  | p :: q :: l, h => by
    obtain ⟨j, i, rfl⟩ := h p List.mem_cons_self
    obtain ⟨w, M, hM⟩ := exists_iso_ofFactorization_of_arcs (q :: l)
      fun p' hp' => h p' (List.mem_cons_of_mem _ hp')
    exact ⟨_, _, (complex.Piece.Iso.tensor (complex.Piece.Iso.refl _) hM).trans
      (complex.Piece.iso_tensor_ofFactorization _ M)⟩

/-- **The complex of a wiring made of arcs** is a graded factorization of its potential over the
boundary variables, placed in cohomological degree `0`. -/
theorem exists_complexEquiv_wiringComplex_single (l : List (PieceCode ι))
    (hl : ∀ p ∈ l, ∃ j i, p = PieceCode.arc j i) (f : κ → ι) (hf : Function.Injective f)
    (w : MvPolynomial κ ℚ) (hw : (wiringPiece n l).1 = MvPolynomial.rename f w) :
    ∃ X₀ : GradedFactorization κ n w, ComplexEquiv (wiringComplex n l f w)
      ((HomologicalComplex.single (GradedFactorization κ n w) (ComplexShape.up ℤ) 0).obj X₀) := by
  obtain ⟨w', M, hw', ⟨e⟩⟩ := exists_iso_ofFactorization_of_arcs (n := n) l hl
  have h₂ : w' = MvPolynomial.rename f w := hw'.symm.trans hw
  refine ⟨(ofEqFunctor h₂ ⋙ restrictFunctor f hf n w).obj M, ?_⟩
  rw [wiringComplex_of l f w hf hw]
  exact (complexEquiv_restrict_ofEq hw' (ComplexEquiv.of_iso e) f hf w hw h₂).trans
    (ComplexEquiv.of_iso ((HomologicalComplex.singleMapHomologicalComplex
      (ofEqFunctor h₂ ⋙ restrictFunctor f hf n w) (ComplexShape.up ℤ) 0).app M))

/-- The complex of three parallel arcs is a graded factorization of the potential of three
strands, placed in cohomological degree `0`. -/
theorem exists_complexEquiv_strandArcs₃ (n : ℕ) :
    ∃ X₀ : GradedFactorization (Fin (3 + 3)) n (strandPotential n 3),
      ComplexEquiv (strandArcs₃ n)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj X₀) :=
  exists_complexEquiv_wiringComplex_single _
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩)
    id Function.injective_id _ (wiringPiece_strandArcs₃_fst n)

/-- The complex of two parallel arcs is a graded factorization of the potential of two strands,
placed in cohomological degree `0`. -/
theorem exists_complexEquiv_strandArcs₂ (n : ℕ) :
    ∃ X₀ : GradedFactorization (Fin (2 + 2)) n (strandPotential n 2),
      ComplexEquiv (strandArcs₂ n)
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj X₀) :=
  exists_complexEquiv_wiringComplex_single _
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨_, _, rfl⟩)
    id Function.injective_id _ (wiringPiece_strandArcs₂_fst n)

/-- An index of the first block of `Fin (m + m)` is never equal to an index of the second block. -/
theorem castAdd_ne_natAdd {m : ℕ} (x i : Fin m) : Fin.castAdd m x ≠ Fin.natAdd m i := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The potential of `m` strands does not change when the upper ends of two strands are
exchanged. -/
theorem rename_swap_strandPotential (n m : ℕ) (i j : Fin m) :
    rename (Equiv.swap (Fin.natAdd m i) (Fin.natAdd m j)) (strandPotential n m) =
      strandPotential n m := by
  rw [strandPotential]
  simp only [map_sum, map_sub, map_pow, rename_X]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.swap i j)
      fun x => (X (Fin.natAdd m x) : MvPolynomial (Fin (m + m)) ℚ) ^ (n + 1)]
    exact Finset.sum_congr rfl fun x _ => by rw [(Fin.natAdd_injective m m).swap_apply]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (castAdd_ne_natAdd x i) (castAdd_ne_natAdd x j)]

end KhovanovRozansky

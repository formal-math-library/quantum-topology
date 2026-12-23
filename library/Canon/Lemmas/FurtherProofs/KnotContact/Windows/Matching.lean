import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Invariance

/-!
# Windows with matched generators

Near a time of a generic isotopy each window of lengths holds chords that persist, alone, and chords
that are born or die, in pairs.  Then the hypotheses of the invariance in windows are that certain
coefficients are units.

* `KnotContact.Windows.isStableTameIsomorphic_of_matching`: this statement.
-/

noncomputable section

namespace KnotContact.Windows

open NgDGA Matrix

variable {R : Type*} [CommRing R] {X Y I P Q : Type*} {deg : X → ℕ} {d : X → FreeAlgebra R X}
  {deg' : Y → ℕ} {d' : Y → FreeAlgebra R Y} {f : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}

section Pairs

variable [DecidableEq P]

/-- The linear part of a differential on generators that persist and on pairs. -/
def pairMatrix (a : P → R) : Matrix (I ⊕ (P ⊕ P)) (I ⊕ (P ⊕ P)) R :=
  fromBlocks 0 0 0 (fromBlocks 0 (diagonal a) 0 0)

/-- The homotopy that contracts the pairs. -/
def pairHomotopy (a : P → Rˣ) : Matrix (I ⊕ (P ⊕ P)) (I ⊕ (P ⊕ P)) R :=
  fromBlocks 0 0 0 (fromBlocks 0 0 (diagonal fun p => -((a p)⁻¹ : Rˣ)) 0)

theorem one_add_pairHomotopy [Fintype I] [DecidableEq I] [Fintype P] (a : P → Rˣ) :
    1 + (pairMatrix (fun p => (a p : R)) * pairHomotopy a +
      pairHomotopy a * pairMatrix fun p => (a p : R)) =
      (fromBlocks 1 0 0 0 : Matrix (I ⊕ (P ⊕ P)) (I ⊕ (P ⊕ P)) R) := by
  have h : (diagonal fun _ : P ⊕ P => (-1 : R)) = -1 := by rw [← diagonal_one, diagonal_neg]
  simp [pairMatrix, pairHomotopy, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one, h]

theorem pairMatrix_eq_zero_or (a : P → R) (u v : I ⊕ (P ⊕ P)) : pairMatrix a u v = 0 ∨
    ∃ p, u = .inr (.inl p) ∧ v = .inr (.inr p) ∧ pairMatrix a u v = a p := by
  rcases u with i | p | p <;> rcases v with j | q | q <;> simp [pairMatrix, diagonal_apply]
  tauto

theorem pairMatrix_unit (a : P → Rˣ) (u v : I ⊕ (P ⊕ P)) (c : I → Rˣ) : ∃ n : ℤ,
    pairMatrix (fun p => (a p : R)) u v * (Sum.elim c (Sum.elim a 1) v : Rˣ) =
      n * (Sum.elim c (Sum.elim a 1) u : Rˣ) := by
  rcases pairMatrix_eq_zero_or (fun p => (a p : R)) u v with h | ⟨p, rfl, rfl, h⟩
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

theorem sum_pairMatrix_smul [Fintype X] [Fintype I] [Fintype P] (a : P → R)
    (e : I ⊕ (P ⊕ P) ≃ X) (u : I ⊕ (P ⊕ P)) :
    ∑ z, (pairMatrix a).submatrix e.symm e.symm (e u) z • FreeAlgebra.ι R z =
      Sum.elim (fun _ => 0) (Sum.elim (fun p => a p • FreeAlgebra.ι R (e (.inr (.inr p))))
        fun _ => 0) u := by
  rw [← e.sum_comp]
  rcases u with i | p | p <;>
    simp [pairMatrix, Fintype.sum_sum_type, diagonal_apply, ite_smul]

end Pairs

/-- **Invariance by matching.** Let `f` be a chain map of finite semifree algebras.  Suppose that
some generators of the two algebras correspond, and `f` multiplies them by units up to terms in
lower windows, and that the other generators of each algebra are pairs in one window, the
differential of the first a unit times the second up to terms in lower windows.  Then the algebras
are stable tame isomorphic. -/
theorem isStableTameIsomorphic_of_matching [CharZero R] (ε : R →+* ℤ) [Finite I] [Finite P]
    [Finite Q] (hd : IsSemifree deg d) (hd' : IsSemifree deg' d')
    (hf : ∀ x, f (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
    (hfd : ∀ x, f (d x) = signedDer deg' d' (f (FreeAlgebra.ι R x))) {w : X → ℕ} {w' : Y → ℕ}
    (e : I ⊕ (P ⊕ P) ≃ X) (e' : I ⊕ (Q ⊕ Q) ≃ Y) {a : P → Rˣ} {b : Q → Rˣ} {c : I → Rˣ}
    (hw : ∀ i, w' (e' (.inl i)) = w (e (.inl i)))
    (hwP : ∀ p, w (e (.inr (.inr p))) = w (e (.inr (.inl p))))
    (hwQ : ∀ q, w' (e' (.inr (.inr q))) = w' (e' (.inr (.inl q))))
    (hI : ∀ i, d (e (.inl i)) ∈ below R w (w (e (.inl i))))
    (hP : ∀ p, d (e (.inr (.inl p))) - (a p : R) • FreeAlgebra.ι R (e (.inr (.inr p))) ∈
      below R w (w (e (.inr (.inl p)))))
    (hP' : ∀ p, d (e (.inr (.inr p))) ∈ below R w (w (e (.inr (.inr p)))))
    (hI' : ∀ i, d' (e' (.inl i)) ∈ below R w' (w' (e' (.inl i))))
    (hQ : ∀ q, d' (e' (.inr (.inl q))) - (b q : R) • FreeAlgebra.ι R (e' (.inr (.inr q))) ∈
      below R w' (w' (e' (.inr (.inl q)))))
    (hQ' : ∀ q, d' (e' (.inr (.inr q))) ∈ below R w' (w' (e' (.inr (.inr q)))))
    (hfI : ∀ i, f (FreeAlgebra.ι R (e (.inl i))) - (c i : R) • FreeAlgebra.ι R (e' (.inl i)) ∈
      below R w' (w (e (.inl i))))
    (hfP : ∀ p, f (FreeAlgebra.ι R (e (.inr p))) ∈ below R w' (w (e (.inr p)))) :
    IsStableTameIsomorphic deg d deg' d' := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have := Fintype.ofEquiv _ e
  have := Fintype.ofEquiv _ e'
  let Φ : Matrix (I ⊕ (P ⊕ P)) (I ⊕ (Q ⊕ Q)) R := fromBlocks (diagonal fun i => (c i : R)) 0 0 0
  let Ψ : Matrix (I ⊕ (Q ⊕ Q)) (I ⊕ (P ⊕ P)) R :=
    fromBlocks (diagonal fun i => ((c i)⁻¹ : Rˣ)) 0 0 0
  have hΦ (u : I ⊕ (P ⊕ P)) : ∑ y, Φ.submatrix e.symm e'.symm (e u) y • FreeAlgebra.ι R y =
      Sum.elim (fun i => (c i : R) • FreeAlgebra.ι R (e' (.inl i))) (fun _ => 0) u := by
    rw [← e'.sum_comp]
    rcases u with i | p <;> simp [Φ, Fintype.sum_sum_type, diagonal_apply, ite_smul]
  refine isStableTameIsomorphic_of_windows hd hd' hf hfd ε (w := w) (w' := w')
    (A := (pairMatrix fun p => (a p : R)).submatrix e.symm e.symm)
    (B := (pairMatrix fun q => (b q : R)).submatrix e'.symm e'.symm)
    (Φ := Φ.submatrix e.symm e'.symm) (Ψ := Ψ.submatrix e'.symm e.symm)
    (H := (pairHomotopy a).submatrix e.symm e.symm)
    (K := (pairHomotopy b).submatrix e'.symm e'.symm)
    (c := fun x => Sum.elim c (Sum.elim a 1) (e.symm x))
    (c' := fun y => Sum.elim 1 (Sum.elim b 1) (e'.symm y))
    (e.forall_congr_right.1 fun u => ?_) (e'.forall_congr_right.1 fun u => ?_)
    (e.forall_congr_right.1 fun u => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [sum_pairMatrix_smul]
    rcases u with i | p | p
    · simpa using hI i
    · exact hP p
    · simpa using hP' p
  · rw [sum_pairMatrix_smul]
    rcases u with i | p | p
    · simpa using hI' i
    · exact hQ p
    · simpa using hQ' p
  · rw [hΦ]
    rcases u with i | p
    · exact hfI i
    · simpa using hfP p
  · intro x z h
    obtain ⟨p, h1, h2, -⟩ := (pairMatrix_eq_zero_or _ _ _).resolve_left h
    rw [e.symm_apply_eq.1 h1, e.symm_apply_eq.1 h2, hwP]
  · intro x z h
    obtain ⟨p, h1, h2, -⟩ := (pairMatrix_eq_zero_or _ _ _).resolve_left h
    rw [e'.symm_apply_eq.1 h1, e'.symm_apply_eq.1 h2, hwQ]
  · refine e.forall_congr_right.1 fun u => e'.forall_congr_right.1 fun v => ?_
    rcases u with i | p <;> rcases v with j | q <;> simp [Φ, diagonal_apply]
    rintro rfl
    exact hw i
  · exact fun x z => pairMatrix_unit _ _ _ _
  · exact fun x z => pairMatrix_unit _ _ _ _
  · refine e.forall_congr_right.1 fun u => e'.forall_congr_right.1 fun v => ?_
    rcases u with i | p
    · rcases v with j | q
      · by_cases h : i = j
        · exact ⟨1, by simp [Φ, h]⟩
        · exact ⟨0, by simp [Φ, h]⟩
      · exact ⟨0, by simp [Φ]⟩
    · exact ⟨0, by rcases v with j | q <;> simp [Φ]⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv]
    simp [pairMatrix, Ψ, fromBlocks_multiply]
  · have h : Φ * Ψ = fromBlocks 1 0 0 0 := by simp [Φ, Ψ, fromBlocks_multiply]
    simp only [submatrix_mul_equiv, ← submatrix_one_equiv e.symm]
    rw [h, ← one_add_pairHomotopy a]
    rfl
  · have h : Ψ * Φ = fromBlocks 1 0 0 0 := by simp [Φ, Ψ, fromBlocks_multiply]
    simp only [submatrix_mul_equiv, ← submatrix_one_equiv e'.symm]
    rw [h, ← one_add_pairHomotopy b]
    rfl

end KnotContact.Windows

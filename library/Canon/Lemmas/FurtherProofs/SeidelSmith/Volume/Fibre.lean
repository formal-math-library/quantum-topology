import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Division

/-!
# Volume forms of fibres in coordinates

In coordinates by a smaller slice and matrices the volume form of a fibre is a multiple of the
product of that of a smaller fibre and a form in the matrices.
-/

open Matrix Module Polynomial SymplecticKhovanov

noncomputable section

namespace FurtherProofs.SeidelSmith

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {p q : ℕ}

/-- The determinant of vectors of a kernel with any others. -/
theorem det_append_eq_mul (B : Basis (Fin (p + q)) ℂ V) {A : V →ₗ[ℂ] Fin q → ℂ} {v : Fin p → V}
    (hv : ∀ i, A (v i) = 0) {w : Fin q → V} (hw : ∀ k, A (w k) = Pi.single k 1) (w' : Fin q → V) :
    B.det (Fin.append v w') = (Pi.basisFun ℂ (Fin q)).det (A ∘ w') * B.det (Fin.append v w) := by
  let E := Pi.basisFun ℂ (Fin q)
  let N : (Fin q → ℂ) →ₗ[ℂ] V := E.constr ℂ fun k => w' k - w k
  have hN : ∀ k, N (Pi.single k 1) = w' k - w k := fun k => by
    rw [← Pi.basisFun_apply, Basis.constr_basis]
  let T : End ℂ (Fin q → ℂ) := 1 + A ∘ₗ N
  have h1 : T ∘ E = A ∘ w' := funext fun k => by simp [T, E, hN, hw]
  have h2 : LinearMap.det (1 + N ∘ₗ A) = E.det (A ∘ w') := by
    rw [← h1, E.det_comp, E.det_self, mul_one, ← LinearMap.det_toMatrix B, map_add,
      LinearMap.toMatrix_one, LinearMap.toMatrix_comp _ E, Matrix.det_one_add_mul_comm,
      ← LinearMap.toMatrix_comp, ← LinearMap.det_toMatrix E, map_add, LinearMap.toMatrix_one]
  rw [← h2, ← B.det_comp]
  refine congrArg _ (funext fun i => Fin.addCases (fun i => ?_) (fun k => ?_) i)
  · simp [hv]
  · simp [hw, hN]

end Linear

/-- The volume form of a fibre, by the determinant with any other vectors. -/
theorem fibreVolume_mul_det {n : ℕ} {y : Slice n}
    (hy : Function.Surjective (fderiv ℂ (adjointQuotient n) y)) {a : Fin (2 * n) → Slice n}
    (ha : ∀ i, fderiv ℂ (adjointQuotient n) y (a i) = 0) (w : Fin (2 * n - 1) → Slice n) :
    (Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient n) y ∘ w) * fibreVolume n y a =
      (finBasisOfFinrankEq ℂ (Slice n) (finrank_slice n)).det (Fin.append a w) := by
  rw [fibreVolume, dif_pos hy]
  exact (det_append_eq_mul _ (A := (fderiv ℂ (adjointQuotient n) y).toLinearMap) ha
    (fun k => (hy (Pi.single k 1)).choose_spec) w).symm

/-- The indices of the vectors of a fibre and of a complement, sorted by quotients and
remainders. -/
def sortIndex (p q : ℕ) : Fin ((p + 2) + (q + 2)) ≃ Fin (p + q) ⊕ (Fin 2 ⊕ Fin 2) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))))

theorem sumElim_comp_sortIndex {X : Type*} {p q : ℕ} (v : Fin p → X) (w : Fin q → X)
    (m m' : Fin 2 → X) : Sum.elim (Fin.append v w) (Sum.elim m m') ∘ sortIndex p q =
      Fin.append (Fin.append v m) (Fin.append w m') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [sortIndex]

/-- A complex basis of the `2 × 2` matrices with real coordinates for the Hermitian ones. -/
def matrixBasis : Basis (Fin 2 ⊕ Fin 2) ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  .ofEquivFun
    { toFun := fun M => Sum.elim ![M 0 0, M 1 1] ![M 0 1 + M 1 0, Complex.I * (M 0 1 - M 1 0)]
      map_add' := fun M N => by
        funext i
        rcases i with i | i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun a M => by
        funext i
        rcases i with i | i <;> fin_cases i <;> simp <;> ring
      invFun := fun f => !![f (.inl 0), (f (.inr 0) - Complex.I * f (.inr 1)) / 2;
        (f (.inr 0) + Complex.I * f (.inr 1)) / 2, f (.inl 1)]
      left_inv := fun M => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        · linear_combination (M 1 0 - M 0 1) / 2 * Complex.I_mul_I
        · linear_combination (M 0 1 - M 1 0) / 2 * Complex.I_mul_I
      right_inv := fun f => by
        funext i
        rcases i with i | i <;> fin_cases i <;> simp
        · ring
        · linear_combination -f (.inr 1) * Complex.I_mul_I }

variable {k : ℕ}

/-- The determinant of a linear map from vectors of a slice and matrices to the next slice. -/
def sliceDet (Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)) : ℂ :=
  (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))).det
    (Φ ∘ ((finBasisOfFinrankEq ℂ (Slice (k + 1)) (finrank_slice (k + 1))).prod matrixBasis) ∘
      sortIndex (2 * (k + 1)) (2 * (k + 1) - 1))

theorem det_comp_sortIndex (Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2))
    (z : Fin (2 * (k + 1) + (2 * (k + 1) - 1)) ⊕ (Fin 2 ⊕ Fin 2) →
      Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) :
    (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))).det
      (Φ ∘ z ∘ sortIndex (2 * (k + 1)) (2 * (k + 1) - 1)) = sliceDet Φ * ((finBasisOfFinrankEq ℂ
        (Slice (k + 1)) (finrank_slice (k + 1))).prod matrixBasis).det z := by
  let B := (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))).reindex
    (sortIndex (2 * (k + 1)) (2 * (k + 1) - 1))
  have h : ∀ z, B.det (Φ ∘ z) = (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))).det
      (Φ ∘ z ∘ sortIndex (2 * (k + 1)) (2 * (k + 1) - 1)) := fun z => Basis.det_reindex _ _ _
  rw [sliceDet, ← h, ← h]
  exact congrArg (fun f : AlternatingMap _ _ _ _ => f z)
    ((B.det.compLinearMap Φ).eq_smul_basis_det _)

/-- The determinant of a map that agrees with a division on the quotients. -/
theorem sliceDet_eq_det_mul {Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)}
    {e : ℂ} {μ : Matrix (Fin 2) (Fin 2) ℂ} {ρ : Slice (k + 2) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ∀ z, ρ (linearDivision (k + 1) e μ z) = z.2)
    (hΦ : ∀ v, Φ (v, 0) = linearDivision (k + 1) e μ (v, 0)) :
    sliceDet Φ = LinearMap.det (ρ ∘ₗ Φ ∘ₗ .inr ℂ _ _) * sliceDet (linearDivision (k + 1) 0 0) := by
  obtain ⟨h1, h2⟩ := bijective_linearDivision (n := k + 1) (by omega)
    (finBasisOfFinrankEq ℂ (Slice (k + 2)) (finrank_slice (k + 2))) e μ
  exact (det_comp_eq_det_mul _ h1 hρ hΦ _).trans (congrArg _ (h2 _))

/-- **The volume form of a fibre in coordinates.** -/
theorem det_mul_fibreVolume {Φ : Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (k + 2)}
    {y : Slice (k + 2)} (hy : Function.Surjective (fderiv ℂ (adjointQuotient (k + 2)) y))
    {Q : Slice (k + 1)} (hQ : Function.Surjective (fderiv ℂ (adjointQuotient (k + 1)) Q))
    {v : Fin (2 * (k + 1)) → Slice (k + 1)} {l : Fin (2 * (k + 1)) → Matrix (Fin 2) (Fin 2) ℂ}
    {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ i, fderiv ℂ (adjointQuotient (k + 1)) Q (v i) = 0)
    (hl : ∀ i, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (v i, l i)) = 0)
    (hm : ∀ i, fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, m i)) = 0)
    (w : Fin (2 * (k + 1) - 1) → Slice (k + 1)) (m' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    (Pi.basisFun ℂ (Fin (2 * (k + 1) - 1 + 2))).det (Fin.append
        (fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (w i, 0)))
        fun i => fderiv ℂ (adjointQuotient (k + 2)) y (Φ (0, m' i))) *
      fibreVolume (k + 2) y (Fin.append (fun i => Φ (v i, l i)) fun i => Φ (0, m i)) =
    sliceDet Φ * ((Pi.basisFun ℂ _).det (fderiv ℂ (adjointQuotient (k + 1)) Q ∘ w) *
      fibreVolume (k + 1) Q v * matrixBasis.det (Sum.elim m m')) := by
  let z : Fin (2 * (k + 1) + (2 * (k + 1) - 1)) ⊕ (Fin 2 ⊕ Fin 2) →
      Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ :=
    Sum.elim (Fin.append (fun i => (v i, l i)) fun i => (w i, 0))
      (Sum.elim (fun i => (0, m i)) fun i => (0, m' i))
  have h1 : z = Sum.elim (fun i => (Fin.append v w i, Fin.append l 0 i))
      fun i => (0, Sum.elim m m' i) := by
    funext i
    rcases i with i | i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [z]
    · rcases i with i | i <;> simp [z]
  have h2 : Φ ∘ z ∘ sortIndex (2 * (k + 1)) (2 * (k + 1) - 1) = Fin.append
      (Fin.append (fun i => Φ (v i, l i)) fun i => Φ (0, m i))
      (Fin.append (fun i => Φ (w i, 0)) fun i => Φ (0, m' i)) := by
    rw [sumElim_comp_sortIndex]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h3 := det_comp_sortIndex Φ z
  rw [h1, prod_det_sumElim, ← fibreVolume_mul_det hQ hv, ← h1, h2] at h3
  rw [← h3]
  have h4 := fibreVolume_mul_det hy (a := Fin.append (fun i => Φ (v i, l i)) fun i => Φ (0, m i))
    (fun i => Fin.addCases (fun i => by simpa using hl i) (fun i => by simpa using hm i) i)
    (Fin.append (m := 2 * (k + 1) - 1) (fun i => Φ (w i, 0)) fun i => Φ (0, m' i))
  refine Eq.trans (congrArg (· * _) (congrArg (Pi.basisFun ℂ _).det (funext fun i => ?_))) h4
  refine Fin.addCases (m := 2 * (k + 1) - 1) (n := 2) (fun i => ?_) (fun i => ?_) i <;> simp

end FurtherProofs.SeidelSmith

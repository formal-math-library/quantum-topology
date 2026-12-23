/-
Relative signs of framings, read from matrices of finite families of vectors.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# Framings on finite families of vectors

Let a linear map take each vector of a finite family to combinations of a second family, which also
give the vectors of a border.  Then the map extended by the border has a square matrix on these
families, and the relative sign of two framings is the product of the signs of their determinants.

## Main definition

* `FurtherTheory.extendedDet`: the determinant of the extended map on finite families.

## Main result

* `FurtherTheory.relSign_mul_sign_extendedDet`: the relative sign of two framings.
-/

open Set SingularInstanton Matrix

noncomputable section

namespace FurtherTheory

variable {U T : Type*} {a c : ℕ}

/-- The determinant of the map extended by `b` if it takes the vectors `v` to the combinations `A`
and `b` has the combinations `C` as vectors, in the order of the vectors and the unknowns. -/
def extendedDet (b : Border U T) (v : Fin a → U) (A : Matrix (Fin c) (Fin a) ℝ)
    (C : Matrix (Fin c) (Fin b.m) ℝ) (h : a + b.m = c + b.n) : ℝ :=
  det ((fromBlocks A C (of fun i j => b.Q (v j) i) b.M).submatrix finSumFinEquiv.symm
    (finSumFinEquiv.symm ∘ Fin.cast h.symm))

private theorem order_left {a m k : ℕ} (i : Fin (a + m)) :
    finSumFinEquiv.symm (Fin.cast (Nat.add_assoc a m k) (i.castAdd k)) =
      Sum.map id (Fin.castAdd k) (finSumFinEquiv.symm i) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq]
  rcases i with i | i <;> exact Fin.ext (by simp)

private theorem order_right {a m k : ℕ} (i : Fin k) :
    finSumFinEquiv.symm (Fin.cast (Nat.add_assoc a m k) (i.natAdd (a + m))) =
      Sum.inr (i.natAdd m) := by
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (by simp [Nat.add_assoc])

variable [AddCommGroup T] [Module ℝ T]

/-- Further unknowns and equations at the end do not change the determinant. -/
private theorem det_pad (b : Border U T) (v : Fin a → U) (A : Matrix (Fin c) (Fin a) ℝ)
    (C : Matrix (Fin c) (Fin b.m) ℝ) {μ ν k : ℕ} (hμ : μ = b.m + k) (hν : ν = b.n + k)
    (h : a + b.m = c + b.n) (h' : a + μ = c + ν) :
    ∃ C' : Matrix (Fin c) (Fin μ) ℝ,
      (∀ w : Fin c → T, (∀ j, b.ψ j = ∑ i, C i j • w i) → ∀ j, b.padψ μ j = ∑ i, C' i j • w i) ∧
      det ((fromBlocks A C' (of fun i j => b.padQ ν (v j) i) (b.padM μ ν)).submatrix
        finSumFinEquiv.symm (finSumFinEquiv.symm ∘ Fin.cast h'.symm)) = extendedDet b v A C h := by
  subst hμ hν
  refine ⟨of fun i => Fin.addCases (C i) 0, fun w hw j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Border.padψ_castAdd, hw]
      simp
    · rw [Border.padψ_natAdd]
      simp
  · let e : Fin (c + b.n) ⊕ Fin k ≃ Fin (c + (b.n + k)) :=
      finSumFinEquiv.trans (finCongr (Nat.add_assoc c b.n k))
    rw [← det_submatrix_equiv_self e, extendedDet]
    refine Eq.trans ?_ ((det_fromBlocks_zero₂₁ ((fromBlocks A C (of fun i j => b.Q (v j) i)
      b.M).submatrix finSumFinEquiv.symm (finSumFinEquiv.symm ∘ Fin.cast h.symm)) 0
        (1 : Matrix (Fin k) (Fin k) ℝ)).trans (by rw [det_one, mul_one]))
    congr 1
    ext i j
    have hi (i : Fin (c + b.n)) : finSumFinEquiv.symm (e (.inl i)) =
        Sum.map id (Fin.castAdd k) (finSumFinEquiv.symm i) := order_left i
    have hi' (i : Fin k) : finSumFinEquiv.symm (e (.inr i)) =
        (Sum.inr (i.natAdd b.n) : Fin c ⊕ Fin (b.n + k)) := order_right i
    have hj (j : Fin (c + b.n)) : finSumFinEquiv.symm (Fin.cast h'.symm (e (.inl j))) =
        Sum.map id (Fin.castAdd k) (finSumFinEquiv.symm (Fin.cast h.symm j)) :=
      order_left (Fin.cast h.symm j)
    have hj' (j : Fin k) : finSumFinEquiv.symm (Fin.cast h'.symm (e (.inr j))) =
        (Sum.inr (j.natAdd b.m) : Fin a ⊕ Fin (b.m + k)) := by
      rw [← order_right (a := a) j]
      congr 1
      exact Fin.ext (by simp [e, h])
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [submatrix_apply, Function.comp_apply, hi, hi', hj, hj', fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · rcases finSumFinEquiv.symm i with i | i <;>
        rcases finSumFinEquiv.symm (Fin.cast h.symm j) with j | j <;>
          simp [Border.padQ_castAdd, Border.padM_castAdd_castAdd]
    · rcases finSumFinEquiv.symm i with i | i <;> simp [Border.padM_castAdd_natAdd]
    · rcases finSumFinEquiv.symm (Fin.cast h.symm j) with j | j <;>
        simp [Border.padQ_natAdd, Border.padM_natAdd_castAdd]
    · simp [Border.padM_natAdd_natAdd, one_apply]

variable [AddCommGroup U] [Module ℝ U] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {Q0 : Set (U → ℝ)} {D : U → T}

private theorem map_combination {P : Type*} [AddCommGroup P] [Module ℝ P] {R : U → P}
    (hR : IsLinearMap ℝ fun u : U0 => R u) {v : Fin a → U} (hv : ∀ j, v j ∈ U0) (f : Fin a → ℝ) :
    R (∑ j, f j • v j) = ∑ j, f j • R (v j) := by
  have h := map_sum (hR.mk' _) (fun j => f j • (⟨v j, hv j⟩ : U0)) Finset.univ
  simp only [map_smul, IsLinearMap.mk'_apply] at h
  simpa using h

private theorem det_compMatrix_mul (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ ψ' : Fin μ → T} {Q Q' : U → Fin ν → ℝ} {M M' : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsUniquelySolvable D U0 T0 ψ Q M)
    (hg : Border.IsUniquelySolvable D U0 T0 ψ' Q' M')
    {v : Fin a → U} (hv : ∀ j, v j ∈ U0) {w : Fin c → T} {A : Matrix (Fin c) (Fin a) ℝ}
    (hA : ∀ j, D (v j) = ∑ i, A i j • w i) {C C' : Matrix (Fin c) (Fin μ) ℝ}
    (hC : ∀ j, ψ j = ∑ i, C i j • w i) (hC' : ∀ j, ψ' j = ∑ i, C' i j • w i)
    (e : Fin c ⊕ Fin ν ≃ Fin a ⊕ Fin μ)
    (h0 : ((fromBlocks A C' (of fun i j => Q' (v j) i) M').submatrix id e).det ≠ 0) :
    (Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M').det *
        ((fromBlocks A C' (of fun i j => Q' (v j) i) M').submatrix id e).det =
      ((fromBlocks A C (of fun i j => Q (v j) i) M).submatrix id e).det := by
  set G := (fromBlocks A C' (of fun i j => Q' (v j) i) M').submatrix id e with hG
  set V : Matrix (Fin μ ⊕ Fin ν) (Fin a ⊕ Fin μ) ℝ :=
    fromBlocks 0 1 (of fun i j => Q (v j) i - Q' (v j) i) (M - M') with hV
  set W : Matrix (Fin c ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ := fromBlocks (C - C') 0 0 1 with hW
  have h1 : (fromBlocks A C (of fun i j => Q (v j) i) M).submatrix id e =
      G + W * V.submatrix id e := by
    have h2 : fromBlocks A C (of fun i j => Q (v j) i) M =
        fromBlocks A C' (of fun i j => Q' (v j) i) M' + W * V := by
      rw [hW, hV, fromBlocks_multiply, fromBlocks_add]
      congr 1 <;> ext i j <;> simp
    rw [h2, hG]
    rfl
  have hGi : IsUnit G.det := isUnit_iff_ne_zero.2 h0
  set X := G⁻¹ * W with hX
  have hGX : G * X = W := by rw [hX, mul_nonsing_inv_cancel_left _ _ hGi]
  have h3 : Border.compMatrix D (U0 : Set U) ψ ψ' Q Q' M M' = 1 + V.submatrix id e * X := by
    ext l k
    have hk (i) : ∑ s, fromBlocks A C' (of fun i j => Q' (v j) i) M' i s * X (e.symm s) k =
        W i k := by
      rw [← hGX, mul_apply, ← e.sum_comp]
      simp [hG]
    set x : Fin a → ℝ := fun j => X (e.symm (.inl j)) k with hx
    set r : Fin μ → ℝ := fun j => X (e.symm (.inr j)) k with hr
    have hs : Border.solve D (U0 : Set U) ψ' Q' M'
        (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
          (fun i => ((0 : T), Pi.single i (1 : ℝ))) k) = (∑ j, x j • v j, r) := by
      have hu : ∃ f y, f ∈ T0 ∧ (Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
          (fun i => ((0 : T), Pi.single i (1 : ℝ))) k) = (f, y) := by
        rcases k with j | i
        · exact ⟨_, _, sub_mem (hf.mem j) (hg.mem j), rfl⟩
        · exact ⟨_, _, zero_mem _, rfl⟩
      obtain ⟨f, y, hf', hfy⟩ := hu
      rw [hfy]
      refine Border.solve_eq (hg.existsUnique f hf' y) ⟨show ∑ j, x j • v j ∈ U0 from
        sum_mem fun j _ => U0.smul_mem _ (hv j), ?_⟩
      rw [← hfy]
      refine Prod.ext ?_ (funext fun i => ?_)
      · have h4 (i : Fin c) : ∑ j, A i j * x j + ∑ j, C' i j * r j = W (.inl i) k := by
          rw [← hk (.inl i), Fintype.sum_sum_type]
          rfl
        show D (∑ j, x j • v j) + ∑ j, r j • ψ' j = _
        have h5 : D (∑ j, x j • v j) + ∑ j, r j • ψ' j = ∑ i, W (.inl i) k • w i := by
          simp only [map_combination hD hv, hA, hC', ← h4, Finset.smul_sum, smul_smul, add_smul,
            Finset.sum_smul, Finset.sum_add_distrib]
          rw [Finset.sum_comm, Finset.sum_comm (γ := Fin μ)]
          simp only [mul_comm]
        rw [h5]
        rcases k with j | i
        · simp [hW, hC, hC', sub_smul]
        · simp [hW]
      · have h4 : ∑ j, Q' (v j) i * x j + ∑ j, M' i j * r j = W (.inr i) k := by
          rw [← hk (.inr i), Fintype.sum_sum_type]
          rfl
        show (Q' (∑ j, x j • v j) + M'.mulVec r) i = _
        rw [map_combination hg.isLinearMap hv]
        have h5 : (∑ j, x j • Q' (v j) + M'.mulVec r) i = W (.inr i) k := by
          rw [← h4]
          simp [mulVec, dotProduct, mul_comm]
        rw [h5]
        rcases k with j | i'
        · simp [hW]
        · simp [hW, one_apply, Pi.single_apply]
    rw [Border.compMatrix, of_apply, hs, Matrix.add_apply, mul_apply, ← e.symm.sum_comp,
      Fintype.sum_sum_type]
    refine congrArg (_ + ·) ?_
    rcases l with j | i
    · simp [hV, one_apply, hr]
    · simp [hV, map_combination hf.isLinearMap hv, map_combination hg.isLinearMap hv, mulVec,
        dotProduct, hx, hr, sub_mul, Finset.sum_sub_distrib, mul_comm]
  rw [h1, h3, det_one_add_mul_comm, mul_comm, ← det_mul, mul_add, mul_one, hX, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ hGi]

/-- **The relative sign of two framings** is the one of the matrices which the extended maps have on
finite families of vectors. -/
theorem relSign_mul_sign_extendedDet (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) {v : Fin a → U}
    (hv : ∀ j, v j ∈ U0) {w : Fin c → T} {A : Matrix (Fin c) (Fin a) ℝ}
    (hA : ∀ j, D (v j) = ∑ i, A i j • w i) {C : Matrix (Fin c) (Fin f.m) ℝ}
    {C' : Matrix (Fin c) (Fin g.m) ℝ} (hC : ∀ j, f.ψ j = ∑ i, C i j • w i)
    (hC' : ∀ j, g.ψ j = ∑ i, C' i j • w i) (h : a + f.m = c + f.n) (h' : a + g.m = c + g.n)
    (h0 : extendedDet g v A C' h' ≠ 0) :
    relSign D (U0 : Set U) T0 Q0 f g * (SignType.sign (extendedDet g v A C' h') : ℤ) =
      SignType.sign (extendedDet f v A C h) := by
  have hν : f.n + g.m = g.n + f.m := by omega
  have hs : a + (f.m + g.m) = c + (f.n + g.m) := by omega
  obtain ⟨E, hE, hd⟩ := det_pad f v A C rfl rfl h hs
  obtain ⟨E', hE', hd'⟩ := det_pad g v A C' (add_comm _ _) hν h' hs
  let e : Fin c ⊕ Fin (f.n + g.m) ≃ Fin a ⊕ Fin (f.m + g.m) :=
    finSumFinEquiv.trans ((finCongr hs.symm).trans finSumFinEquiv.symm)
  have he (F : Matrix (Fin c ⊕ Fin (f.n + g.m)) (Fin a ⊕ Fin (f.m + g.m)) ℝ) :
      det (F.submatrix finSumFinEquiv.symm (finSumFinEquiv.symm ∘ Fin.cast hs.symm)) =
        det (F.submatrix id e) := by
    rw [← det_submatrix_equiv_self finSumFinEquiv.symm (F.submatrix id e)]
    congr 1
    ext i j
    simp [e]
  rw [he] at hd hd'
  rw [relSign_eq hD hf hg rfl rfl (add_comm f.m g.m) hν, ← hd, ← hd', ← SignType.coe_mul,
    ← sign_mul, det_compMatrix_mul hD (hf.isUniquelySolvable_pad g.m rfl rfl)
      (hg.isUniquelySolvable_pad f.m (add_comm f.m g.m) hν) hv hA (hE w hC) (hE' w hC') e
      (by rwa [hd'])]

end FurtherTheory

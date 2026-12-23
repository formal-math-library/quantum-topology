import Canon.Lemmas.NgDGA.BraidTwist

/-!
# One letter of a braid from its matrices

A twist whose two matrices have the shape of those of a crossing of neighbouring strands, with a
scalar at each corner and a scaling of the strands, and which respects both triangular matrices of
cords, is the twist of the crossing followed by the scaling: the two corners must be `1`, and the
scalings on the two sides are inverse to each other.

## Main results

* `NgDGA.Twist.eq_swapTwist_mul_scaleTwist`
-/

namespace NgDGA

variable {R : Type*} [CommRing R]

section

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- A scalar that fixes a cord is `1`. -/
private theorem eq_one_of_smul {x : R} {a : OffDiag ι}
    (h : FreeAlgebra.ι R a - x • FreeAlgebra.ι R a = 0) : x = 1 := by
  have e := congrArg (FreeAlgebra.lift R fun _ => (1 : R)) h
  simp only [map_sub, map_smul, FreeAlgebra.lift_ι_apply, smul_eq_mul, mul_one, map_zero] at e
  exact (sub_eq_zero.1 e).symm

private theorem SwapCompatible.symm {α : ι → ι → R} {δ : R} {p q : ι}
    (h : SwapCompatible α δ p q) : SwapCompatible α δ q p :=
  ⟨add_comm (α p q) _ ▸ h.1, fun a b hab h₁ h₂ => Equiv.swap_comm p q ▸ h.2 a b hab h₂ h₁⟩

variable [Fintype ι] {p q : ι} {x y : R} {u v : ι → Rˣ} {t : Twist R ι} {α : ι → ι → R}

/-- The entries of a product with two scaled matrices. -/
private theorem scaled_apply (A B T : Matrix ι ι (CordAlg R ι)) (i j : ι) :
    (Matrix.diagonal (fun i => algebraMap R (CordAlg R ι) (u i : R)) * A * T *
        (B * Matrix.diagonal fun i => algebraMap R (CordAlg R ι) (v i : R)) :
      Matrix ι ι (CordAlg R ι)) i j = ((u i * v j : Rˣ) : R) • (A * T * B) i j := by
  rw [← mul_assoc, Matrix.mul_diagonal, mul_assoc, mul_assoc, Matrix.diagonal_mul, ← mul_assoc,
    ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, smul_smul, Units.val_mul,
    mul_comm (v j : R)]

variable (hpq : p ≠ q)
  (hL : t.L = Matrix.diagonal (fun i => algebraMap R _ (u i : R)) *
    swapMat p q (x • FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag ι)))
  (hR : t.R' = swapMat p q (y • FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag ι)) *
    Matrix.diagonal fun i => algebraMap R _ (v i : R))
  (h : (weighted α 1 (FreeAlgebra.ι R)).map t.φ = t.L * weighted α 1 (FreeAlgebra.ι R) * t.R')

include hL hR h

/-- The corner on the right is `1` if `q p` is no entry. -/
private theorem right_eq_one (h₁ : α p q = 1) (h₀ : α q p = 0) : y = 1 := by
  have e := congrFun (congrFun h q) p
  rw [hL, hR, scaled_apply, Matrix.map_apply, weighted_ne _ _ _ hpq.symm, h₀, zero_smul, map_zero,
    mul_swapMat_apply, swapMat_mul_apply, swapMat_mul_apply] at e
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, if_neg hpq.symm, sub_zero, if_true,
    weighted_self, map_one, one_mul, weighted_ne _ _ _ hpq, h₁, one_smul] at e
  exact eq_one_of_smul ((smul_eq_zero_iff_eq (u q * v p)).1 e.symm)

/-- The corner on the left is `1` if `p q` is no entry. -/
private theorem left_eq_one (h₁ : α q p = 1) (h₀ : α p q = 0) : x = 1 := by
  have e := congrFun (congrFun h p) q
  rw [hL, hR, scaled_apply, Matrix.map_apply, weighted_ne _ _ _ hpq, h₀, zero_smul, map_zero,
    mul_swapMat_apply, swapMat_mul_apply] at e
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, if_neg hpq.symm, sub_zero, if_true,
    weighted_self, map_one, mul_one, weighted_ne _ _ _ hpq.symm, h₁, one_smul] at e
  exact eq_one_of_smul ((smul_eq_zero_iff_eq (u p * v q)).1 e.symm)

/-- The scalings on the two sides are inverse to each other. -/
private theorem mul_eq_one (hx : x = 1) (hy : y = 1) (hα : α p q + α q p = 1) (i : ι) :
    u i * v i = 1 := by
  have e := congrFun (congrFun h i) i
  rw [hL, hR, scaled_apply, Matrix.map_apply, weighted_self, map_one, map_one,
    mul_swapMat_apply, swapMat_mul_apply, swapMat_mul_apply, weighted_self, map_one, hx, hy,
    one_smul, one_smul] at e
  have e' : (1 : CordAlg R ι) = ((u i * v i : Rˣ) : R) • 1 := by
    by_cases hi : i = p
    · subst hi
      simp only [if_true, Equiv.swap_apply_left, weighted_self, map_one, mul_one,
        weighted_ne _ _ _ hpq, weighted_ne _ _ _ hpq.symm, sub_mul] at e
      rw [mul_smul_comm, smul_mul_assoc, ← sub_add, sub_sub, ← add_smul, hα, one_smul,
        sub_add_cancel] at e
      exact e
    · simpa [hi] using e
  have e'' := congrArg (FreeAlgebra.lift R fun _ => (1 : R)) e'
  simp only [map_smul, map_one, smul_eq_mul, mul_one] at e''
  exact Units.ext e''.symm

end

variable {n : ℕ} {p q : Fin n}

/-- **One letter.** A twist whose matrices have the shape of those of a crossing of neighbours and
which respects the two triangular matrices of cords is the crossing followed by a scaling. -/
theorem Twist.eq_swapTwist_mul_scaleTwist (hpq : p ≠ q) (hn : (p : ℕ) + 1 = q ∨ (q : ℕ) + 1 = p)
    {t : Twist R (Fin n)} (ht : t.IsValid (braidWeight 1 0 0 1 n)) {x y : R} {u v : Fin n → Rˣ}
    (hL : t.L = Matrix.diagonal (fun i => algebraMap R _ (u i : R)) *
      swapMat p q (x • FreeAlgebra.ι R (⟨(q, p), hpq.symm⟩ : OffDiag (Fin n))))
    (hR : t.R' = swapMat p q (y • FreeAlgebra.ι R (⟨(p, q), hpq⟩ : OffDiag (Fin n))) *
      Matrix.diagonal fun i => algebraMap R _ (v i : R)) :
    t = swapTwist R hpq * scaleTwist u := by
  have hA := ht.mapA
  have hH := ht.mapH
  simp only [Weight.mA, Weight.mH, braidWeight, add_zero, zero_add] at hA hH
  -- the crossing is valid
  have hc : ∀ a b : R, SwapCompatible (fun i j : Fin n => if i < j then a else b) (a + b) p q := by
    intro a b
    rcases hn with hn | hn
    · have := swapCompatible_adjacent a b (⟨p, by omega⟩ : Fin (n - 1))
      have hq : q = ⟨p + 1, by omega⟩ := Fin.ext hn.symm
      rwa [← hq] at this
    · have := swapCompatible_adjacent a b (⟨q, by omega⟩ : Fin (n - 1))
      have hp : p = ⟨q + 1, by omega⟩ := Fin.ext hn.symm
      rw [← hp] at this
      exact this.symm
  have hg : (swapTwist R hpq * scaleTwist u).IsValid (braidWeight 1 0 0 1 n) :=
    (swapTwist_isValid hpq (hc _ _) (hc _ _)).mul (scaleTwist_isValid _ _)
  -- the scalars
  obtain ⟨hx, hy⟩ : x = 1 ∧ y = 1 := by
    rcases hn with hn | hn
    · have h₁ : p < q := Fin.lt_def.2 (by omega)
      exact ⟨left_eq_one hpq hL hR hH (by simp [h₁.not_gt]) (by simp [h₁]),
        right_eq_one hpq hL hR hA (by simp [h₁]) (by simp [h₁.not_gt])⟩
    · have h₁ : q < p := Fin.lt_def.2 (by omega)
      exact ⟨left_eq_one hpq hL hR hA (by simp [h₁]) (by simp [h₁.not_gt]),
        right_eq_one hpq hL hR hH (by simp [h₁.not_gt]) (by simp [h₁])⟩
  have hv : ∀ i, v i = (u i)⁻¹ := fun i =>
    eq_inv_of_mul_eq_one_right (mul_eq_one hpq hL hR hA hx hy (by simpa using (hc 1 0).1) i)
  have hL' : t.L = (swapTwist R hpq * scaleTwist u).L := by
    rw [hL, hx, one_smul, mul_L]
    simp [scaleTwist, swapTwist, Matrix.diagonal_map]
  have hR' : t.R' = (swapTwist R hpq * scaleTwist u).R' := by
    rw [hR, hy, one_smul, mul_R']
    simp [scaleTwist, swapTwist, Matrix.diagonal_map, hv]
  refine Twist.ext (FreeAlgebra.hom_ext (funext fun a => ?_)) hL' hR'
  obtain ⟨⟨i, j⟩, hij⟩ := a
  change t.φ _ = (swapTwist R hpq * scaleTwist u).φ _
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have e := congrFun (congrFun (ht.mapA.trans (hL' ▸ hR' ▸ hg.mapA.symm)) i) j
    simpa [Weight.mA, braidWeight, weighted_ne _ _ _ hij, hlt] using e
  · have e := congrFun (congrFun (ht.mapH.trans (hL' ▸ hR' ▸ hg.mapH.symm)) i) j
    simpa [Weight.mH, braidWeight, weighted_ne _ _ _ hij, hlt.not_gt] using e

end NgDGA

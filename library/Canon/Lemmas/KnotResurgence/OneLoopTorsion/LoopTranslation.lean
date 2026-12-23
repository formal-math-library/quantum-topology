/-
The vectors fixed by the holonomy of a normal loop of non-zero translation.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux

/-!
# Fixed vectors of a translation

The product of the transitions along a normal loop fixes the spinor of its vertex up to sign and
translates the other ideal points by the pairing of the loop with the side vectors.  When this is
not zero the product is parabolic, so in the adjoint representation it fixes a single line.

* `Hyperbolic.Spinor.exists_smul_sqVec_of_fixed`: the fixed line of a parabolic element.
* `TuraevViro.GluedTetrahedra.Decoration.exists_smul_sqVec_of_loopTrans_fixed`: the fixed line of
  a loop.
-/

noncomputable section

open Finset Matrix Equiv Hyperbolic Hyperbolic.Spinor Fin.NatCast
open scoped MatrixGroups

namespace Hyperbolic.Spinor

/-- **The fixed line of a parabolic element.**  An element that fixes a spinor up to sign and
moves another line fixes only the multiples of the nilpotent vector of the spinor. -/
theorem exists_smul_sqVec_of_fixed (A : SL(2, ℂ)) {u r : Fin 2 → ℂ} {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (hAu : (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u = ε • u)
    (hur : omega u r ≠ 0) (hr : omega ((A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r) r ≠ 0)
    {P : Fin 3 → ℂ} (hP : adjointMatrixHom A *ᵥ P = P) : ∃ c : ℂ, P = c • sqVec u := by
  set q := (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r with hq
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hω : omega u q = ε * omega u r := by
    have h := omega_mulVec A u r
    rw [hAu, ← hq] at h
    simp only [omega, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination ε * h - (u 0 * q 1 - u 1 * q 0) * hε2
  set k := omega q r / omega u r
  have hk : k ≠ 0 := div_ne_zero hr hur
  have hdec : ∀ i, q i = ε * r i + k * u i := fun i => by
    rw [show k = omega q r / omega u r from rfl, div_mul_eq_mul_div, ← sub_eq_iff_eq_add',
      eq_div_iff hur]
    simp only [omega] at hω ⊢
    fin_cases i <;> simp <;>
      first | linear_combination r 0 * hω | linear_combination r 1 * hω
  -- the coordinates of the vector in the basis of the two spinors
  let B : Matrix (Fin 3) (Fin 3) ℂ := (Matrix.of ![sqVec u, sqVec r, hVec u r])ᵀ
  have hB : IsUnit B.det := by
    rw [det_transpose, det_sqVec_hVec hur, isUnit_iff_ne_zero]
    exact pow_ne_zero 2 hur
  set x := B⁻¹ *ᵥ P
  have hPx : P = x 0 • sqVec u + x 1 • sqVec r + x 2 • hVec u r := by
    have h : B *ᵥ x = P := by rw [mulVec_mulVec, mul_nonsing_inv B hB, one_mulVec]
    rw [← h]
    ext i
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hAu' : adjointMatrixHom A *ᵥ sqVec u = sqVec u := by
    rw [adjoint_sqVec, hAu]
    rcases hε with rfl | rfl
    · rw [one_smul]
    · ext i; fin_cases i <;> simp [sqVec]
  have hAr : adjointMatrixHom A *ᵥ sqVec r =
      sqVec r + (k ^ 2) • sqVec u + (ε * k * omega u r) • hVec u r := by
    rw [adjoint_sqVec, ← hq]
    ext i
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [sqVec, hVec, hdec] <;> field_simp <;> ring
  have hAh : adjointMatrixHom A *ᵥ hVec u r =
      hVec u r + (2 * ε * k / omega u r) • sqVec u := by
    rw [adjoint_hVec, hAu, ← hq]
    have hsm : omega (ε • u) q = omega u r := by
      simp only [omega, Pi.smul_apply, smul_eq_mul] at hω ⊢
      linear_combination ε * hω + (u 0 * r 1 - u 1 * r 0) * hε2
    ext i
    rcases hε with rfl | rfl <;> fin_cases i <;> simp [sqVec, hVec, hdec] at hsm ⊢ <;>
      simp [hsm] <;> field_simp <;> ring
  rw [hPx, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul, hAu', hAr, hAh] at hP
  have hrel : B *ᵥ ![x 1 * k ^ 2 + x 2 * (2 * ε * k / omega u r), 0,
      x 1 * (ε * k * omega u r)] = 0 := by
    ext i
    have h := congrFun hP i
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h ⊢
    linear_combination h
  have hzero := eq_zero_of_mulVec_eq_zero hB.ne_zero hrel
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε2
  have h1 : x 1 = 0 := by
    have h := congrFun hzero 2
    simpa [hε0, hk, hur] using h
  have h2 : x 2 = 0 := by
    have h := congrFun hzero 0
    simpa [h1, hε0, hk, hur] using h
  exact ⟨x 0, by rw [hPx, h1, h2]; simp⟩

end Hyperbolic.Spinor

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace Decoration

variable (D : T.Decoration) (L : T.CuspLoop)

/-- The product of the transitions along the first steps of a loop. -/
def loopTrans : ℕ → SL(2, ℂ)
  | 0 => 1
  | i + 1 => D.trans (L.step (i : Fin (L.n + 1))).1 ((L.step (i : Fin (L.n + 1))).2 3) *
      loopTrans i

/-- The spinor of the vertex of a loop is carried along it up to sign. -/
theorem exists_sign_loopTrans (i : ℕ) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
    (D.loopTrans L i : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ D.v (L.step 0).1 ((L.step 0).2 0) =
      s • D.v (L.step (i : Fin (L.n + 1))).1 ((L.step (i : Fin (L.n + 1))).2 0) := by
  induction i with
  | zero => exact ⟨1, Or.inl rfl, by simp [loopTrans]⟩
  | succ i ih =>
    obtain ⟨s, hs, e⟩ := ih
    obtain ⟨s', hs', e'⟩ := D.exists_sign (L.step (i : Fin (L.n + 1))).1
      ((L.step (i : Fin (L.n + 1))).2.injective.ne (by decide : (0 : Fin 4) ≠ 3))
    have h1 := congrArg Prod.fst (L.tet_step_succ (i : Fin (L.n + 1)))
    have h2 := L.vertex_step_succ (i : Fin (L.n + 1))
    simp only at h1
    refine ⟨s * s', by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp, ?_⟩
    rw [loopTrans, Matrix.SpecialLinearGroup.coe_mul, ← mulVec_mulVec, e, mulVec_smul,
      Nat.cast_succ, h1, h2, e', smul_smul]
    congr 1
    rcases hs' with rfl | rfl <;> simp

/-- **The fixed line of a loop with non-zero translation.** -/
theorem exists_smul_sqVec_of_loopTrans_fixed
    (htr : T.cuspPairing D.sideVec (T.complexFlux (loopFlux L)) ≠ 0) {P : Fin 3 → ℂ}
    (hP : adjointMatrixHom (D.loopTrans L (L.n + 1)) *ᵥ P = P) :
    ∃ c : ℂ, P = c • sqVec (D.v (L.step 0).1 ((L.step 0).2 0)) := by
  obtain ⟨ε, hε, hAu⟩ := D.exists_sign_loopTrans L (L.n + 1)
  rw [Fin.natCast_self] at hAu
  set r := D.v (L.step 0).1 ((L.step 0).2 1) with hr
  let st : ℕ → T.Tet × Perm (Fin 4) := fun i => L.step (i : Fin (L.n + 1))
  let sp : ℕ → Fin 2 → ℂ := fun i => D.v (st i).1 ((st i).2 0)
  let im : ℕ → Fin 2 → ℂ := fun i => (D.loopTrans L i : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r
  let δ : ℕ → Fin 4 → ℂ := fun i b => omega (im i) (D.v (st i).1 ((st i).2 b)) /
    (omega (sp i) (im i) * omega (sp i) (D.v (st i).1 ((st i).2 b)))
  have hne : ∀ i, omega (sp i) (im i) ≠ 0 := fun i => by
    obtain ⟨s, hs, e⟩ := D.exists_sign_loopTrans L i
    have h := omega_mulVec (D.loopTrans L i) (D.v (L.step 0).1 ((L.step 0).2 0)) r
    rw [e] at h
    intro h0
    refine D.w_ne (L.step 0).1 ((L.step 0).2.injective.ne (by decide : (0 : Fin 4) ≠ 1)) ?_
    rw [w, ← hr, ← h]
    simp only [omega, Pi.smul_apply, smul_eq_mul, sp, st, im] at h0 ⊢
    linear_combination s * h0
  have hsp : ∀ i {b : Fin 4}, 0 ≠ b → omega (sp i) (D.v (st i).1 ((st i).2 b)) ≠ 0 :=
    fun i b hb => D.w_ne _ ((st i).2.injective.ne hb)
  -- the middle of the side of entry of the next step is that of the side of exit
  have hnext : ∀ i, δ (i + 1) 1 + δ (i + 1) 3 = δ i 1 + δ i 2 := by
    intro i
    set π := (st i).2 with hπ
    set b := π 3 with hb
    have e1 : (st (i + 1)).1 = (T.neighbourSide (st i).1 b).1 := by
      simp only [st, Nat.cast_succ, hb, hπ]
      exact congrArg Prod.fst (L.tet_step_succ _)
    have e2 : (st (i + 1)).2 2 = T.gluingPerm (st i).1 b b := by
      simp only [st, Nat.cast_succ, hb, hπ, gluingPerm_apply_self]
      exact congrArg Prod.snd (L.tet_step_succ _)
    have e0 : (st (i + 1)).2 0 = T.gluingPerm (st i).1 b (π 0) := by
      simp only [st, Nat.cast_succ, hb, hπ]
      exact L.vertex_step_succ _
    have hglue : ∀ x y, π x ≠ b → (st (i + 1)).2 y = T.gluingPerm (st i).1 b (π x) →
        δ (i + 1) y = δ i x := by
      intro x y hx hy
      obtain ⟨s, hs, es⟩ := D.exists_sign (st i).1 (show π 0 ≠ b from π.injective.ne (by decide))
      obtain ⟨s', hs', es'⟩ := D.exists_sign (st i).1 hx
      have him : im (i + 1) = (D.trans (st i).1 b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ im i := by
        simp only [im, loopTrans, Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]
        rfl
      have hsmul : ∀ (p q : ℂ) u u', omega (p • u) (q • u') = p * q * omega u u' :=
          fun p q u u' => by
        simp only [omega, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [δ, sp, e1, e0, hy, es, es', him]
      rw [← one_smul ℂ ((D.trans (st i).1 b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ im i), hsmul, hsmul,
        hsmul, omega_mulVec, omega_mulVec, omega_mulVec]
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp [← hπ, neg_div, div_neg]
    obtain ⟨π', hπ'⟩ : ∃ π', π' = (st (i + 1)).2 := ⟨_, rfl⟩
    rw [← hπ'] at e0 e2
    have hcases : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 2 = 3 →
        (τ 1 = 1 ∧ τ 3 = 2) ∨ (τ 1 = 2 ∧ τ 3 = 1) := by decide +kernel
    rcases hcases ((T.gluingPerm (st i).1 b * π)⁻¹ * π')
      (by simp [Perm.mul_apply, e0]) (by simp [Perm.mul_apply, e2, hb]) with ⟨c1, c3⟩ | ⟨c1, c3⟩ <;>
      simp only [Perm.mul_apply, Equiv.symm_apply_eq, Perm.inv_def] at c1 c3
    · rw [hglue 1 1 (π.injective.ne (by decide)) (by rw [← hπ', c1]),
        hglue 2 3 (π.injective.ne (by decide)) (by rw [← hπ', c3])]
    · rw [hglue 2 1 (π.injective.ne (by decide)) (by rw [← hπ', c1]),
        hglue 1 3 (π.injective.ne (by decide)) (by rw [← hπ', c3]), add_comm]
  -- across a step the middle moves by half of the side vector
  have hstep : ∀ i, (δ (i + 1) 1 + δ (i + 1) 3) - (δ i 1 + δ i 3) =
      -D.sideLen (st i).1 ((st i).2 0) ((st i).2 2) ((st i).2 3) := by
    intro i
    rw [hnext i]
    have h := omega_plucker (sp i) (im i) (D.v (st i).1 ((st i).2 3)) (D.v (st i).1 ((st i).2 2))
    rw [omega_swap (im i) (D.v (st i).1 ((st i).2 2))] at h
    have := hne i
    have := hsp i (b := 2) (by decide)
    have := hsp i (b := 3) (by decide)
    simp only [δ, sideLen, w, sp] at *
    rw [omega_swap (D.v (st i).1 ((st i).2 3)) (D.v (st i).1 ((st i).2 2))]
    field_simp
    linear_combination -h
  have htel := Finset.sum_range_sub (fun i => δ i 1 + δ i 3) (L.n + 1)
  rw [sum_congr rfl fun i _ => hstep i, sum_neg_distrib, ← Fin.sum_univ_eq_sum_range
    (fun i => D.sideLen (st i).1 ((st i).2 0) ((st i).2 2) ((st i).2 3)) (L.n + 1)] at htel
  simp only [st, Fin.cast_val_eq_self] at htel
  refine exists_smul_sqVec_of_fixed _ hε hAu
    (D.w_ne _ ((L.step 0).2.injective.ne (by decide : (0 : Fin 4) ≠ 1))) (fun h0 => htr ?_) hP
  -- a fixed reference point would make the translation zero
  have hsame : ∀ b, 0 ≠ b → δ (L.n + 1) b = δ 0 b := by
    intro b hb
    have e : (D.loopTrans L 0 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ r = r := by simp [loopTrans]
    have hn := hne (L.n + 1)
    have h0' := hne 0
    have hsb := hsp 0 hb
    have h := omega_plucker (sp 0) (im (L.n + 1)) r (D.v (st 0).1 ((st 0).2 b))
    simp only [δ, sp, st, im, e, Fin.natCast_self, Nat.cast_zero] at *
    rw [← hr] at h0
    rw [h0, mul_zero, add_zero, omega_swap _ (D.v (L.step 0).1 ((L.step 0).2 b))] at h
    field_simp
    linear_combination -h
  rw [hsame 1 (by decide), hsame 3 (by decide), sub_self, neg_eq_zero] at htel
  rw [cuspPairing_sideVec_loopFlux, htel, zero_div]

end Decoration

end TuraevViro.GluedTetrahedra

end

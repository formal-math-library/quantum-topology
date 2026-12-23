/-
Knot operators of the torus exist only at compatible roots of unity.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Conjugation
import Canon.Lemmas.FurtherTheory.RefinedSMatrix

/-!
# Compatible roots

The knot operators ask for an action of `SL(2, ℤ)` by multiples of `S` and `T`, so `S²` commutes
with `T`.  As `S²` is a multiple of the inversion of the variables, `T` then has one eigenvalue at
`X_1 + ⋯ + X_N` and at `X_1⁻¹ + ⋯ + X_N⁻¹`.  The class of the latter is a multiple of a Macdonald
polynomial of the basis, and the two eigenvalues agree only if `r^((k + β N)(k + β)) = 1`.

## Main results

* `FurtherNotions.RefinedTorusKnots.root_compatible_of_isKnotOperator`: the condition on the root.
-/

noncomputable section

open DAHA.TypeA Matrix

namespace FurtherNotions.RefinedTorusKnots

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- The inversion of the variables carries an eigenvector to one at the reflected point. -/
theorem isPointEigenvector_invertVars {K : Type*} [Field K] {M : ℕ} [NeZero M] {q v : Kˣ}
    (hq : q ^ M = 1) (ht : v ^ 2 = q ^ β) {p : Fin (n + 1) → ZMod M} {P : Laurent K n}
    (h : IsPointEigenvector q v p P) :
    IsPointEigenvector q v (reflectPoint β p) (invertVars P) := by
  refine ⟨simpleSwap_invertVars h.1, ?_, fun b hb => ?_⟩
  · rw [← evalPoint_rhoPoint hq ht, evalPoint_invertVars hq ht h.1, reflectPoint_rhoPoint,
      evalPoint_rhoPoint hq ht]
    exact h.2.1
  · have h1 := polynomialRep_reflectHom (q := q) (v := v) (yLaurent (invertVars b)) P
    rwa [reflectHom_yLaurent (simpleSwap_invertVars hb), invertVars_invertVars,
      reflectVars_of_symmetric h.1, h.2.2 _ (simpleSwap_invertVars hb), map_smul,
      reflectVars_of_symmetric h.1, evalPoint_invertVars hq ht hb] at h1

/-- Eigenvectors at one point have proportional classes. -/
theorem smul_mk_eq_of_isPointEigenvector (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    {p : Fin (n + 1) → ZMod (k + β * (n + 1))} {f g : symmetricLaurent ℂ n}
    (hf : IsPointEigenvector (r ^ 2) v p (f : Laurent ℂ n))
    (hg : IsPointEigenvector (r ^ 2) v p (g : Laurent ℂ n)) :
    evalRho v (g : Laurent ℂ n) • (Submodule.Quotient.mk f : TorusSpace n r v) =
      evalRho v (f : Laurent ℂ n) • Submodule.Quotient.mk g := by
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, torusMk_eq_iff hL.beta_pos
    hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE, mem_vanishingSubmodule_iff_pairing hL.beta_pos
    hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE fun i => by
      simp [hf.1, hg.1]]
  intro a ha
  rw [map_sub, mul_sub, map_sub, SetLike.val_smul, SetLike.val_smul, map_smul, map_smul,
    mul_smul_comm, mul_smul_comm, map_smul, map_smul, hf.pairing ha, hg.pairing ha, smul_eq_mul,
    smul_eq_mul]
  ring

/-- If `S²` commutes with `T`, labels whose points are reflections of each other have one eigenvalue
of `T`. -/
theorem refinedEigenvalue_eq_of_reflectPoint (hL : IsRefinedLevel n k β r v)
    (hb : IsTorusBasis k r v B P b)
    (hc : Commute (refinedS hL hb * refinedS hL hb) (refinedT hL hb)) {μ ν : B}
    {σ : Equiv.Perm (Fin (n + 1))}
    (h : reflectPoint β (partitionPoint n (k + β * (n + 1)) β (μ : YoungDiagram)) =
      partitionPoint n (k + β * (n + 1)) β (ν : YoungDiagram) ∘ σ) :
    refinedEigenvalue n r v μ = refinedEigenvalue n r v ν := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hT : ∀ μ : B, (refinedT hL hb) (b μ) = (refinedEigenvalue n r v μ : ℂ) • b μ :=
    b.constr_basis ℂ _
  have hpe : ∀ μ : B, IsPointEigenvector (r ^ 2) v
      (partitionPoint n (k + β * (n + 1)) β (μ : YoungDiagram)) (P μ) := fun μ =>
    (hb.specialization μ).isPointEigenvector hL (hb.length_le μ) (hb.gap_le μ)
  obtain ⟨F, hF, hbF⟩ := hb.class_eq μ
  obtain ⟨G, hG, hbG⟩ := hb.class_eq ν
  obtain ⟨c, hc0, hsq⟩ := FurtherTheory.RefinedSMatrix.exists_sq_eq_smul hL hb
  have hI := isPointEigenvector_invertVars hL.isPrimitiveRoot_sq.pow_eq_one hL.sq_root (hpe μ)
  set I : symmetricLaurent ℂ n := ⟨invertVars (P μ), mem_symmetricLaurent.2 hI.1⟩
  have hprop := smul_mk_eq_of_isPointEigenvector hL (f := I) (g := G) (h ▸ hI)
    (hG ▸ (hpe ν).comp_perm σ)
  have hS : refinedS hL hb (refinedS hL hb (b μ)) =
      (c * (evalRho v (I : Laurent ℂ n) / evalRho v (P ν))) • b ν := by
    rw [hbF, hsq F I (by rw [hF]), div_eq_inv_mul, ← mul_assoc, mul_smul, hbG, ← hprop, hG,
      smul_smul, inv_mul_cancel_right₀ (hpe ν).2.1]
  have h1 := LinearMap.congr_fun hc.eq (b μ)
  simp only [Module.End.mul_apply] at h1
  rw [hT, map_smul, map_smul, hS, map_smul, hT, smul_comm] at h1
  exact Units.ext (smul_left_injective ℂ (b.ne_zero ν) (smul_right_injective _
    (mul_ne_zero hc0 (div_ne_zero hI.2.1 (hpe ν).2.1)) h1))

/-- The eigenvalue of `T` at a diagram with rows `x, y, …, y`. -/
theorem refinedEigenvalue_of_rowLen (hL : IsRefinedLevel n k β r v) {μ : YoungDiagram} {x y : ℕ}
    (hμ : ∀ j, μ.rowLen j = if j < n + 1 then if j = 0 then x else y else 0) :
    refinedEigenvalue n r v μ = r ^ ((x : ℤ) ^ 2 + n * y ^ 2 + β * n * (x - y)) := by
  have h1 : ∑ j : Fin (n + 1), (μ.rowLen j : ℤ) ^ 2 = (x : ℤ) ^ 2 + n * y ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp [hμ]
  have h2 : ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℤ)) * (μ.rowLen j : ℤ) = n * (x - y) := by
    have h := congrArg (Nat.cast (R := ℤ)) (Finset.sum_range_id_mul_two (n + 1))
    rw [← Fin.sum_univ_eq_sum_range fun j => j, Fin.sum_univ_succ] at h
    rw [Fin.sum_univ_succ]
    simp [hμ, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h ⊢
    linear_combination -(y : ℤ) * h
  rw [refinedEigenvalue, one_pow, div_one, h1, h2, hL.root_eq, ← zpow_natCast r β, ← zpow_mul,
    ← zpow_add, mul_assoc]

/-- **If `S²` commutes with `T`, the root is compatible.** -/
theorem root_compatible_of_commute (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hc : Commute (refinedS hL hb * refinedS hL hb) (refinedT hL hb)) :
    r ^ ((k + β * (n + 1)) * (k + β)) = 1 := by
  have hk := hL.level_pos
  have hβ := hL.beta_pos
  have hrows : ∀ x y : ℕ, y ≤ x → ∃ μ : YoungDiagram, ∀ j, μ.rowLen j =
      if j < n + 1 then if j = 0 then x else y else 0 := fun x y hxy =>
    ⟨_, YoungDiagram.rowLen_ofRows (n + 1) (fun j => if j = 0 then x else y) fun a b hab => by
      dsimp only
      split_ifs <;> omega⟩
  obtain ⟨μ, hμ⟩ := hrows 1 0 zero_le_one
  obtain ⟨ν, hν⟩ := hrows (k + β - 1) β (by omega)
  have hμB : μ ∈ B := (hb.mem_iff hL μ).2
    ⟨colLen_le_of_rowLen_eq_zero (by simp [hμ]), by simp [hμ]; omega, by simp [hμ]; omega⟩
  have hνB : ν ∈ B := (hb.mem_iff hL ν).2
    ⟨colLen_le_of_rowLen_eq_zero (by simp [hν]), by simp [hν]; split_ifs <;> omega,
      by simp [hν]; omega⟩
  have hx : ((k + β - 1 : ℕ) : ℤ) = k + β - 1 := by omega
  have h := refinedEigenvalue_eq_of_reflectPoint hL hb hc (μ := ⟨μ, hμB⟩) (ν := ⟨ν, hνB⟩)
    (σ := finRotate (n + 1)) (funext fun j => by
      simp only [reflectPoint, partitionPoint, Function.comp_apply, hμ, hν, coe_finRotate,
        ← Int.cast_natCast (R := ZMod (k + β * (n + 1))), ← Int.cast_sub, Fin.val_rev]
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      rcases eq_or_ne j (Fin.last n) with rfl | hj
      · refine ⟨-1, ?_⟩
        simp [hx]
        ring
      · refine ⟨0, ?_⟩
        have := Fin.val_lt_last hj
        simp [hj, this, Nat.sub_ne_zero_of_lt this, Nat.cast_sub this.le]
        ring)
  have h2 := hL.isPrimitiveRoot_sq.pow_eq_one
  rw [← pow_mul, ← zpow_natCast] at h2
  rw [refinedEigenvalue_of_rowLen hL hμ, refinedEigenvalue_of_rowLen hL hν, hx, eq_comm,
    ← mul_inv_eq_one, ← zpow_sub] at h
  rw [← zpow_natCast]
  convert (zpow_add r _ _).trans ((congrArg₂ (· * ·) h h2).trans (one_mul 1)) using 2
  push_cast
  ring

/-- **Knot operators exist only at compatible roots**: at others `S` and `T` do not give an action
of `SL(2, ℤ)`. -/
theorem root_compatible_of_isKnotOperator {hL : IsRefinedLevel n k β r v}
    {hb : IsTorusBasis k r v B P b} {μ : YoungDiagram} {m l : ℤ}
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator hL hb μ m l W) :
    r ^ ((k + β * (n + 1)) * (k + β)) = 1 := by
  obtain ⟨ρ, c, d, -, -, -, hS, hT, -⟩ := hW
  have h : Commute (ρ (ModularGroup.S⁻¹ * ModularGroup.S⁻¹)) (ρ ModularGroup.T) := by
    refine Commute.map ?_ ρ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Matrix.adjugate_fin_two]
  rw [map_mul, hS, hT, smul_mul_smul_comm, Commute.smul_left_iff₀ (mul_ne_zero c.ne_zero c.ne_zero),
    Commute.smul_right_iff₀ d.ne_zero] at h
  exact root_compatible_of_commute hL hb h

end FurtherNotions.RefinedTorusKnots

end

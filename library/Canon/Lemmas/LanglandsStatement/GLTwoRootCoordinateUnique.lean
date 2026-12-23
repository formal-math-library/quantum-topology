import Canon.Lemmas.LanglandsStatement.GLTwoRootCoordinate

/-!
# The crossed homomorphism of the root of `GL₂` is unique

An upper triangular matrix is a diagonal one times a unitriangular one.  On the unitriangular
matrices a character is `1` and an additive polynomial is linear in characteristic zero, so a
crossed homomorphism that vanishes on the diagonal is determined by its derivative.

## Main results

* `HopfAlgebra.GLTwoBorelTorus.eq_rootChar_and_rootCoord`
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra HopfPoint WithConv

namespace HopfAlgebra.GLTwoBorelTorus

open PointDerivation

variable (k : Type) [Field k] [IsAlgClosed k]

/-- Restriction of functions to the upper unitriangular matrices. -/
def unitriangular : G k →ₐ[k] Polynomial k :=
  Algebra.TensorProduct.lift (Algebra.ofId k _)
    (GLTwo.lift (fun i j => if i = j then 1 else if i = 0 then Polynomial.X else 0) (by simp))
    fun _ _ => Commute.all _ _

omit [IsAlgClosed k] in
theorem unitriangular_x (i j : Fin 2) :
    unitriangular k ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
      if i = j then 1 else if i = 0 then Polynomial.X else 0 := by
  simp [unitriangular]

theorem borel_le_ker_unitriangular :
    (glTwo k).borel ≤ RingHom.ker (unitriangular k) := by
  refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
  rintro _ rfl
  simp [RingHom.mem_ker, unitriangular]

/-- Restriction of functions on the upper triangular matrices to the unitriangular ones. -/
def unipotentRestrict : G k ⧸ (glTwo k).borel →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ _ (unitriangular k) (borel_le_ker_unitriangular k)

theorem unipotentRestrict_mk (c : G k) :
    unipotentRestrict k (Ideal.Quotient.mk _ c) = unitriangular k c :=
  Ideal.Quotient.lift_mk _ _ _

/-- The unitriangular point with entry `x` at `(0, 1)`. -/
def unipotentPoint (x : k) : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k) :=
  toConv ((Polynomial.aeval x).comp (unipotentRestrict k))

theorem point_ext {g h : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k)}
    (e : ∀ i j, g.ofConv (borelEntry k i j) = h.ofConv (borelEntry k i j)) : g = h := by
  refine WithConv.ofConv_injective (AlgHom.ext fun c => ?_)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact AlgHom.congr_fun (GLTwo.baseChange_ext
    (f := g.ofConv.comp (Ideal.Quotient.mkₐ k _)) (g := h.ofConv.comp (Ideal.Quotient.mkₐ k _)) e) c

theorem unipotentPoint_entry (x : k) (i j : Fin 2) :
    (unipotentPoint k x).ofConv (borelEntry k i j) = if i = j then 1 else if i = 0 then x else 0 := by
  rw [unipotentPoint, WithConv.ofConv_toConv, AlgHom.comp_apply, borelEntry, unipotentRestrict_mk,
    unitriangular_x]
  split_ifs <;> simp

theorem mul_entry (g h : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k)) (i j : Fin 2) :
    (g * h).ofConv (borelEntry k i j) =
      ∑ l, g.ofConv (borelEntry k i l) * h.ofConv (borelEntry k l j) := by
  rw [AlgHom.convMul_apply, comul_borelEntry]
  simp

/-- Unitriangular points multiply by adding their entries. -/
theorem unipotentPoint_add (x y : k) :
    unipotentPoint k x * unipotentPoint k y = unipotentPoint k (x + y) :=
  point_ext k fun i j => by
    simp only [mul_entry, unipotentPoint_entry, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [add_comm]

theorem unipotentPoint_zero : unipotentPoint k 0 = 1 :=
  point_ext k fun i j => by
    have hε : Coalgebra.counit (R := k) (borelEntry k i j) = if i = j then 1 else 0 :=
      (CoalgHomClass.counit_comp_apply (Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel)
        ((1 : k) ⊗ₜ[k] GLTwo.x i j)).trans (by simp [GLTwo.counit_x])
    rw [unipotentPoint_entry, AlgHom.convOne_def]
    simp [hε]

/-- The point of a diagonal matrix. -/
def diagonalPoint (s : Multiplicative (ℤ × ℤ) →* k) :
    WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k) :=
  toConv ((AddMonoidAlgebra.lift k k (ℤ × ℤ) s).comp (Ideal.Quotient.liftₐ _
    ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) (glTwo k).borel_le_ker_torus))

theorem diagonalPoint_entry (s : Multiplicative (ℤ × ℤ) →* k) (i j : Fin 2) :
    (diagonalPoint k s).ofConv (borelEntry k i j) =
      if i = j then s (Multiplicative.ofAdd (e i)) else 0 := by
  rw [diagonalPoint, WithConv.ofConv_toConv, AlgHom.comp_apply, borelEntry, torus_mk, diagAlgHom_x,
    diagEntry]
  split_ifs <;> simp

/-- Every upper triangular point is a unitriangular one times a diagonal one. -/
theorem exists_eq_mul (g : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k)) :
    ∃ x s, g = unipotentPoint k x * diagonalPoint k s := by
  have hd : IsUnit (g.ofConv (borelEntry k 1 1)) :=
    IsUnit.of_mul_eq_one _ (by
      rw [← map_mul, borelEntry_one_one_mul, map_one] :
        g.ofConv (borelEntry k 1 1) * g.ofConv (Ideal.Quotient.mk _ (lowerInv k)) = 1)
  have hp : IsUnit (g.ofConv (borelEntry k 0 0)) := by
    have h := congrArg (fun a : GLTwo k => g.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] a)))
      (GLTwo.det_mul_dinv (k := k))
    have hmul : ∀ a b : GLTwo k, g.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] (a * b))) =
        g.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] a)) *
          g.ofConv (Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] b)) := fun a b => by
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have h0 := borelEntry_one_zero k
    simp only [borelEntry] at h0 ⊢
    simp only [hmul, TensorProduct.tmul_sub, map_sub, h0, map_zero, mul_zero, sub_zero,
      ← Algebra.TensorProduct.one_def, map_one] at h
    exact IsUnit.of_mul_eq_one _ (by rw [← mul_assoc]; exact h)
  obtain ⟨p, hp⟩ := hp
  obtain ⟨r, hr⟩ := hd
  let s : Multiplicative (ℤ × ℤ) →* k :=
    (Units.coeHom k).comp
      { toFun := fun q => p ^ q.toAdd.1 * r ^ q.toAdd.2
        map_one' := by simp
        map_mul' := fun q q' => by simp [zpow_add]; ac_rfl }
  refine ⟨g.ofConv (borelEntry k 0 1) * (r⁻¹ : kˣ), s, point_ext k fun i j => ?_⟩
  have hr0 : g.ofConv (borelEntry k 1 1) ≠ 0 := hr ▸ r.ne_zero
  simp only [mul_entry, unipotentPoint_entry, diagonalPoint_entry, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [s, e, hp, hr, borelEntry_one_zero, hr0]

variable [CharZero k]

/-- A crossed homomorphism for a character restricting to `(1, -1)` that vanishes on the diagonal
and has derivative `1` at the elementary matrix is `q / r`, and the character is `p / r`. -/
theorem eq_rootChar_and_rootCoord {ξ a : G k ⧸ (glTwo k).borel}
    (hξ : Coalgebra.comul (R := k) ξ = ξ ⊗ₜ[k] ξ)
    (hξT : Ideal.Quotient.liftₐ (glTwo k).borel
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) (glTwo k).borel_le_ker_torus ξ =
        single ((1, -1) : ℤ × ℤ) 1)
    (hc : Coalgebra.comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (haT : Ideal.Quotient.liftₐ (glTwo k).borel
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ)) (glTwo k).borel_le_ker_torus a = 0)
    (hn : ∀ b : G k, Ideal.Quotient.mk _ b = a → toForm k (G k) (unitTangent 0 1) b = 1) :
    ξ = rootChar k ∧ a = rootCoord k := by
  have hψ : unipotentRestrict k ξ = 1 := by
    have hadd : ∀ x y : k, (unipotentRestrict k ξ).eval (x + y) =
        (unipotentRestrict k ξ).eval x * (unipotentRestrict k ξ).eval y := fun x y => by
      have e := congrArg (fun g : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k) => g.ofConv ξ)
        (unipotentPoint_add k x y)
      simp only [AlgHom.convMul_apply, hξ] at e
      simpa [unipotentPoint] using e.symm
    have h0 : (unipotentRestrict k ξ).eval 0 = 1 := by
      have e := congrArg (fun g : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k) => g.ofConv ξ)
        (unipotentPoint_zero k)
      have hε : Coalgebra.counit (R := k) ξ = 1 := by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
        rw [torus_mk] at hξT
        have e' := congrArg (Coalgebra.counit (R := k)) hξT
        rw [← show (glTwo k).torus b = diagAlgHom k b from rfl,
          CoalgHomClass.counit_comp_apply] at e'
        exact (CoalgHomClass.counit_comp_apply
          (Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel) b).trans (e'.trans (by simp))
      simpa [unipotentPoint, AlgHom.convOne_def, hε, ← Polynomial.coe_aeval_eq_eval] using e
    have hu : IsUnit (unipotentRestrict k ξ) :=
      IsUnit.of_mul_eq_one ((unipotentRestrict k ξ).comp (-Polynomial.X)) (Polynomial.funext fun x => by
        simp [← hadd, h0])
    obtain ⟨c, -, hc'⟩ := Polynomial.isUnit_iff.1 hu
    rw [← hc', Polynomial.eval_C] at h0
    rw [← hc', h0, map_one]
  have hφ : unipotentRestrict k a = Polynomial.X := by
    let φ := unipotentRestrict k a
    have hadd : ∀ x y : k, φ.eval (x + y) = φ.eval y + φ.eval x := fun x y => by
      have e := congrArg (fun g : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k) => g.ofConv a)
        (unipotentPoint_add k x y)
      simp only [AlgHom.convMul_apply, hc, map_add] at e
      simp [unipotentPoint, hψ] at e
      exact e.symm
    have hlin : φ = Polynomial.C (φ.eval 1) * Polynomial.X := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
        (Set.infinite_range_of_injective (Nat.cast_injective (R := k))))
      rintro _ ⟨n, rfl⟩
      show φ.eval (n : k) = _
      induction n with
      | zero =>
        have := hadd 0 0
        simp at this ⊢
        exact this
      | succ n ih =>
        rw [Nat.cast_succ, hadd, ih]
        simp
        ring
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
    have hb' : φ = unitriangular k b := by
      show unipotentRestrict k a = _
      rw [← hb, unipotentRestrict_mk]
    have hcoeff : ∀ c, Coalgebra.counit (R := k) c = (unitriangular k c).coeff 0 := fun c =>
      AlgHom.congr_fun (GLTwo.baseChange_ext (f := Bialgebra.counitAlgHom k (G k))
        (g := (Polynomial.aeval (0 : k)).comp (unitriangular k)) fun i j => by
          simp [unitriangular_x, GLTwo.counit_x]
          fin_cases i <;> fin_cases j <;> simp) c |>.trans
        (Polynomial.coeff_zero_eq_aeval_zero _).symm
    let D : PointDerivation k (G k) :=
      PointDerivation.mk ((Polynomial.lcoeff k 1) ∘ₗ (unitriangular k).toLinearMap) fun f g => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.lcoeff_apply, map_mul,
          hcoeff]
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        simp
    have hD : unitTangent 0 1 = D := ext_entry fun i j => by
      rw [entry_unitTangent]
      simp only [entry, D, toForm_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        unitriangular_x]
      fin_cases i <;> fin_cases j <;> simp [Polynomial.coeff_one]
    have h1 := hn b hb
    rw [hD] at h1
    simp only [D, toForm_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      Polynomial.lcoeff_apply, ← hb'] at h1
    rw [hlin, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one] at h1
    show φ = Polynomial.X
    rw [hlin, h1, map_one, one_mul]
  have hsep : ∀ c : G k ⧸ (glTwo k).borel,
      (∀ g : WithConv (G k ⧸ (glTwo k).borel →ₐ[k] k), g.ofConv c = 0) → c = 0 := by
    intro c hc0
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have : Algebra.Smooth k (G k ⧸ (glTwo k).borel) := (isSmoothConnected_upper k).2.1
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_of_forall_algHom_eq_zero (K := k) fun h hh => ?_)
    exact hc0 (toConv (Ideal.Quotient.liftₐ _ h hh))
  have hu : ∀ x : k, (unipotentPoint k x).ofConv (rootChar k) = 1 ∧
      (unipotentPoint k x).ofConv (rootCoord k) = x := fun x => by
    have h1 := congrArg (unipotentPoint k x).ofConv (borelEntry_one_one_mul k)
    rw [map_mul, map_one, unipotentPoint_entry, if_pos rfl, one_mul] at h1
    refine ⟨?_, ?_⟩
    · rw [rootChar, map_mul, h1, unipotentPoint_entry, if_pos rfl, one_mul]
    · rw [show rootCoord k = borelEntry k 0 1 * Ideal.Quotient.mk _ (lowerInv k) from map_mul _ _ _,
        map_mul, h1, unipotentPoint_entry]
      simp
  have hdiag : ∀ s, (diagonalPoint k s).ofConv ξ = (diagonalPoint k s).ofConv (rootChar k) ∧
      (diagonalPoint k s).ofConv a = 0 ∧ (diagonalPoint k s).ofConv (rootCoord k) = 0 := fun s =>
    ⟨congrArg (AddMonoidAlgebra.lift k k (ℤ × ℤ) s) (hξT.trans (torus_rootChar k).symm),
      (congrArg (AddMonoidAlgebra.lift k k (ℤ × ℤ) s) haT).trans (map_zero _),
      (congrArg (AddMonoidAlgebra.lift k k (ℤ × ℤ) s) (torus_rootCoord k)).trans (map_zero _)⟩
  refine ⟨sub_eq_zero.1 (hsep _ fun g => ?_), sub_eq_zero.1 (hsep _ fun g => ?_)⟩ <;>
    obtain ⟨x, s, rfl⟩ := exists_eq_mul k g <;> rw [map_sub, sub_eq_zero, AlgHom.convMul_apply,
      AlgHom.convMul_apply]
  · rw [hξ, comul_rootChar]
    simp [(hu x).1, (hdiag s).1, show (unipotentPoint k x).ofConv ξ = 1 by simp [unipotentPoint, hψ]]
  · rw [hc, comul_rootCoord]
    simp [(hu x).1, (hu x).2, (hdiag s).2.1, (hdiag s).2.2,
      show (unipotentPoint k x).ofConv a = x by simp [unipotentPoint, hφ]]

end HopfAlgebra.GLTwoBorelTorus

end

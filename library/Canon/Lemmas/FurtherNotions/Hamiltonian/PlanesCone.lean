/-
The composite of two symplectic planes along the torus.
-/
import Canon.Lemmas.Hamiltonian.PlanePair
import Canon.Lemmas.FurtherNotions.Hamiltonian.MiddleGroups
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Two planes compose to a cone

Two symplectic planes with coordinates `x₁, y₁` and `x₂, y₂` compose along the torus that moves
both.  On the zero locus `x₁ y₁ + x₂ y₂ = 0` the invariant functions are the polynomials in
`a = x₁ y₂`, `b = y₁ x₂` and `c = x₁ y₁`, and the composite is the cone `a b + c ^ 2 = 0`.

## Main results

* `FurtherNotions.Hamiltonian.exists_cone`: the functions on the composite and their brackets.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness HamiltonianAlgebra

namespace FurtherNotions.Hamiltonian

/-- The cone `a b + c ^ 2 = 0` is reduced and irreducible. -/
theorem prime_cone : Prime (X 0 * X 1 + X 2 ^ 2 : MvPolynomial (Fin 3) ℂ) := by
  rw [mul_comm]
  refine (irreducible_mul_X_add _ _ 0 (X_ne_zero 1) (by simp)
    (fun h ↦ by simpa using vars_pow (X 2) 2 h)
      ((X_prime (i := 1)).irreducible.isRelPrime_iff_not_dvd.2 fun h ↦ ?_)).prime
  simpa using X_dvd_X.1 ((X_prime (i := 1)).dvd_of_dvd_pow h)

/-- The functions `x₁ y₂`, `y₁ x₂` and `x₁ y₁` on the product of two planes. -/
def coneCoordinate : Fin 3 → PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ :=
  ![X 0 ⊗ₜ X 1, X 1 ⊗ₜ X 0, (X 0 * X 1) ⊗ₜ 1]

/-- The function `x₁ y₁ + x₂ y₂` on the product of two planes. -/
def planesMoment : PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ :=
  (X 0 * X 1) ⊗ₜ 1 + 1 ⊗ₜ (X 0 * X 1)

/-- A monomial of the plane. -/
theorem monomial_plane (m : Fin 2 →₀ ℕ) :
    (monomial m 1 : PoissonPlane.Plane ℂ) = X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_two, C_1, one_mul]

/-- A point of the torus scales the monomials. -/
theorem planeAct_monomial (g : multiplicativeGroup.Point) (m : Fin 2 →₀ ℕ) :
    planeAct g (monomial m 1) =
      (g (character (-1)) ^ m 0 * g (character 1) ^ m 1) • monomial m 1 := by
  simp [monomial_plane, planeAct, smul_eq_C_mul, mul_pow]
  ring

/-- The torus acts diagonally on the product of two planes. -/
theorem diagonalAct_planes (k : Unit) (g : multiplicativeGroup.Point)
    (z : PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ) :
    diagonalAct planeFrom planeTo k g z =
      Algebra.TensorProduct.map (planeAct g) (planeAct g) z := by
  change Algebra.TensorProduct.map (planeAction.act g) (planeAction.act g) z = _
  rw [show planeAction.act g = planeAct g from
    AlgHom.ext fun p ↦ (planeAction.act_apply g p).trans (formAction_point g p)]

/-- The torus fixes the three functions. -/
theorem map_planeAct_coneCoordinate (g : multiplicativeGroup.Point) (i : Fin 3) :
    Algebra.TensorProduct.map (planeAct g) (planeAct g) (coneCoordinate i) = coneCoordinate i := by
  fin_cases i <;>
    simp [coneCoordinate, planeAct, ← TensorProduct.smul_tmul', smul_smul, point_mul_neg g 1,
      mul_comm (g (character (-1)))]

/-- The components of the moment map are the multiples of one function. -/
theorem momentIdeal_planes : momentIdeal planeFrom planeTo = Ideal.span {planesMoment} := by
  have h : ∀ ξ, planeComoment ξ ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] planeComoment ξ =
      PointDerivation.toForm ℂ _ ξ (character 1) • planesMoment := fun ξ ↦ by
    rw [planeComoment_apply, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
      planesMoment]
  have h' : ∀ ξ, planeComoment ξ ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] planeComoment ξ ∈
      Ideal.span {planesMoment} := fun ξ ↦
    h ξ ▸ Submodule.smul_of_tower_mem _ _ (Ideal.mem_span_singleton_self planesMoment)
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨⟨_, ξ⟩, rfl⟩
    exact h' ξ
  · rintro _ rfl
    exact Ideal.subset_span ⟨⟨(), tangent 1⟩, (h _).trans (by rw [toForm_tangent, one_smul])⟩

/-- On the zero locus a function fixed by the torus is a polynomial in the three functions. -/
theorem exists_aeval_coneCoordinate_sub_mem {z : PoissonPlane.Plane ℂ ⊗[ℂ] PoissonPlane.Plane ℂ}
    (hz : ∀ g, Algebra.TensorProduct.map (planeAct g) (planeAct g) z = z) :
    ∃ f : MvPolynomial (Fin 3) ℂ, aeval coneCoordinate f - z ∈ Ideal.span {planesMoment} := by
  let e := (basisMonomials (Fin 2) ℂ).tensorProduct (basisMonomials (Fin 2) ℂ)
  have he : ∀ i, e i = monomial i.1 1 ⊗ₜ monomial i.2 1 := fun i ↦
    (Module.Basis.tensorProduct_apply' _ _ i).trans (by rw [coe_basisMonomials])
  let κ := Ideal.Quotient.mkₐ ℂ (Ideal.span {planesMoment})
  let U := (κ.comp (aeval coneCoordinate)).range.comap κ
  suffices h : z ∈ U by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, Ideal.Quotient.eq.1 hf⟩
  have hU : ∀ k l s i,
      coneCoordinate 2 ^ k * (1 ⊗ₜ[ℂ] (X 0 * X 1)) ^ l * coneCoordinate i ^ s ∈ U :=
    fun k l s i ↦ by
      refine U.mul_mem (U.mul_mem (U.pow_mem ⟨X 2, by simp⟩ k) (U.pow_mem ⟨-X 2, ?_⟩ l))
        (U.pow_mem ⟨X i, by simp⟩ s)
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton'.2 ⟨-1, ?_⟩)
      simp [coneCoordinate, planesMoment]
      ring
  refine (Submodule.span_le (p := U.toSubmodule)).2 ?_ (e.mem_span_repr_support z)
  rintro _ ⟨i, hi, rfl⟩
  have h : e.coord i ∘ₗ (Algebra.TensorProduct.map (planeAct (point (Units.mk0 2 two_ne_zero)))
      (planeAct (point (Units.mk0 2 two_ne_zero)))).toLinearMap =
      ((2⁻¹ : ℂ) ^ (i.1 0 + i.2 0) * 2 ^ (i.1 1 + i.2 1)) • e.coord i := e.ext fun j ↦ by
    rw [LinearMap.comp_apply, he, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      planeAct_monomial, planeAct_monomial, TensorProduct.smul_tmul_smul, ← he, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
    rcases eq_or_ne j i with rfl | hji
    · simp [point_character, pow_add]
      ring
    · simp [hji]
  replace h := LinearMap.congr_fun h z
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hz, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, right_eq_mul₀ (Finsupp.mem_support_iff.1 hi), inv_pow,
    inv_mul_eq_one₀ (by simp)] at h
  replace h : i.1 0 + i.2 0 = i.1 1 + i.2 1 := Nat.pow_right_injective le_rfl (by exact_mod_cast h)
  rw [he, monomial_plane, monomial_plane]
  rcases le_total (i.1 0) (i.1 1) with h' | h'
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h'
    convert hU (i.1 0) (i.2 1) s 1 using 1
    simp [coneCoordinate, hs, show i.2 0 = i.2 1 + s by omega]
    ring_nf
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h'
    convert hU (i.1 1) (i.2 0) s 0 using 1
    simp [coneCoordinate, hs, show i.2 1 = i.2 0 + s by omega]
    ring_nf

/-- On the zero locus the three functions satisfy the equation of the cone and its multiples
alone. -/
theorem aeval_coneCoordinate_mem_radical {f : MvPolynomial (Fin 3) ℂ} :
    aeval coneCoordinate f ∈ (Ideal.span {planesMoment}).radical ↔
      f ∈ Ideal.span {X 0 * X 1 + X 2 ^ 2} := by
  constructor
  · intro hf
    have := (Ideal.span_singleton_prime prime_cone.ne_zero).2 prime_cone
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (Ideal.span {_})]
    intro x hx
    replace hx : x 0 * x 1 + x 2 ^ 2 = 0 := by
      simpa using hx _ (Ideal.mem_span_singleton_self _)
    obtain ⟨u, v, huv, h⟩ : ∃ u v : Fin 2 → ℂ, u 0 * u 1 + v 0 * v 1 = 0 ∧
        ![u 0 * v 1, u 1 * v 0, u 0 * u 1] = x := by
      by_cases h0 : x 0 = 0
      · refine ⟨![0, 1], ![x 1, 0], by simp, ?_⟩
        ext i
        fin_cases i <;> simp_all
      · refine ⟨![1, x 2], ![-x 2 / x 0, x 0], by simp [h0], ?_⟩
        ext i
        fin_cases i
        · simp
        · simp
          field_simp
          linear_combination -hx
        · simp
    let χ := Algebra.TensorProduct.productMap (aeval u : PoissonPlane.Plane ℂ →ₐ[ℂ] ℂ) (aeval v)
    have hχ : (fun i ↦ χ (coneCoordinate i)) = x := by
      rw [← h]
      ext i
      fin_cases i <;> simp [χ, coneCoordinate]
    have hker : Ideal.span {planesMoment} ≤ RingHom.ker χ := Ideal.span_le.2 <| by
      rintro _ rfl
      simpa [χ, planesMoment] using huv
    have := (RingHom.ker_isPrime χ).radical_le_iff.2 hker hf
    rwa [RingHom.mem_ker, comp_aeval_apply, hχ] at this
  · refine fun hf ↦ Ideal.le_radical ((Ideal.span_le.2 ?_ : Ideal.span {X 0 * X 1 + X 2 ^ 2} ≤
      (Ideal.span {planesMoment}).comap (aeval coneCoordinate)) hf)
    rintro _ rfl
    refine Ideal.mem_span_singleton'.2 ⟨(X 0 * X 1) ⊗ₜ 1, ?_⟩
    simp [coneCoordinate, planesMoment, mul_add, pow_two, add_comm, mul_comm]

/-- The composite of two planes along the torus is the cone `a b + c ^ 2 = 0` with the brackets
`{a, b} = -2 c`, `{c, a} = -a` and `{c, b} = b`. -/
theorem exists_cone {W : HamiltonianAlgebra (Sum.elim oneTorus oneTorus)}
    (h : IsReducedComposite planeFrom planeTo W) : ∃ p : Fin 3 → W.carrier,
      Function.Surjective (aeval p : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] W.carrier) ∧
      RingHom.ker (aeval p : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] W.carrier) =
        Ideal.span {X 0 * X 1 + X 2 ^ 2} ∧
      W.poisson.bracket (p 0) (p 1) = -2 * p 2 ∧ W.poisson.bracket (p 2) (p 0) = -p 0 ∧
        W.poisson.bracket (p 2) (p 1) = p 1 := by
  have : ∀ k, Algebra.Smooth ℂ (oneTorus k).functions := fun _ ↦ smooth_multiplicativeGroup
  obtain ⟨π, hπ⟩ := (isReducedComposite_iff_fixed (b := oneTorus) (μ := fun _ ↦ torusIntegral)
    (fun _ ↦ ⟨(torusIntegral_spec 1).1, fun f ↦ (torusIntegral_spec f).2⟩)
      fun z ↦ mem_invariantsModulo_bot).1 h
  let q : Fin 3 → invariantsModulo planeFrom planeTo ⊥ := fun i ↦
    ⟨coneCoordinate i, mem_invariantsModulo_bot.2 fun k g ↦
      (diagonalAct_planes k g _).trans (map_planeAct_coneCoordinate g i)⟩
  have hq : ∀ f : MvPolynomial (Fin 3) ℂ, (aeval q f).1 = aeval coneCoordinate f := fun f ↦
    comp_aeval_apply q (invariantsModulo planeFrom planeTo ⊥).val f
  have hp : ∀ f : MvPolynomial (Fin 3) ℂ, aeval (fun i ↦ π (q i)) f = π (aeval q f) := fun f ↦
    (comp_aeval_apply q π f).symm
  have hb : ∀ i j f, (planePoisson.tensorProduct planePoisson).bracket (coneCoordinate i)
      (coneCoordinate j) - aeval coneCoordinate f ∈ Ideal.span {planesMoment} →
        W.poisson.bracket (π (q i)) (π (q j)) = aeval (fun i ↦ π (q i)) f := fun i j f hf ↦ by
    obtain ⟨r, hr, hr'⟩ := hπ.bracket (q i) (q j) (q i).2 (q j).2
    rw [← hr', hp, ← sub_eq_zero, ← map_sub, hπ.eq_zero_iff, momentIdeal_planes]
    exact Ideal.le_radical (Set.mem_of_eq_of_mem (congrArg₂ (· - ·) hr (hq f)) hf)
  have hB : ∀ a b c d, (planePoisson.tensorProduct planePoisson).bracket (a ⊗ₜ b) (c ⊗ₜ d) =
      planePoisson.bracket a c ⊗ₜ (b * d) + (a * c) ⊗ₜ planePoisson.bracket b d := fun a b c ↦
    PoissonAlgebra.tensorProductBracket_tmul planePoisson planePoisson a c b
  refine ⟨fun i ↦ π (q i), fun w ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hπ.surjective w
    obtain ⟨f, hf⟩ := exists_aeval_coneCoordinate_sub_mem (z := z.1) fun g ↦
      (diagonalAct_planes () g _).symm.trans (mem_invariantsModulo_bot.1 z.2 () g)
    refine ⟨f, (hp f).trans ?_⟩
    rw [← sub_eq_zero, ← map_sub, hπ.eq_zero_iff, momentIdeal_planes]
    exact Ideal.le_radical (Set.mem_of_eq_of_mem (congrArg (· - z.1) (hq f)) hf)
  · ext f
    rw [RingHom.mem_ker, hp, hπ.eq_zero_iff, hq, momentIdeal_planes]
    exact aeval_coneCoordinate_mem_radical
  · refine (hb 0 1 (-2 * X 2) (Ideal.mem_span_singleton'.2 ⟨1, ?_⟩)).trans (by simp)
    simp [coneCoordinate, hB, planesMoment, PoissonPlane.planeBracket_apply, tmul_neg,
      mul_comm (X 1 : PoissonPlane.Plane ℂ)]
    ring
  · refine (hb 2 0 (-X 0) (Ideal.mem_span_singleton'.2 ⟨0, ?_⟩)).trans (by simp)
    simp [coneCoordinate, hB, PoissonPlane.planeBracket_apply, neg_tmul]
  · refine (hb 2 1 (X 1) (Ideal.mem_span_singleton'.2 ⟨0, ?_⟩)).trans (by simp)
    simp [coneCoordinate, hB, PoissonPlane.planeBracket_apply]

end FurtherNotions.Hamiltonian

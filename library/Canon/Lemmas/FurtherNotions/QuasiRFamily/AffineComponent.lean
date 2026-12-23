/-
The component of degree `α₀ + α₁` of the quasi-R-matrix of type `A₁⁽¹⁾`.
-/
import Canon.Lemmas.FurtherNotions.QuasiRFamily.Radical
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.IntegralFree.Free
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# A component with a denominator

For the Cartan datum `A₁⁽¹⁾` the relation of the quasi-R-matrix with the `F_i` determines its
component of degree `α₀ + α₁`, and this component has the denominator `q + q⁻¹`.

* `FurtherNotions.QuasiRFamily.affineComponent`: the component.
* `FurtherNotions.QuasiRFamily.eq_affineComponent`: it is determined by the relation.
* `FurtherNotions.QuasiRFamily.exists_evalRep`: a representation of the quantum group on pairs, on which
  `FurtherNotions.QuasiRFamily.evalRep_apply_mem` the elements of the integral form have entries in
  `ℤ[X, X⁻¹]`.
* `FurtherNotions.QuasiRFamily.exists_mul_eq_of_smul_affineComponent`: a Laurent polynomial that clears
  the denominators of the component is divisible by `X + X⁻¹`, up to the factor `X - X⁻¹`.
-/

open scoped TensorProduct

namespace FurtherNotions.QuasiRFamily

open QuantumGroup QuantumGroup.Uq CartanDatum

/-- The relation of the quasi-R-matrix with `F_i` in degree `α_i + α_j`, for two elements `e`, `e'`
and two elements `f`, `f'` of an algebra that commute like the `E` and `F` of type `A₁⁽¹⁾`. -/
theorem affine_relation {k U : Type*} [Field k] [Ring U] [Algebra k U] {x : k} (hx : x ≠ 0)
    (h1 : x - x⁻¹ ≠ 0) (h2 : x + x⁻¹ ≠ 0) {e e' f f' K K' : U}
    (hef : e * f = f * e + (x - x⁻¹)⁻¹ • (K - K')) (he'f : e' * f = f * e')
    (hK : K * e' = (x ^ 2)⁻¹ • (e' * K)) (hK' : K' * e' = x ^ 2 • (e' * K')) {t : U ⊗[k] U}
    (ht : t = ((x - x⁻¹) / (x + x⁻¹)) • (x ^ 2 • ((f * f') ⊗ₜ[k] (e * e')) -
      (f * f') ⊗ₜ[k] (e' * e) - (f' * f) ⊗ₜ[k] (e * e') + x ^ 2 • ((f' * f) ⊗ₜ[k] (e' * e)))) :
    (1 ⊗ₜ[k] f) * t + (f ⊗ₜ[k] K') * (-(x - x⁻¹) • (f' ⊗ₜ[k] e')) =
      t * (1 ⊗ₜ[k] f) + (-(x - x⁻¹) • (f' ⊗ₜ[k] e')) * (f ⊗ₜ[k] K) := by
  have e1 : e * e' * f = f * (e * e') +
      (x - x⁻¹)⁻¹ • ((x ^ 2)⁻¹ • (e' * K) - x ^ 2 • (e' * K')) := by
    rw [mul_assoc, he'f, ← mul_assoc, hef, add_mul, smul_mul_assoc, sub_mul, hK, hK', mul_assoc]
  have e2 : e' * e * f = f * (e' * e) + (x - x⁻¹)⁻¹ • (e' * K - e' * K') := by
    rw [mul_assoc, hef, mul_add, mul_smul_comm, mul_sub, ← mul_assoc, he'f, mul_assoc]
  have h3 : x ^ 2 + 1 ≠ 0 := fun h => h2 (by field_simp; rw [mul_zero, h])
  have h4 : x ^ 2 - 1 ≠ 0 := fun h => h1 (by field_simp; rw [mul_zero, h])
  subst ht
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e1, e2, hK', TensorProduct.tmul_add,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  match_scalars <;> field_simp <;> ring

variable {k : Type*} [Field k] {q : kˣ}

/-- If `q` is not a root of unity, `q - q⁻¹` and `q + q⁻¹` are not zero. -/
theorem sub_inv_ne_zero_and_add_inv_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (q : k) - (q : k)⁻¹ ≠ 0 ∧ (q : k) + (q : k)⁻¹ ≠ 0 := by
  have h4 : (q : k) ^ 4 ≠ 1 := fun h0 => hq 4 four_ne_zero (Units.ext (by simpa using h0))
  have hq0 := q.ne_zero
  refine ⟨fun h0 => h4 ?_, fun h0 => h4 ?_⟩ <;> field_simp at h0
  · linear_combination (q ^ 2 + 1 : k) * h0
  · linear_combination (q ^ 2 - 1 : k) * h0

variable (k q) in
/-- The component of degree `α₀ + α₁` of the quasi-R-matrix of type `A₁⁽¹⁾`. -/
noncomputable def affineComponent :
    Uq k q (RootDatum.rootLattice affineA1) ⊗[k] Uq k q (RootDatum.rootLattice affineA1) :=
  (((q : k) - (q : k)⁻¹) / ((q : k) + (q : k)⁻¹)) • (
    ((q : k) ^ 2) • ((F k q _ 0 * F k q _ 1) ⊗ₜ[k] (E k q _ 0 * E k q _ 1)) -
    (F k q _ 0 * F k q _ 1) ⊗ₜ[k] (E k q _ 1 * E k q _ 0) -
    (F k q _ 1 * F k q _ 0) ⊗ₜ[k] (E k q _ 0 * E k q _ 1) +
    ((q : k) ^ 2) • ((F k q _ 1 * F k q _ 0) ⊗ₜ[k] (E k q _ 1 * E k q _ 0)))

/-- The component of degree `α₀ + α₁` is determined by the relation with the `F_i` and by the
components `-(q - q⁻¹) • F_i ⊗ E_i` of degree `α_i`. -/
theorem eq_affineComponent (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {s : Fin 2 → Uq k q (RootDatum.rootLattice affineA1) ⊗[k]
      Uq k q (RootDatum.rootLattice affineA1)}
    {t : Uq k q (RootDatum.rootLattice affineA1) ⊗[k] Uq k q (RootDatum.rootLattice affineA1)}
    (ht : t ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice affineA1))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice affineA1)) 2))
    (hs : ∀ i j, i ≠ j → s i = -((q : k) - (q : k)⁻¹) • (F k q _ j ⊗ₜ[k] E k q _ j))
    (h : ∀ i, (1 ⊗ₜ[k] F k q _ i) * t +
          (F k q _ i ⊗ₜ[k] K k q _ (-(RootDatum.rootLattice affineA1).root i)) * s i =
        t * (1 ⊗ₜ[k] F k q _ i) +
          s i * (F k q _ i ⊗ₜ[k] K k q _ ((RootDatum.rootLattice affineA1).root i))) :
    t = affineComponent k q := by
  have hmem : ∀ i j : Fin 2, E k q (RootDatum.rootLattice affineA1) i * E k q _ j ∈
      Words.wordSpan (k := k) (E k q (RootDatum.rootLattice affineA1)) 2 := fun i j =>
    Submodule.subset_span ⟨[i, j], rfl, by simp⟩
  obtain ⟨hx, hx'⟩ := sub_inv_ne_zero_and_add_inv_ne_zero hq
  refine eq_of_comul_F_mul hq two_ne_zero ht ?_ h fun i => ?_
  · refine Submodule.smul_mem _ _ (add_mem (sub_mem (sub_mem (Submodule.smul_mem _ _ ?_) ?_) ?_)
      (Submodule.smul_mem _ _ ?_)) <;> exact Words.tmul_mem_tensorSpan _ (hmem _ _)
  -- the other letter
  obtain ⟨j, hij⟩ : ∃ j, i ≠ j := ⟨i + 1, by fin_cases i <;> simp⟩
  have hd : ∀ l, affineA1.d l = 1 := fun _ => rfl
  have hp : (RootDatum.rootLattice affineA1).pairing j ((RootDatum.rootLattice affineA1).root i) =
      -2 := by
    rw [LatticeDatum.pairing_root]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
  rw [hs i j hij]
  refine affine_relation q.ne_zero hx hx' (e := E k q _ i) ?_ (E_mul_F_comm hij.symm) ?_ ?_ ?_
  · have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice affineA1) i
    rw [hd, pow_one, Units.val_inv_eq_inv_val] at h
    rw [← h]
    abel
  · rw [K_mul_E, hp]
    simp [zpow_neg]
  · rw [K_mul_E, map_neg, hp]
    simp
  · rw [affineComponent]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one]
      module

variable (k q) in
/-- The elements `K_μ` on the evaluation representation. -/
noncomputable def evalK (μ : Fin 2 →₀ ℤ) : Matrix (Fin 2) (Fin 2) k :=
  !![((q ^ (μ 0 - μ 1) : kˣ) : k), 0; 0, ((q ^ (μ 1 - μ 0) : kˣ) : k)]

/-- The evaluation representation of the quantum group of type `A₁⁽¹⁾` on pairs: `E_0` and `F_1`
act by one elementary matrix, `E_1` and `F_0` by the other. -/
theorem exists_evalRep (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    ∃ ρ : Uq k q (RootDatum.rootLattice affineA1) →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      ρ (E k q _ 0) = !![0, 1; 0, 0] ∧ ρ (E k q _ 1) = !![0, 0; 1, 0] ∧
      ρ (F k q _ 0) = !![0, 0; 1, 0] ∧ ρ (F k q _ 1) = !![0, 1; 0, 0] ∧
      ∀ μ, ρ (K k q _ μ) = evalK k q μ := by
  let fE : Fin 2 → Matrix (Fin 2) (Fin 2) k := ![!![0, 1; 0, 0], !![0, 0; 1, 0]]
  let fF : Fin 2 → Matrix (Fin 2) (Fin 2) k := ![!![0, 0; 1, 0], !![0, 1; 0, 0]]
  have hp : ∀ (i : Fin 2) (μ : Fin 2 →₀ ℤ), (RootDatum.rootLattice affineA1).pairing i μ =
      ![2 * (μ 0 - μ 1), 2 * (μ 1 - μ 0)] i := by
    intro i μ
    have h0 : affineA1.cartan = !![2, -2; -2, 2] := rfl
    have hd : ∀ l, affineA1.d l = 1 := fun _ => rfl
    rw [RootDatum.rootLattice, LatticeDatum.pairing_mk, Finsupp.liftAddHom_apply,
      Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, h0, hd, hd]
    fin_cases i <;> simp <;> ring
  have hK0 : evalK k q 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalK]
  have hKK : ∀ μ ν, evalK k q μ * evalK k q ν = evalK k q (μ + ν) := by
    intro μ ν
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evalK, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · rw [← zpow_add₀ q.ne_zero]
        congr 1
        ring
  have hKE : ∀ μ i, evalK k q μ * fE i =
      ((q ^ (RootDatum.rootLattice affineA1).pairing i μ : kˣ) : k) • (fE i * evalK k q μ) := by
    intro μ i
    rw [hp]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [evalK, fE, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · rw [← zpow_add₀ q.ne_zero]
        congr 1
        ring
  have hKF : ∀ μ i, evalK k q μ * fF i =
      ((q ^ (-(RootDatum.rootLattice affineA1).pairing i μ) : kˣ) : k) • (fF i * evalK k q μ) := by
    intro μ i
    rw [hp]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [evalK, fF, Matrix.mul_apply, Fin.sum_univ_two] <;>
      · rw [← zpow_neg, ← zpow_add₀ q.ne_zero]
        congr 1
        ring
  have hEF : ∀ i, fE i * fF i - fF i * fE i =
      (((q ^ affineA1.d i : kˣ) : k) - ((q ^ affineA1.d i)⁻¹ : kˣ))⁻¹ •
        (evalK k q ((RootDatum.rootLattice affineA1).root i) -
          evalK k q (-(RootDatum.rootLattice affineA1).root i)) := by
    intro i
    have hd : ∀ l, affineA1.d l = 1 := fun _ => rfl
    rw [hd, pow_one, Units.val_inv_eq_inv_val]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [evalK, fE, fF, hq] <;>
      · rw [← neg_sub (q : k), mul_neg, inv_mul_cancel₀ hq]
  have hEF' : ∀ i j, i ≠ j → fE i * fF j = fF j * fE i := by
    intro i j hij
    ext a b
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals fin_cases a <;> fin_cases b <;> simp [fE, fF, Matrix.mul_apply, Fin.sum_univ_two]
  have hS : ∀ (f : Fin 2 → Matrix (Fin 2) (Fin 2) k), f 0 * f 0 = 0 → f 1 * f 1 = 0 →
      ∀ i j, i ≠ j → qSerre k (q ^ affineA1.d i) (affineA1.serreExp i j) (f i) (f j) = 0 := by
    intro f h0 h1 i j hij
    have h2 : affineA1.serreExp i j = 3 := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl
    have hf : f i * f i = 0 := by
      fin_cases i
      exacts [h0, h1]
    rw [h2, qSerre]
    refine Finset.sum_eq_zero fun l hl => ?_
    have h3 : f i ^ (3 - l) * f j * f i ^ l = 0 := by
      have hl := Finset.mem_range.1 hl
      interval_cases l <;> simp [pow_succ, hf]
    rw [h3, smul_zero]
  have hsq : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 1; 0, 0] = 0 ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k) * !![0, 0; 1, 0] = 0 := by
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  exact ⟨lift fE fF (evalK k q) hK0 hKK hKE hKF hEF hEF' (hS fE hsq.1 hsq.2) (hS fF hsq.2 hsq.1),
    lift_E .., lift_E .., lift_F .., lift_F .., fun μ => lift_K ..⟩

/-- The entries of the elements of Lusztig's integral form on the evaluation representation are
Laurent polynomials. -/
theorem evalRep_apply_mem {ρ : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice affineA1) →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ)}
    (hE0 : ρ (E _ _ _ 0) = !![0, 1; 0, 0]) (hE1 : ρ (E _ _ _ 1) = !![0, 0; 1, 0])
    (hF0 : ρ (F _ _ _ 0) = !![0, 0; 1, 0]) (hF1 : ρ (F _ _ _ 1) = !![0, 1; 0, 0])
    (hK : ∀ μ, ρ (K _ _ _ μ) = evalK _ (genericParameter ℚ) μ)
    {u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice affineA1)}
    (hu : u ∈ lusztigForm ℤ ℚ (RootDatum.rootLattice affineA1)) (a b : Fin 2) :
    ρ u a b ∈ laurentSubalgebra ℤ ℚ := by
  have hdiv : ∀ (v : (RatFunc ℚ)ˣ) (z : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice affineA1)), ρ z = !![0, 1; 0, 0] ∨ ρ z = !![0, 0; 1, 0] →
      ∀ (n : ℕ) (a b : Fin 2), ρ (dividedPowerB v z n) a b ∈ laurentSubalgebra ℤ ℚ := by
    intro v z hz n a b
    have hz2 : ρ z * ρ z = 0 := by
      rcases hz with h | h <;> rw [h] <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
    rcases n with _ | _ | n
    · rw [dividedPower_zero, map_one, Matrix.one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    · rw [zero_add, dividedPower_one]
      rcases hz with h | h <;> rw [h] <;> fin_cases a <;> fin_cases b <;>
        first | exact zero_mem _ | exact one_mem _
    · have h0 : ρ (dividedPowerB v z (n + 1 + 1)) = 0 := by
        rw [dividedPowerB, map_smul, map_pow, pow_succ, pow_succ, mul_assoc, hz2, mul_zero,
          smul_zero]
      rw [h0]
      exact zero_mem _
  induction hu using Algebra.adjoin_induction generalizing a b with
  | mem x hx =>
    obtain (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩ := hx
    · refine hdiv _ _ ?_ n a b
      fin_cases i
      exacts [Or.inl hE0, Or.inr hE1]
    · refine hdiv _ _ ?_ n a b
      fin_cases i
      exacts [Or.inr hF0, Or.inl hF1]
    · rw [hK]
      fin_cases a <;> fin_cases b <;>
        first | exact zero_mem _ | exact zpow_mem_adjoin_unit _ _
  | algebraMap r =>
    have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice affineA1)
    have h0 : ρ (algebraMap (laurentSubalgebra ℤ ℚ) _ r) = r.1 • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, ← algebraMap_smul (RatFunc ℚ) r, map_smul, map_one]
      rfl
    have h1 : r.1 * (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) a b ∈ laurentSubalgebra ℤ ℚ :=
      mul_mem r.2 (by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
    exact (congrFun (congrFun h0 a) b).symm ▸ h1
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem (hx a b) (hy a b)
  | mul x y _ _ hx hy =>
    rw [map_mul, Matrix.mul_apply]
    exact sum_mem fun c _ => mul_mem (hx a c) (hy c b)

/-- A Laurent polynomial `d` that clears the denominators of the component of degree `α₀ + α₁` of the
quasi-R-matrix of type `A₁⁽¹⁾` over `ℚ(X)` satisfies `(X + X⁻¹) r = (X - X⁻¹) d` for some Laurent
polynomial `r`. -/
theorem exists_mul_eq_of_smul_affineComponent {n : ℕ}
    (x y : Fin n → lusztigForm ℤ ℚ (RootDatum.rootLattice affineA1)) (d : laurentSubalgebra ℤ ℚ)
    (hxy : (d : RatFunc ℚ) • affineComponent (RatFunc ℚ) (genericParameter ℚ) =
      ∑ s, (x s).1 ⊗ₜ[RatFunc ℚ] (y s).1) :
    ∃ r : laurentSubalgebra ℤ ℚ, ((RestrictedUq.parameterUnit : laurentSubalgebra ℤ ℚ) +
        (RestrictedUq.parameterUnit⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ)) * r =
      ((RestrictedUq.parameterUnit : laurentSubalgebra ℤ ℚ) -
        (RestrictedUq.parameterUnit⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ)) * d := by
  rw [affineComponent] at hxy
  obtain ⟨hX, hX'⟩ := sub_inv_ne_zero_and_add_inv_ne_zero (k := RatFunc ℚ) genericParameter_pow_ne_one
  obtain ⟨ρ, hE0, hE1, hF0, hF1, hK⟩ := exists_evalRep hX
  let φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice affineA1) →ₗ[RatFunc ℚ]
      RatFunc ℚ := LinearMap.proj 0 ∘ₗ LinearMap.proj 0 ∘ₗ
        (Matrix.ofLinearEquiv (RatFunc ℚ)).symm.toLinearMap ∘ₗ ρ.toLinearMap
  have hφ : ∀ u, φ u = ρ u 0 0 := fun _ => rfl
  have h1 := congrArg (TensorProduct.lift ((LinearMap.mul (RatFunc ℚ) (RatFunc ℚ)).compl₁₂ φ φ)) hxy
  simp only [map_smul, map_sub, map_add, map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', hφ, map_mul, hE0, hE1, hF0, hF1] at h1
  refine ⟨-⟨∑ s, ρ (x s).1 0 0 * ρ (y s).1 0 0, sum_mem fun s _ => mul_mem
    (evalRep_apply_mem hE0 hE1 hF0 hF1 hK (x s).2 0 0)
      (evalRep_apply_mem hE0 hE1 hF0 hF1 hK (y s).2 0 0)⟩, Subtype.ext ?_⟩
  have h2 : (((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) +
      ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹) *
        -∑ s, ρ (x s).1 0 0 * ρ (y s).1 0 0 =
      (((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹) * d := by
    have h3 (a b c : RatFunc ℚ) (hb : b ≠ 0) : b * (c * (a / b)) = a * c := by field_simp
    rw [← h1, ← h3 _ _ (d : RatFunc ℚ) hX']
    simp
  exact h2

end FurtherNotions.QuasiRFamily

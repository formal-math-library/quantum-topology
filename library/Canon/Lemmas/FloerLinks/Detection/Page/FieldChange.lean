/-
The vertices of a cube model modulo one variable over an extension of the rationals.
-/
import Canon.Lemmas.FloerLinks.Detection.Page.Vertices
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.Exact
import Canon.Lemmas.FloerLinks.Detection.UnrolledDouble
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# A change of field for the vertices of a cube model

A linear map on vectors of rational polynomials extends linearly to an extension `K` of the
rationals, and linear forms on `K`, taken coefficientwise, separate its values and commute with
matrices of rational polynomials.  So the maps of the vertices to the reduced chains keep their
properties over `K`.

## Main results

* `FloerLinks.Detection.exists_vertexPage_field`: the maps over `K`.
-/

namespace FloerLinks.Detection

open MvPolynomial KhovanovB Diagram Matrix Dowlin Function

variable {K : Type} [Field K] [CharZero K] {τ : Type}

/-- A linear form on the field, taken on every coefficient. -/
noncomputable def coeffPart (π : K →ₗ[ℚ] ℚ) : MvPolynomial τ K →ₗ[ℚ] MvPolynomial τ ℚ :=
  (basisMonomials τ ℚ).repr.symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap π ∘ₗ
    (basisMonomials τ K).repr.toLinearMap.restrictScalars ℚ

/-- The coefficients of `coeffPart`. -/
theorem coeff_coeffPart (π : K →ₗ[ℚ] ℚ) (P : MvPolynomial τ K) (e : τ →₀ ℕ) :
    coeff e (coeffPart π P) = π (coeff e P) := by
  have hQ : ∀ (F : (τ →₀ ℕ) →₀ ℚ), coeff e ((basisMonomials τ ℚ).repr.symm F) = F e := fun F => by
    obtain ⟨q, rfl⟩ := (basisMonomials τ ℚ).repr.surjective F
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact hQ _

/-- A form commutes with rational polynomials. -/
theorem coeffPart_map_mul (π : K →ₗ[ℚ] ℚ) (q : MvPolynomial τ ℚ) (P : MvPolynomial τ K) :
    coeffPart π (MvPolynomial.map (algebraMap ℚ K) q * P) = q * coeffPart π P := by
  classical
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_coeffPart, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffPart, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- A form on a monomial. -/
theorem coeffPart_monomial (π : K →ₗ[ℚ] ℚ) (e : τ →₀ ℕ) (x : K) :
    coeffPart π (monomial e x) = monomial e (π x) := by
  classical
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_coeffPart, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

/-- A form on the image of a rational polynomial. -/
theorem coeffPart_map (π : K →ₗ[ℚ] ℚ) (q : MvPolynomial τ ℚ) :
    coeffPart π (MvPolynomial.map (algebraMap ℚ K) q) = π 1 • q := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [coeff_coeffPart, coeff_map, coeff_smul, Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- A form commutes with matrices of rational polynomials. -/
theorem coeffPart_comp_vecMul {α β : Type} [Fintype α] (π : K →ₗ[ℚ] ℚ)
    (v : α → MvPolynomial τ K) (B : Matrix α β (MvPolynomial τ ℚ)) :
    coeffPart π ∘ (v ᵥ* B.map (MvPolynomial.map (algebraMap ℚ K))) = (coeffPart π ∘ v) ᵥ* B := by
  funext y
  simp only [Function.comp_apply, vecMul, dotProduct, map_sum, Matrix.map_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, coeffPart_map_mul, mul_comm]

/-- Forms separate the elements of the field. -/
theorem eq_of_forall_form {x y : K} (h : ∀ π : K →ₗ[ℚ] ℚ, π x = π y) : x = y :=
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun π => by
    rw [map_sub, h π, sub_self])

/-- **The linear extension to the field** of a map on vectors of rational polynomials, the forms
commuting with it. -/
theorem exists_extension {α ρ : Type} [Fintype α]
    (f : (α → MvPolynomial τ ℚ) →ₗ[ℚ] (ρ → ℚ)) :
    ∃ F : (α → MvPolynomial τ K) →ₗ[K] (ρ → K),
      ∀ (π : K →ₗ[ℚ] ℚ) v, π ∘ F v = f (coeffPart π ∘ v) := by
  classical
  let b := Pi.basis fun _ : α => basisMonomials τ K
  let F := b.constr K fun p : Σ _ : α, τ →₀ ℕ =>
    algebraMap ℚ K ∘ f (Pi.single p.1 (monomial p.2 1))
  refine ⟨F, fun π v => ?_⟩
  let L₁ : (α → MvPolynomial τ K) →ₗ[ℚ] (ρ → ℚ) := π.compLeft ρ ∘ₗ F.restrictScalars ℚ
  let L₂ : (α → MvPolynomial τ K) →ₗ[ℚ] (ρ → ℚ) := f ∘ₗ (coeffPart π).compLeft α
  suffices h : L₁ = L₂ from LinearMap.congr_fun h v
  refine LinearMap.pi_ext fun y P => ?_
  induction P using MvPolynomial.induction_on' with
  | monomial e x =>
    have hbasis : (Pi.single y (monomial e x) : α → MvPolynomial τ K) = x • b ⟨y, e⟩ := by
      rw [Pi.basis_apply, ← Pi.single_smul', coe_basisMonomials, smul_monomial, smul_eq_mul,
        mul_one]
    have hsingle : coeffPart π ∘ (Pi.single y (monomial e x) : α → MvPolynomial τ K) =
        π x • (Pi.single y (monomial e 1) : α → MvPolynomial τ ℚ) := by
      funext z
      rcases eq_or_ne z y with rfl | hz
      · simp [coeffPart_monomial, smul_monomial]
      · simp [hz]
    show π ∘ F (Pi.single y (monomial e x)) =
      f (coeffPart π ∘ (Pi.single y (monomial e x) : α → MvPolynomial τ K))
    rw [hsingle, hbasis, map_smul, map_smul, Module.Basis.constr_basis]
    funext z
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm x, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add P Q hP hQ => rw [Pi.single_add, map_add, map_add, hP, hQ]

/-- **The maps of the vertices over the field.** -/
theorem exists_vertexPage_field {D : PD} {ι σ : Type} [Fintype ι] [Fintype σ]
    (M : CubeModel D ι σ) {c j : ι} (hj : j ≠ c) {a b : D.Edge}
    (ha : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X c) = MvPolynomial.C u * X a)
    {e : ℚ} (hb : M.arcs (X j) = MvPolynomial.C e * X b)
    {φ : MvPolynomial ι ℚ →+* MvPolynomial {l // l ≠ c} K}
    (hφ : φ = (MvPolynomial.map (algebraMap ℚ K)).comp (dropVar c).toRingHom) :
    ∃ Φ : ∀ s : D.State, ({x // M.vertex x = s} → MvPolynomial {l // l ≠ c} K) →ₗ[K]
        (ReducedState D a → K),
      (∀ s v x, x.1.state ≠ s → Φ s v x = 0) ∧
      (∀ s f, (∀ x, f x ≠ 0 → x.1.state = s) →
        ∃ v, v ᵥ* (M.block s s).map φ = 0 ∧ Φ s v = f) ∧
      (∀ s v, Φ s (v ᵥ* (M.block s s).map φ) = 0) ∧
      (∀ s v, v ᵥ* (M.block s s).map φ = 0 → Φ s v = 0 →
        ∃ w, v = w ᵥ* (M.block s s).map φ) ∧
      (∀ s v, v ᵥ* (M.block s s).map φ = 0 → Φ s v ᵥ* reducedMatrix K a =
        ∑ k, if s k = false then
          Φ (update s k true) (v ᵥ* (M.block s (update s k true)).map φ) else 0) ∧
      ∀ s v, v ᵥ* (M.block s s).map φ = 0 →
        Φ s ((X ⟨j, hj⟩ : MvPolynomial {l // l ≠ c} K) • v) =
          algebraMap ℚ K e • (Φ s v ᵥ* pointMatrix K a b) := by
  classical
  obtain ⟨f, hsupp, hsurj, hkill, hker, hedge, hpoint⟩ := exists_vertexPage M ha hj hb
  choose Φ hΦ using fun s => exists_extension (K := K) (f s)
  let ι' : (MvPolynomial {l // l ≠ c} ℚ) →+* MvPolynomial {l // l ≠ c} K :=
    MvPolynomial.map (algebraMap ℚ K)
  have hblock : ∀ {s t : D.State}, (M.block s t).map φ =
      ((M.block s t).map (dropVar c)).map ι' := fun {s t} => by
    rw [hφ, Matrix.map_map]
    rfl
  have hpart : ∀ (π : K →ₗ[ℚ] ℚ) {s t : D.State}
      (v : {x // M.vertex x = s} → MvPolynomial {l // l ≠ c} K),
      coeffPart π ∘ (v ᵥ* (M.block s t).map φ) =
        (coeffPart π ∘ v) ᵥ* (M.block s t).map (dropVar c) := fun π {s t} v => by
    rw [hblock]
    exact coeffPart_comp_vecMul π v _
  have hcyc : ∀ {s : D.State} {v : {x // M.vertex x = s} → MvPolynomial {l // l ≠ c} K},
      v ᵥ* (M.block s s).map φ = 0 → ∀ π : K →ₗ[ℚ] ℚ,
        (coeffPart π ∘ v) ᵥ* (M.block s s).map (dropVar c) = 0 := fun {s v} hv π => by
    rw [← hpart, hv]
    funext y
    exact map_zero _
  have hsep : ∀ {u w : ReducedState D a → K},
      (∀ π : K →ₗ[ℚ] ℚ, π ∘ u = π ∘ w) → u = w :=
    fun h => funext fun x => eq_of_forall_form fun π => congrFun (h π) x
  refine ⟨Φ, fun s v x hx => eq_of_forall_form fun π => ?_, fun s g hg => ?_,
    fun s v => hsep fun π => ?_, fun s v hv h0 => ?_, fun s v hv => hsep fun π => ?_,
    fun s v hv => hsep fun π => ?_⟩
  · exact (congrFun (hΦ s π v) x).trans ((hsupp s _ x hx).trans (map_zero π).symm)
  · have hone : ∀ x : ReducedState D a, ∃ v,
        v ᵥ* (M.block s s).map (dropVar c) = 0 ∧
          f s v = if x.1.state = s then Pi.single x 1 else 0 := fun x => by
      by_cases hx : x.1.state = s
      · rw [if_pos hx]
        refine hsurj s _ fun y hy => ?_
        obtain rfl : y = x := by_contra fun h => hy (Pi.single_eq_of_ne h _)
        exact hx
      · exact ⟨0, by rw [zero_vecMul], by rw [if_neg hx, map_zero]⟩
    choose v hv hfv using hone
    refine ⟨∑ x, g x • (ι' ∘ v x), ?_, ?_⟩
    · rw [sum_vecMul, Finset.sum_eq_zero]
      intro x _
      rw [smul_vecMul, hblock, ← IsExactMatrix.map_vecMul, hv]
      funext y
      simp
    · rw [map_sum]
      funext z
      rw [Finset.sum_apply]
      have hval : ∀ x, Φ s (g x • (ι' ∘ v x)) z =
          g x * algebraMap ℚ K ((if x.1.state = s then Pi.single x 1 else 0 :
            ReducedState D a → ℚ) z) := fun x => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine eq_of_forall_form fun π => ?_
        refine (congrFun (hΦ s π _) z).trans ?_
        rw [show coeffPart π ∘ (ι' ∘ v x) = π 1 • v x from
            funext fun y => coeffPart_map π (v x y), map_smul, hfv, Pi.smul_apply, smul_eq_mul,
          Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun x _ => hval x, Fintype.sum_eq_single z fun x hx => by
        split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hx)]]
      by_cases hz : z.1.state = s
      · simp [hz]
      · simp [hz, of_not_not fun h => hz (hg z h)]
  · rw [hΦ, hpart, hkill]
    funext x
    exact (map_zero π).symm
  · let β := Module.Basis.ofVectorSpace ℚ K
    let J := Finset.univ.biUnion fun y => (v y).support.biUnion fun d =>
      (β.repr (coeff d (v y))).support
    have hz : ∀ π : K →ₗ[ℚ] ℚ, f s (coeffPart π ∘ v) = 0 := fun π => by
      rw [← hΦ, h0]
      funext x
      exact map_zero π
    choose w hw using fun k => hker s _ (hcyc hv (β.coord k)) (hz (β.coord k))
    refine ⟨∑ k ∈ J, (β k : K) • (ι' ∘ w k), ?_⟩
    rw [sum_vecMul]
    funext y
    rw [Finset.sum_apply]
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_sum]
    have hterm : ∀ k, coeff d ((((β k : K) • (ι' ∘ w k)) ᵥ* (M.block s s).map φ) y) =
        β k * algebraMap ℚ K (β.repr (coeff d (v y)) k) := fun k => by
      rw [smul_vecMul, hblock, ← IsExactMatrix.map_vecMul, ← hw k, Pi.smul_apply, coeff_smul,
        smul_eq_mul]
      show β k * coeff d (MvPolynomial.map _ (coeffPart (β.coord k) (v y))) = _
      rw [coeff_map, coeff_coeffPart]
      rfl
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    conv_lhs => rw [← β.linearCombination_repr (coeff d (v y))]
    rw [Finsupp.linearCombination_apply]
    have hJ : (β.repr (coeff d (v y))).support ⊆ J := fun k hk => by
      refine Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨d, ?_, hk⟩⟩
      rw [mem_support_iff]
      intro h
      rw [h, map_zero] at hk
      simp at hk
    rw [Finsupp.sum_of_support_subset _ hJ (fun k r => r • β k) fun k _ => zero_smul ℚ _]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def, mul_comm]
  · rw [(linearForm_vecMul π (b := b) (Φ s v)).1, hΦ, hedge s _ (hcyc hv π)]
    funext x
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · exact ((congrFun (hΦ _ π _) x).trans (by rw [hpart])).symm
    · exact (map_zero π).symm
  · have hsmul : π ∘ (algebraMap ℚ K e • (Φ s v ᵥ* pointMatrix K a b)) =
        e • (π ∘ (Φ s v ᵥ* pointMatrix K a b)) := funext fun x => by
      show π (algebraMap ℚ K e * _) = e * π _
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    rw [hsmul, (linearForm_vecMul π (b := b) (Φ s v)).2, hΦ, hΦ,
      ← hpoint s _ (hcyc hv π)]
    congr 1
    funext y
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← MvPolynomial.map_X (algebraMap ℚ K), coeffPart_map_mul]

end FloerLinks.Detection

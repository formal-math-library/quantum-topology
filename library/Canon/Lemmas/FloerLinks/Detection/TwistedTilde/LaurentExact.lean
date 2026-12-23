/-
Exact matrices over Laurent series from acyclic deformed series.
-/
import Canon.Lemmas.FloerLinks.Detection.Degeneration.SeriesAcyclic
import Canon.Lemmas.FloerLinks.Detection.TwistedTilde.Exact
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.LaurentSeries

/-!
# Exact matrices over Laurent series

If the scaled deformation of a polynomial matrix is acyclic on series modulo an element `u`, then
the matrix evaluated at the parameter `s ε ^ 2` is exact over the Laurent series in `ε` with
coefficients reduced modulo `u`.  An exact matrix of square zero over Laurent series in polynomials
stays exact when all variables are set to zero.

## Main results

* `FloerLinks.Detection.laurentMap`: a change of coefficients of Laurent series.
* `FloerLinks.Detection.isExactMatrix_eval_of_series`: from series to Laurent series.
* `FloerLinks.Detection.IsExactMatrix.map_constantCoeff`: all variables to zero.
-/

open Matrix

namespace FloerLinks.Detection

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The change of coefficients of Laurent series along a map of rings. -/
def laurentMap (φ : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map φ
  map_one' := by ext n; by_cases h : n = 0 <;> simp [h, HahnSeries.coeff_one]
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

/-- The change of coefficients acts on every coefficient. -/
@[simp]
theorem coeff_laurentMap (φ : R →+* S) (x : LaurentSeries R) (n : ℤ) :
    (laurentMap φ x).coeff n = φ (x.coeff n) :=
  rfl

/-- Coefficients along an onto map give an onto map. -/
theorem laurentMap_surjective {φ : R →+* S} (hφ : Function.Surjective φ) :
    Function.Surjective (laurentMap φ) := by
  classical
  intro y
  choose g hg using hφ
  refine ⟨⟨fun n => if y.coeff n = 0 then 0 else g (y.coeff n),
    y.isPWO_support.mono fun n hn h => hn (if_pos h)⟩, ?_⟩
  ext n
  by_cases h : y.coeff n = 0 <;> simp [h, hg]

variable {u : R} {φ : R →+* S}

/-- The constant series of a regular element is regular. -/
theorem C_mul_eq_zero (hu : ∀ a, u * a = 0 → a = 0) (x : LaurentSeries R)
    (hx : HahnSeries.C u * x = 0) : x = 0 := by
  ext n
  refine hu _ ?_
  simpa [HahnSeries.C_mul_eq_smul] using congrArg (fun y => y.coeff n) hx

/-- Series with coefficients multiples of `u` are multiples of the constant series. -/
theorem laurentMap_eq_zero_iff (hker : ∀ a, φ a = 0 ↔ u ∣ a) (x : LaurentSeries R) :
    laurentMap φ x = 0 ↔ HahnSeries.C u ∣ x := by
  classical
  constructor
  · intro h
    have hd : ∀ n, u ∣ x.coeff n := fun n => (hker _).1 (by
      simpa using congrArg (fun y => y.coeff n) h)
    choose z hz using hd
    refine ⟨⟨fun n => if x.coeff n = 0 then 0 else z n,
      x.isPWO_support.mono fun n hn h => hn (if_pos h)⟩, ?_⟩
    ext n
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hx : x.coeff n = 0 <;> simp [hx, ← hz n]
  · rintro ⟨z, rfl⟩
    ext n
    simp [(hker u).2 dvd_rfl]

variable {σ : Type*} [Fintype σ]

/-- One coefficient of the product with a polynomial matrix evaluated at `ε ^ 2` times a
constant. -/
theorem coeff_vecMul_eval (ψ : R →+* S) (N : Matrix σ σ (Polynomial R)) (s : R) {M : ℕ}
    (hM : ∀ i j, (N i j).natDegree < M) (z : σ → LaurentSeries S) (j : σ) (n : ℤ) :
    ((z ᵥ* N.map (Polynomial.eval₂RingHom ((HahnSeries.C : S →+* LaurentSeries S).comp ψ)
      (HahnSeries.single 2 (ψ s)))) j).coeff n =
    ∑ p ∈ Finset.range M, ∑ i, ψ (s ^ p * (N i j).coeff p) * (z i).coeff (n - 2 * p) := by
  rw [Finset.sum_comm]
  simp only [vecMul, dotProduct, HahnSeries.coeff_sum, Matrix.map_apply,
    Polynomial.coe_eval₂RingHom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_eq_sum_range' _ (hM i j), Finset.mul_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [RingHom.comp_apply, HahnSeries.C_apply, HahnSeries.single_pow,
    HahnSeries.single_mul_single, zero_add, mul_comm, HahnSeries.coeff_single_mul,
    nsmul_eq_mul, map_mul, map_pow, mul_comm (ψ _) (ψ s ^ p), mul_comm (p : ℤ)]

/-- **From series to Laurent series**: if the scaled deformation of a polynomial matrix turns
cycles modulo `u` into boundaries modulo `u` on series that vanish below some index, the matrix
at the parameter `s ε ^ 2` is exact over the Laurent series modulo `u`. -/
theorem isExactMatrix_eval_of_series {ψ : R →+* S} (hψ : Function.Surjective ψ)
    (hker : ∀ a, ψ a = 0 ↔ u ∣ a) (N : Matrix σ σ (Polynomial R)) (s : R) {M : ℕ}
    (hM : ∀ i j, (N i j).natDegree < M)
    (h : ∀ (x : ℤ → σ → R) (N₀ : ℤ), (∀ n < N₀, x n = 0) →
      (∀ n, ∃ z, seriesMap (fun p => (N.map fun q => q.coeff p).vecMulLinear) s M x n = u • z) →
      ∃ (y : ℤ → σ → R) (N' : ℤ), (∀ n < N', y n = 0) ∧ ∀ n, ∃ z,
        x n - seriesMap (fun p => (N.map fun q => q.coeff p).vecMulLinear) s M y n = u • z) :
    IsExactMatrix (N.map (Polynomial.eval₂RingHom ((HahnSeries.C : S →+* LaurentSeries S).comp ψ)
      (HahnSeries.single 2 (ψ s)))) := by
  classical
  intro v hv
  have hseries : ∀ (x : ℤ → σ → R) (z : σ → LaurentSeries S) (d : ℤ),
      (∀ m i, (z i).coeff m = ψ (x (m + d) i)) → ∀ n j,
      ψ (seriesMap (fun p => (N.map fun q => q.coeff p).vecMulLinear) s M x n j) =
        ((z ᵥ* N.map (Polynomial.eval₂RingHom ((HahnSeries.C : S →+* LaurentSeries S).comp ψ)
          (HahnSeries.single 2 (ψ s)))) j).coeff (n + 1 - d) := fun x z d hz n j => by
    rw [coeff_vecMul_eval ψ N s hM, seriesMap_apply, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, Matrix.vecMulLinear_apply, vecMul, dotProduct, smul_eq_mul, map_mul,
      map_sum, Finset.mul_sum, hz, Matrix.map_apply,
      show n + 1 - d - 2 * (p : ℤ) + d = n + 1 - 2 * p by ring]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- a lift of the cycle
  choose g hg using hψ
  let x : ℤ → σ → R := fun n i => if (v i).coeff n = 0 then 0 else g ((v i).coeff n)
  have hx : ∀ n i, ψ (x n i) = (v i).coeff n := fun n i => by
    by_cases hc : (v i).coeff n = 0 <;> simp [x, hc, hg]
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ i, ∀ n < b, (v i).coeff n = 0 := by
    refine ⟨-∑ i, |(v i).order|, fun i n hn => ?_⟩
    refine HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn ?_)
    have h₁ := Finset.single_le_sum (f := fun i => |(v i).order|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    exact le_trans (neg_le_neg h₁) (neg_abs_le _)
  obtain ⟨y, N', hy, hyx⟩ := h x b (fun n hn => funext fun i => if_pos (hb i n hn)) fun n => by
    have hd : ∀ j, u ∣ seriesMap (fun p => (N.map fun q => q.coeff p).vecMulLinear) s M x n j :=
      fun j => (hker _).1 (by
        rw [hseries x v 0 (fun m i => by rw [add_zero, hx]) n j, hv]
        rfl)
    choose z hz using hd
    exact ⟨z, funext hz⟩
  let w : σ → LaurentSeries S := fun i => HahnSeries.ofSuppBddBelow (fun m => ψ (y (m + 1) i))
    ⟨N' - 1, fun m hm => by
      by_contra hlt
      refine hm ?_
      show ψ (y (m + 1) i) = 0
      rw [hy _ (by omega), Pi.zero_apply, map_zero]⟩
  refine ⟨w, funext fun j => HahnSeries.ext (funext fun n => ?_)⟩
  obtain ⟨z, hz⟩ := hyx n
  have h₁ := congrArg ψ (congrFun hz j)
  rw [Pi.sub_apply, map_sub, hseries y w 1 (fun m i => rfl) n j, hx, Pi.smul_apply, smul_eq_mul,
    map_mul, (hker u).2 dvd_rfl, zero_mul, sub_eq_zero, add_sub_cancel_right] at h₁
  exact h₁.symm

/-- The substitution of zero for the variable `none` is onto, with kernel its multiples. -/
theorem killNone_surjective_and_ker {K τ : Type*} [CommRing K] :
    Function.Surjective (MvPolynomial.aeval fun o : Option τ =>
        o.elim (0 : MvPolynomial τ K) MvPolynomial.X : MvPolynomial (Option τ) K →ₐ[K] _) ∧
      ∀ P : MvPolynomial (Option τ) K, MvPolynomial.aeval (fun o : Option τ =>
        o.elim (0 : MvPolynomial τ K) MvPolynomial.X) P = 0 ↔ MvPolynomial.X none ∣ P := by
  set f : MvPolynomial (Option τ) K →ₐ[K] MvPolynomial τ K :=
    MvPolynomial.aeval fun o => o.elim 0 MvPolynomial.X with hf
  have hcoeff : ∀ P, f P = (MvPolynomial.optionEquivLeft K τ P).coeff 0 := fun P => by
    have h : f = ((Polynomial.aeval (0 : MvPolynomial τ K)).restrictScalars K).comp
        (MvPolynomial.optionEquivLeft K τ).toAlgHom := by
      refine MvPolynomial.algHom_ext fun o => ?_
      rcases o with _ | i <;>
        simp [f, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
    rw [h]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  constructor
  · intro Q
    refine ⟨MvPolynomial.rename some Q, ?_⟩
    rw [hf, MvPolynomial.aeval_rename]
    exact MvPolynomial.aeval_X_left_apply Q
  · intro P
    rw [hcoeff, ← Polynomial.X_dvd_iff, ← map_dvd_iff (MvPolynomial.optionEquivLeft K τ),
      MvPolynomial.optionEquivLeft_X_none]

/-- An isomorphism of rings keeps exactness. -/
theorem IsExactMatrix.map_of_bijective {R S : Type*} [CommRing R] [CommRing S] {P : Matrix σ σ R}
    (hP : IsExactMatrix P) (φ : R →+* S) (hφ : Function.Bijective φ) :
    IsExactMatrix (P.map φ) := by
  intro x hx
  obtain ⟨x', rfl⟩ : ∃ x' : σ → R, φ ∘ x' = x :=
    ⟨fun i => (hφ.2 (x i)).choose, funext fun i => (hφ.2 (x i)).choose_spec⟩
  rw [← IsExactMatrix.map_vecMul] at hx
  obtain ⟨y, hy⟩ := hP x' (funext fun i => hφ.1 ((congrFun hx i).trans (map_zero φ).symm))
  exact ⟨φ ∘ y, by rw [← IsExactMatrix.map_vecMul, hy]⟩

/-- Coefficients along an injective map give an injective map. -/
theorem laurentMap_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (laurentMap φ) := fun x y h => HahnSeries.ext (funext fun n =>
  hφ (by simpa using congrArg (fun z => z.coeff n) h))

/-- Changes of coefficients compose. -/
theorem laurentMap_laurentMap {T : Type*} [CommRing T] (φ : R →+* S) (φ' : S →+* T)
    (x : LaurentSeries R) : laurentMap φ' (laurentMap φ x) = laurentMap (φ'.comp φ) x :=
  HahnSeries.ext (funext fun _ => rfl)

/-- **All variables to zero**: an exact matrix of square zero over Laurent series in polynomials
stays exact when every variable is set to zero. -/
theorem IsExactMatrix.map_constantCoeff {K : Type*} [CommRing K] [IsDomain K] {τ : Type}
    [Fintype τ] {P : Matrix σ σ (LaurentSeries (MvPolynomial τ K))} (hP : IsExactMatrix P)
    (hsq : P * P = 0) :
    IsExactMatrix (P.map (laurentMap MvPolynomial.constantCoeff)) := by
  classical
  have key := (Fintype.induction_empty_option
    (P := fun τ _ => ∀ P : Matrix σ σ (LaurentSeries (MvPolynomial τ K)), IsExactMatrix P →
      P * P = 0 → IsExactMatrix (P.map (laurentMap MvPolynomial.constantCoeff)))
    ?hE ?h0 ?hS τ)
  · exact key P hP hsq
  · intro α β _ e ih P hP hsq
    let f : MvPolynomial β K →+* MvPolynomial α K :=
      (MvPolynomial.renameEquiv K e.symm).toRingEquiv.toRingHom
    have hf : Function.Bijective f := (MvPolynomial.renameEquiv K e.symm).bijective
    have hb : Function.Bijective (laurentMap f) :=
      ⟨laurentMap_injective hf.1, laurentMap_surjective hf.2⟩
    have hc : (MvPolynomial.constantCoeff : MvPolynomial α K →+* K).comp f =
        MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun r => by simp [f]) fun i => by simp [f]
    have h := ih (P.map (laurentMap f)) (hP.map_of_bijective _ hb) (by
      rw [← Matrix.map_mul, hsq, Matrix.map_zero _ (map_zero _)])
    rwa [Matrix.map_map, show (laurentMap (MvPolynomial.constantCoeff (σ := α) (R := K))) ∘
      (laurentMap f) = laurentMap MvPolynomial.constantCoeff from funext fun x => by
        rw [Function.comp_apply, laurentMap_laurentMap, hc]] at h
  · intro P hP _
    exact hP.map_of_bijective _
      ⟨laurentMap_injective (fun a b h => by
          rw [MvPolynomial.eq_C_of_isEmpty a, MvPolynomial.eq_C_of_isEmpty b]
          exact congrArg MvPolynomial.C h),
        laurentMap_surjective fun a => ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ a⟩⟩
  · intro τ' _ ih P hP hsq
    obtain ⟨hsurj, hker⟩ := killNone_surjective_and_ker (K := K) (τ := τ')
    set f : MvPolynomial (Option τ') K →ₐ[K] MvPolynomial τ' K :=
      MvPolynomial.aeval fun o => o.elim 0 MvPolynomial.X with hf
    have hX : ∀ a : MvPolynomial (Option τ') K, MvPolynomial.X none * a = 0 → a = 0 :=
      fun a ha => (mul_eq_zero.1 ha).resolve_left (MvPolynomial.X_ne_zero none)
    have h₁ := hP.map_of_regular hsq (laurentMap f.toRingHom) (laurentMap_surjective hsurj)
      (C_mul_eq_zero hX) (laurentMap_eq_zero_iff hker)
    have hc : (MvPolynomial.constantCoeff : MvPolynomial τ' K →+* K).comp f.toRingHom =
        MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun r => by simp [f]) fun o => by cases o <;> simp [f]
    have h := ih (P.map (laurentMap f.toRingHom)) h₁ (by
      rw [← Matrix.map_mul, hsq, Matrix.map_zero _ (map_zero _)])
    rwa [Matrix.map_map, show (laurentMap (MvPolynomial.constantCoeff (σ := τ') (R := K))) ∘
      (laurentMap f.toRingHom) = laurentMap MvPolynomial.constantCoeff from funext fun x => by
        rw [Function.comp_apply, laurentMap_laurentMap, hc]] at h

end FloerLinks.Detection

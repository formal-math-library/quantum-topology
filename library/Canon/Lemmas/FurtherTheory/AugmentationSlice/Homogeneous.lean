/-
The augmentation polynomial of a knot is homogeneous and restricts to the slices `V = 1`, `U = 1`.
-/
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Variety
import Canon.Lemmas.FurtherTheory.LinkAugmentation.TwoVariables

/-!
# The augmentation polynomial is homogeneous

Whether the DGA of a knot has an augmentation at `(λ, μ, U, V)` depends on `λ V`, `μ V` and `U V`
alone. Hence the augmentation polynomial `A` is homogeneous for the weights `1`, `1`, `1`, `-1`, and
setting one of `U`, `V` to `1` loses nothing:

* `FurtherTheory.isHomogeneousAlongV`: `A` is homogeneous.
* `FurtherTheory.cutsOut_atV`: the polynomial of the slice `V = 1` is `A(λ, μ, Q, 1)`.
* `FurtherTheory.isSlicedAugmentationPolynomial_atU`: the polynomial of the slice `U = 1` is
  `A(λ, μ, 1, Q)`.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial KnotContact LinkAugmentation

section Scaling

variable {σ K : Type*} [Field K]

/-- The scaling of the variables by `c`. -/
def scaleVariables (c : σ → Kˣ) : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K :=
  have h (c : σ → Kˣ) : (aeval fun i => C (c i : K) * X i).comp
      (aeval fun i => C ((c i)⁻¹ : K) * X i) = AlgHom.id K (MvPolynomial σ K) :=
    algHom_ext fun i => by simp [← mul_assoc, ← C_mul]
  AlgEquiv.ofAlgHom (aeval fun i => C (c i : K) * X i) (aeval fun i => C ((c i)⁻¹ : K) * X i) (h c)
    (by simpa using h fun i => (c i)⁻¹)

/-- The values of a polynomial after scaling. -/
theorem aeval_scaleVariables (c : σ → Kˣ) (x : σ → K) (f : MvPolynomial σ K) :
    aeval x (scaleVariables c f) = aeval (fun i => c i * x i) f := by
  change aeval x (aeval _ f) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  simp

/-- The coefficients of a polynomial after scaling. -/
theorem coeff_scaleVariables [Fintype σ] (c : σ → Kˣ) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    coeff m (scaleVariables c f) = (∏ i, (c i : K) ^ m i) * coeff m f := by
  classical
  change coeff m (aeval _ f) = _
  induction f using MvPolynomial.induction_on' with
  | monomial v a =>
    have hv : ∏ i, (X i : MvPolynomial σ K) ^ v i = monomial v 1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
      simp
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← C_pow, ← map_prod, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, coeff_C_mul, coeff_monomial, hv, coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · simp
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]; ring

end Scaling

section Algebra

variable {R : Type*} [CommRing R]

/-- Powers of a variable have no constant factors. -/
theorem C_dvd_of_dvd_X_pow_mul {σ : Type*} {i : σ} {a : ℕ} {d : R} {f : MvPolynomial σ R}
    (h : C d ∣ X i ^ a * f) : C d ∣ f := by
  rw [C_dvd_iff_dvd_coeff] at h ⊢
  intro m
  have := h (Finsupp.single i a + m)
  rwa [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at this

/-- A variable that divides a polynomial occurs in all its monomials. -/
theorem ne_zero_of_X_dvd {σ : Type*} {i : σ} {f : MvPolynomial σ R} (h : X i ∣ f) {m : σ →₀ ℕ}
    (hm : coeff m f ≠ 0) : m i ≠ 0 := by
  classical
  obtain ⟨g, rfl⟩ := h
  exact fun h0 => hm (by rw [coeff_X_mul', if_neg (by simpa using h0)])

/-- If the square of `g` divides `u ^ a * f` for a prime `u`, then `g` is a power of `u` times a
factor whose square divides `f`. -/
theorem exists_sq_dvd [IsDomain R] [UniqueFactorizationMonoid R] {u g f : R} (hu : Prime u)
    (hg : g ≠ 0) {a : ℕ} (h : g * g ∣ u ^ a * f) : ∃ c g', g = u ^ c * g' ∧ g' * g' ∣ f := by
  obtain ⟨g', he, hg'⟩ := (FiniteMultiplicity.of_prime_left hu hg).exists_eq_pow_mul_and_not_dvd
  have hr : IsRelPrime g' (u ^ a) := (hu.irreducible.isRelPrime_iff_not_dvd.2 hg').symm.pow_right
  refine ⟨_, g', he, (hr.mul_left hr).dvd_of_dvd_mul_left (dvd_trans ?_ h)⟩
  rw [he]
  exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)

/-- Setting the last of four variables to one. -/
def atV : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R := aeval ![X 0, X 1, X 2, 1]

/-- Setting the third of four variables to one. -/
def atU : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R := aeval ![X 0, X 1, 1, X 2]

/-- The pull-back along `(λ V, μ V, U V)`. -/
def spread : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R :=
  aeval ![X 0 * X 3, X 1 * X 3, X 2 * X 3]

/-- The pull-back along `(λ Q, μ Q, Q)`. -/
def twist : MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 3) R :=
  aeval ![X 0 * X 2, X 1 * X 2, X 2]

theorem atV_spread (f : MvPolynomial (Fin 3) R) : atV (spread f) = f := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun (?_ : _ = AlgHom.id R _) f
  exact algHom_ext fun i => by fin_cases i <;> simp [atV, spread, Matrix.cons_val_three]

theorem atU_spread (f : MvPolynomial (Fin 3) R) : atU (spread f) = twist f := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ f
  exact algHom_ext fun i => by fin_cases i <;> simp [atU, spread, twist, Matrix.cons_val_three]

theorem spread_X (i : Fin 3) :
    spread (X i : MvPolynomial (Fin 3) R) = X i.castSucc * X 3 := by
  fin_cases i <;> simp [spread]

theorem map_atV {S : Type*} [CommRing S] (φ : R →+* S) (f : MvPolynomial (Fin 4) R) :
    map φ (atV f) = atV (map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [atV]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul]
    fin_cases i <;> simp [atV, Matrix.cons_val_three]

theorem map_atU {S : Type*} [CommRing S] (φ : R →+* S) (f : MvPolynomial (Fin 4) R) :
    map φ (atU f) = atU (map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [atU]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul, map_mul]
    fin_cases i <;> simp [atU, Matrix.cons_val_three]

theorem aeval_atV (x : Fin 3 → R) (f : MvPolynomial (Fin 4) R) :
    aeval x (atV f) = aeval ![x 0, x 1, x 2, 1] f := by
  rw [atV, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

theorem aeval_atU (x : Fin 3 → R) (f : MvPolynomial (Fin 4) R) :
    aeval x (atU f) = aeval ![x 0, x 1, 1, x 2] f := by
  rw [atU, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

/-- The exponents that are left when the third of four variables is set to one. -/
def dropU (m : Fin 4 →₀ ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1, m 3]

theorem atU_monomial (m : Fin 4 →₀ ℕ) (r : R) : atU (monomial m r) = monomial (dropU m) r := by
  rw [atU, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, Fin.prod_univ_three]
  simp [dropU, Matrix.cons_val_three]

/-- The polynomial is homogeneous for the weights `1`, `1`, `1`, `-1` of the variables. -/
def IsHomogeneousAlongV (A : MvPolynomial (Fin 4) R) : Prop :=
  ∀ m ∈ A.support, ∀ m' ∈ A.support, m 0 + m 1 + m 2 + m' 3 = m' 0 + m' 1 + m' 2 + m 3

variable {A : MvPolynomial (Fin 4) R}

/-- A homogeneous polynomial is recovered from its restriction to `V = 1`, up to powers of `V`. -/
theorem IsHomogeneousAlongV.exists_pow_mul_eq (h : IsHomogeneousAlongV A) :
    ∃ a b, X 3 ^ a * A = X 3 ^ b * spread (atV A) := by
  rcases A.support.eq_empty_or_nonempty with h0 | ⟨m', hm'⟩
  · exact ⟨0, 0, by simp [support_eq_empty.1 h0]⟩
  refine ⟨m' 0 + m' 1 + m' 2, m' 3, ?_⟩
  have key : ∀ m ∈ A.support, X 3 ^ (m' 0 + m' 1 + m' 2) * monomial m (coeff m A) =
      X 3 ^ m' 3 * spread (atV (monomial m (coeff m A))) := fun m hm => by
    have e : X 3 ^ (m' 0 + m' 1 + m' 2) * X 3 ^ m 3 =
        (X 3 ^ m' 3 * (X 3 ^ m 0 * X 3 ^ m 1 * X 3 ^ m 2) : MvPolynomial (Fin 4) R) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← h m hm m' hm']
      congr 1
      ring
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
    simp only [atV, spread, map_mul, map_pow, aeval_X, algHom_C, algebraMap_eq]
    simp [Matrix.cons_val_three, mul_pow]
    linear_combination C (coeff m A) * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * e
  conv_lhs => rw [A.as_sum, Finset.mul_sum]
  conv_rhs => rw [A.as_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl key

/-- A homogeneous polynomial keeps its coefficients when `U` is set to one. -/
theorem IsHomogeneousAlongV.coeff_atU (h : IsHomogeneousAlongV A) {m : Fin 4 →₀ ℕ}
    (hm : m ∈ A.support) : coeff (dropU m) (atU A) = coeff m A := by
  conv_lhs => rw [A.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem m hm fun m' hm' hne => ?_, atU_monomial, coeff_monomial,
    if_pos rfl]
  rw [atU_monomial, coeff_monomial, if_neg fun e => hne ?_]
  have e0 := DFunLike.congr_fun e 0
  have e1 := DFunLike.congr_fun e 1
  have e2 := DFunLike.congr_fun e 2
  simp [dropU] at e0 e1 e2
  have := h m hm m' hm'
  ext i
  fin_cases i
  exacts [e0, e1, by simp; omega, e2]

/-- Up to a power of `Q`, each polynomial in `λ`, `μ`, `Q` is one in `λ Q`, `μ Q`, `Q`. -/
theorem exists_twist_eq (f : MvPolynomial (Fin 3) R) : ∃ m g, twist g = X 2 ^ m * f := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨0, C r, by simp [twist]⟩
  | add f f' hf hf' =>
    obtain ⟨m, g, hg⟩ := hf
    obtain ⟨m', g', hg'⟩ := hf'
    refine ⟨m + m', X 2 ^ m' * g + X 2 ^ m * g', ?_⟩
    have h2 : twist (X 2 : MvPolynomial (Fin 3) R) = X 2 := by simp [twist]
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h2, hg, hg']
    ring
  | mul_X f i hf =>
    obtain ⟨m, g, hg⟩ := hf
    fin_cases i
    · exact ⟨m + 1, g * X 0, by rw [map_mul, hg]; simp [twist]; ring⟩
    · exact ⟨m + 1, g * X 1, by rw [map_mul, hg]; simp [twist]; ring⟩
    · exact ⟨m, g * X 2, by rw [map_mul, hg]; simp [twist]; ring⟩

theorem injective_twist {K : Type*} [Field K] [Infinite K] :
    Function.Injective (twist : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K) := fun f g h => by
  refine eq_of_forall_aeval_eq (X_ne_zero 2) fun q hq => ?_
  rw [aeval_X] at hq
  have key : ∀ f : MvPolynomial (Fin 3) K,
      aeval ![q 0 / q 2, q 1 / q 2, q 2] (twist f) = aeval q f := fun f => by
    rw [twist, ← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp [hq]
  rw [← key f, h, key g]

end Algebra

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {A : MvPolynomial (Fin 4) ℤ}

/-- The augmentation set does not change when `λ`, `μ`, `U` are multiplied and `V` is divided by a
number. -/
theorem mem_augmentationSet_scale_iff (hw : IsKnotWord n w) (t : ℂˣ) (p : Fin 4 → ℂ) :
    (fun i => ((![t, t, t, t⁻¹] : Fin 4 → ℂˣ) i : ℂ) * p i) ∈ augmentationSet n w ↔
      p ∈ augmentationSet n w := by
  rw [mem_augmentationSet_iff_sliceAtOne hw, mem_augmentationSet_iff_sliceAtOne hw]
  refine and_congr ?_ ?_
  · simp [Fin.forall_fin_succ]
  · have h (x : ℂ) : (t : ℂ) * x * ((t : ℂ)⁻¹ * p 3) = x * p 3 := by field_simp
    simp [h, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The augmentation polynomial is homogeneous when `λ`, `μ`, `U` have weight one and `V` has weight
minus one. -/
theorem isHomogeneousAlongV (hA : IsAugmentationPolynomial n w A) : IsHomogeneousAlongV A := by
  obtain ⟨hw, -, hs, -, hz⟩ := hA
  set f := map (Int.castRingHom ℂ) A with hf
  let t : ℂˣ := Units.mk0 2 two_ne_zero
  let c : Fin 4 → ℂˣ := ![t, t, t, t⁻¹]
  have hS : (fun p i => (c i : ℂ) * p i) ⁻¹' augmentationSet n w = augmentationSet n w :=
    Set.ext fun p => mem_augmentationSet_scale_iff hw t p
  have hL : Function.Surjective fun (p : Fin 4 → ℂ) i => (c i : ℂ) * p i := fun p =>
    ⟨fun i => ((c i)⁻¹ : ℂˣ) * p i, by simp⟩
  have hP := purePart_preimage (scaleVariables c).toRingEquiv hL
    (fun x f => aeval_scaleVariables c x f) 3 (augmentationSet n w)
  rw [hS, ← hz] at hP
  have hz' : zeroLocus ℂ (Ideal.span {f}) = zeroLocus ℂ (Ideal.span {scaleVariables c f}) := by
    rw [hP]
    ext x
    simp only [zeroLocus_span, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      forall_eq, aeval_scaleVariables]
  have hs' : Squarefree (scaleVariables c f) :=
    (squarefree_map_iff (scaleVariables c).toRingEquiv).2 hs
  obtain ⟨a, -, ha⟩ := PlaneLocus.exists_C_mul_eq_of_zeroLocus_eq hs hs' hz'
  have key : ∀ m ∈ A.support, (2 : ℂ) ^ (m 0 + m 1 + m 2) = a * 2 ^ m 3 := fun m hm => by
    have h := congrArg (coeff m) ha
    have h0 : coeff m f ≠ 0 := by
      rw [hf, coeff_map]
      simpa using mem_support_iff.1 hm
    rw [coeff_scaleVariables, coeff_C_mul] at h
    have h' := mul_right_cancel₀ h0 h
    simp [Fin.prod_univ_four, c, t] at h'
    field_simp at h'
    rw [pow_add, pow_add]
    linear_combination h'
  intro m hm m' hm'
  have e : (2 : ℂ) ^ (m 0 + m 1 + m 2 + m' 3) = 2 ^ (m' 0 + m' 1 + m' 2 + m 3) := by
    rw [pow_add _ _ (m' 3), pow_add _ _ (m 3), key m hm, key m' hm']
    ring
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast e)

theorem isHomogeneousAlongV_map (hA : IsAugmentationPolynomial n w A) :
    IsHomogeneousAlongV (map (Int.castRingHom ℂ) A) := fun m hm m' hm' =>
  isHomogeneousAlongV hA m (support_map_subset _ _ hm) m' (support_map_subset _ _ hm')

/-- The polynomial of the slice `V = 1` is `A(λ, μ, Q, 1)`. -/
theorem cutsOut_atV (hA : IsAugmentationPolynomial n w A) :
    CutsOut (atV A) 2 {p | ![p 0, p 1, p 2, 1] ∈ augmentationSet n w} := by
  obtain ⟨a, b, hab⟩ := (isHomogeneousAlongV hA).exists_pow_mul_eq
  obtain ⟨hw, hd, hs, hX, hz⟩ := (isAugmentationPolynomial_iff_sliceAtOne A).1 hA
  have hX' : ∀ i, ¬ X i ∣ atV A := fun i hi => by
    have h := (map_dvd spread hi).mul_left (X 3 ^ b)
    rw [← hab, spread_X] at h
    refine hX _ ((X_prime.dvd_or_dvd (dvd_of_mul_right_dvd h)).resolve_left fun h => ?_)
    exact Fin.castSucc_ne_last i (X_dvd_X.1 (X_prime.dvd_of_dvd_pow h))
  refine ⟨fun d h => hd d ?_, fun g hg => ?_, hX',
    zeroLocus_eq_purePart_of_forall_ne_zero (by simp)
      (fun i => not_X_dvd_map_of_not_X_dvd (hX' i)) (fun x hx i => ?_) fun p hp => ?_⟩
  · have h := (map_dvd spread h).mul_left (X 3 ^ b)
    rw [← hab] at h
    exact C_dvd_of_dvd_X_pow_mul (by simpa [spread] using h)
  · rw [map_atV] at hg
    obtain ⟨a', b', hab'⟩ := (isHomogeneousAlongV_map hA).exists_pow_mul_eq
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [mul_zero, zero_dvd_iff] at hg
      rw [hg, map_zero, mul_zero] at hab'
      exact hs.ne_zero ((mul_eq_zero.1 hab').resolve_left (pow_ne_zero _ (X_ne_zero 3)))
    have hg' : spread g ≠ 0 := fun h => hg0 (by rw [← atV_spread g, h, map_zero])
    obtain ⟨c, g', he, hsq⟩ := exists_sq_dvd (X_prime (i := 3)) hg' (a := a')
      (f := map (Int.castRingHom ℂ) A) (by
        rw [hab', ← map_mul]
        exact (map_dvd spread hg).mul_left _)
    rw [← atV_spread g, he, map_mul, map_pow]
    exact (IsUnit.pow _ (by simp [atV, Matrix.cons_val_three])).mul ((hs g' hsq).map atV)
  · have h := ne_zero_of_mem_augmentationSet hx i.castSucc
    fin_cases i <;> simpa using h
  · have hp' : ∀ i, ![p 0, p 1, p 2, 1] i ≠ 0 := fun i => by fin_cases i <;> simp [hp]
    have e : ![p 0, p 1, p 2] = p := by funext i; fin_cases i <;> rfl
    have h := hz _ hp'
    simp [Matrix.cons_val_three, e] at h
    rw [map_atV, aeval_atV, aeval_map_intCast, h]
    rfl

/-- The polynomial of the slice `U = 1` is `A(λ, μ, 1, Q)`. -/
theorem isSlicedAugmentationPolynomial_atU (hA : IsAugmentationPolynomial n w A) :
    IsSlicedAugmentationPolynomial n w (atU A) := by
  have hh := isHomogeneousAlongV hA
  obtain ⟨hw, hd, hs, hX, hz⟩ := (isAugmentationPolynomial_iff_sliceAtOne A).1 hA
  have hX' : ∀ i, ¬ X i ∣ atU A := fun i hi => by
    refine hX (![0, 1, 3] i) ?_
    rw [A.as_sum]
    refine Finset.dvd_sum fun m hm => X_dvd_monomial.2 (.inr ?_)
    have := ne_zero_of_X_dvd hi (m := dropU m) (by rw [hh.coeff_atU hm]; exact mem_support_iff.1 hm)
    fin_cases i <;> simpa [dropU] using this
  refine ⟨hw, fun d h => hd d ?_, fun g hg => ?_, hX',
    zeroLocus_eq_purePart_of_forall_ne_zero (by simp)
      (fun i => not_X_dvd_map_of_not_X_dvd (hX' i)) (fun x hx i => ?_) fun p hp => ?_⟩
  · rw [C_dvd_iff_dvd_coeff] at h ⊢
    intro m
    by_cases hm : m ∈ A.support
    · exact hh.coeff_atU hm ▸ h _
    · rw [notMem_support_iff.1 hm]
      exact dvd_zero _
  · have hX2 := not_X_dvd_map_of_not_X_dvd (hX' 2)
    have hB := (cutsOut_atV hA).2.1
    obtain ⟨a, b, hab⟩ := (isHomogeneousAlongV_map hA).exists_pow_mul_eq
    rw [map_atV] at hB
    rw [map_atU] at hg hX2
    set f := map (Int.castRingHom ℂ) A
    have hab' := congrArg atU hab
    have hV : atU (X 3 : MvPolynomial (Fin 4) ℂ) = X 2 := by simp [atU, Matrix.cons_val_three]
    have hT : twist (X 2 : MvPolynomial (Fin 3) ℂ) = X 2 := by simp [twist]
    rw [map_mul, map_mul, map_pow, map_pow, hV, atU_spread] at hab'
    obtain ⟨h, hh'⟩ := id hg
    obtain ⟨m, g₁, hg₁⟩ := exists_twist_eq g
    obtain ⟨k, h₁, hh₁⟩ := exists_twist_eq h
    have key : X 2 ^ a * (g₁ * g₁ * h₁) = X 2 ^ (m + m + k + b) * atV f := by
      refine injective_twist ?_
      simp only [map_mul, map_pow, hT, hg₁, hh₁]
      linear_combination (X 2 ^ (m + m + k) : MvPolynomial (Fin 3) ℂ) * hab' -
        X 2 ^ (a + m + m + k) * hh'
    have hg0 : g₁ ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, mul_eq_zero] at hg₁
      obtain rfl := hg₁.resolve_left (pow_ne_zero _ (X_ne_zero 2))
      rw [zero_mul, zero_mul] at hh'
      exact hX2 (hh' ▸ dvd_zero _)
    obtain ⟨c, g₂, rfl, hsq⟩ := exists_sq_dvd (X_prime (i := 2)) hg0 (a := m + m + k + b)
      (f := atV f) (by
        rw [← key]
        exact (dvd_mul_right _ _).mul_left _)
    have hu : IsUnit (twist g₂) := (hB g₂ hsq).map twist
    have hdvd : g ∣ X 2 ^ c := by
      rw [← hu.dvd_mul_right, ← hT, ← map_pow, ← map_mul, hg₁]
      exact dvd_mul_left _ _
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow X_prime c).1 hdvd
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hi.isUnit_iff.2 (by simp)
    · refine (hX2 ?_).elim
      exact ((dvd_pow_self _ hi0.ne').trans hi.symm.dvd).trans ((dvd_mul_right g g).trans hg)
  · have h := ne_zero_of_mem_augmentationSet hx (![0, 1, 3] i)
    fin_cases i <;> simpa using h
  · have hp' : ∀ i, ![p 0, p 1, 1, p 2] i ≠ 0 := fun i => by fin_cases i <;> simp [hp]
    have h := hz _ hp'
    simp [Matrix.cons_val_three] at h
    rw [map_atU, aeval_atU, aeval_map_intCast, h]
    exact (mem_purePart_sliced_iff hw (hp 2)).symm

end FurtherTheory

/-
Adding a strand to a Bott–Samelson bimodule, and Markov's rule for its trace quotient.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylRotation
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Tactic.Abel

/-!
# One more strand

* `GlFoam.Vinyl.extend`: the bimodule with one more variable, the same on both sides.
* `GlFoam.Vinyl.nonempty_bottSamelson_extend_equiv`: a word read on one more strand.
* `GlFoam.Vinyl.nonempty_traceQuotient_extend_equiv`: a free strand multiplies the trace quotient
  by `N`.
* `GlFoam.Vinyl.nonempty_traceQuotient_markov_equiv`: a single letter at the last strand multiplies
  it by `N - 1`.
-/

open MvPolynomial

namespace GlFoam

namespace Vinyl

variable {k : ℕ}

/-- The polynomials in one more variable as polynomials in it. -/
noncomputable def extendSubst (k : ℕ) : Sides (k + 1) →ₐ[ℚ] Polynomial (Sides k) :=
  aeval (Sum.elim (Fin.lastCases Polynomial.X fun p => Polynomial.C (X (.inl p)))
    (Fin.lastCases Polynomial.X fun p => Polynomial.C (X (.inr p))))

/-- The bimodule with one more variable, acting alike on both sides. -/
noncomputable def extend (M : Bimodule k) : Bimodule (k + 1) where
  carrier := PolynomialModule (Sides k) M.carrier
  module := Module.compHom _ (extendSubst k).toRingHom

namespace extend

variable {M M' : Bimodule k}

/-- An element as a polynomial with coefficients in the bimodule. -/
noncomputable def toPolynomialModule : extend M ≃+ PolynomialModule (Sides k) M.carrier :=
  AddEquiv.refl _

/-- Scalars act on the extension through the substitution of the last variable. -/
theorem toPolynomialModule_smul (s : Sides (k + 1)) (z : extend M) :
    toPolynomialModule (s • z) = extendSubst k s • toPolynomialModule z := rfl

/-- The coefficient of a power of the new variable. -/
noncomputable def coefficient (n : ℕ) : extend M →+ M where
  toFun z := (toPolynomialModule z).coeff n
  map_zero' := by simp
  map_add' _ _ := by simp

/-- An element times a power of the new variable. -/
noncomputable def single (n : ℕ) : M →+ extend M where
  toFun m := toPolynomialModule.symm (PolynomialModule.single (Sides k) n m)
  map_zero' := by simp
  map_add' _ _ := by simp

/-- An element of the extension is determined by its coefficients. -/
@[ext]
theorem ext {z z' : extend M} (h : ∀ n, coefficient n z = coefficient n z') : z = z' :=
  toPolynomialModule.injective <| PolynomialModule.ext <| Finsupp.ext h

/-- The coefficients of a single term. -/
theorem coefficient_single (n n' : ℕ) (m : M) :
    coefficient n' (single n m) = if n = n' then m else 0 :=
  PolynomialModule.lsingle_apply (R := Sides k) n m n'

/-- An element of the extension is the sum of its terms. -/
theorem sum_single (z : extend M) :
    z = ∑ n ∈ (toPolynomialModule z).coeff.support, single n (coefficient n z) := by
  refine ext fun n' => ?_
  rw [map_sum, Finset.sum_eq_single n']
  · simp [coefficient_single]
  · intro n _ hn
    simp [coefficient_single, hn]
  · intro hn
    rw [coefficient_single, if_pos rfl]
    exact Finsupp.notMem_support_iff.1 hn

/-- A scalar substituting to a constant acts on each coefficient. -/
theorem coefficient_smul_of_subst {s : Sides (k + 1)} {t : Sides k}
    (h : extendSubst k s = Polynomial.C t) (n : ℕ) (z : extend M) :
    coefficient n (s • z) = t • coefficient n z := by
  show (toPolynomialModule (s • z)).coeff n = _
  rw [toPolynomialModule_smul, h, ← Polynomial.monomial_zero_left,
    PolynomialModule.monomial_smul_apply, if_pos (Nat.zero_le n)]
  rfl

/-- The left variables of the first strands act on each coefficient. -/
@[simp]
theorem coefficient_left (p : Fin k) (n : ℕ) (z : extend M) :
    coefficient n ((X (.inl p.castSucc) : Sides (k + 1)) • z) =
      (X (.inl p) : Sides k) • coefficient n z :=
  coefficient_smul_of_subst (by simp [extendSubst]) n z

/-- The right variables of the first strands act on each coefficient. -/
@[simp]
theorem coefficient_right (p : Fin k) (n : ℕ) (z : extend M) :
    coefficient n ((X (.inr p.castSucc) : Sides (k + 1)) • z) =
      (X (.inr p) : Sides k) • coefficient n z :=
  coefficient_smul_of_subst (by simp [extendSubst]) n z

/-- A scalar substituting to the variable shifts the coefficients by one. -/
theorem coefficient_smul_of_subst_X {s : Sides (k + 1)} (h : extendSubst k s = Polynomial.X)
    (n : ℕ) (z : extend M) :
    coefficient n (s • z) = if n = 0 then 0 else coefficient (n - 1) z := by
  show (toPolynomialModule (s • z)).coeff n = _
  rw [toPolynomialModule_smul, h, ← Polynomial.monomial_one_one_eq_X,
    PolynomialModule.monomial_smul_apply]
  rcases n with _ | n
  · simp
  · simp [coefficient]

/-- The last left variable shifts the coefficients by one. -/
@[simp]
theorem coefficient_left_last (n : ℕ) (z : extend M) :
    coefficient n ((X (.inl (Fin.last k)) : Sides (k + 1)) • z) =
      if n = 0 then 0 else coefficient (n - 1) z :=
  coefficient_smul_of_subst_X (by simp [extendSubst]) n z

/-- The last right variable shifts the coefficients by one. -/
@[simp]
theorem coefficient_right_last (n : ℕ) (z : extend M) :
    coefficient n ((X (.inr (Fin.last k)) : Sides (k + 1)) • z) =
      if n = 0 then 0 else coefficient (n - 1) z :=
  coefficient_smul_of_subst_X (by simp [extendSubst]) n z

/-- The old variables among the new ones. -/
noncomputable def incl (k : ℕ) : Sides k →ₐ[ℚ] Sides (k + 1) :=
  rename (Sum.map Fin.castSucc Fin.castSucc)

/-- Scalars of the first strands substitute to constants. -/
theorem extendSubst_incl (s : Sides k) : extendSubst k (incl k s) = Polynomial.C s := by
  induction s using MvPolynomial.induction_on with
  | C q => simp [incl, extendSubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, hp]
    rcases x with x | x <;> simp [incl, extendSubst]

/-- Scalars of the first strands act on each coefficient. -/
theorem coefficient_incl (s : Sides k) (n : ℕ) (z : extend M) :
    coefficient n (incl k s • z) = s • coefficient n z :=
  coefficient_smul_of_subst (extendSubst_incl s) n z

/-- A scalar of the first strands acts on a single term in its coefficient. -/
theorem incl_smul_single (s : Sides k) (n : ℕ) (m : M) :
    incl k s • single n m = single n (s • m) := by
  refine ext fun n' => ?_
  rw [coefficient_incl, coefficient_single, coefficient_single]
  split_ifs <;> simp

/-- A power of the last variable moves the constant term to that degree. -/
theorem last_pow_smul_single (n : ℕ) (m : M) :
    (X (.inr (Fin.last k)) : Sides (k + 1)) ^ n • single 0 m = single n m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih]
    refine ext fun n' => ?_
    rw [coefficient_right_last, coefficient_single, coefficient_single]
    rcases n' with _ | n' <;> simp

/-- An additive map applied to every coefficient. -/
noncomputable def mapCoefficients (f : M →+ M') : extend M →+ extend M' :=
  toPolynomialModule.symm.toAddMonoidHom.comp
    ((PolynomialModule.coeffAddEquiv.symm.toAddMonoidHom.comp
      ((Finsupp.mapRange.addMonoidHom f).comp PolynomialModule.coeffAddEquiv.toAddMonoidHom)).comp
        toPolynomialModule.toAddMonoidHom)

/-- An additive map of coefficients acts on each coefficient. -/
@[simp]
theorem coefficient_mapCoefficients (f : M →+ M') (n : ℕ) (z : extend M) :
    coefficient n (mapCoefficients f z) = f (coefficient n z) := by
  simp [coefficient, mapCoefficients]

/-- The map of the extended bimodules of a map of bimodules. -/
noncomputable def map (f : M →ₗ[Sides k] M') : extend M →ₗ[Sides (k + 1)] extend M' :=
  ofVariables (mapCoefficients f.toAddMonoidHom) fun x z => by
    refine ext fun n => ?_
    rcases x with p | p <;> cases p using Fin.lastCases <;> simp [apply_ite f]

/-- A linear map of bimodules acts on each coefficient of the extension. -/
@[simp]
theorem coefficient_map (f : M →ₗ[Sides k] M') (n : ℕ) (z : extend M) :
    coefficient n (map f z) = f (coefficient n z) := by
  simp [map]

/-- Extending commutes with a thick edge between old strands. -/
noncomputable def thickEquiv (i j : Fin k) (hij : i ≠ j) (M : Bimodule k) :
    extend (thick i j M) ≃ₗ[Sides (k + 1)] thick i.castSucc j.castSucc (extend M) := by
  let f : extend (thick i j M) ≃+ thick i.castSucc j.castSucc (extend M) :=
    { toFun := fun z => thick.mk _ _ _ (mapCoefficients thick.fst z, mapCoefficients thick.snd z)
      invFun := fun z =>
        mapCoefficients ((thick.mk i j M).comp (AddMonoidHom.inl M.carrier M.carrier))
            (thick.fst z) +
          mapCoefficients ((thick.mk i j M).comp (AddMonoidHom.inr M.carrier M.carrier))
            (thick.snd z)
      left_inv := fun z => by
        refine ext fun n => ?_
        simp only [map_add, coefficient_mapCoefficients, AddMonoidHom.coe_comp,
          Function.comp_apply, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
        rw [← map_add (thick.mk i j M)]
        simp
      right_inv := fun z => by
        refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;> simp
      map_add' := fun z z' => by rw [← map_add]; simp }
  refine equivOfVariables f fun x z => ?_
  have h₀ : ∀ (z : extend (thick i j M)) n,
      coefficient n (thick.fst (f z)) = thick.fst (coefficient n z) := fun z n => by simp [f]
  have h₁ : ∀ (z : extend (thick i j M)) n,
      coefficient n (thick.snd (f z)) = thick.snd (coefficient n z) := fun z n => by simp [f]
  rcases x with p | p
  · cases p using Fin.lastCases with
    | last =>
      rw [thick.variable_left_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
      refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
        simp only [h₀, h₁, thick.fst_mk, thick.snd_mk, coefficient_left_last] <;>
        split_ifs <;> simp
    | cast p =>
      by_cases hi : p = i
      · subst hi
        rw [thick.variable_left_self]
        refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
          simp [h₀, h₁, thick.variable_left_self, sumLeft, prodLeft, add_smul, mul_smul]
      by_cases hj : p = j
      · subst hj
        rw [thick.variable_left_other (by simpa using hij)]
        refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
          simp [h₀, h₁, thick.variable_left_other hij, sumLeft, prodLeft, add_smul, mul_smul]
      rw [thick.variable_left_of_ne (by simpa using hi) (by simpa using hj)]
      refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
        simp [h₀, h₁, thick.variable_left_of_ne hi hj]
  · rw [thick.variable_right]
    cases p using Fin.lastCases with
    | last =>
      refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
        simp only [h₀, h₁, thick.fst_mk, thick.snd_mk, coefficient_right_last] <;>
        split_ifs <;> simp
    | cast p =>
      refine thick.ext (ext fun n => ?_) (ext fun n => ?_) <;>
        simp [h₀, h₁, thick.variable_right]

/-- The polynomials in one more variable, as the extension of the polynomials. -/
noncomputable def regularHom (k : ℕ) : extend (regular k) →+ regular (k + 1) :=
  (Finsupp.liftAddHom fun n : ℕ => toPolynomial.symm.toAddMonoidHom.comp
      ((AddMonoidHom.mulRight ((X (Fin.last k) : MvPolynomial (Fin (k + 1)) ℚ) ^ n)).comp
        ((rename Fin.castSucc :
          MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin (k + 1)) ℚ).toRingHom.toAddMonoidHom.comp
          toPolynomial.toAddMonoidHom))).comp
    (PolynomialModule.coeffAddEquiv.toAddMonoidHom.comp toPolynomialModule.toAddMonoidHom)

/-- A single term becomes the polynomial times the power of the last variable. -/
theorem toPolynomial_regularHom_single (n : ℕ) (m : regular k) :
    toPolynomial (regularHom k (single n m)) =
      rename Fin.castSucc (toPolynomial m) * X (Fin.last k) ^ n := by
  simp [regularHom, single]

/-- The comparison with polynomials commutes with scalars of the first strands. -/
theorem regularHom_incl_smul (s : Sides k) (n : ℕ) (m : regular k) :
    regularHom k (incl k s • single n m) = incl k s • regularHom k (single n m) :=
  toPolynomial.injective <| by
    rw [incl_smul_single, toPolynomial_regularHom_single, toPolynomial_smul, toPolynomial_smul,
      toPolynomial_regularHom_single, map_mul, fold, fold, incl, rename_rename, rename_rename]
    rw [show (Fin.castSucc ∘ Sum.elim id id : Fin k ⊕ Fin k → Fin (k + 1)) =
      Sum.elim id id ∘ Sum.map Fin.castSucc Fin.castSucc from funext fun x => by cases x <;> rfl]
    ring

/-- The comparison with polynomials commutes with the last variables. -/
theorem regularHom_smul_of_subst_X {s : Sides (k + 1)} (hs : extendSubst k s = Polynomial.X)
    (hf : fold (k + 1) s = X (Fin.last k)) (n : ℕ) (m : regular k) :
    regularHom k (s • single n m) = s • regularHom k (single n m) :=
  toPolynomial.injective <| by
    have e : s • single n m = single (n + 1) m := by
      refine ext fun n' => ?_
      rw [coefficient_smul_of_subst_X hs, coefficient_single, coefficient_single]
      rcases n' with _ | n' <;> simp
    rw [e, toPolynomial_regularHom_single, toPolynomial_smul, toPolynomial_regularHom_single, hf]
    ring

/-- The polynomials in one more variable as extension, as a map of bimodules. -/
noncomputable def regularLinear (k : ℕ) : extend (regular k) →ₗ[Sides (k + 1)] regular (k + 1) :=
  ofVariables (regularHom k) fun x z => by
    rw [sum_single z]
    simp only [Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    generalize coefficient n z = m
    rcases x with p | p <;> cases p using Fin.lastCases with
    | last => exact regularHom_smul_of_subst_X (by simp [extendSubst]) (by simp [fold]) n m
    | cast p => first
      | simpa [incl] using regularHom_incl_smul (X (.inl p)) n m
      | simpa [incl] using regularHom_incl_smul (X (.inr p)) n m

/-- A polynomial in one more variable as an element of the extension. -/
noncomputable def regularInverse (f : regular (k + 1)) : extend (regular k) :=
  (rename Sum.inl (toPolynomial f) : Sides (k + 1)) •
    single 0 (toPolynomial.symm (1 : MvPolynomial (Fin k) ℚ))

/-- The comparison with polynomials after its inverse is the identity. -/
theorem regularLinear_regularInverse (f : regular (k + 1)) :
    regularLinear k (regularInverse f) = f := by
  rw [regularInverse, map_smul, regularLinear, ofVariables_apply]
  refine toPolynomial.injective ?_
  simp [toPolynomial_regularHom_single, fold, rename_rename]

/-- The inverse recovers a single term. -/
theorem regularInverse_single (n : ℕ) (m : regular k) :
    regularInverse (regularHom k (single n m)) = single n m := by
  rw [regularInverse, toPolynomial_regularHom_single, map_mul, map_pow, rename_X, rename_rename,
    mul_smul]
  have e : (X (.inl (Fin.last k)) : Sides (k + 1)) ^ n •
      single 0 (toPolynomial.symm (1 : MvPolynomial (Fin k) ℚ)) =
        single n (toPolynomial.symm 1) := by
    rw [← last_pow_smul_single n]
    refine toPolynomialModule.injective ?_
    rw [toPolynomialModule_smul, toPolynomialModule_smul]
    simp [extendSubst]
  rw [e, show rename (Sum.inl ∘ Fin.castSucc) (toPolynomial m) =
      incl k (rename Sum.inl (toPolynomial m)) by
    rw [incl, rename_rename]; rfl, incl_smul_single]
  congr 1
  refine toPolynomial.injective ?_
  simp [fold, rename_rename]

/-- The inverse after the comparison with polynomials is the identity. -/
theorem regularInverse_regularLinear (z : extend (regular k)) :
    regularInverse (regularLinear k z) = z := by
  have hadd : ∀ f g : regular (k + 1),
      regularInverse (f + g) = regularInverse f + regularInverse g := fun f g => by
    simp [regularInverse, add_smul]
  let g := AddMonoidHom.mk' (regularInverse (k := k)) hadd
  show g (regularLinear k z) = z
  rw [sum_single z]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun n _ => regularInverse_single n _

/-- The polynomials in one more variable are the extension of the polynomials. -/
noncomputable def regularEquiv (k : ℕ) : extend (regular k) ≃ₗ[Sides (k + 1)] regular (k + 1) :=
  LinearEquiv.ofBijective (regularLinear k)
    ⟨Function.LeftInverse.injective regularInverse_regularLinear,
      Function.RightInverse.surjective regularLinear_regularInverse⟩

/-- The top coefficient of a polynomial in one more variable is that of the coefficient of the
power `N - 1` of the new variable. -/
theorem topCoefficient_regularEquiv (N : ℕ) (z : extend (regular k)) :
    topCoefficient N (k + 1) (regularEquiv k z) = topCoefficient N k (coefficient (N - 1) z) := by
  rw [sum_single z]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  generalize coefficient n z = m
  rw [coefficient_single]
  set d : Fin (k + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1 with hd
  set d' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N - 1 with hd'
  have hsplit : d = Finsupp.mapDomain Fin.castSucc d' + Finsupp.single (Fin.last k) (N - 1) := by
    refine Finsupp.ext fun p => ?_
    cases p using Fin.lastCases with
    | last =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range]
      · simp [hd]
      · simp
    | cast p =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply (Fin.castSucc_injective k)]
      simp [hd, hd']
  show coeff d (toPolynomial (regularHom k (single n m))) = _
  rw [toPolynomial_regularHom_single, X_pow_eq_monomial, coeff_mul_monomial']
  by_cases hn : n = N - 1
  · subst hn
    rw [if_pos (rfl : N - 1 = N - 1), if_pos (by rw [hsplit]; exact le_add_self), hsplit,
      add_tsub_cancel_right,
      coeff_rename_mapDomain _ (Fin.castSucc_injective k), mul_one]
    rfl
  · rw [if_neg hn]
    show _ = (0 : ℚ)
    split_ifs with hle
    · rw [mul_one, coeff_rename_eq_zero]
      intro u hu
      exfalso
      have h := congrArg (fun f => f (Fin.last k)) hu
      simp only [Finsupp.mapDomain_of_notMem_range _ _
        (by simp : Fin.last k ∉ Set.range Fin.castSucc),
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at h
      have h' := hle (Fin.last k)
      simp [hd] at h h'
      omega
    · rfl

end extend

/-- A word in the old strands read on one more strand. -/
theorem nonempty_bottSamelson_extend_equiv :
    ∀ w : List ℕ, (∀ x ∈ w, x + 1 < k) →
      Nonempty (bottSamelson (k + 1) w ≃ₗ[Sides (k + 1)] extend (bottSamelson k w))
  | [], _ => ⟨(extend.regularEquiv k).symm⟩
  | a :: w, h => by
    obtain ⟨e⟩ := nonempty_bottSamelson_extend_equiv w fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a (by simp)
    rw [bottSamelson_cons (show a + 1 < k + 1 by omega), bottSamelson_cons ha]
    exact ⟨(thickCongr _ _ e).trans
      (extend.thickEquiv ⟨a, by omega⟩ ⟨a + 1, ha⟩ (by simp) _).symm⟩

/-- An element of the extension is invariant exactly when all its coefficients are. -/
theorem mem_invariants_extend {M : Bimodule k} {z : extend M} :
    z ∈ invariants (extend M) ↔ ∀ n, extend.coefficient n z ∈ invariants M := by
  simp only [mem_invariants]
  constructor
  · intro h n p
    simpa using congrArg (extend.coefficient n) (h p.castSucc)
  · intro h p
    refine extend.ext fun n => ?_
    cases p using Fin.lastCases with
    | last => simp
    | cast p => simpa using h n p

/-- A map of the extended bimodule into the polynomials has top coefficient zero on an element
exactly if the maps of the bimodule have it on the coefficients of the powers below `N`. -/
theorem forall_topCoefficient_extend_iff (N : ℕ) (hN : 1 ≤ N) {M : Bimodule k} (z : extend M) :
    (∀ φ : extend M →ₗ[Sides (k + 1)] regular (k + 1), topCoefficient N (k + 1) (φ z) = 0) ↔
      ∀ n < N, ∀ φ : M →ₗ[Sides k] regular k,
        topCoefficient N k (φ (extend.coefficient n z)) = 0 := by
  constructor
  · intro h n hn φ
    have := h ((extend.regularEquiv k).toLinearMap.comp
      ((X (.inr (Fin.last k)) : Sides (k + 1)) ^ (N - 1 - n) • extend.map φ))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, extend.topCoefficient_regularEquiv] at this
    have shift : ∀ (t m : ℕ) (y : extend (regular k)), extend.coefficient (m + t)
        ((X (.inr (Fin.last k)) : Sides (k + 1)) ^ t • y) = extend.coefficient m y := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro m y
        rw [pow_succ', mul_smul, extend.coefficient_right_last, if_neg (by omega),
          show m + (t + 1) - 1 = m + t by omega, ih]
    have e : N - 1 = n + (N - 1 - n) := by omega
    rw [congrArg (fun t => extend.coefficient (M := regular k) t
      ((X (.inr (Fin.last k)) : Sides (k + 1)) ^ (N - 1 - n) • extend.map φ z)) e, shift] at this
    simpa using this
  · intro h φ
    let Φ := (extend.regularEquiv k).symm.toLinearMap.comp φ
    have hval : φ z = extend.regularEquiv k (Φ z) := by simp [Φ]
    rw [hval, extend.topCoefficient_regularEquiv, extend.sum_single z]
    simp only [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [← extend.last_pow_smul_single, map_smul]
    generalize hy : Φ (extend.single 0 (extend.coefficient n z)) = y
    have shift : ∀ (t m : ℕ) (y : extend (regular k)), extend.coefficient m
        ((X (.inr (Fin.last k)) : Sides (k + 1)) ^ t • y) =
          if t ≤ m then extend.coefficient (m - t) y else 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro m y
        rw [pow_succ', mul_smul, extend.coefficient_right_last, ih]
        rcases m with _ | m <;> simp
    rw [shift]
    split_ifs with hle
    · subst hy
      let ψ : M →ₗ[Sides k] regular k :=
        { toFun := fun m => extend.coefficient (N - 1 - n) (Φ (extend.single 0 m))
          map_add' := fun a b => by simp
          map_smul' := fun s m => by
            rw [← extend.incl_smul_single, map_smul, extend.coefficient_incl, RingHom.id_apply] }
      exact h n (by omega) ψ
    · exact map_zero _

/-- A free strand multiplies the trace quotient by `N`. -/
theorem nonempty_traceQuotient_extend_equiv (N : ℕ) (hN : 1 ≤ N) (M : Bimodule k) :
    Nonempty (traceQuotient N (extend M) ≃ₗ[ℚ] (Fin N → traceQuotient N M)) := by
  let f : invariants (extend M) →+ (Fin N → traceQuotient N M) :=
    { toFun := fun z n => Submodule.Quotient.mk
        ⟨extend.coefficient n z.1, mem_invariants_extend.1 z.2 n⟩
      map_zero' := funext fun n => by simp [← Submodule.Quotient.mk_zero]; rfl
      map_add' := fun z z' => funext fun n => by
        rw [Pi.add_apply, ← Submodule.Quotient.mk_add]
        congr 1 }
  have hsurj : Function.Surjective f.toRatLinearMap := fun x => by
    choose m hm using fun n => Submodule.Quotient.mk_surjective _ (x n)
    have hmem : (∑ n : Fin N, extend.single (n : ℕ) (m n).1) ∈ invariants (extend M) := by
      refine mem_invariants_extend.2 fun n' => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun n _ => ?_
      rw [extend.coefficient_single]
      split_ifs
      exacts [(m n).2, zero_mem _]
    refine ⟨⟨_, hmem⟩, funext fun n => ?_⟩
    rw [← hm n]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    show extend.coefficient (n : ℕ) (∑ n : Fin N, extend.single (n : ℕ) (m n).1) = _
    simp [extend.coefficient_single, Fin.val_inj]
  have hker : LinearMap.ker f.toRatLinearMap =
      (pairingKernel N (extend M)).restrictScalars ℚ := by
    ext z
    rw [LinearMap.mem_ker, funext_iff, Submodule.restrictScalars_mem]
    show (∀ n : Fin N, Submodule.Quotient.mk _ = 0) ↔
      ∀ φ : extend M →ₗ[Sides (k + 1)] regular (k + 1), topCoefficient N (k + 1) (φ z.1) = 0
    rw [forall_topCoefficient_extend_iff N hN]
    simp only [Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv ℚ _).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (f.toRatLinearMap.quotKerEquivOfSurjective hsurj))⟩

/-- A power above `N - 1` of a variable kills the trace quotient. -/
theorem pow_variable_smul_eq_zero (N : ℕ) (hN : 1 ≤ N) (p : Fin k) {M : Bimodule k}
    (u : traceQuotient N M) : (X (.inr p) : Sides k) ^ N • u = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  intro φ
  rw [Submodule.coe_smul, map_smul]
  show coeff _ (toPolynomial _) = (0 : ℚ)
  rw [toPolynomial_smul, map_pow, fold, rename_X, Sum.elim_inr, id, mul_comm, X_pow_eq_monomial,
    coeff_mul_monomial', if_neg]
  intro hle
  have := hle p
  simp at this
  omega

/-- A single letter at the last strand multiplies the trace quotient by `N - 1`. -/
theorem nonempty_traceQuotient_markov_equiv (N : ℕ) (hN : 1 ≤ N) (M : Bimodule (k + 1)) :
    Nonempty (traceQuotient N (thick (Fin.last k).castSucc (Fin.last (k + 1)) (extend M)) ≃ₗ[ℚ]
      (Fin (N - 1) → traceQuotient N M)) := by
  set i := (Fin.last k).castSucc
  set j := Fin.last (k + 1)
  have hij : i ≠ j := Fin.castSucc_ne_last _
  obtain ⟨e⟩ := nonempty_traceQuotient_thick_equiv N hij (extend M)
  set T : Sides (k + 1) := X (.inr (Fin.last k))
  have both : ∀ z : extend M, (X (.inl j) : Sides (k + 2)) • z = (X (.inr j) : Sides (k + 2)) • z :=
    fun z => extend.ext fun n => by simp [j]
  have hmem : ∀ z : extend M, z ∈ thickInvariants i j (extend M) ↔
      ∀ n, extend.coefficient n z ∈ invariants M := by
    intro z
    rw [← mem_invariants_extend, mem_invariants]
    constructor
    · rintro ⟨h1, h2, -⟩ p
      by_cases hj : p = j
      · subst hj
        exact both z
      by_cases hi : p = i
      · subst hi
        rwa [sumLeft, sumRight, add_smul, add_smul, both, add_left_inj] at h2
      exact h1 p hi hj
    · intro h
      refine ⟨fun p _ _ => h p, ?_, ?_⟩
      · simp [sumLeft, sumRight, add_smul, h]
      · simp only [prodLeft, prodRight, mul_smul]
        rw [h j, smul_comm, h i, smul_comm]
  have hdual : ∀ z : extend M, (∀ ψ : extend M →+ regular (k + 2), IsThickDual i j ψ →
      topCoefficient N (k + 2) (diffRight i j • ψ z) = 0) ↔
      ∀ φ : extend M →ₗ[Sides (k + 2)] regular (k + 2),
        topCoefficient N (k + 2) (φ (diffRight i j • z)) = 0 := by
    intro z
    constructor
    · intro h φ
      rw [map_smul]
      exact h φ.toAddMonoidHom ⟨fun _ _ => map_smul φ _ _, fun _ _ _ _ => map_smul φ _ _,
        fun _ => map_smul φ _ _, fun _ => map_smul φ _ _⟩
    · intro h ψ hψ
      have := h (ofVariables ψ fun x m => by
        rcases x with p | p
        · by_cases hj : p = j
          · subst hj
            rw [both, hψ.right, regular_left_smul]
          by_cases hi : p = i
          · subst hi
            have e := hψ.sum m
            rw [sumLeft, add_smul, map_add, both, hψ.right, add_smul, regular_left_smul j,
              add_left_inj] at e
            exact e
          exact hψ.left p m hi hj
        · exact hψ.right p m)
      rwa [map_smul] at this
  let f : thickInvariants i j (extend M) →+ (Fin (N - 1) → traceQuotient N M) :=
    { toFun := fun z n => Submodule.Quotient.mk
          ⟨extend.coefficient n z.1, (hmem _).1 z.2 n⟩ -
        T ^ (N - 1 - (n : ℕ)) • Submodule.Quotient.mk
          ⟨extend.coefficient (N - 1) z.1, (hmem _).1 z.2 _⟩
      map_zero' := funext fun n => by
        simp only [ZeroMemClass.coe_zero, map_zero]
        exact (congrArg₂ (· - ·) (Submodule.Quotient.mk_zero _)
          ((congrArg (T ^ _ • ·) (Submodule.Quotient.mk_zero _)).trans (smul_zero _))).trans
          (sub_zero 0)
      map_add' := fun z z' => funext fun n => by
        rw [Pi.add_apply, sub_add_sub_comm, ← smul_add, ← Submodule.Quotient.mk_add,
          ← Submodule.Quotient.mk_add]
        congr 2 }
  have hsurj : Function.Surjective f.toRatLinearMap := fun x => by
    choose m hm using fun n => Submodule.Quotient.mk_surjective _ (x n)
    have hz : (∑ n : Fin (N - 1), extend.single (n : ℕ) (m n).1) ∈
        thickInvariants i j (extend M) := by
      refine (hmem _).2 fun n' => ?_
      rw [map_sum]
      refine Submodule.sum_mem _ fun n _ => ?_
      rw [extend.coefficient_single]
      split_ifs
      exacts [(m n).2, zero_mem _]
    refine ⟨⟨_, hz⟩, funext fun n => ?_⟩
    show Submodule.Quotient.mk _ - _ • Submodule.Quotient.mk _ = x n
    rw [← hm n]
    have h0 : (⟨extend.coefficient (N - 1) (∑ n : Fin (N - 1), extend.single (n : ℕ) (m n).1),
        (hmem _).1 hz _⟩ : invariants M) = 0 := by
      refine Subtype.ext ?_
      simp only [map_sum, extend.coefficient_single, ZeroMemClass.coe_zero]
      exact Finset.sum_eq_zero fun a _ => if_neg (Nat.ne_of_lt a.2)
    rw [h0, Submodule.Quotient.mk_zero, smul_zero, sub_zero]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    simp [extend.coefficient_single, Fin.val_inj]
  have hker : LinearMap.ker f.toRatLinearMap = thickKernel i j N (extend M) := by
    ext z
    rw [LinearMap.mem_ker, funext_iff]
    show (∀ n : Fin (N - 1), _ - _ = (0 : traceQuotient N M)) ↔ ∀ ψ, _
    rw [hdual, forall_topCoefficient_extend_iff N hN]
    let u : ℕ → traceQuotient N M := fun n =>
      Submodule.Quotient.mk ⟨extend.coefficient n z.1, (hmem _).1 z.2 n⟩
    have coef : ∀ n, extend.coefficient n (diffRight i j • z.1) = T • extend.coefficient n z.1 -
        (if n = 0 then 0 else extend.coefficient (n - 1) z.1) := fun n => by
      simp [diffRight, sub_smul, i, j, T]
    have equations : (∀ n < N, ∀ φ : M →ₗ[Sides (k + 1)] regular (k + 1),
        topCoefficient N (k + 1) (φ (extend.coefficient n (diffRight i j • z.1))) = 0) ↔
        T • u 0 = 0 ∧ ∀ n, n + 1 < N → T • u (n + 1) = u n := by
      constructor
      · intro h
        refine ⟨?_, fun n hn => ?_⟩
        · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          intro φ
          simpa [coef] using h 0 (by omega) φ
        · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          intro φ
          simpa [coef] using h (n + 1) hn φ
      · rintro ⟨h0, h1⟩ n hn φ
        rcases n with _ | n
        · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
          simpa [coef] using h0 φ
        · have h := h1 n hn
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
          simpa [coef] using h φ
    rw [equations]
    change (∀ n : Fin (N - 1), u n - T ^ (N - 1 - (n : ℕ)) • u (N - 1) = 0) ↔ _
    simp only [sub_eq_zero]
    constructor
    · intro h
      have h' : ∀ n, n ≤ N - 1 → u n = T ^ (N - 1 - n) • u (N - 1) := fun n hn => by
        rcases hn.lt_or_eq with hn | rfl
        · exact h ⟨n, hn⟩
        · simp
      refine ⟨?_, fun n hn => ?_⟩
      · rw [h' 0 (Nat.zero_le _), ← mul_smul, ← pow_succ',
          show N - 1 - 0 + 1 = N by omega]
        exact pow_variable_smul_eq_zero N hN _ _
      · rw [h' (n + 1) (by omega), h' n (by omega), ← mul_smul, ← pow_succ',
          show N - 1 - (n + 1) + 1 = N - 1 - n by omega]
    · rintro ⟨-, h1⟩ ⟨n, hn⟩
      show u n = T ^ (N - 1 - n) • u (N - 1)
      have key : ∀ t, n + t ≤ N - 1 → T ^ t • u (n + t) = u n := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          intro ht
          rw [pow_succ, mul_smul, ← add_assoc, h1 _ (by omega), ih (by omega)]
      rw [← key (N - 1 - n) (by omega), show n + (N - 1 - n) = N - 1 by omega]
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.toRatLinearMap.quotKerEquivOfSurjective hsurj))⟩

end Vinyl

end GlFoam

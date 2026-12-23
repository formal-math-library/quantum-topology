/-
Traces of powers of diagonal matrices in irreducible representations of highest weight.
-/
import Canon.Lemmas.LieSuper.SlTrace.WeightCharacter
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The character of an irreducible representation of highest weight

In an irreducible representation of `gl_n` by matrices with a highest vector of weight `ν` the
traces of the powers of the diagonal matrices are the values of the trace series at `ν + ρ`.

## Main results

* `SlTrace.trace_pow_diagonal_of_highest`: the highest vector killed below the diagonal.
* `SlTrace.trace_pow_diagonal_of_highest_upper`: the highest vector killed above the diagonal.
-/

noncomputable section

open Finset Module Matrix MvPolynomial

namespace SlTrace

variable {n : ℕ}

/-- The exponential series of an exponent shifted by `u`. -/
def expSeries (u : Fin n → ℂ) (d : Fin n → ℤ) : PowerSeries (MvPolynomial (Fin n) ℂ) :=
  PowerSeries.rescale (∑ i, C (u i + d i) * X i) (PowerSeries.exp _)

/-- The series depends only on the shifted exponent. -/
theorem expSeries_congr {u w : Fin n → ℂ} {d e : Fin n → ℤ} (h : ∀ i, u i + d i = w i + e i) :
    expSeries u d = expSeries w e := by
  simp only [expSeries, h]

/-- The exponential series multiply by adding the exponents. -/
theorem expSeries_mul (u w : Fin n → ℂ) (d e : Fin n → ℤ) :
    expSeries u d * expSeries w e = expSeries (u + w) (d + e) := by
  have h : (∑ i, C (u i + d i) * X i) + ∑ i, C (w i + e i) * X i =
      (∑ i, C ((u + w) i + ((d + e) i : ℤ)) * X i : MvPolynomial (Fin n) ℂ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Int.cast_add, map_add]
    ring
  rw [expSeries, expSeries, PowerSeries.exp_mul_exp_eq_exp_add, h, expSeries]

/-- The exponential series of an element of the group algebra, shifted by `u`. -/
def evalSeries (u : Fin n → ℂ) (f : WeightAlgebra n) : PowerSeries (MvPolynomial (Fin n) ℂ) :=
  f.coeff.sum fun d r => PowerSeries.C (C r) * expSeries u d

/-- The series of a single exponential. -/
theorem evalSeries_single (u : Fin n → ℂ) (d : Fin n → ℤ) (r : ℂ) :
    evalSeries u (AddMonoidAlgebra.single d r) = PowerSeries.C (C r) * expSeries u d := by
  rw [evalSeries, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

/-- The series of a sum. -/
theorem evalSeries_add (u : Fin n → ℂ) (f g : WeightAlgebra n) :
    evalSeries u (f + g) = evalSeries u f + evalSeries u g := by
  rw [evalSeries, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
    fun d r s => by simp [add_mul]]
  rfl

/-- The series of a finite sum. -/
theorem evalSeries_sum (u : Fin n → ℂ) {α : Type*} (s : Finset α) (f : α → WeightAlgebra n) :
    evalSeries u (∑ a ∈ s, f a) = ∑ a ∈ s, evalSeries u (f a) :=
  map_sum (AddMonoidHom.mk' (evalSeries u) (evalSeries_add u)) f s

/-- The series of a product. -/
theorem evalSeries_mul (u w : Fin n → ℂ) (f g : WeightAlgebra n) :
    evalSeries (u + w) (f * g) = evalSeries u f * evalSeries w g := by
  have h0 : ∀ u : Fin n → ℂ, evalSeries u 0 = 0 := fun u => by simp [evalSeries]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [h0]
  | add f₁ f₂ h₁ h₂ => simp only [add_mul, evalSeries_add, h₁, h₂]
  | single d r =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp [h0]
    | add g₁ g₂ h₁ h₂ => simp only [mul_add, evalSeries_add, h₁, h₂]
    | single e s =>
      rw [AddMonoidAlgebra.single_mul_single, evalSeries_single, evalSeries_single,
        evalSeries_single, mul_mul_mul_comm, ← map_mul, ← map_mul, expSeries_mul]

/-- The alternant at a weight as a sum of exponential series. -/
theorem map_eval_alternantSeries (μ : Fin n → ℂ) :
    PowerSeries.map (MvPolynomial.map (eval μ)) (alternantSeries n) =
      ∑ σ : Equiv.Perm (Fin n), PowerSeries.C (C ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
        expSeries (μ ∘ σ) 0 := by
  rw [alternantSeries, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_mul, map_intCast, ← PowerSeries.rescale_map, PowerSeries.map_exp]
  simp [expSeries, pairingForm]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V) (ν : Fin n → ℂ)
  (hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x)
  (hirr : ∀ W : Submodule ℂ V, (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤)
  {v : V} (hv : v ≠ 0) (hup : ∀ a b, b < a → ρ (Matrix.single a b 1) v = 0)
  (hwt : v ∈ weightSpace ρ ν 0)
include hirr hv hup hwt

/-- The character of an irreducible module is the value of the trace series at `ν + ρ`. -/
theorem map_eval_traceSeries_eq_character
    (hdom : ∀ a b, a ≤ b → ∃ m : ℕ, ν b - ν a = m) :
    PowerSeries.map (MvPolynomial.map (eval fun i => ν i + rhoVector n i)) (traceSeries n) =
      evalSeries ν (weightCharacter ρ ν hρ) := by
  obtain ⟨c, l, hl, hc⟩ : ∃ (c : ℂ) (l : Fin n → ℤ), StrictMono l ∧
      ∀ i, ν i + rhoVector n i = c + l i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, fun a => a.elim0, fun a => a.elim0⟩
    choose m hm using fun i : Fin n => hdom ⟨0, hn⟩ i (Nat.zero_le _)
    refine ⟨ν ⟨0, hn⟩ + rhoVector n ⟨0, hn⟩, fun i => (m i : ℤ) + (i : ℕ), fun a b hab => ?_,
      fun i => ?_⟩
    · obtain ⟨k, hk⟩ := hdom a b hab.le
      have h : ((m a + k : ℕ) : ℂ) = (m b : ℕ) := by
        push_cast
        rw [← hk, ← hm a, ← hm b]
        ring
      have := Nat.cast_injective h
      have : (a : ℕ) < b := hab
      simp only
      omega
    · simp only [rhoVector]
      push_cast
      linear_combination hm i
  refine map_eval_traceSeries_eq n _ _ ?_
  have h : evalSeries (centre n + ν) (denominator n * weightCharacter ρ ν hρ) =
      evalSeries (centre n) (denominator n) * evalSeries ν (weightCharacter ρ ν hρ) :=
    evalSeries_mul _ _ _ _
  rw [denominator_mul_weightCharacter ρ ν hρ hirr hv hup hwt hl hc, evalSeries_sum,
    denominator_eq_sum, evalSeries_sum] at h
  rw [map_eval_alternantSeries, map_eval_alternantSeries]
  refine (sum_congr rfl fun σ _ => ?_).trans (h.trans (congrArg (· * _)
    (sum_congr rfl fun σ _ => ?_)))
  · rw [evalSeries_single]
    refine congrArg (HMul.hMul _) (expSeries_congr fun i => ?_)
    have h1 := hc (σ i)
    have h2 := hc i
    rw [← centre_add_weylVector] at h2
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply]
    push_cast
    linear_combination h1 - h2
  · rw [evalSeries_single]
    refine congrArg (HMul.hMul _) (expSeries_congr fun i => ?_)
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [← centre_add_weylVector]
    simp [centre]

include hρ in
/-- The weight spaces decompose the trace of a power of a diagonal matrix. -/
theorem trace_apply_diagonal_pow (x : Fin n → ℂ) (j : ℕ) :
    LinearMap.trace ℂ V (ρ (Matrix.diagonal x) ^ j) = (weightCharacter ρ ν hρ).coeff.sum
      fun d r => r * (∑ i, (ν i + d i) * x i) ^ j := by
  classical
  set S := (finite_setOf_weightSpace_ne_bot ρ ν hρ).toFinset
  have hsup : ⨆ d : S, weightSpace ρ ν (d : Fin n → ℤ) = ⊤ := by
    rw [eq_top_iff, ← iSup_weightSpace_eq_top ρ ν hρ hirr hv hup hwt]
    refine iSup₂_le fun d _ => ?_
    by_cases hd : weightSpace ρ ν d = ⊥
    · simp [hd]
    · exact le_iSup (fun d : S => weightSpace ρ ν (d : Fin n → ℤ))
        ⟨d, (Set.Finite.mem_toFinset _).2 hd⟩
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((iSupIndep_weightSpace ρ ν (commute_single ρ hρ)).comp (f := ((↑) : S → Fin n → ℤ))
      Subtype.val_injective) hsup
  have hpow : ∀ (d : Fin n → ℤ), ∀ w ∈ weightSpace ρ ν d,
      (ρ (Matrix.diagonal x) ^ j) w = (∑ i, (ν i + d i) * x i) ^ j • w := by
    intro d w hw
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply, apply_diagonal_of_mem ρ ν hw, map_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hmaps : ∀ d : S, Set.MapsTo (ρ (Matrix.diagonal x) ^ j)
      (weightSpace ρ ν (d : Fin n → ℤ)) (weightSpace ρ ν (d : Fin n → ℤ)) := fun d w hw => by
    rw [SetLike.mem_coe, hpow _ w hw]
    exact Submodule.smul_mem _ _ hw
  rw [LinearMap.trace_eq_sum_trace_restrict hint hmaps,
    Finsupp.sum_of_support_subset _ (s := S) (fun d hd => ?_) _ (fun _ _ => by simp),
    ← Finset.sum_coe_sort S]
  · refine sum_congr rfl fun d _ => ?_
    rw [show LinearMap.restrict (ρ (Matrix.diagonal x) ^ j) (hmaps d) =
      (∑ i, (ν i + (d : Fin n → ℤ) i) * x i) ^ j • LinearMap.id from
        LinearMap.ext fun w => Subtype.ext (hpow _ w w.2), map_smul, LinearMap.trace_id,
      coeff_weightCharacter, smul_eq_mul, mul_comm]
    rfl
  · rw [Set.Finite.mem_toFinset]
    intro hbot
    exact Finsupp.mem_support_iff.1 hd (by simp [coeff_weightCharacter, hbot])

omit hρ hirr hv hup hwt [FiniteDimensional ℂ V]

/-- **The character of a representation of highest weight.** For a linear map from `n × n`
matrices to matrices preserving commutators, without invariant subspaces and with a vector killed
by the units below the diagonal on which the diagonal matrices act by `ν`, the traces of the
powers of the diagonal matrices are given by the trace series at `ν + rhoVector n`. -/
theorem trace_pow_diagonal_of_highest {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hπ : ∀ x y, π (x * y - y * x) = π x * π y - π y * π x)
    (hirr : ∀ W : Submodule ℂ (κ → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : κ → ℂ} (hv : v ≠ 0) (hup : ∀ a b, b < a → π (Matrix.single a b 1) *ᵥ v = 0)
    (ν : Fin n → ℂ) (hwt : ∀ x, π (Matrix.diagonal x) *ᵥ v = (∑ i, ν i * x i) • v)
    (hdom : ∀ a b, a ≤ b → ∃ m : ℕ, ν b - ν a = m) (k : ℕ) (x : Fin n → ℂ) :
    Matrix.trace (π (Matrix.diagonal x) ^ k) = (k.factorial : ℂ) *
      eval x (MvPolynomial.map (eval fun i => ν i + rhoVector n i)
        (PowerSeries.coeff k (traceSeries n))) := by
  let ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ (κ → ℂ) :=
    Matrix.toLinAlgEquiv'.toLinearMap ∘ₗ π
  have hρ : ∀ x y, ρ (x * y - y * x) = ρ x * ρ y - ρ y * ρ x := fun x y => by simp [ρ, hπ]
  have hwt' : v ∈ weightSpace ρ ν 0 := (mem_weightSpace ρ ν).2 fun i => by
    have h := hwt (Pi.single i 1)
    rw [Matrix.diagonal_single] at h
    simpa [ρ, Pi.single_apply] using h
  have hirr' : ∀ W : Submodule ℂ (κ → ℂ), (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun W hW => hirr W fun x w hw => by simpa [ρ] using hW x w hw
  have hup' : ∀ a b, b < a → ρ (Matrix.single a b 1) v = 0 := fun a b h => by
    simpa [ρ] using hup a b h
  have htr : Matrix.trace (π (Matrix.diagonal x) ^ k) =
      LinearMap.trace ℂ (κ → ℂ) (ρ (Matrix.diagonal x) ^ k) := by
    rw [← Matrix.trace_toLin'_eq, show ρ (Matrix.diagonal x) ^ k =
      Matrix.toLinAlgEquiv' (π (Matrix.diagonal x) ^ k) from
        (map_pow (Matrix.toLinAlgEquiv' : Matrix κ κ ℂ ≃ₐ[ℂ] _) _ k).symm]
    rfl
  rw [htr, trace_apply_diagonal_pow ρ ν hρ hirr' hv hup' hwt' x k, ← PowerSeries.coeff_map,
    map_eval_traceSeries_eq_character ρ ν hρ hirr' hv hup' hwt' hdom, evalSeries]
  simp only [Finsupp.sum, map_sum, mul_sum, PowerSeries.coeff_C_mul, expSeries,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  refine sum_congr rfl fun d _ => ?_
  have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simp only [map_mul, map_pow, map_sum, eval_C, eval_X, one_div, map_inv₀, map_natCast,
    IsScalarTower.algebraMap_apply ℚ ℂ (MvPolynomial (Fin n) ℂ), MvPolynomial.algebraMap_eq]
  field_simp

/-- **The character, upper triangular convention.** With a highest vector killed by the units
above the diagonal, on which the diagonal matrices act by a decreasing weight `ν`, the traces
are given by the trace series at `ν ∘ Fin.rev + rhoVector n`. -/
theorem trace_pow_diagonal_of_highest_upper {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (hπ : ∀ x y, π (x * y - y * x) = π x * π y - π y * π x)
    (hirr : ∀ W : Submodule ℂ (κ → ℂ), (∀ x, ∀ w ∈ W, π x *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤)
    {v : κ → ℂ} (hv : v ≠ 0) (hup : ∀ a b, a < b → π (Matrix.single a b 1) *ᵥ v = 0)
    (ν : Fin n → ℂ) (hwt : ∀ x, π (Matrix.diagonal x) *ᵥ v = (∑ i, ν i * x i) • v)
    (hdom : ∀ a b, a ≤ b → ∃ m : ℕ, ν a - ν b = m) (k : ℕ) (x : Fin n → ℂ) :
    Matrix.trace (π (Matrix.diagonal x) ^ k) = (k.factorial : ℂ) *
      eval x (MvPolynomial.map (eval fun i => ν (Fin.rev i) + rhoVector n i)
        (PowerSeries.coeff k (traceSeries n))) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm : Equiv.Perm (Fin n))
  have he : ∀ A, e A = A.submatrix Fin.rev Fin.rev := fun A => rfl
  have hdiag : ∀ y : Fin n → ℂ, e (Matrix.diagonal y) = Matrix.diagonal (y ∘ Fin.rev) := fun y => by
    rw [he, Matrix.submatrix_diagonal _ _ Fin.rev_injective]
  have h := trace_pow_diagonal_of_highest (π ∘ₗ e.toLinearMap)
    (fun x y => by simp [hπ])
    (fun W hW => hirr W fun x w hw => by
      simpa using hW (e.symm x) w hw) hv
    (fun a b hab => by
      have hs : e (Matrix.single a b 1) = Matrix.single (Fin.rev a) (Fin.rev b) 1 :=
        Matrix.ext fun i j => by
          simp only [he, Matrix.submatrix_apply, Matrix.single_apply, Fin.rev_eq_iff]
      simpa [hs] using hup _ _ (Fin.rev_lt_rev.2 hab))
    (ν ∘ Fin.rev) (fun y => by
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hdiag, hwt]
      congr 1
      exact Fintype.sum_equiv Fin.revPerm _ _ fun i => by simp)
    (fun a b hab => hdom _ _ (Fin.rev_le_rev.2 hab)) k (x ∘ Fin.rev)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hdiag,
    Function.comp_assoc, Function.Involutive.comp_self Fin.rev_involutive, Function.comp_id] at h
  rw [h, show (x ∘ Fin.rev) = x ∘ ⇑(Fin.revPerm : Equiv.Perm (Fin n)) from rfl, ← eval_rename,
    ← map_rename, isSymmetric_coeff_traceSeries]
  rfl

end SlTrace

end

import Canon.Lemmas.Crystal.LusztigString
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.QuantumGroup.LusztigDenominators

/-!
# Recognising the integral form of Lusztig's algebra

Let a ring have elements `D (i, n)` that generate it and satisfy `[n]! D (i, n) = D (i, 1)^n`, and a
nondegenerate pairing. If the pairing of two words in the `D (i, 1)` is the value of Lusztig's form
at the monomials in the `θ_i`, the ring is the integral form of Lusztig's algebra `f`. The relations
between the generators need not be known.

## Main results

* `FurtherTheorems.CanonicalBasis.exists_algEquiv_of_pairing`: the isomorphism.
-/

open scoped RatFunc

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The divided power `θ_i^(n)` as an element of the integral form. -/
noncomputable def dividedPower (p : I × ℕ) : integralForm C :=
  ⟨_, dividedPower_theta_mem_integralForm C (laurentSubalgebra ℤ ℚ) p.1 p.2⟩

/-- The divided powers generate the integral form. -/
theorem adjoin_range_dividedPower :
    Algebra.adjoin (laurentSubalgebra ℤ ℚ) (Set.range (dividedPower C)) = ⊤ := by
  refine (congrArg (Algebra.adjoin _) (Set.ext fun x => ?_)).trans
    (Algebra.adjoin_adjoin_coe_preimage (R := laurentSubalgebra ℤ ℚ)
      (s := {x : LusztigAlgebraB C | ∃ (i : I) (n : ℕ),
        x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) n}))
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp ▸ rfl⟩, fun ⟨i, n, h⟩ => ⟨(i, n), Subtype.ext h.symm⟩⟩

variable {C} {K F : Type*} [Ring K] [Algebra (laurentSubalgebra ℤ ℚ) K] [Field F]
  {ι : RatFunc ℚ →+* F} {Ψ : K →+ K →+ F} {D : I × ℕ → K}

/-- A word in the divided powers is a fraction of a word in the generators, in the same way in the
integral form and in a ring with elements that behave like the divided powers. -/
theorem exists_smul_lift_eq
    (hfac : ∀ i n, ∃ r : laurentSubalgebra ℤ ℚ, (r : RatFunc ℚ) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n ∧
        r • D (i, n) = D (i, 1) ^ n)
    {m : FreeAlgebra (laurentSubalgebra ℤ ℚ) (I × ℕ)}
    (hm : m ∈ Submonoid.closure (Set.range (FreeAlgebra.ι (laurentSubalgebra ℤ ℚ) : I × ℕ → _))) :
    ∃ (r : laurentSubalgebra ℤ ℚ) (u : List I), r ≠ 0 ∧
      (r : RatFunc ℚ) • (FreeAlgebra.lift _ (dividedPower C) m : LusztigAlgebraB C) =
        mk C (LusztigFree.word u) ∧
      r • FreeAlgebra.lift _ D m = (u.map fun i => D (i, 1)).prod := by
  induction hm using Submonoid.closure_induction with
  | mem m hm =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hm
    obtain ⟨r, hr, hrD⟩ := hfac i n
    have h0 := qFactorial_X_pow_ne_zero (C.d_pos i) n
    refine ⟨r, List.replicate n i, fun h => h0 ?_, ?_, ?_⟩
    · rw [← hr, h, ZeroMemClass.coe_zero]
    · rw [FreeAlgebra.lift_ι_apply, hr, LusztigFree.word, List.map_replicate, List.prod_replicate,
        map_pow]
      exact qFactorial_smul_dividedPower _ _ h0
    · rw [FreeAlgebra.lift_ι_apply, hrD, List.map_replicate, List.prod_replicate]
  | one => exact ⟨1, [], one_ne_zero, by simp [LusztigFree.word], by simp⟩
  | mul m m' _ _ hm hm' =>
    obtain ⟨r, u, hr, h1, h2⟩ := hm
    obtain ⟨r', u', hr', h1', h2'⟩ := hm'
    refine ⟨r * r', u ++ u', mul_ne_zero hr hr', ?_, ?_⟩
    · rw [map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← smul_mul_smul_comm, h1, h1', ← map_mul,
        LusztigFree.word, LusztigFree.word, LusztigFree.word, List.map_append, List.prod_append]
    · rw [map_mul, ← smul_mul_smul_comm, h2, h2', List.map_append, List.prod_append]

/-- A pairing that agrees with Lusztig's form on the words in the generators agrees with it on all
elements. -/
theorem apply_lift_eq_form (hl : ∀ (s : laurentSubalgebra ℤ ℚ) (x y), Ψ (s • x) y = ι s * Ψ x y)
    (hr : ∀ (s : laurentSubalgebra ℤ ℚ) (x y), Ψ x (s • y) = ι s * Ψ x y)
    (hfac : ∀ i n, ∃ r : laurentSubalgebra ℤ ℚ, (r : RatFunc ℚ) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n ∧
        r • D (i, n) = D (i, 1) ^ n)
    (hform : ∀ u v : List I, Ψ (u.map fun i => D (i, 1)).prod (v.map fun i => D (i, 1)).prod =
      ι (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)))
    (x y : FreeAlgebra (laurentSubalgebra ℤ ℚ) (I × ℕ)) :
    Ψ (FreeAlgebra.lift _ D x) (FreeAlgebra.lift _ D y) =
      ι (form C (FreeAlgebra.lift _ (dividedPower C) x : LusztigAlgebraB C)
        (FreeAlgebra.lift _ (dividedPower C) y : LusztigAlgebraB C)) := by
  have hmem : ∀ x : FreeAlgebra (laurentSubalgebra ℤ ℚ) (I × ℕ),
      x ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
        ((Submonoid.closure (Set.range (FreeAlgebra.ι (laurentSubalgebra ℤ ℚ) : I × ℕ → _)) :
          Submonoid _) : Set (FreeAlgebra (laurentSubalgebra ℤ ℚ) (I × ℕ))) := fun x => by
    rw [← Algebra.adjoin_eq_span, FreeAlgebra.adjoin_range_ι]
    trivial
  induction hmem x, hmem y using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨r, u, hr0, h1, h2⟩ := exists_smul_lift_eq hfac hx
    obtain ⟨r', u', hr0', h1', h2'⟩ := exists_smul_lift_eq hfac hy
    have h := hform u u'
    rw [← h2, ← h2', ← form_mk, ← h1, ← h1', hl, hr, LinearMap.map_smul₂, map_smul (form C _),
      smul_eq_mul, smul_eq_mul, map_mul, map_mul] at h
    have hι : ∀ r : laurentSubalgebra ℤ ℚ, r ≠ 0 → ι r ≠ 0 := fun r hr =>
      (map_ne_zero ι).2 fun h0 => hr (Subtype.ext h0)
    exact mul_left_cancel₀ (hι r' hr0') (mul_left_cancel₀ (hι r hr0) h)
  | zero_left y hy => simp
  | zero_right x hx => simp
  | add_left x x' y hx hx' hy h h' =>
    rw [map_add, map_add, map_add, AddMonoidHom.add_apply, h, h', Subalgebra.coe_add, map_add,
      LinearMap.add_apply, map_add]
  | add_right x y y' hx hy hy' h h' =>
    rw [map_add, map_add, map_add, h, h', Subalgebra.coe_add, map_add, map_add]
  | smul_left r x y hx hy h =>
    rw [AlgHom.map_smul_of_tower, hl, h, AlgHom.map_smul_of_tower]
    change _ = ι (form C ((r : RatFunc ℚ) • _) _)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  | smul_right r x y hx hy h =>
    rw [AlgHom.map_smul_of_tower, hr, h, AlgHom.map_smul_of_tower]
    change _ = ι (form C _ ((r : RatFunc ℚ) • _))
    rw [map_smul, smul_eq_mul, map_mul]

/-- **A ring with a nondegenerate pairing that agrees with Lusztig's form on words is Lusztig's
integral form.** -/
theorem exists_algEquiv_of_pairing
    (hl : ∀ (s : laurentSubalgebra ℤ ℚ) (x y), Ψ (s • x) y = ι s * Ψ x y)
    (hr : ∀ (s : laurentSubalgebra ℤ ℚ) (x y), Ψ x (s • y) = ι s * Ψ x y)
    (hfac : ∀ i n, ∃ r : laurentSubalgebra ℤ ℚ, (r : RatFunc ℚ) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) n ∧
        r • D (i, n) = D (i, 1) ^ n)
    (hform : ∀ u v : List I, Ψ (u.map fun i => D (i, 1)).prod (v.map fun i => D (i, 1)).prod =
      ι (LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v)))
    (hK : ∀ x, (∀ y, Ψ x y = 0) → x = 0)
    (hD : Algebra.adjoin (laurentSubalgebra ℤ ℚ) (Set.range D) = ⊤) :
    ∃ γ : integralForm C ≃ₐ[laurentSubalgebra ℤ ℚ] K, (∀ p, γ (dividedPower C p) = D p) ∧
      ∀ x y : integralForm C, Ψ (γ x) (γ y) =
        ι (form C (x : LusztigAlgebraB C) (y : LusztigAlgebraB C)) := by
  let α := FreeAlgebra.lift (laurentSubalgebra ℤ ℚ) (dividedPower C)
  let β := FreeAlgebra.lift (laurentSubalgebra ℤ ℚ) D
  have hα : Function.Surjective α := (AlgHom.range_eq_top _).1 <|
    (Algebra.adjoin_range_eq_range_freeAlgebra_lift _ _ _).symm.trans (adjoin_range_dividedPower C)
  have hβ : Function.Surjective β := (AlgHom.range_eq_top _).1 <|
    (Algebra.adjoin_range_eq_range_freeAlgebra_lift _ _ _).symm.trans hD
  have hker : RingHom.ker α = RingHom.ker β := by
    ext x
    refine ⟨fun hx => hK _ fun y => ?_,
      fun hx => Subtype.ext (eq_zero_of_form_eq_zero _ fun z => ?_)⟩
    · obtain ⟨y, rfl⟩ := hβ y
      have h := apply_lift_eq_form hl hr hfac hform x y
      rwa [show FreeAlgebra.lift _ (dividedPower C) x = 0 from hx, ZeroMemClass.coe_zero, map_zero,
        LinearMap.zero_apply, map_zero] at h
    · obtain ⟨s, hs, hsz⟩ := KLRAlgebra.exists_smul_mem_span_word C z
      have hle : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range fun w : List I =>
          mk C (LusztigFree.word w)) ≤ Subalgebra.toSubmodule (integralForm C) :=
        Submodule.span_le.2 (by
          rintro _ ⟨w, rfl⟩
          exact mk_word_mem_integralForm _ _ w)
      obtain ⟨y, hy⟩ := hα ⟨s • z, hle hsz⟩
      have h := apply_lift_eq_form hl hr hfac hform x y
      rw [show FreeAlgebra.lift _ D x = 0 from hx, map_zero, AddMonoidHom.zero_apply,
        show FreeAlgebra.lift _ (dividedPower C) y = _ from hy] at h
      have h1 := (map_eq_zero_iff ι ι.injective).1 h.symm
      change form C (α x : LusztigAlgebraB C) ((s : RatFunc ℚ) • z) = 0 at h1
      rw [map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left fun h0 => hs (Subtype.ext h0)
  let γ := (Ideal.quotientKerAlgEquivOfSurjective hα).symm.trans
    ((Ideal.quotientEquivAlgOfEq _ hker).trans (Ideal.quotientKerAlgEquivOfSurjective hβ))
  have hγ : ∀ x, γ (α x) = β x := fun x => by
    have h : (Ideal.quotientKerAlgEquivOfSurjective hα).symm (α x) = Ideal.Quotient.mk _ x := by
      rw [AlgEquiv.symm_apply_eq, Ideal.quotientKerAlgEquivOfSurjective_mk]
    rw [AlgEquiv.trans_apply, h]
    rfl
  refine ⟨γ, fun p => ?_, fun x y => ?_⟩
  · have h := hγ (FreeAlgebra.ι _ p)
    rwa [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h
  · obtain ⟨x, rfl⟩ := hα x
    obtain ⟨y, rfl⟩ := hα y
    rw [hγ, hγ]
    exact apply_lift_eq_form hl hr hfac hform x y

end FurtherTheorems.CanonicalBasis

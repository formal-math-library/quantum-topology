/-
Least order of a recursion from its value at `q = 1`.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.RecursionAlgebra
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Least order from the value at `q = 1`

In the operators `∑ α_i(Q) E ^ i`, `E Q = q Q E`, an operator killing a sequence is, up to a
coefficient on the left, a left multiple of one of least order.  Modulo `q - 1` the product is
that of commutative polynomials, so if the value of the operator at `q = 1` is a coefficient
times a prime polynomial of its full order, no operator of smaller order kills the sequence.
Killing is meant for all large `n`, so that coefficients on the left can be cancelled.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_C_mul_eq_skewMul`: division on the right;
* `Homfly.SymColour.natDegree_le_of_prime_at_one`: the criterion.
-/

noncomputable section

open Polynomial Finset

namespace Homfly.SymColour

variable {R D K : Type*} [CommRing R] [CommRing D] [Field K]

/-- The substitution `Q ↦ c Q`. -/
def scaleVar (c : R) : R[X] →+* R[X] :=
  compRingHom (C c * X)

/-- The operator `E ^ j β`. -/
def shiftMul (q : R) (j : ℕ) (β : R[X][X]) : R[X][X] :=
  Polynomial.X ^ j * β.map (scaleVar (q ^ j))

/-- The product `(∑ j < N, δ_j E ^ j) β` of operators. -/
def skewMul (q : R) (N : ℕ) (δ : ℕ → R[X]) (β : R[X][X]) : R[X][X] :=
  ∑ j ∈ range N, C (δ j) * shiftMul q j β

/-- The operator kills the sequence from some place on. -/
def KillsEventually (ι : R →+* K) (q : R) (f : ℕ → K) (α : R[X][X]) : Prop :=
  ∃ n₀, ∀ n, n₀ ≤ n → opValue (ι q) f n (α.map (mapRingHom ι)) = 0

/-- The values of a shifted operator. -/
theorem opValue_map_shiftMul (ι : R →+* K) (q : R) (f : ℕ → K) (n j : ℕ) (β : R[X][X]) :
    opValue (ι q) f n ((shiftMul q j β).map (mapRingHom ι)) =
      opValue (ι q) f (n + j) (β.map (mapRingHom ι)) := by
  induction β using Polynomial.induction_on' with
  | add β β' h h' =>
    have hadd : ∀ (m : ℕ) (γ δ : K[X][X]),
        opValue (ι q) f m (γ + δ) = opValue (ι q) f m γ + opValue (ι q) f m δ := fun m γ δ =>
      sum_add_index γ δ _ (fun i => by simp) fun i c d => by simp [eval_add, add_mul]
    rw [shiftMul, Polynomial.map_add, mul_add, Polynomial.map_add, ← shiftMul, ← shiftMul, hadd,
      h, h', Polynomial.map_add, hadd]
  | monomial i p =>
    simp only [shiftMul, map_monomial, X_pow_mul_monomial, coe_mapRingHom]
    rw [opValue, opValue, sum_monomial_index _ _ (by simp), sum_monomial_index _ _ (by simp)]
    simp only [scaleVar, coe_compRingHom, eval_map, eval₂_comp, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X, map_pow]
    rw [← pow_add, add_comm j n, add_assoc, add_comm j i]

variable {ι : R →+* K} {q : R} {f : ℕ → K}

/-- The operators killing eventually are closed under the operations used by division. -/
theorem KillsEventually.sub_shiftMul {α β : R[X][X]} (hα : KillsEventually ι q f α)
    (hβ : KillsEventually ι q f β) (u w : R[X]) (j : ℕ) :
    KillsEventually ι q f (C u * α - C w * shiftMul q j β) := by
  obtain ⟨n₁, h₁⟩ := hα
  obtain ⟨n₂, h₂⟩ := hβ
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, opValue_sub,
    opValue_C_mul, opValue_C_mul, h₁ n (by omega), opValue_map_shiftMul, h₂ _ (by omega),
    mul_zero, mul_zero, sub_zero]

/-- The substitution `Q ↦ c Q` is injective for `c ≠ 0`. -/
theorem scaleVar_ne_zero [IsDomain R] {c : R} (hc : c ≠ 0) {p : R[X]} (hp : p ≠ 0) :
    scaleVar c p ≠ 0 := by
  rw [scaleVar, coe_compRingHom, ← leadingCoeff_ne_zero,
    leadingCoeff_comp (by rw [natDegree_C_mul_X _ hc]; exact one_ne_zero)]
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hp) (pow_ne_zero _ (by simpa using hc))

/-- **Division on the right by an operator of least order.** -/
theorem exists_C_mul_eq_skewMul [IsDomain R] (hq : q ≠ 0) {β : R[X][X]} (hβ : β ≠ 0)
    (hkβ : KillsEventually ι q f β)
    (hmin : ∀ ε, KillsEventually ι q f ε → ε.natDegree < β.natDegree → ε = 0) :
    ∀ (N : ℕ) (α : R[X][X]), KillsEventually ι q f α → α.natDegree < N + β.natDegree →
      ∃ (s : R[X]) (δ : ℕ → R[X]), s ≠ 0 ∧ C s * α = skewMul q N δ β := by
  intro N
  induction N with
  | zero =>
    intro α hα hdeg
    exact ⟨1, 0, one_ne_zero, by simp [skewMul, hmin α hα (by omega)]⟩
  | succ N ih =>
    intro α hα hdeg
    set l := scaleVar (q ^ N) β.leadingCoeff with hl
    have hl0 : l ≠ 0 := scaleVar_ne_zero (pow_ne_zero _ hq) (leadingCoeff_ne_zero.2 hβ)
    set ε := C l * α - C (α.coeff (N + β.natDegree)) * shiftMul q N β with hε
    rcases Nat.eq_zero_or_pos (N + β.natDegree) with h0 | h0
    · obtain ⟨rfl, hd⟩ : N = 0 ∧ β.natDegree = 0 := by omega
      refine ⟨l, fun _ => α.coeff 0, hl0, ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a, α = C a := ⟨_, eq_C_of_natDegree_le_zero (by omega)⟩
      obtain ⟨b, rfl⟩ : ∃ b, β = C b := ⟨_, eq_C_of_natDegree_le_zero (by omega)⟩
      rw [hl, leadingCoeff_C]
      simp [skewMul, shiftMul, mul_comm (C a)]
    have hdε : ε.natDegree < N + β.natDegree := by
      refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 (fun m hm => ?_))
        (Nat.sub_one_lt_of_lt h0)
      rw [hε, coeff_sub, coeff_C_mul, coeff_C_mul, shiftMul, coeff_X_pow_mul', if_pos (by omega),
        coeff_map]
      rcases (show m = N + β.natDegree ∨ N + β.natDegree < m by omega) with rfl | hm'
      · rw [Nat.add_sub_cancel_left, coeff_natDegree, ← hl]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (show α.natDegree < m by omega),
          coeff_eq_zero_of_natDegree_lt (show β.natDegree < m - N by omega), map_zero]
        ring
    obtain ⟨s, δ, hs, he⟩ := ih ε (hα.sub_shiftMul hkβ _ _ _) hdε
    refine ⟨s * l, Function.update δ N (s * α.coeff (N + β.natDegree)), mul_ne_zero hs hl0, ?_⟩
    rw [skewMul, sum_range_succ, Function.update_self]
    rw [sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_range.1 hj).ne], ← skewMul, ← he, hε, map_mul, map_mul]
    ring

variable {ψ : R →+* D} {p : R}

/-- A polynomial vanishes at `q = 1` exactly when `q - 1` divides it. -/
theorem C_dvd_of_map_eq_zero (hker : ∀ r, ψ r = 0 → p ∣ r) {u : R[X]} (h : u.map ψ = 0) :
    C p ∣ u :=
  (C_dvd_iff_dvd_coeff _ _).2 fun i => hker _ (by simpa using congrArg (fun v => v.coeff i) h)

/-- Modulo `q - 1` the product of operators is that of polynomials. -/
theorem map_skewMul (hψ : ψ q = 1) (N : ℕ) (δ : ℕ → R[X]) (β : R[X][X]) :
    (skewMul q N δ β).map (mapRingHom ψ) =
      (∑ j ∈ range N, C ((δ j).map ψ) * Polynomial.X ^ j) * β.map (mapRingHom ψ) := by
  have h : ∀ j, (mapRingHom ψ).comp (scaleVar (q ^ j)) = mapRingHom ψ := fun j => by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [scaleVar, hψ]
  simp only [skewMul, Polynomial.map_sum, Finset.sum_mul, Polynomial.map_mul, map_C, shiftMul,
    Polynomial.map_pow, map_X, mul_assoc, Polynomial.map_map, h, coe_mapRingHom]

/-- A relation of division can be reduced modulo `q - 1`. -/
theorem exists_map_eq_mul [IsDomain R] [UniqueFactorizationMonoid R] [IsDomain D]
    (hψ : ψ q = 1) (hp : p ≠ 0) (hψp : ψ p = 0) (hker : ∀ r, ψ r = 0 → p ∣ r)
    {N : ℕ} {α β : R[X][X]} (hβ : β.map (mapRingHom ψ) ≠ 0)
    {s : R[X]} (hs : s ≠ 0) (δ : ℕ → R[X]) (h : C s * α = skewMul q N δ β) :
    ∃ (t : D[X]) (g : D[X][X]), t ≠ 0 ∧ g.natDegree ≤ N - 1 ∧
      C t * α.map (mapRingHom ψ) = g * β.map (mapRingHom ψ) := by
  induction s using WellFounded.induction (wellFounded_dvdNotUnit (α := R[X])) generalizing δ with
  | _ s ih =>
    have hmap := congrArg (Polynomial.map (mapRingHom ψ)) h
    rw [map_skewMul hψ, Polynomial.map_mul, map_C] at hmap
    by_cases h0 : s.map ψ = 0
    · simp only [coe_mapRingHom, h0, map_zero, zero_mul] at hmap
      have hg := (mul_eq_zero.1 hmap.symm).resolve_right hβ
      have hδ : ∀ j < N, ∃ d, δ j = C p * d := fun j hj => by
        refine C_dvd_of_map_eq_zero hker ?_
        have := congrArg (fun v => v.coeff j) hg
        simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, hj] using this
      choose d hd using hδ
      obtain ⟨s', rfl⟩ := C_dvd_of_map_eq_zero hker h0
      refine ih s' ⟨right_ne_zero_of_mul hs, C p, fun hu => ?_, mul_comm _ _⟩
        (right_ne_zero_of_mul hs) (fun j => if hj : j < N then d j hj else 0) ?_
      · exact not_isUnit_zero (hψp ▸ (isUnit_C.1 hu).map ψ)
      · refine mul_left_cancel₀ (C_ne_zero.2 (C_ne_zero.2 hp)) ?_
        rw [← mul_assoc, ← map_mul, h, skewMul, skewMul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [dif_pos (Finset.mem_range.1 hj), ← mul_assoc, ← map_mul, ← hd]
    · refine ⟨_, _, h0, natDegree_sum_le_of_forall_le _ _ fun j hj => ?_, hmap⟩
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hj; omega)

/-- A primitive operator does not vanish at `q = 1`. -/
theorem map_ne_zero_of_isPrimitive (hψp : ψ p = 0) [Nontrivial D] (hker : ∀ r, ψ r = 0 → p ∣ r)
    {β : R[X][X]} (hβ : β.IsPrimitive) : β.map (mapRingHom ψ) ≠ 0 := fun h => by
  have hu := hβ (C p) ((C_dvd_iff_dvd_coeff _ _).2 fun i => C_dvd_of_map_eq_zero hker
    (by simpa using congrArg (fun v => v.coeff i) h))
  exact not_isUnit_zero (hψp ▸ (isUnit_C.1 hu).map ψ)

/-- **Least order from a prime value at `q = 1`.**  The operator `α` kills the sequence, its
value at `q = 1` is a nonzero coefficient times the prime `g` of the same degree, and infinitely
many terms of the sequence are not zero: then no nonzero operator of smaller order kills it, over
the field. -/
theorem natDegree_le_of_prime_at_one [IsDomain R] [UniqueFactorizationMonoid R] [IsDomain D]
    [Algebra R K] [IsFractionRing R K] (hι : ι = algebraMap R K)
    (hq : Function.Injective fun n : ℕ => ι q ^ n) (hψ : ψ q = 1) (hp : p ≠ 0) (hψp : ψ p = 0)
    (hker : ∀ r, ψ r = 0 → p ∣ r) {α : R[X][X]} (hα : KillsEventually ι q f α)
    {k : D[X]} {g : D[X][X]} (hk : k ≠ 0) (hg : Prime g) (hdeg : g.natDegree = α.natDegree)
    (hat : α.map (mapRingHom ψ) = C k * g) (hf : {n | f n ≠ 0}.Infinite)
    {β : K[X][X]} (hβ : β ≠ 0) (hrec : QHolonomic.IsRecursion (ι q) f β) :
    α.natDegree ≤ β.natDegree := by
  classical
  by_contra hlt
  have hprim : ∀ γ : K[X][X], γ ≠ 0 → (∃ n₀, ∀ n, n₀ ≤ n → opValue (ι q) f n γ = 0) →
      ∃ γ₀ : R[X][X], γ₀.IsPrimitive ∧ γ₀.natDegree ≤ γ.natDegree ∧
        KillsEventually ι q f γ₀ := by
    intro γ hγ hkill
    obtain ⟨c, γ₀, hc, hγ₀, rfl⟩ := exists_isPrimitive (R := R) hγ
    refine ⟨γ₀, hγ₀, ?_, ?_⟩
    · rw [natDegree_C_mul hc, opMap, coe_mapRingHom, natDegree_map_eq_of_injective
        (map_injective _ (IsFractionRing.injective R K))]
    · obtain ⟨n₀, hn₀⟩ := hkill
      obtain ⟨n₁, hn₁⟩ := ((c.roots.toFinset.finite_toSet.subset
        fun x (hx : c.eval x = 0) => Multiset.mem_toFinset.2 ((mem_roots hc).2 hx)).preimage
          hq.injOn).bddAbove
      refine ⟨max n₀ (n₁ + 1), fun n hn => ?_⟩
      have h1 := hn₀ n (by omega)
      rw [opValue_C_mul, mul_eq_zero] at h1
      subst hι
      exact h1.resolve_left fun h0 => absurd (hn₁ h0) (by omega)
  obtain ⟨γ₁, h₁, hd₁, hk₁⟩ := hprim β hβ ⟨0, fun n _ => hrec n⟩
  have hex : ∃ d, ∃ γ : R[X][X], γ ≠ 0 ∧ KillsEventually ι q f γ ∧ γ.natDegree = d :=
    ⟨_, γ₁, h₁.ne_zero, hk₁, rfl⟩
  obtain ⟨γ₂, h₂, hk₂, hd₂⟩ := Nat.find_spec hex
  have hinj : Function.Injective (mapRingHom ι) := by
    subst hι
    exact map_injective _ (IsFractionRing.injective R K)
  obtain ⟨γ, hγ, hd, hkγ⟩ := hprim (γ₂.map (mapRingHom ι))
    ((Polynomial.map_ne_zero_iff hinj).2 h₂) hk₂
  rw [natDegree_map_eq_of_injective hinj, hd₂] at hd
  have hmin : ∀ ε, KillsEventually ι q f ε → ε.natDegree < γ.natDegree → ε = 0 := fun ε hε hl =>
    by_contra fun hne => absurd (Nat.find_le ⟨ε, hne, hε, rfl⟩ : Nat.find hex ≤ _) (by omega)
  have hsmall : γ.natDegree < α.natDegree := by
    have := Nat.find_le (h := hex) ⟨γ₁, h₁.ne_zero, hk₁, rfl⟩
    omega
  have hqR : q ≠ 0 := fun h0 => by simp [h0] at hψ
  obtain ⟨s, δ, hs, he⟩ := exists_C_mul_eq_skewMul hqR hγ.ne_zero hkγ hmin
    (α.natDegree + 1 - γ.natDegree) α hα (by omega)
  have hγ0 := map_ne_zero_of_isPrimitive hψp hker hγ
  obtain ⟨t, G, ht, hG, heq⟩ := exists_map_eq_mul hψ hp hψp hker hγ0 hs δ he
  have hγpos : γ.natDegree ≠ 0 := fun h0 => by
    obtain ⟨n₀, hn₀⟩ := hkγ
    rw [eq_C_of_natDegree_eq_zero h0, map_C] at hn₀
    refine hγ.ne_zero ((eq_C_of_natDegree_eq_zero h0).trans ?_)
    rw [← (Polynomial.map_eq_zero_iff hinj), map_C, C_eq_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot _ (((hf.sdiff (Set.finite_lt_nat n₀)).image
      hq.injOn).mono ?_)
    rintro _ ⟨n, ⟨hn, hn'⟩, rfl⟩
    have := hn₀ n (not_lt.1 hn')
    rw [opValue, sum_C_index (by simp), add_zero, smul_eq_mul, mul_eq_zero] at this
    exact this.resolve_right hn
  rw [hat, ← mul_assoc, ← map_mul] at heq
  have hne : G * γ.map (mapRingHom ψ) ≠ 0 :=
    heq ▸ mul_ne_zero (C_ne_zero.2 (mul_ne_zero ht hk)) hg.ne_zero
  rcases hg.dvd_or_dvd (heq ▸ dvd_mul_left g _) with h | h
  · have := natDegree_le_of_dvd h (left_ne_zero_of_mul hne)
    omega
  · have := (natDegree_le_of_dvd h hγ0).trans natDegree_map_le
    omega

end Homfly.SymColour

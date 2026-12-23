/-
Drinfeld's unitarization of a universal R-matrix, in ring-theoretic form.
-/
import Canon.Lemmas.Hadic.InvSqrt

/-!
# Unitarization of an R-matrix

Let `T` be a separated and complete algebra over `k⟦X⟧`, `h = X`, with an involution `τ` (the
flip of a completed tensor square), and let `R ≡ 1` modulo `h` be an element of `T`.  Drinfeld's
unitarization of `R` is `R̃ = R (R₂₁ R) ^ (-1/2)`, where `R₂₁ = τ R`.  This file proves, for
abstract algebra maps in the roles of the leg embeddings and of the coproduct applied to a leg,
the three identities that make `R̃` a coboundary structure when `R` is a universal R-matrix.

## Main statements

* `Hadic.commute_map_mul_self`: `R₂₁ R` commutes with every `y` with `R y = τ(y) R`.
* `Hadic.mul_invSqrt_mul_of_mul_eq`: `R̃ y = τ(y) R̃` for such `y`.
* `Hadic.mul_invSqrt_mul_map_eq_one`: `R̃ R̃₂₁ = 1`.
* `Hadic.map_mul_invSqrt_mul_map_eq`: `R̃₁₂ (Δ ⊗ id)(R̃) = R̃₂₃ (id ⊗ Δ)(R̃)`, from the same
  identity for `R` and for the inverse of `R₂₁`.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] [Algebra ℚ k] {T : Type*} [Ring T] [Algebra k⟦X⟧ T]

omit [Algebra ℚ k] in
/-- An algebra map preserves the elements `≡ 1` modulo `h`. -/
theorem exists_map_eq_one_add_X_smul {L : Type*} [Ring L] [Algebra k⟦X⟧ L] (φ : T →ₐ[k⟦X⟧] L)
    {x : T} (hx : ∃ c : T, x = 1 + (X : k⟦X⟧) • c) :
    ∃ c : L, φ x = 1 + (X : k⟦X⟧) • c := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨φ c, by rw [map_add, map_one, map_smul]⟩

omit [Algebra ℚ k] in
/-- A product of two elements `≡ 1` modulo `h` is `≡ 1` modulo `h`. -/
theorem exists_mul_eq_one_add_X_smul {x y : T} (hx : ∃ c : T, x = 1 + (X : k⟦X⟧) • c)
    (hy : ∃ c : T, y = 1 + (X : k⟦X⟧) • c) : ∃ c : T, x * y = 1 + (X : k⟦X⟧) • c := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  refine ⟨c + c' + c * ((X : k⟦X⟧) • c'), ?_⟩
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, smul_add, smul_add]
  abel

omit [Algebra ℚ k] in
/-- If `R y = τ(y) R` for an involution `τ`, then `τ(R) R` commutes with `y`. -/
theorem commute_map_mul_self (τ : T →ₐ[k⟦X⟧] T) (hτ : ∀ x, τ (τ x) = x) {R y : T}
    (h : R * y = τ y * R) : Commute (τ R * R) y := by
  have h' : τ R * τ y = y * τ R := by
    have := congrArg τ h
    rwa [map_mul, map_mul, hτ] at this
  rw [commute_iff_eq, mul_assoc, h, ← mul_assoc, h', mul_assoc]

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) T]

/-- If `R y = τ(y) R` for an involution `τ` and `R ≡ 1` modulo `h`, then the unitarization
`R̃ = R (τ(R) R) ^ (-1/2)` satisfies `R̃ y = τ(y) R̃`. -/
theorem mul_invSqrt_mul_of_mul_eq (τ : T →ₐ[k⟦X⟧] T) (hτ : ∀ x, τ (τ x) = x) {R y : T}
    (hR : ∃ c : T, R = 1 + (X : k⟦X⟧) • c) (h : R * y = τ y * R) :
    R * invSqrt k (τ R * R) * y = τ y * (R * invSqrt k (τ R * R)) := by
  have hM : ∃ c : T, τ R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul (exists_map_eq_one_add_X_smul τ hR) hR
  rw [mul_assoc, (commute_invSqrt hM (commute_map_mul_self τ hτ h)).eq, ← mul_assoc, h, mul_assoc]

/-- The unitarization `R̃ = R (τ(R) R) ^ (-1/2)` of an element `R ≡ 1` modulo `h` satisfies
`R̃ τ(R̃) = 1`, for an involution `τ`. -/
theorem mul_invSqrt_mul_map_eq_one (τ : T →ₐ[k⟦X⟧] T) (hτ : ∀ x, τ (τ x) = x) {R : T}
    (hR : ∃ c : T, R = 1 + (X : k⟦X⟧) • c) :
    R * invSqrt k (τ R * R) * τ (R * invSqrt k (τ R * R)) = 1 := by
  have hM : ∃ c : T, τ R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul (exists_map_eq_one_add_X_smul τ hR) hR
  have hτM : τ (τ R * R) = R * τ R := by rw [map_mul, hτ]
  have hM' : ∃ c : T, R * τ R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul hR (exists_map_eq_one_add_X_smul τ hR)
  have hτN : τ (invSqrt k (τ R * R)) = invSqrt k (R * τ R) := by
    rw [map_invSqrt τ hM, hτM]
  have hNR : invSqrt k (R * τ R) * R = R * invSqrt k (τ R * R) :=
    invSqrt_mul_of_mul_eq hM' hM (mul_assoc _ _ _)
  have hcomm : Commute (invSqrt k (R * τ R)) (R * τ R) :=
    commute_invSqrt hM' (Commute.refl _)
  calc R * invSqrt k (τ R * R) * τ (R * invSqrt k (τ R * R))
      = invSqrt k (R * τ R) * R * (τ R * invSqrt k (R * τ R)) := by
        rw [map_mul, hτN, hNR]
    _ = invSqrt k (R * τ R) * (R * τ R) * invSqrt k (R * τ R) := by
        simp only [mul_assoc]
    _ = invSqrt k (R * τ R) * invSqrt k (R * τ R) * (R * τ R) := by
        rw [mul_assoc _ (R * τ R), hcomm.symm.eq, ← mul_assoc]
    _ = 1 := invSqrt_mul_self_mul hM'

variable {L L' : Type*} [Ring L] [Algebra k⟦X⟧ L] [Ring L'] [Algebra k⟦X⟧ L']
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L']

omit [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) T]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) L'] in
/-- If `α` sends `i(V) d(V)` to `i'(V) d'(V)` for a two-sided inverse `V` of `W`, then it sends
`d(W) i(W)` to `d'(W) i'(W)`: both are the inverses. -/
theorem map_map_mul_map_of_inverse (i d : T →ₐ[k⟦X⟧] L) (i' d' : T →ₐ[k⟦X⟧] L')
    (α : L →ₐ[k⟦X⟧] L') {V W : T} (hVW : V * W = 1) (hWV : W * V = 1)
    (h : α (i V * d V) = i' V * d' V) : α (d W * i W) = d' W * i' W := by
  have e1 : i V * d V * (d W * i W) = 1 := by
    rw [mul_assoc, ← mul_assoc (d V), ← map_mul, hVW, map_one, one_mul, ← map_mul, hVW, map_one]
  have e2 : d' W * i' W * (i' V * d' V) = 1 := by
    rw [mul_assoc, ← mul_assoc (i' W), ← map_mul, hWV, map_one, one_mul, ← map_mul, hWV, map_one]
  have e3 : i' V * d' V * α (d W * i W) = 1 := by
    rw [← h, ← map_mul, e1, map_one]
  calc α (d W * i W) = d' W * i' W * (i' V * d' V) * α (d W * i W) := by rw [e2, one_mul]
    _ = d' W * i' W := by rw [mul_assoc, e3, mul_one]

/-- **The third identity of a coboundary structure for the unitarization.**  Let `τ` be an
involution of `T`, let `i`, `d : T → L` and `i'`, `d' : T → L'` be algebra maps in the roles of
`x ↦ x₁₂`, `Δ ⊗ id`, `x ↦ x₂₃` and `id ⊗ Δ`, and `α : L → L'` one in the role of the
associativity map.  Let `R ≡ 1` modulo `h` be such that `M = τ(R) R` and its inverse square root
satisfy `i(M) d(z) = d(z) i(M)` and `i'(M) d'(z) = d'(z) i'(M)` for all `z`, and such that `R` and
a two-sided inverse `V` of `τ(R)` satisfy `α(i(x) d(x)) = i'(x) d'(x)`.  Then the unitarization
`R̃ = R M ^ (-1/2)` satisfies `α(i(R̃) d(R̃)) = i'(R̃) d'(R̃)`. -/
theorem map_mul_invSqrt_mul_map_eq (τ : T →ₐ[k⟦X⟧] T) (i d : T →ₐ[k⟦X⟧] L)
    (i' d' : T →ₐ[k⟦X⟧] L') (α : L →ₐ[k⟦X⟧] L') {R V : T}
    (hR : ∃ c : T, R = 1 + (X : k⟦X⟧) • c) (hVR : V * τ R = 1) (hRV : τ R * V = 1)
    (hi : ∀ z, i (τ R * R) * d z = d z * i (τ R * R))
    (hi' : ∀ z, i' (τ R * R) * d' z = d' z * i' (τ R * R))
    (hiN : ∀ z, i (invSqrt k (τ R * R)) * d z = d z * i (invSqrt k (τ R * R)))
    (hiN' : ∀ z, i' (invSqrt k (τ R * R)) * d' z = d' z * i' (invSqrt k (τ R * R)))
    (hY : α (i R * d R) = i' R * d' R) (hYV : α (i V * d V) = i' V * d' V) :
    α (i (R * invSqrt k (τ R * R)) * d (R * invSqrt k (τ R * R))) =
      i' (R * invSqrt k (τ R * R)) * d' (R * invSqrt k (τ R * R)) := by
  have hM : ∃ c : T, τ R * R = 1 + (X : k⟦X⟧) • c :=
    exists_mul_eq_one_add_X_smul (exists_map_eq_one_add_X_smul τ hR) hR
  set M : T := τ R * R with hMdef
  set N : T := invSqrt k M with hNdef
  -- the two sides split into the parts of `R` and of `N`
  have eL : i (R * N) * d (R * N) = i R * d R * (i N * d N) := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (i N), hiN, mul_assoc, ← mul_assoc]
  have eR : i' (R * N) * d' (R * N) = i' R * d' R * (i' N * d' N) := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (i' N), hiN', mul_assoc, ← mul_assoc]
  -- the part of `M`
  have hYW : α (d (τ R) * i (τ R)) = d' (τ R) * i' (τ R) :=
    map_map_mul_map_of_inverse i d i' d' α hVR hRV hYV
  have eM : α (i M * d M) = i' M * d' M := by
    have e1 : i M * d M = d (τ R) * i (τ R) * (i R * d R) := by
      rw [hMdef, map_mul d, ← mul_assoc, hi, mul_assoc (d (τ R)), map_mul i, mul_assoc,
        mul_assoc]
    have e2 : i' M * d' M = d' (τ R) * i' (τ R) * (i' R * d' R) := by
      rw [hMdef, map_mul d', ← mul_assoc, hi', mul_assoc (d' (τ R)), map_mul i', mul_assoc,
        mul_assoc]
    rw [e1, map_mul, hYW, hY, e2]
  -- the part of `N`, by the uniqueness of inverse square roots
  have eN : α (i N * d N) = i' N * d' N := by
    have h1 : i N * d N = invSqrt k (i M * d M) := by
      rw [hNdef, map_invSqrt i hM, map_invSqrt d hM]
      exact (invSqrt_mul (exists_map_eq_one_add_X_smul i hM)
        (exists_map_eq_one_add_X_smul d hM) (hi M)).symm
    have h2 : i' N * d' N = invSqrt k (i' M * d' M) := by
      rw [hNdef, map_invSqrt i' hM, map_invSqrt d' hM]
      exact (invSqrt_mul (exists_map_eq_one_add_X_smul i' hM)
        (exists_map_eq_one_add_X_smul d' hM) (hi' M)).symm
    rw [h1, h2, map_invSqrt α (exists_mul_eq_one_add_X_smul
      (exists_map_eq_one_add_X_smul i hM) (exists_map_eq_one_add_X_smul d hM)), eM]
  rw [eL, eR, map_mul, hY, eN]

end Hadic

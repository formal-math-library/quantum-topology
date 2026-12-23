/-
Elements of a topological Hopf algebra that are primitive modulo `h`.
-/
import Canon.Lemmas.Hadic.Antipode

/-!
# Primitive elements modulo `h`

Let `A` be an algebra over `k⟦X⟧`, `h = X`, with a coproduct `Δ : A → A ⊗̂ A` into the completed
tensor square, a counit `ε : A → k⟦X⟧` and a linear map `S : A → A`.  An element `a` of `A` is
primitive modulo `h` when `Δ a ≡ a ⊗̂ 1 + 1 ⊗̂ a`, `ε a ≡ 0` and `S a ≡ -a` modulo the multiples
of `h` (`Hadic.IsPrimitiveModH`).  The elements that are primitive modulo `h` form a submodule
that contains the multiples of `h` and, when `S` reverses products, is closed under
commutators: modulo `h` they form a Lie algebra.  In a topological Hopf algebra over a field
whose unit is not a multiple of `h`, the congruence for `Δ` implies the other two
(`Hadic.IsAntipode.isPrimitiveModH_of_comul`).
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The element `a` is primitive modulo `h`: `Δ a ≡ a ⊗̂ 1 + 1 ⊗̂ a`, `ε a ≡ 0` and `S a ≡ -a`
modulo the multiples of `h`. -/
def IsPrimitiveModH (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (S : A →ₗ[k⟦X⟧] A) (a : A) : Prop :=
  (∃ c : completedTensor k A A, Δ a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) ∧
    (∃ r : k⟦X⟧, ε a = X * r) ∧ ∃ b : A, S a = -a + (X : k⟦X⟧) • b

variable {k} {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- `⊗̂` is subtractive in the first argument. -/
theorem sub_tmul {B : Type*} [Ring B] [Algebra k⟦X⟧ B] (a a' : A) (b : B) :
    tmul k (a - a') b = tmul k a b - tmul k a' b := by
  rw [eq_sub_iff_add_eq, ← add_tmul, sub_add_cancel]

/-- `⊗̂` is subtractive in the second argument. -/
theorem tmul_sub {B : Type*} [Ring B] [Algebra k⟦X⟧ B] (a : A) (b b' : B) :
    tmul k a (b - b') = tmul k a b - tmul k a b' := by
  rw [eq_sub_iff_add_eq, ← tmul_add, sub_add_cancel]

/-- Every multiple of `h` is primitive modulo `h`. -/
theorem isPrimitiveModH_X_smul (v : A) : IsPrimitiveModH k Δ ε S ((X : k⟦X⟧) • v) := by
  refine ⟨⟨Δ v - tmul k v 1 - tmul k 1 v, ?_⟩, ⟨ε v, ?_⟩, ⟨S v + v, ?_⟩⟩
  · rw [map_smul, smul_tmul, tmul_smul, smul_sub, smul_sub]
    abel
  · rw [map_smul, smul_eq_mul]
  · rw [map_smul, smul_add]
    abel

/-- Zero is primitive modulo `h`. -/
theorem isPrimitiveModH_zero : IsPrimitiveModH k Δ ε S 0 := by
  have h := isPrimitiveModH_X_smul (Δ := Δ) (ε := ε) (S := S) (0 : A)
  rwa [smul_zero] at h

/-- A sum of two elements that are primitive modulo `h` is primitive modulo `h`. -/
theorem IsPrimitiveModH.add {a b : A} (ha : IsPrimitiveModH k Δ ε S a)
    (hb : IsPrimitiveModH k Δ ε S b) : IsPrimitiveModH k Δ ε S (a + b) := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩, ⟨u, hu⟩⟩ := ha
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩, ⟨v, hv⟩⟩ := hb
  refine ⟨⟨c + d, ?_⟩, ⟨r + s, ?_⟩, ⟨u + v, ?_⟩⟩
  · rw [map_add, hc, hd, add_tmul, tmul_add, smul_add]
    abel
  · rw [map_add, hr, hs, mul_add]
  · rw [map_add, hu, hv, smul_add]
    abel

/-- A multiple, by a power series, of an element that is primitive modulo `h` is primitive
modulo `h`. -/
theorem IsPrimitiveModH.smul {a : A} (ha : IsPrimitiveModH k Δ ε S a) (p : k⟦X⟧) :
    IsPrimitiveModH k Δ ε S (p • a) := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩, ⟨u, hu⟩⟩ := ha
  refine ⟨⟨p • c, ?_⟩, ⟨p * r, ?_⟩, ⟨p • u, ?_⟩⟩
  · rw [map_smul, hc, smul_tmul, tmul_smul, smul_add, smul_add, smul_comm p X c]
  · rw [map_smul, hr, smul_eq_mul]
    ring
  · rw [map_smul, hu, smul_add, smul_neg, smul_comm p X u]

/-- An element that differs by a multiple of `h` from an element that is primitive modulo `h`
is primitive modulo `h`. -/
theorem IsPrimitiveModH.add_X_smul {a : A} (ha : IsPrimitiveModH k Δ ε S a) (v : A) :
    IsPrimitiveModH k Δ ε S (a + (X : k⟦X⟧) • v) :=
  ha.add (isPrimitiveModH_X_smul v)

/-- When `S` reverses products, the commutator of two elements that are primitive modulo `h` is
primitive modulo `h`. -/
theorem IsPrimitiveModH.commutator (hS : ∀ x y : A, S (x * y) = S y * S x) {a b : A}
    (ha : IsPrimitiveModH k Δ ε S a) (hb : IsPrimitiveModH k Δ ε S b) :
    IsPrimitiveModH k Δ ε S (a * b - b * a) := by
  obtain ⟨⟨c, hc⟩, ⟨r, hr⟩, ⟨u, hu⟩⟩ := ha
  obtain ⟨⟨d, hd⟩, ⟨s, hs⟩, ⟨v, hv⟩⟩ := hb
  refine ⟨⟨(tmul k a 1 + tmul k 1 a) * d + c * (tmul k b 1 + tmul k 1 b) + c * ((X : k⟦X⟧) • d) -
      ((tmul k b 1 + tmul k 1 b) * c + d * (tmul k a 1 + tmul k 1 a) + d * ((X : k⟦X⟧) • c)),
      ?_⟩, ⟨0, ?_⟩,
    ⟨-(b * u) - v * a + v * ((X : k⟦X⟧) • u) - (-(a * v) - u * b + u * ((X : k⟦X⟧) • v)), ?_⟩⟩
  · rw [map_sub, map_mul, map_mul, hc, hd]
    simp only [add_mul, mul_add, tmul_mul_tmul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, sub_tmul, tmul_sub]
    abel
  · rw [map_sub, map_mul, map_mul, mul_comm (ε b) (ε a), sub_self, mul_zero]
  · rw [map_sub, hS, hS, hu, hv]
    simp only [add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_neg]
    abel

section Hopf

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- In a topological bialgebra over `k⟦X⟧`, `k` a field, whose unit is not a multiple of `h`,
the counit of an element `a` with `Δ a ≡ a ⊗̂ 1 + 1 ⊗̂ a` modulo `h` is a multiple of `h`. -/
theorem IsBialgebra.exists_counit_eq_X_mul (hΔ : IsBialgebra k Δ ε)
    (h1 : ∀ b : A, (1 : A) ≠ (X : k⟦X⟧) • b) {a : A} {c : completedTensor k A A}
    (ha : Δ a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) : ∃ r : k⟦X⟧, ε a = X * r := by
  have h := hΔ.mulMap_counit_comul a
  rw [ha, map_add, map_add, map_smul, mulMap_tmul, mulMap_tmul] at h
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
    LinearMap.id_apply, map_one, one_mul, mul_one] at h
  by_contra hne
  have hu : IsUnit (ε a) := isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr fun h0 => hne (X_dvd_iff.mpr h0))
  obtain ⟨u, hu⟩ := hu
  refine h1 ((↑u⁻¹ : k⟦X⟧) • -mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) LinearMap.id c)
    ?_
  have h2 : algebraMap k⟦X⟧ A (ε a) = (X : k⟦X⟧) •
      -mulMap k (Algebra.linearMap k⟦X⟧ A ∘ₗ ε.toLinearMap) LinearMap.id c := by
    rw [smul_neg, eq_neg_iff_add_eq_zero]
    exact add_right_cancel (b := a) (by rw [zero_add, add_right_comm]; exact h)
  rw [smul_comm, ← h2, ← hu, Algebra.algebraMap_eq_smul_one, smul_smul, Units.inv_mul, one_smul]

/-- In a topological Hopf algebra over `k⟦X⟧`, `k` a field, whose unit is not a multiple of
`h`, an element `a` with `Δ a ≡ a ⊗̂ 1 + 1 ⊗̂ a` modulo `h` is primitive modulo `h`: the
congruences `ε a ≡ 0` and `S a ≡ -a` follow from the counit axiom and the antipode axiom. -/
theorem IsAntipode.isPrimitiveModH_of_comul (hS : IsAntipode k Δ ε S)
    (h1 : ∀ b : A, (1 : A) ≠ (X : k⟦X⟧) • b) {a : A}
    (ha : ∃ c : completedTensor k A A, Δ a = tmul k a 1 + tmul k 1 a + (X : k⟦X⟧) • c) :
    IsPrimitiveModH k Δ ε S a := by
  obtain ⟨c, hc⟩ := ha
  obtain ⟨r, hr⟩ := hS.isBialgebra.exists_counit_eq_X_mul h1 hc
  refine ⟨⟨c, hc⟩, ⟨r, hr⟩, ⟨r • (1 : A) - mulMap k S LinearMap.id c, ?_⟩⟩
  have hS1 : S 1 = 1 := by
    have h := (hS.mul_comul 1).1
    rwa [map_one Δ, ← tmul_one_one, mulMap_tmul, LinearMap.id_apply, mul_one, map_one ε,
      map_one (algebraMap k⟦X⟧ A)] at h
  have h := (hS.mul_comul a).1
  rw [hc, map_add, map_add, map_smul, mulMap_tmul, mulMap_tmul, LinearMap.id_apply,
    LinearMap.id_apply, mul_one, hS1, one_mul, hr, Algebra.algebraMap_eq_smul_one, mul_smul] at h
  rw [smul_sub, ← h]
  abel

end Hopf

end Hadic

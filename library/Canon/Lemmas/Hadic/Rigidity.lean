/-
Rigidity of enveloping algebras: a complete flat algebra over `k⟦X⟧` that reduces to `U(𝔤)`
modulo `X` is `U(𝔤)[[h]]`, when the second cohomology of `𝔤` with values in `U(𝔤)` vanishes.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.NoncommRing
import Canon.Lemmas.Hadic.FormalSeries
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Lie.Cohomology.Associative

/-!
# Rigidity of enveloping algebras

Let `k` be a commutative ring and `A` an algebra over `k⟦X⟧` that is separated and complete for
the `X`-adic topology and has no `X`-torsion, with a surjective homomorphism of `k`-algebras
`π : A → B` whose kernel is `X A`.

* `Hadic.Rigidity.exists_lieHom_lift`: a homomorphism `j : 𝔤 → B` from a Lie algebra that is
  projective as a `k`-module lifts to a homomorphism of Lie algebras `𝔤 → A`, when every
  `2`-cocycle of `𝔤` with values in `B`, for the action `x · b = j x * b - b * j x`, is a
  coboundary.  The lift is built order by order in `X`: the obstruction to correcting a lift
  modulo `X ^ (n + 1)` to a lift modulo `X ^ (n + 2)` is such a cocycle.
* `Hadic.Rigidity.seriesEquiv`: if `π` has a section `σ : B → A` that is a homomorphism of
  `k`-algebras, then `∑ bₙ hⁿ ↦ ∑ Xⁿ σ(bₙ)` is an isomorphism `B[[h]] ≃ A` of algebras over
  `k⟦X⟧`.
* `Hadic.Rigidity.exists_algEquiv_formalSeries`: for `B = U(𝔤)` the two statements give an
  isomorphism `A ≃ U(𝔤)[[h]]` of algebras over `k⟦X⟧` that induces `π` modulo `X`.
* `Hadic.Rigidity.exists_algEquiv_formalSeries_of_isKilling`: the same for a finite-dimensional
  Lie algebra with nondegenerate Killing form over a field of characteristic zero, with no
  cohomological hypothesis.
* `Hadic.Rigidity.algHom_eq_map_counit`: for a perfect Lie algebra, the only homomorphism of
  `k⟦X⟧`-algebras from `U(𝔤)[[h]]` to `k⟦X⟧` is the counit of `U(𝔤)` applied to the
  coefficients.

The cohomological hypothesis is stated with bare commutators, with no module structure on the
coefficients; for a Lie algebra with nondegenerate Killing form over a field of characteristic
zero it is Whitehead's second lemma for the locally finite module `U(𝔤)`.
-/

open PowerSeries

namespace Hadic

namespace Rigidity

attribute [local instance 100] LieRing.ofAssociativeRing

section Defect

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {A : Type*} [Ring A] [Algebra k A]

/-- The defect of a linear map `φ : 𝔤 → A` from a Lie algebra to an associative algebra from
being a homomorphism of Lie algebras: the bilinear map
`(x, y) ↦ φ ⁅x, y⁆ - (φ x * φ y - φ y * φ x)`. -/
def defect (φ : g →ₗ[k] A) : g →ₗ[k] g →ₗ[k] A :=
  LinearMap.mk₂ k (fun x y => φ ⁅x, y⁆ - (φ x * φ y - φ y * φ x))
    (fun x y z => by simp only [add_lie, map_add, add_mul, mul_add]; abel)
    (fun c x y => by simp only [smul_lie, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
    (fun x y z => by simp only [lie_add, map_add, add_mul, mul_add]; abel)
    (fun c x y => by simp only [lie_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub])

theorem defect_apply (φ : g →ₗ[k] A) (x y : g) :
    defect φ x y = φ ⁅x, y⁆ - (φ x * φ y - φ y * φ x) :=
  rfl

theorem defect_self (φ : g →ₗ[k] A) (x : g) : defect φ x x = 0 := by
  simp [defect_apply]

/-- The Jacobi identities of `𝔤` and of the commutator of `A` give a cocycle identity for the
defect of a linear map. -/
theorem defect_jacobi (φ : g →ₗ[k] A) (x y z : g) :
    defect φ ⁅x, y⁆ z + defect φ ⁅y, z⁆ x + defect φ ⁅z, x⁆ y +
      ((defect φ x y * φ z - φ z * defect φ x y) + (defect φ y z * φ x - φ x * defect φ y z) +
        (defect φ z x * φ y - φ y * defect φ z x)) = 0 := by
  have hJ : φ ⁅⁅x, y⁆, z⁆ + φ ⁅⁅y, z⁆, x⁆ + φ ⁅⁅z, x⁆, y⁆ = 0 := by
    rw [← map_add, ← map_add]
    have : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      have h := lie_jacobi x y z
      rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y, ← neg_add, ← neg_add,
        neg_eq_zero, ← h]
      abel
    rw [this, map_zero]
  simp only [defect_apply]
  have e : φ ⁅⁅x, y⁆, z⁆ - (φ ⁅x, y⁆ * φ z - φ z * φ ⁅x, y⁆) +
      (φ ⁅⁅y, z⁆, x⁆ - (φ ⁅y, z⁆ * φ x - φ x * φ ⁅y, z⁆)) +
      (φ ⁅⁅z, x⁆, y⁆ - (φ ⁅z, x⁆ * φ y - φ y * φ ⁅z, x⁆)) +
      ((φ ⁅x, y⁆ - (φ x * φ y - φ y * φ x)) * φ z - φ z * (φ ⁅x, y⁆ - (φ x * φ y - φ y * φ x)) +
        ((φ ⁅y, z⁆ - (φ y * φ z - φ z * φ y)) * φ x -
          φ x * (φ ⁅y, z⁆ - (φ y * φ z - φ z * φ y))) +
        ((φ ⁅z, x⁆ - (φ z * φ x - φ x * φ z)) * φ y -
          φ y * (φ ⁅z, x⁆ - (φ z * φ x - φ x * φ z)))) =
      φ ⁅⁅x, y⁆, z⁆ + φ ⁅⁅y, z⁆, x⁆ + φ ⁅⁅z, x⁆, y⁆ := by
    noncomm_ring
  rw [e, hJ]

end Defect

section Torsion

variable {k : Type*} [CommRing k] {A : Type*} [AddCommGroup A] [Module k⟦X⟧ A]

/-- In a module without `X`-torsion the multiplication by a power of `X` is injective. -/
theorem eq_of_X_pow_smul_eq (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) (n : ℕ) {a b : A}
    (h : (X ^ n : k⟦X⟧) • a = (X ^ n : k⟦X⟧) • b) : a = b := by
  induction n generalizing a b with
  | zero => simpa using h
  | succ n ih =>
    refine ih ?_
    rw [← sub_eq_zero, ← smul_sub]
    refine htf _ ?_
    rw [smul_smul, ← pow_succ', smul_sub, h, sub_self]

end Torsion

section Step

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {A : Type*} [Ring A] [Algebra k A] [Algebra k⟦X⟧ A]
  {B : Type*} [Ring B] [Algebra k B] (π : A →ₐ[k] B) (j : g →ₗ⁅k⁆ B)

/-- The class modulo `X` of a multiple of a positive power of `X` vanishes. -/
theorem map_X_pow_succ_smul (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b) (n : ℕ) (a : A) :
    π ((X ^ (n + 1) : k⟦X⟧) • a) = 0 :=
  (hker _).2 ⟨(X ^ n : k⟦X⟧) • a, by rw [smul_smul, ← pow_succ']⟩

variable [IsScalarTower k k⟦X⟧ A]

/-- A bilinear map whose values are multiples of `X ^ m` is `X ^ m` times a bilinear map, when
there is no `X`-torsion. -/
theorem exists_bilin_eq_X_pow_smul (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) (m : ℕ)
    (D : g →ₗ[k] g →ₗ[k] A) (hD : ∀ x y, ∃ a, D x y = (X ^ m : k⟦X⟧) • a) :
    ∃ D' : g →ₗ[k] g →ₗ[k] A, ∀ x y, D x y = (X ^ m : k⟦X⟧) • D' x y := by
  choose f hf using hD
  refine ⟨LinearMap.mk₂ k f (fun x y z => eq_of_X_pow_smul_eq htf m ?_)
    (fun c x y => eq_of_X_pow_smul_eq htf m ?_) (fun x y z => eq_of_X_pow_smul_eq htf m ?_)
    (fun c x y => eq_of_X_pow_smul_eq htf m ?_), fun x y => hf x y⟩
  · rw [smul_add, ← hf, ← hf, ← hf, map_add, LinearMap.add_apply]
  · rw [smul_comm, ← hf, ← hf, map_smul, LinearMap.smul_apply]
  · rw [smul_add, ← hf, ← hf, ← hf, map_add]
  · rw [smul_comm, ← hf, ← hf, map_smul]

/-- One step of the lifting: a linear lift of `j` that is a homomorphism of Lie algebras modulo
`X ^ (n + 1)` can be corrected at order `n + 1` to one that is a homomorphism modulo
`X ^ (n + 2)`, when the `2`-cocycles of `𝔤` with values in `B` are coboundaries. -/
theorem exists_step [Module.Projective k g] (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0)
    (hW : ∀ ω : g →ₗ[k] g →ₗ[k] B, (∀ x, ω x x = 0) →
      (∀ x y z, (j x * ω y z - ω y z * j x) - (j y * ω x z - ω x z * j y) +
        (j z * ω x y - ω x y * j z) - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0) →
      ∃ θ : g →ₗ[k] B, ∀ x y, ω x y =
        (j x * θ y - θ y * j x) - (j y * θ x - θ x * j y) - θ ⁅x, y⁆)
    (n : ℕ) (φ : g →ₗ[k] A) (hφ : ∀ x, π (φ x) = j x)
    (hd : ∀ x y, ∃ a, defect φ x y = (X ^ (n + 1) : k⟦X⟧) • a) :
    ∃ θ : g →ₗ[k] A, ∀ x y, ∃ a,
      defect (φ + (X ^ (n + 1) : k⟦X⟧) • θ) x y = (X ^ (n + 2) : k⟦X⟧) • a := by
  obtain ⟨γ, hγ⟩ := exists_bilin_eq_X_pow_smul htf (n + 1) (defect φ) hd
  have hγself : ∀ x, γ x x = 0 := fun x =>
    eq_of_X_pow_smul_eq htf (n + 1) (by rw [← hγ, defect_self, smul_zero])
  have hγskew : ∀ x y, γ y x = -γ x y := fun x y => by
    have h := hγself (x + y)
    simp only [map_add, LinearMap.add_apply, hγself, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hγjac : ∀ x y z, γ ⁅x, y⁆ z + γ ⁅y, z⁆ x + γ ⁅z, x⁆ y +
      ((γ x y * φ z - φ z * γ x y) + (γ y z * φ x - φ x * γ y z) +
        (γ z x * φ y - φ y * γ z x)) = 0 := fun x y z => by
    refine eq_of_X_pow_smul_eq htf (n + 1) ?_
    have h := defect_jacobi φ x y z
    simp only [hγ] at h
    rw [smul_zero, ← h]
    simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
  obtain ⟨θ, hθ⟩ := hW (γ.compr₂ π.toLinearMap) (fun x => by simp [hγself])
    (fun x y z => by
      have h := congrArg π (hγjac x y z)
      simp only [map_add, map_sub, map_mul, hφ, map_zero] at h
      simp only [LinearMap.compr₂_apply, AlgHom.toLinearMap_apply]
      have e1 : γ ⁅x, z⁆ y = -γ ⁅z, x⁆ y := by
        rw [← lie_skew x z, map_neg, LinearMap.neg_apply]
      rw [e1, hγskew z x] at *
      simp only [map_neg] at h ⊢
      rw [← neg_eq_zero, ← h]
      noncomm_ring)
  obtain ⟨θ', hθ'⟩ := Module.projective_lifting_property π.toLinearMap θ hπ
  have hθ'x : ∀ x, π (θ' x) = θ x := fun x => LinearMap.congr_fun hθ' x
  refine ⟨θ', fun x y => ?_⟩
  have hz : π (γ x y + θ' ⁅x, y⁆ - (φ x * θ' y - θ' y * φ x) - (θ' x * φ y - φ y * θ' x) -
      (X ^ (n + 1) : k⟦X⟧) • (θ' x * θ' y - θ' y * θ' x)) = 0 := by
    have h := hθ x y
    simp only [LinearMap.compr₂_apply, AlgHom.toLinearMap_apply] at h
    simp only [map_add, map_sub, map_mul, hφ, hθ'x, map_X_pow_succ_smul π hker, h]
    noncomm_ring
  obtain ⟨b, hb⟩ := (hker _).1 hz
  refine ⟨b, ?_⟩
  have e : (X ^ (n + 2) : k⟦X⟧) • b = (X ^ (n + 1) : k⟦X⟧) • ((X : k⟦X⟧) • b) := by
    rw [smul_smul, ← pow_succ]
  rw [e, ← hb, defect_apply]
  have h := hγ x y
  rw [defect_apply] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_sub, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← h]
  noncomm_ring

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- **Lifting of homomorphisms of Lie algebras.**  Let `A` be an algebra over `k⟦X⟧`,
separated, complete and without torsion for `X`, and `π : A → B` a surjective homomorphism of
`k`-algebras with kernel `X A`.  Let `j : 𝔤 → B` be a homomorphism from a Lie algebra `𝔤`,
projective as a `k`-module, such that every `2`-cocycle of `𝔤` with values in `B`, for the
action `x · b = j x * b - b * j x`, is a coboundary.  Then `j` lifts to a homomorphism of Lie
algebras `𝔤 → A`. -/
theorem exists_lieHom_lift [Module.Projective k g] (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0)
    (hW : ∀ ω : g →ₗ[k] g →ₗ[k] B, (∀ x, ω x x = 0) →
      (∀ x y z, (j x * ω y z - ω y z * j x) - (j y * ω x z - ω x z * j y) +
        (j z * ω x y - ω x y * j z) - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0) →
      ∃ θ : g →ₗ[k] B, ∀ x y, ω x y =
        (j x * θ y - θ y * j x) - (j y * θ x - θ x * j y) - θ ⁅x, y⁆) :
    ∃ φ : g →ₗ⁅k⁆ A, ∀ x, π (φ x) = j x := by
  -- the first approximation: any linear lift
  obtain ⟨φ₀, hφ₀⟩ := Module.projective_lifting_property π.toLinearMap (j : g →ₗ[k] B) hπ
  have hφ₀x : ∀ x, π (φ₀ x) = j x := fun x => LinearMap.congr_fun hφ₀ x
  have hd₀ : ∀ x y, ∃ a, defect φ₀ x y = (X ^ (0 + 1) : k⟦X⟧) • a := fun x y => by
    have hz : π (defect φ₀ x y) = 0 := by
      rw [defect_apply, map_sub, map_sub, map_mul, map_mul, hφ₀x, hφ₀x, hφ₀x, LieHom.map_lie,
        LieRing.of_associative_ring_bracket, sub_self]
    obtain ⟨b, hb⟩ := (hker _).1 hz
    exact ⟨b, by rw [hb, zero_add, pow_one]⟩
  -- the corrections, one for every order
  have step : ∀ (n : ℕ) (φ : g →ₗ[k] A), ∃ θ : g →ₗ[k] A,
      ((∀ x, π (φ x) = j x) ∧ ∀ x y, ∃ a, defect φ x y = (X ^ (n + 1) : k⟦X⟧) • a) →
      ∀ x y, ∃ a, defect (φ + (X ^ (n + 1) : k⟦X⟧) • θ) x y = (X ^ (n + 2) : k⟦X⟧) • a := by
    intro n φ
    by_cases h : (∀ x, π (φ x) = j x) ∧ ∀ x y, ∃ a, defect φ x y = (X ^ (n + 1) : k⟦X⟧) • a
    · obtain ⟨θ, hθ⟩ := exists_step π j hπ hker htf hW n φ h.1 h.2
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose θ hθ using step
  let Φ : ℕ → g →ₗ[k] A := fun n =>
    Nat.rec φ₀ (fun n φ => φ + (X ^ (n + 1) : k⟦X⟧) • θ n φ) n
  have hΦsucc : ∀ n, Φ (n + 1) = Φ n + (X ^ (n + 1) : k⟦X⟧) • θ n (Φ n) := fun n => rfl
  have hΦ : ∀ n, (∀ x, π (Φ n x) = j x) ∧
      ∀ x y, ∃ a, defect (Φ n) x y = (X ^ (n + 1) : k⟦X⟧) • a := by
    intro n
    induction n with
    | zero => exact ⟨hφ₀x, hd₀⟩
    | succ n ih =>
      refine ⟨fun x => ?_, hθ n (Φ n) ih⟩
      rw [hΦsucc, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_X_pow_succ_smul π hker, add_zero, ih.1]
  -- the limit of the approximations
  let b : ℕ → g →ₗ[k] A := fun n => Nat.casesOn n φ₀ (fun n => θ n (Φ n))
  have hb : ∀ n x, Φ n x = ∑ i ∈ Finset.range (n + 1), (X ^ i : k⟦X⟧) • b i x := by
    intro n x
    induction n with
    | zero => simp [Φ, b]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, hΦsucc, LinearMap.add_apply, LinearMap.smul_apply]
  let φ : g →ₗ[k] A :=
    { toFun := fun x => hsum (X : k⟦X⟧) (fun n => b n x)
      map_add' := fun x y => by
        rw [← hsum_add]
        exact hsum_congr _ fun n => map_add _ _ _
      map_smul' := fun c x => by
        have e : c • hsum (X : k⟦X⟧) (fun n => b n x) =
            algebraMap k k⟦X⟧ c • hsum (X : k⟦X⟧) (fun n => b n x) :=
          (algebraMap_smul k⟦X⟧ c _).symm
        rw [RingHom.id_apply, e, ← hsum_smul]
        exact hsum_congr _ fun n => by rw [map_smul, algebraMap_smul] }
  have hφΦ : ∀ n x, ∃ y, φ x - Φ n x = (X ^ (n + 1) : k⟦X⟧) • y := fun n x => by
    rw [hb]
    exact hsum_spec (X : k⟦X⟧) (fun n => b n x) (n + 1)
  have hφπ : ∀ x, π (φ x) = j x := fun x => by
    obtain ⟨y, hy⟩ := hφΦ 0 x
    rw [sub_eq_iff_eq_add] at hy
    rw [hy, map_add, map_X_pow_succ_smul π hker, zero_add, (hΦ 0).1]
  have hφd : ∀ x y, defect φ x y = 0 := fun x y => by
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
    obtain ⟨u, hu⟩ := hφΦ n x
    obtain ⟨v, hv⟩ := hφΦ n y
    obtain ⟨w, hw⟩ := hφΦ n ⁅x, y⁆
    obtain ⟨a, ha⟩ := (hΦ n).2 x y
    rw [sub_eq_iff_eq_add] at hu hv hw
    refine ⟨(X : k⟦X⟧) • (w - (u * Φ n y + Φ n x * v - v * Φ n x - Φ n y * u) -
      (X ^ (n + 1) : k⟦X⟧) • (u * v - v * u) + a), ?_⟩
    rw [defect_apply] at ha ⊢
    rw [smul_smul, ← pow_succ, hu, hv, hw]
    simp only [smul_add, smul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← ha]
    noncomm_ring
  refine ⟨{ φ with map_lie' := fun {x y} => ?_ }, hφπ⟩
  have h := hφd x y
  rw [defect_apply, sub_eq_zero] at h
  exact h

end Step

section Series

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {B : Type*} [Ring B] [Algebra k B] (π : A →ₐ[k] B) (σ : B →ₐ[k] A)

/-- Modulo `X`, the value at `X` of a series with coefficients in `B`, formed along a section
`σ` of `π`, is its constant coefficient. -/
theorem map_seriesEval (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (hσ : ∀ b, π (σ b) = b) (f : PowerSeries B) :
    π (seriesEval (X : k⟦X⟧) σ.toRingHom f) = constantCoeff f := by
  rw [seriesEval_apply, hsum_succ, map_add, (hker ((X : k⟦X⟧) • _)).2 ⟨_, rfl⟩, add_zero,
    ← coeff_zero_eq_constantCoeff_apply]
  exact hσ (coeff 0 f)

/-- The value at `X` of `X ^ n * f` is `X ^ n` times the value of `f`. -/
theorem seriesEval_X_pow_mul (n : ℕ) (f : PowerSeries B) :
    seriesEval (X : k⟦X⟧) σ.toRingHom (X ^ n * f) =
      (X ^ n : k⟦X⟧) • seriesEval (X : k⟦X⟧) σ.toRingHom f := by
  rw [map_mul, map_pow, seriesEval_X, smul_pow, one_pow, smul_one_mul]

/-- Evaluation at `X` along a section of `π` is injective when `A` has no `X`-torsion. -/
theorem seriesEval_injective (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) (hσ : ∀ b, π (σ b) = b) :
    Function.Injective (seriesEval (X : k⟦X⟧) σ.toRingHom) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hfn : f = X ^ n * PowerSeries.mk fun m => coeff (m + n) f := by
      ext m
      rw [coeff_X_pow_mul']
      split_ifs with h
      · rw [coeff_mk, Nat.sub_add_cancel h]
      · exact ih m (not_le.1 h)
    rw [hfn, seriesEval_X_pow_mul] at hf
    have h0 := eq_of_X_pow_smul_eq htf n (hf.trans (smul_zero _).symm)
    have h1 := map_seriesEval π σ hker hσ (PowerSeries.mk fun m => coeff (m + n) f)
    rw [h0, map_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add] at h1
    exact h1.symm

/-- Evaluation at `X` along a section of `π` is surjective. -/
theorem seriesEval_surjective (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (hσ : ∀ b, π (σ b) = b) :
    Function.Surjective (seriesEval (X : k⟦X⟧) σ.toRingHom) := by
  intro y
  have key : ∀ a : A, ∃ a' : A, a = σ (π a) + (X : k⟦X⟧) • a' := fun a => by
    have hz : π (a - σ (π a)) = 0 := by rw [map_sub, hσ, sub_self]
    obtain ⟨a', ha'⟩ := (hker _).1 hz
    exact ⟨a', by rw [← ha']; abel⟩
  choose r hr using key
  have hiter : ∀ n : ℕ, y = ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • σ (π (r^[i] y)) +
      (X ^ n : k⟦X⟧) • r^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc,
        ← smul_add, ← hr]
      exact ih
  refine ⟨PowerSeries.mk fun n => π (r^[n] y), ?_⟩
  rw [seriesEval_mk]
  exact hsum_eq _ _ fun n => ⟨r^[n] y, sub_eq_iff_eq_add'.2 (hiter n)⟩

variable [IsScalarTower k k⟦X⟧ A]

/-- A complete algebra `A` over `k⟦X⟧` without `X`-torsion, with a homomorphism of `k`-algebras
`π : A → B` of kernel `X A` that has a section `σ : B → A`, is the algebra `B[[h]]` of formal
series: the isomorphism sends `∑ bₙ hⁿ` to `∑ Xⁿ σ(bₙ)`. -/
noncomputable def seriesEquiv (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) (hσ : ∀ b, π (σ b) = b) :
    FormalSeries B ≃ₐ[k⟦X⟧] A :=
  AlgEquiv.ofBijective
    { toRingHom := (seriesEval (X : k⟦X⟧) σ.toRingHom).comp
        (FormalSeries.toPowerSeries (S := B)).toRingHom
      commutes' := fun r => by
        refine seriesEval_map_algebraMap σ.toRingHom (fun c => ?_) r
        change σ (algebraMap k B c) = _
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k k⟦X⟧ A]
        rfl }
    ⟨(seriesEval_injective π σ hker htf hσ).comp FormalSeries.toPowerSeries.injective,
      (seriesEval_surjective π σ hker hσ).comp FormalSeries.toPowerSeries.surjective⟩

theorem seriesEquiv_apply (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0) (hσ : ∀ b, π (σ b) = b) (f : FormalSeries B) :
    seriesEquiv π σ hker htf hσ f =
      seriesEval (X : k⟦X⟧) σ.toRingHom (FormalSeries.toPowerSeries f) :=
  rfl

end Series

section Enveloping

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {A : Type*} [Ring A] [Algebra k A] [Algebra k⟦X⟧ A] [IsScalarTower k k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

open UniversalEnvelopingAlgebra in
/-- **Rigidity of the enveloping algebra.**  Let `𝔤` be a Lie algebra over `k`, projective as
a `k`-module, such that every `2`-cocycle of `𝔤` with values in `U(𝔤)`, for the adjoint action
`x · u = x u - u x`, is a coboundary.  Let `A` be an algebra over `k⟦X⟧`, separated, complete
and without torsion for `X`, and `π : A → U(𝔤)` a surjective homomorphism of `k`-algebras with
kernel `X A`.  Then `A` is isomorphic, as an algebra over `k⟦X⟧`, to the algebra `U(𝔤)[[h]]` of
formal series, by an isomorphism that induces `π` modulo `X`. -/
theorem exists_algEquiv_formalSeries [Module.Projective k g]
    (π : A →ₐ[k] UniversalEnvelopingAlgebra k g) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b)
    (htf : ∀ a : A, (X : k⟦X⟧) • a = 0 → a = 0)
    (hW : ∀ ω : g →ₗ[k] g →ₗ[k] UniversalEnvelopingAlgebra k g, (∀ x, ω x x = 0) →
      (∀ x y z, (ι k x * ω y z - ω y z * ι k x) - (ι k y * ω x z - ω x z * ι k y) +
        (ι k z * ω x y - ω x y * ι k z) - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0) →
      ∃ θ : g →ₗ[k] UniversalEnvelopingAlgebra k g, ∀ x y, ω x y =
        (ι k x * θ y - θ y * ι k x) - (ι k y * θ x - θ x * ι k y) - θ ⁅x, y⁆) :
    ∃ ψ : A ≃ₐ[k⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra k g),
      ∀ a, constantCoeff (FormalSeries.toPowerSeries (ψ a)) = π a := by
  obtain ⟨φ, hφ⟩ := exists_lieHom_lift π (ι k) hπ hker htf hW
  have hσ : ∀ u, π (lift k φ u) = u := by
    have h : π.comp (lift k φ) = AlgHom.id k (UniversalEnvelopingAlgebra k g) := by
      ext x
      simp [hφ]
    exact fun u => AlgHom.congr_fun h u
  refine ⟨(seriesEquiv π (lift k φ) hker htf hσ).symm, fun a => ?_⟩
  obtain ⟨f, rfl⟩ := (seriesEquiv π (lift k φ) hker htf hσ).surjective a
  rw [AlgEquiv.symm_apply_apply, seriesEquiv_apply, map_seriesEval π _ hker hσ]

end Enveloping

section Counit

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

open UniversalEnvelopingAlgebra in
/-- A homomorphism of `k`-algebras from the enveloping algebra of a perfect Lie algebra to a
commutative algebra is the counit followed by the structure map. -/
theorem algHom_eq_counit {R : Type*} [CommRing R] [Algebra k R]
    (hg : LieAlgebra.derivedSeries k g 1 = ⊤) (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] R)
    (u : UniversalEnvelopingAlgebra k g) : ρ u = algebraMap k R (counit k g u) := by
  have hι : ∀ x : g, ρ (ι k x) = 0 := by
    let φ : g →ₗ⁅k⁆ R := (ρ : UniversalEnvelopingAlgebra k g →ₗ⁅k⁆ R).comp (ι k)
    have hle : LieAlgebra.derivedSeries k g 1 ≤ φ.ker := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
      intro x _ y _
      rw [LieHom.mem_ker, LieHom.map_lie, Ring.lie_def, mul_comm, sub_self]
    intro x
    have hx : x ∈ φ.ker := hle (hg ▸ LieSubmodule.mem_top x)
    exact (LieHom.mem_ker).mp hx
  have h : ρ = (Algebra.ofId k R).comp (counit k g) := by
    refine hom_ext _ (LieHom.ext fun x => ?_)
    change ρ (ι k x) = algebraMap k R (counit k g (ι k x))
    rw [hι, counit, lift_ι_apply, LieHom.zero_apply, map_zero]
  rw [h]
  rfl

open UniversalEnvelopingAlgebra in
/-- Every homomorphism of `k⟦X⟧`-algebras from `U(𝔤)[[h]]` to `k⟦X⟧`, for a perfect Lie
algebra `𝔤`, is the counit of `U(𝔤)` applied to the coefficients. -/
theorem algHom_eq_map_counit (hg : LieAlgebra.derivedSeries k g 1 = ⊤)
    (χ : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧)
    (f : FormalSeries (UniversalEnvelopingAlgebra k g)) :
    χ f = PowerSeries.map (counit k g).toRingHom (FormalSeries.toPowerSeries f) := by
  -- on the constant series
  let c : UniversalEnvelopingAlgebra k g →+* FormalSeries (UniversalEnvelopingAlgebra k g) :=
    (FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
      (PowerSeries.C)
  let ρ : UniversalEnvelopingAlgebra k g →ₐ[k] k⟦X⟧ :=
    { (χ : FormalSeries (UniversalEnvelopingAlgebra k g) →+* k⟦X⟧).comp c with
      commutes' := fun a => by
        have h1 : c (algebraMap k (UniversalEnvelopingAlgebra k g) a) =
            algebraMap k⟦X⟧ (FormalSeries (UniversalEnvelopingAlgebra k g)) (PowerSeries.C a) := by
          apply FormalSeries.toPowerSeries.injective
          rw [FormalSeries.algebraMap_apply, map_C]
          rfl
        change χ (c (algebraMap k (UniversalEnvelopingAlgebra k g) a)) = _
        rw [h1, AlgHom.commutes]
        rfl }
  have hconst : ∀ u, χ (c u) = PowerSeries.C (counit k g u) := fun u =>
    algHom_eq_counit hg ρ u
  -- a series is its constant term plus `X` times its shift
  have hsplit : ∀ f : FormalSeries (UniversalEnvelopingAlgebra k g),
      f = c (constantCoeff (FormalSeries.toPowerSeries f)) + (X : k⟦X⟧) •
        (FormalSeries.toPowerSeries.symm
          (PowerSeries.mk fun p => coeff (p + 1) (FormalSeries.toPowerSeries f))) := by
    intro f
    apply FormalSeries.toPowerSeries.injective
    rw [map_add, FormalSeries.toPowerSeries_smul, map_X, RingEquiv.apply_symm_apply, add_comm]
    exact PowerSeries.eq_X_mul_shift_add_const _
  have key : ∀ (n : ℕ) (f : FormalSeries (UniversalEnvelopingAlgebra k g)),
      coeff n (χ f) = counit k g (coeff n (FormalSeries.toPowerSeries f)) := by
    intro n
    induction n with
    | zero =>
      intro f
      conv_lhs => rw [hsplit f]
      rw [map_add, map_smul, hconst, smul_eq_mul, map_add, coeff_zero_X_mul, add_zero,
        coeff_zero_C, coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      intro f
      conv_lhs => rw [hsplit f]
      rw [map_add, map_smul, hconst, smul_eq_mul, map_add, coeff_succ_X_mul, ih,
        coeff_C, if_neg (Nat.succ_ne_zero n), zero_add, RingEquiv.apply_symm_apply, coeff_mk]
  ext n
  rw [key n f, coeff_map]
  rfl

end Counit

section IsKilling

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [Module.Finite K L] [LieAlgebra.IsKilling K L]
  {A : Type*} [Ring A] [Algebra K A] [Algebra K⟦X⟧ A] [IsScalarTower K K⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) A]

open UniversalEnvelopingAlgebra in
/-- **Rigidity of the enveloping algebra of a semisimple Lie algebra.**  Let `L` be a
finite-dimensional Lie algebra with nondegenerate Killing form over a field `K` of
characteristic zero, `A` an algebra over `K⟦X⟧`, separated, complete and without torsion for
`X`, and `π : A → U(L)` a surjective homomorphism of `K`-algebras with kernel `X A`.  Then `A`
is isomorphic, as an algebra over `K⟦X⟧`, to the algebra `U(L)[[h]]` of formal series, by an
isomorphism that induces `π` modulo `X`. -/
theorem exists_algEquiv_formalSeries_of_isKilling
    (π : A →ₐ[K] UniversalEnvelopingAlgebra K L) (hπ : Function.Surjective π)
    (hker : ∀ a, π a = 0 ↔ ∃ b, a = (X : K⟦X⟧) • b)
    (htf : ∀ a : A, (X : K⟦X⟧) • a = 0 → a = 0) :
    ∃ ψ : A ≃ₐ[K⟦X⟧] FormalSeries (UniversalEnvelopingAlgebra K L),
      ∀ a, constantCoeff (FormalSeries.toPowerSeries (ψ a)) = π a :=
  exists_algEquiv_formalSeries π hπ hker htf fun ω halt hω =>
    LieAlgebra.IsKilling.exists_coboundary_eq_of_cocycle (ι K) exists_fg_stable_ι ω halt hω

end IsKilling

end Rigidity

end Hadic

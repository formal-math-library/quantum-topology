/-
Gluing ideals that are given near the points of a closed set.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Gluing ideals

Let `A` be an algebra of finite type over an algebraically closed field `K`, so that its points are
the homomorphisms from `A` to `K`.  Ideals of `A` that are given near each point of a closed set
`C`, that agree where two of them are defined and are trivial outside `C`, glue.

## Main definitions

* `FurtherNotions.WeightFiltration.glue C I`: the functions that belong to `I q` near each `q` in `C`.

## Main results

* `FurtherNotions.WeightFiltration.exists_pow_mul_mem_glue` and
  `FurtherNotions.WeightFiltration.exists_pow_mul_mem_of_mem_glue`: near a point `q` of `C` the glued
  ideal is `I q`.
* `FurtherNotions.WeightFiltration.exists_pow_mem_glue`: outside `C` it is trivial.
-/

namespace FurtherNotions.WeightFiltration

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The functions that belong near each point `q` of `C` to the ideal `I q`. -/
def glue (C : Set (A →ₐ[K] K)) (I : (A →ₐ[K] K) → Ideal A) : Ideal A where
  carrier := {a | ∀ q ∈ C, ∃ u, q u ≠ 0 ∧ u * a ∈ I q}
  add_mem' := by
    intro a b ha hb q hq
    obtain ⟨u, hu, hua⟩ := ha q hq
    obtain ⟨v, hv, hvb⟩ := hb q hq
    refine ⟨u * v, by simp [hu, hv], ?_⟩
    rw [mul_add]
    refine add_mem ?_ ?_
    · rw [mul_right_comm]
      exact Ideal.mul_mem_right _ _ hua
    · rw [mul_assoc]
      exact Ideal.mul_mem_left _ _ hvb
  zero_mem' := fun q _ => ⟨1, by simp, by simp⟩
  smul_mem' := by
    intro c a ha q hq
    obtain ⟨u, hu, hua⟩ := ha q hq
    refine ⟨u, hu, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ hua

variable [IsAlgClosed K] [Algebra.FiniteType K A]

/-- A function that vanishes at all points at which an ideal vanishes has a power in the ideal. -/
theorem exists_pow_mem_of_forall_point {I : Ideal A} {f : A}
    (h : ∀ q : A →ₐ[K] K, (∀ a ∈ I, q a = 0) → q f = 0) : ∃ n : ℕ, f ^ n ∈ I := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  suffices f ∈ I.radical from this
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨hIm, hm⟩
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  have hbij : Function.Bijective (algebraMap K (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : K ≃ₐ[K] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m)) hbij
  have hq : ∀ a, (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)) a = 0 ↔ a ∈ m := fun a => by
    simp [Ideal.Quotient.eq_zero_iff_mem]
  exact (hq f).1 (h _ fun a ha => (hq a).2 (hIm ha))

/-- A function that belongs to an ideal near each point at which `f` is not zero belongs to it
after multiplication by a power of `f`. -/
theorem exists_pow_mul_mem {I : Ideal A} {f b : A}
    (h : ∀ q : A →ₐ[K] K, q f ≠ 0 → ∃ u, q u ≠ 0 ∧ u * b ∈ I) : ∃ n : ℕ, f ^ n * b ∈ I := by
  obtain ⟨n, hn⟩ := exists_pow_mem_of_forall_point (K := K) (I := I.colon {b}) (f := f)
    fun q hq => by
      by_contra hf
      obtain ⟨u, hu, hub⟩ := h q hf
      exact hu (hq u (by simpa [Submodule.mem_colon_singleton] using hub))
  exact ⟨n, by simpa [Submodule.mem_colon_singleton] using hn⟩

omit [IsAlgClosed K] in
/-- Finitely many of the open sets in which functions `f q` do not vanish cover a set of points, if
`f q` does not vanish at `q`. -/
theorem exists_finset_cover (C : Set (A →ₐ[K] K)) {f : (A →ₐ[K] K) → A}
    (hf : ∀ q ∈ C, q (f q) ≠ 0) :
    ∃ F : Finset (A →ₐ[K] K), ↑F ⊆ C ∧ ∀ r ∈ C, ∃ q ∈ F, r (f q) ≠ 0 := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (f '' C)).1
    ((isNoetherianRing_iff_ideal_fg A).1 this (Ideal.span (f '' C)))
  obtain ⟨F, hF, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨F, hF, fun r hr => ?_⟩
  by_contra! h
  have hle : Ideal.span (f '' C) ≤ RingHom.ker r := by
    rw [Ideal.span, hspan, Submodule.span_le]
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact h q hq
  exact hf r hr (hle (Ideal.subset_span ⟨r, hr, rfl⟩))

section glue

variable {C : Set (A →ₐ[K] K)} {I : (A →ₐ[K] K) → Ideal A} {f : (A →ₐ[K] K) → A}
  (hf : ∀ q ∈ C, q (f q) ≠ 0)
  (hC : ∀ q ∈ C, ∀ r ∈ C, r (f q) ≠ 0 →
    ∀ a, (∃ u, r u ≠ 0 ∧ u * a ∈ I q) ↔ ∃ u, r u ≠ 0 ∧ u * a ∈ I r)
  (hC' : ∀ q ∈ C, ∀ r ∉ C, r (f q) ≠ 0 → ∃ b ∈ I q, r b ≠ 0)

include hC hC' in
/-- In the neighbourhood in which the ideal `I q` is defined it contains the glued ideal. -/
theorem exists_pow_mul_mem_of_mem_glue {q : A →ₐ[K] K} (hq : q ∈ C) {a : A} (ha : a ∈ glue C I) :
    ∃ n : ℕ, f q ^ n * a ∈ I q := by
  refine exists_pow_mul_mem (K := K) fun r hr => ?_
  by_cases hrC : r ∈ C
  · exact (hC q hq r hrC hr a).2 (ha r hrC)
  · obtain ⟨b, hb, hrb⟩ := hC' q hq r hrC hr
    exact ⟨b, hrb, Ideal.mul_mem_right _ _ hb⟩

include hf hC hC' in
/-- In the neighbourhood in which the ideal `I q` is defined it is contained in the glued ideal. -/
theorem exists_pow_mul_mem_glue {q : A →ₐ[K] K} (hq : q ∈ C) {b : A} (hb : b ∈ I q) :
    ∃ n : ℕ, f q ^ n * b ∈ glue C I := by
  obtain ⟨F, hFC, hF⟩ := exists_finset_cover C hf
  have key : ∀ p ∈ F, ∃ n : ℕ, (f q * f p) ^ n * b ∈ I p := fun p hp => by
    refine exists_pow_mul_mem (K := K) fun r hr => ?_
    obtain ⟨hrq, hrp⟩ : r (f q) ≠ 0 ∧ r (f p) ≠ 0 := by simpa using hr
    by_cases hrC : r ∈ C
    · exact (hC p (hFC hp) r hrC hrp b).2 ((hC q hq r hrC hrq b).1 ⟨1, by simp, by simpa using hb⟩)
    · obtain ⟨b', hb', hrb⟩ := hC' p (hFC hp) r hrC hrp
      exact ⟨b', hrb, Ideal.mul_mem_right _ _ hb'⟩
  choose! n hn using key
  refine ⟨F.sup n, fun r hr => ?_⟩
  obtain ⟨p, hp, hrp⟩ := hF r hr
  refine (hC p (hFC hp) r hr hrp _).1 ⟨f p ^ n p, by simp [hrp], ?_⟩
  have := Ideal.mul_mem_left _ (f q ^ (F.sup n - n p)) (hn p hp)
  convert this using 1
  nth_rw 1 [← Nat.sub_add_cancel (Finset.le_sup hp : n p ≤ F.sup n)]
  rw [mul_pow, pow_add]
  ring

include hf hC hC' in
/-- A function that vanishes on `C` has a power in the glued ideal. -/
theorem exists_pow_mem_glue {g : A} (hg : ∀ q ∈ C, q g = 0) : ∃ n : ℕ, g ^ n ∈ glue C I := by
  obtain ⟨F, hFC, hF⟩ := exists_finset_cover C hf
  have key : ∀ p ∈ F, ∃ n : ℕ, (g * f p) ^ n ∈ I p := fun p hp => by
    obtain ⟨n, hn⟩ := exists_pow_mul_mem (K := K) (I := I p) (f := g * f p) (b := 1) fun r hr => by
      obtain ⟨hrg, hrp⟩ : r g ≠ 0 ∧ r (f p) ≠ 0 := by simpa using hr
      obtain ⟨b', hb', hrb⟩ := hC' p (hFC hp) r (fun hrC => hrg (hg r hrC)) hrp
      exact ⟨b', hrb, by simpa using hb'⟩
    exact ⟨n, by simpa using hn⟩
  choose! n hn using key
  refine ⟨F.sup n, fun r hr => ?_⟩
  obtain ⟨p, hp, hrp⟩ := hF r hr
  refine (hC p (hFC hp) r hr hrp _).1 ⟨f p ^ n p, by simp [hrp], ?_⟩
  have := Ideal.mul_mem_left _ (g ^ (F.sup n - n p)) (hn p hp)
  convert this using 1
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hp), mul_comm]

end glue

end FurtherNotions.WeightFiltration

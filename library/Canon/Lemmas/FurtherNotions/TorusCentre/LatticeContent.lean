/-
Lattices that an irreducible family of matrices keeps.
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Lattices that irreducible matrices keep

Let `S` be a factorial ring with the field of fractions `L`.  If a set of matrices over `S` is
irreducible modulo each prime element, the lattices of vectors over `L` that it keeps and that are
given by integrality conditions are the multiples of the standard lattice.

## Main result

* `FurtherNotions.TorusCentre.exists_forall_dotProduct_mem_iff`
-/

open Matrix

namespace FurtherNotions.TorusCentre

/-- A matrix is zero if its product with each member of a family has trace zero, and if the
discriminant of the family is not zero. -/
theorem eq_zero_of_trace_mul_eq_zero {F κ : Type*} [Field F] [Fintype κ] [DecidableEq κ]
    (e : κ × κ → Matrix κ κ F) (he : (of fun i j => (e i * e j).trace).det ≠ 0)
    {X : Matrix κ κ F} (hX : ∀ i, (e i * X).trace = 0) : X = 0 := by
  have hli : LinearIndependent F e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h : (of fun i j => (e i * e j).trace) *ᵥ g = 0 := by
      ext i
      have h1 := congrArg (fun Y => (e i * Y).trace) hg
      simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm] using h1
    exact congrFun (eq_zero_of_mulVec_eq_zero he h)
  have hspan : Submodule.span F (Set.range e) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])
  obtain ⟨g, rfl⟩ : ∃ g : κ × κ → F, ∑ i, g i • e i = X :=
    (Submodule.mem_span_range_iff_exists_fun F).1 (hspan ▸ Submodule.mem_top)
  have h : (of fun i j => (e i * e j).trace) *ᵥ g = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm] using hX i
  simp [eq_zero_of_mulVec_eq_zero he h]

/-- The content of a finite family in a factorial ring. -/
theorem exists_eq_mul_forall_prime {S β : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] [Finite β] (f : β → S) (hf : ∃ b, f b ≠ 0) :
    ∃ (c : S) (g : β → S), c ≠ 0 ∧ (∀ b, f b = c * g b) ∧ ∀ p, Prime p → ∃ b, ¬ p ∣ g b := by
  let _ := Fintype.ofFinite β
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := S)
  let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
  obtain ⟨b₀, hb₀⟩ := hf
  obtain ⟨g, hg, h1⟩ := Finset.extract_gcd f ⟨b₀, Finset.mem_univ b₀⟩
  refine ⟨Finset.univ.gcd f, g, fun h => hb₀ (Finset.gcd_eq_zero_iff.1 h b₀ (Finset.mem_univ b₀)),
    fun b => hg b (Finset.mem_univ b), fun p hp => ?_⟩
  by_contra! h
  exact hp.not_isUnit (isUnit_of_dvd_one (h1 ▸ Finset.dvd_gcd fun b _ => h b))

variable {S L β κ : Type*} [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] [Field L]
  [Algebra S L] [IsFractionRing S L] [Finite β] [Fintype κ] [DecidableEq κ]

/-- A finite family of fractions is a multiple of a family in the ring without a common factor. -/
theorem exists_algebraMap_eq_mul_forall_prime (f : β → L) (hf : ∃ b, f b ≠ 0) :
    ∃ (c : L) (g : β → S), c ≠ 0 ∧ (∀ b, f b = c * algebraMap S L (g b)) ∧
      ∀ p, Prime p → ∃ b, ¬ p ∣ g b := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) f
  choose s hs using hd
  have hd0 : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨b₀, hb₀⟩ := hf
  obtain ⟨c, g, hc, hg, h1⟩ := exists_eq_mul_forall_prime s ⟨b₀, fun h => hb₀ (by
    have h2 := hs b₀
    rw [h, map_zero, Algebra.smul_def] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hd0)⟩
  refine ⟨algebraMap S L c / algebraMap S L d, g, div_ne_zero
    ((map_ne_zero_iff _ (IsFractionRing.injective S L)).2 hc) hd0, fun b => ?_, h1⟩
  have h2 := hs b
  rw [hg, map_mul, Algebra.smul_def] at h2
  field_simp
  rw [mul_comm]
  exact h2.symm

/-- **Lattices that an irreducible family of matrices keeps are multiples of the standard one.**
Let the matrices `T` be irreducible modulo each prime element, in the sense that some discriminant
of members of `T` is not divisible by it. If the row vectors `p b` span a lattice that `T` keeps,
the vectors on which all of them have integral values are the multiples of the integral vectors by a
constant. -/
theorem exists_forall_dotProduct_mem_iff (T : Set (Matrix κ κ S))
    (hT : ∀ q : S, Prime q → ∃ e : κ × κ → Matrix κ κ S, (∀ i, e i ∈ T) ∧
      ¬ q ∣ (of fun i j => (e i * e j).trace).det)
    (p : β → κ → L) (hp : ∃ b, p b ≠ 0)
    (hpT : ∀ t ∈ T, ∀ b, p b ᵥ* t.map (algebraMap S L) ∈ Submodule.span S (Set.range p)) :
    ∃ f : L, f ≠ 0 ∧ ∀ v : κ → L, (∀ b, p b ⬝ᵥ v ∈ (algebraMap S L).range) ↔
      ∀ k, f * v k ∈ (algebraMap S L).range := by
  have hinj := IsFractionRing.injective S L
  let _ := Fintype.ofFinite β
  obtain ⟨b₀, hb₀⟩ := hp
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hb₀
  obtain ⟨f, g, hf, hg, hg1⟩ := exists_algebraMap_eq_mul_forall_prime (S := S)
    (fun i : β × κ => p i.1 i.2) ⟨(b₀, k₀), hk₀⟩
  replace hg (b k) : p b k = f * algebraMap S L (g (b, k)) := hg (b, k)
  -- the matrices keep the lattice without the factor `f`
  have hstab (t) (ht : t ∈ T) (b : β) : ∃ r : β → S, ∀ l,
      ∑ k, g (b, k) * t k l = ∑ c, r c * g (c, l) := by
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 (hpT t ht b)
    refine ⟨r, fun l => hinj (mul_left_cancel₀ hf ?_)⟩
    have h1 := congrFun hr l
    simp only [Finset.sum_apply, Pi.smul_apply] at h1
    simp only [Algebra.smul_def, vecMul, dotProduct, hg, map_apply] at h1
    simp only [map_sum, map_mul, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => by ring) (h1.symm.trans
      (Finset.sum_congr rfl fun c _ => by ring))
  refine ⟨f, hf, fun v => ⟨fun hv => ?_, fun hv b => ?_⟩⟩
  · by_cases hv0 : v = 0
    · simp [hv0]
    obtain ⟨k₁, hk₁⟩ := Function.ne_iff.1 hv0
    -- the vector `f • v` with a denominator prime to its numerators
    obtain ⟨c, a, hc, ha, ha1⟩ := exists_algebraMap_eq_mul_forall_prime (S := S)
      (fun i : Option κ => i.elim 1 fun k => f * v k) ⟨none, one_ne_zero⟩
    have hd : c * algebraMap S L (a none) = 1 := (ha none).symm
    have hd0 : algebraMap S L (a none) ≠ 0 := right_ne_zero_of_mul_eq_one hd
    have hv1 (k) : f * v k * algebraMap S L (a none) = algebraMap S L (a (some k)) := by
      have h1 : f * v k = c * algebraMap S L (a (some k)) := ha (some k)
      rw [h1, mul_right_comm, hd, one_mul]
    suffices hu : IsUnit (a none) by
      obtain ⟨u, hu⟩ := hu
      refine fun k => ⟨↑u⁻¹ * a (some k), ?_⟩
      rw [map_mul, ← hv1, ← hu, mul_comm, mul_assoc, ← map_mul, u.mul_inv, map_one, mul_one]
    by_contra hu
    obtain ⟨q, hq, hqa⟩ := WfDvdMonoid.exists_irreducible_factor hu fun h => hd0 (by simp [h])
    replace hq := hq.prime
    have hdot (b) : q ∣ ∑ k, g (b, k) * a (some k) := by
      obtain ⟨m, hm⟩ := hv b
      refine hqa.trans ⟨m, hinj ?_⟩
      rw [map_mul, hm, map_sum, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← hv1, hg]
      ring
    -- reduction modulo `q`
    have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
    let π := (algebraMap (S ⧸ Ideal.span {q}) (FractionRing (S ⧸ Ideal.span {q}))).comp
      (Ideal.Quotient.mk (Ideal.span {q}))
    have hπ (s) : π s = 0 ↔ q ∣ s := by
      rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    obtain ⟨_ | k₂, hk₂⟩ := ha1 q hq
    · exact hk₂ hqa
    obtain ⟨⟨b₁, k₃⟩, hb₁⟩ := hg1 q hq
    obtain ⟨e, heT, he⟩ := hT q hq
    have hX := eq_zero_of_trace_mul_eq_zero (fun i => (e i).map π)
      (X := of fun k l => π (a (some k)) * π (g (b₁, l))) (fun h => he ((hπ _).1 ?_)) fun i => ?_
    · have h1 := congrFun (congrFun hX k₂) k₃
      exact (mul_eq_zero.1 h1).elim (fun h => hk₂ ((hπ _).1 h)) fun h => hb₁ ((hπ _).1 h)
    · rw [RingHom.map_det, ← h]
      congr 1
      ext i j
      simp [trace, Matrix.mul_apply]
    · obtain ⟨r, hr⟩ := hstab (e i) (heT i) b₁
      have h1 : q ∣ ∑ l, (∑ k, g (b₁, k) * e i k l) * a (some l) := by
        simp_rw [hr, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.dvd_sum fun c _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        exact (hdot c).mul_left _
      rw [← (hπ _).2 h1]
      simp only [trace, diag_apply, Matrix.mul_apply, map_apply, of_apply, map_sum, map_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      ring
  · choose w hw using hv
    refine ⟨∑ k, g (b, k) * w k, ?_⟩
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, map_mul, hw]
    ring

end FurtherNotions.TorusCentre

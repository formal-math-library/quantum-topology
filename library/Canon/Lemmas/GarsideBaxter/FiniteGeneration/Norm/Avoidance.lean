import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Finitely many norms make the polynomial ring finite

Let a finite group permute the variables of a polynomial ring and keep their positive weights.  A
homogeneous polynomial avoids finitely many primes that each miss a variable, so every variable is
in the radical of the ideal of the norms of homogeneous polynomials; as the ring is Noetherian,
finitely many norms suffice and the ring is finite over them.  This works over every field.

## Main statements

* `GarsideBaxter.FiniteGeneration.exists_isWeightedHomogeneous_forall_ne_zero`: the avoidance.
* `GarsideBaxter.FiniteGeneration.finite_aeval_of_X_mem_radical`: the graded finiteness.
* `GarsideBaxter.FiniteGeneration.exists_finite_aeval_norm`: finitely many norms suffice.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration

variable {k J : Type*} [Field k] {w : J → ℕ}

/-- **Homogeneous avoidance**: some homogeneous polynomial of positive weight is nonzero under
finitely many homomorphisms into a domain that are each nonzero on a variable. -/
theorem exists_isWeightedHomogeneous_forall_ne_zero (hw : ∀ j, 0 < w j) {G L : Type*}
    [CommRing L] [IsDomain L] (s : Finset G) (φ : G → MvPolynomial J k →+* L)
    (hφ : ∀ g ∈ s, ∃ j, φ g (X j) ≠ 0) :
    ∃ (b : MvPolynomial J k) (d : ℕ), 0 < d ∧ IsWeightedHomogeneous w b d ∧
      ∀ g ∈ s, φ g b ≠ 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hle : ∃ g ∈ s, ∃ h ∈ s, h ≠ g ∧
        ∀ f d, IsWeightedHomogeneous w f d → φ g f = 0 → φ h f = 0
    · obtain ⟨g, hg, h, hh, hne, hgh⟩ := hle
      obtain ⟨b, d, hd, hb, hne₀⟩ := ih _ (Finset.erase_ssubset hg)
        fun x hx => hφ x (Finset.mem_of_mem_erase hx)
      refine ⟨b, d, hd, hb, fun x hx => ?_⟩
      rcases eq_or_ne x g with rfl | hxg
      · exact fun h0 => hne₀ h (Finset.mem_erase.2 ⟨hne, hh⟩) (hgh b d hb h0)
      · exact hne₀ x (Finset.mem_erase.2 ⟨hxg, hx⟩)
    push Not at hle
    choose f df hf hf0 hf1 using hle
    choose l hl using hφ
    let h : s → MvPolynomial J k := fun x => X (l x x.2) *
      ∏ y : {y : s // y ≠ x}, f y.1 y.1.2 x x.2 fun e => y.2 (Subtype.ext e).symm
    let dh : s → ℕ := fun x => w (l x x.2) +
      ∑ y : {y : s // y ≠ x}, df y.1 y.1.2 x x.2 fun e => y.2 (Subtype.ext e).symm
    have hdh : ∀ x, 0 < dh x := fun x => Nat.lt_of_lt_of_le (hw _) (Nat.le_add_right _ _)
    let e : s → ℕ := fun x => ∏ y ∈ Finset.univ.erase x, dh y
    refine ⟨∑ x, h x ^ e x, ∏ x, dh x, Finset.prod_pos fun x _ => hdh x,
      IsWeightedHomogeneous.sum _ _ _ fun x _ => ?_, fun g hg => ?_⟩
    · rw [show ∏ y, dh y = e x • dh x by
        rw [smul_eq_mul, mul_comm]
        exact (Finset.mul_prod_erase Finset.univ dh (Finset.mem_univ x)).symm]
      exact ((isWeightedHomogeneous_X k w _).mul
        (IsWeightedHomogeneous.prod _ _ _ fun y _ => hf ..)).pow _
    · rw [map_sum, Finset.sum_eq_single ⟨g, hg⟩ (fun x _ hxg => ?_)
        fun hn => absurd (Finset.mem_univ _) hn]
      · rw [map_pow, map_mul, map_prod]
        exact pow_ne_zero _
          (mul_ne_zero (hl g hg) (Finset.prod_ne_zero_iff.2 fun y _ => hf1 _ _ _ _ _))
      · have he : e x ≠ 0 := (Finset.prod_pos fun y _ => hdh y).ne'
        rw [map_pow, map_mul, map_prod, Finset.prod_eq_zero
          (Finset.mem_univ (⟨⟨g, hg⟩, Ne.symm hxg⟩ : {y : s // y ≠ x})) (hf0 ..), mul_zero,
          zero_pow he]

/-- **Graded finiteness**: the polynomial ring is finite over homogeneous polynomials of positive
weight whose ideal has every variable in its radical. -/
theorem finite_aeval_of_X_mem_radical [Finite J] {σ : Type*} [Fintype σ]
    (N : σ → MvPolynomial J k) (dN : σ → ℕ) (hpos : ∀ i, 0 < dN i)
    (hN : ∀ i, IsWeightedHomogeneous w (N i) (dN i))
    (hX : ∀ j, X j ∈ (Ideal.span (Set.range N)).radical) :
    (aeval N : MvPolynomial σ k →ₐ[k] MvPolynomial J k).toRingHom.Finite := by
  classical
  choose e he using hX
  let φ : MvPolynomial σ k →ₐ[k] MvPolynomial J k := aeval N
  let : Algebra (MvPolynomial σ k) (MvPolynomial J k) := φ.toRingHom.toAlgebra
  have hsmul : ∀ r f, r • f = φ r * f := fun r f => rfl
  let T : Set (J →₀ ℕ) := {a | ∀ j, a j < e j}
  have hT : T.Finite := ((Set.Finite.pi fun j => Set.finite_Iio (e j)).preimage
    DFunLike.coe_injective.injOn).subset fun a ha j _ => ha j
  let M : Submodule (MvPolynomial σ k) (MvPolynomial J k) :=
    Submodule.span _ ((fun a => monomial a (1 : k)) '' T)
  refine Module.finite_def.2 ⟨(hT.image fun a => monomial a (1 : k)).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  have hC : ∀ (r : k), ∀ x ∈ M, C r * x ∈ M := fun r x hx => by
    have := M.smul_mem (C r) hx
    rwa [hsmul, aeval_C, algebraMap_eq] at this
  suffices hmon : ∀ n a, Finsupp.weight w a = n → monomial a (1 : k) ∈ M by
    intro f _
    induction f using MvPolynomial.induction_on' with
    | monomial a r =>
      rw [show monomial a r = C r * monomial a 1 by rw [C_mul_monomial, mul_one]]
      exact hC r _ (hmon _ a rfl)
    | add f g hf hg => exact M.add_mem (hf trivial) (hg trivial)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
  intro a ha
  by_cases haT : a ∈ T
  · exact Submodule.subset_span ⟨a, haT, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, e j ≤ a j := by simpa [T] using haT
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (he j)
  have hsum : monomial a (1 : k) =
      ∑ i, monomial (a - Finsupp.single j (e j)) 1 * c i * N i := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hc, X_pow_eq_monomial, monomial_mul, one_mul,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hj)]
  have hhom : IsWeightedHomogeneous w (monomial a (1 : k)) n :=
    isWeightedHomogeneous_monomial w a 1 ha
  rw [← hhom.weightedHomogeneousComponent_same, hsum, map_sum]
  refine M.sum_mem fun i _ => ?_
  generalize monomial (a - Finsupp.single j (e j)) 1 * c i = q
  induction q using MvPolynomial.induction_on' with
  | monomial b r =>
    have hb := (isWeightedHomogeneous_monomial w b r rfl).mul (hN i)
    by_cases hbn : Finsupp.weight w b + dN i = n
    · rw [← hbn, hb.weightedHomogeneousComponent_same]
      have h := M.smul_mem (X i) (hC r _ (ih _ (by have := hpos i; omega) b rfl))
      rwa [hsmul, aeval_X, C_mul_monomial, mul_one, mul_comm] at h
    · rw [hb.weightedHomogeneousComponent_ne _ (Ne.symm hbn)]
      exact M.zero_mem
  | add f g hf hg => rw [add_mul, map_add]; exact M.add_mem hf hg

/-- Renaming the variables by a map keeping the weights keeps homogeneity. -/
theorem isWeightedHomogeneous_rename {J' : Type*} {w' : J' → ℕ} (f : J → J')
    (hf : ∀ j, w' (f j) = w j) {b : MvPolynomial J k} {d : ℕ}
    (hb : IsWeightedHomogeneous w b d) : IsWeightedHomogeneous w' (rename f b) d := fun a ha => by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f b a ha
  rw [← hb hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w' i) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _]
  simp [hf]

/-- The norm of a homogeneous polynomial is homogeneous. -/
theorem isWeightedHomogeneous_norm {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ J]
    (hinv : ∀ (g : Γ) j, w (g • j) = w j) {b : MvPolynomial J k} {d : ℕ}
    (hb : IsWeightedHomogeneous w b d) :
    IsWeightedHomogeneous w (∏ g : Γ, rename (g • ·) b) (Fintype.card Γ * d) := by
  have := IsWeightedHomogeneous.prod Finset.univ (fun g : Γ => rename (g • ·) b) (fun _ => d)
    fun g _ => isWeightedHomogeneous_rename _ (hinv g) hb
  rwa [Finset.sum_const, smul_eq_mul, Finset.card_univ] at this

/-- **Finitely many norms make the polynomial ring finite.** -/
theorem exists_finite_aeval_norm [Finite J] {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ J]
    (hw : ∀ j, 0 < w j) (hinv : ∀ (g : Γ) j, w (g • j) = w j) :
    ∃ (m : ℕ) (b : Fin m → MvPolynomial J k) (d : Fin m → ℕ), (∀ i, 0 < d i) ∧
      (∀ i, IsWeightedHomogeneous w (b i) (d i)) ∧
      (aeval fun i => ∏ g : Γ, rename (g • ·) (b i) :
        MvPolynomial (Fin m) k →ₐ[k] MvPolynomial J k).toRingHom.Finite := by
  classical
  let norm : MvPolynomial J k → MvPolynomial J k := fun b => ∏ g : Γ, rename (g • ·) b
  let B : Set (MvPolynomial J k) := {b | ∃ d, 0 < d ∧ IsWeightedHomogeneous w b d}
  have hrad : ∀ j, X j ∈ (Ideal.span (norm '' B)).radical := fun j => by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hP, hprime⟩
    by_contra hj
    obtain ⟨b, d, hd, hb, hb0⟩ := exists_isWeightedHomogeneous_forall_ne_zero (k := k) hw
      (Finset.univ : Finset Γ)
      (fun g => (Ideal.Quotient.mk P).comp (rename (R := k) (g • ·)).toRingHom)
      fun g _ => ⟨g⁻¹ • j, fun h => hj (by
        rwa [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X,
          smul_inv_smul, Ideal.Quotient.eq_zero_iff_mem] at h)⟩
    have h0 : Ideal.Quotient.mk P (norm b) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hP (Ideal.subset_span ⟨b, ⟨d, hd, hb⟩, rfl⟩))
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    exact h0.elim fun g hg => hb0 g hg.1 hg.2
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (norm '' B)).1
    (IsNoetherian.noetherian (Ideal.span (norm '' B)))
  choose b hbB hb using fun i : Fin t.card => ht (t.equivFin.symm i).2
  choose d hd hbd using hbB
  refine ⟨t.card, b, d, hd, hbd, finite_aeval_of_X_mem_radical _ (fun i => Fintype.card Γ * d i)
    (fun i => Nat.mul_pos Fintype.card_pos (hd i))
    (fun i => isWeightedHomogeneous_norm hinv (hbd i)) fun j => ?_⟩
  have hrange : Set.range (fun i => ∏ g : Γ, rename (g • ·) (b i)) = ↑t := by
    ext x
    refine ⟨?_, fun hx => ⟨t.equivFin ⟨x, hx⟩, (hb _).trans (by simp)⟩⟩
    rintro ⟨i, rfl⟩
    exact Eq.mpr (congrArg (· ∈ t) (hb i)) (t.equivFin.symm i).2
  rw [hrange]
  have h := hrad j
  rwa [Ideal.span, hspan] at h

end GarsideBaxter.FiniteGeneration

end

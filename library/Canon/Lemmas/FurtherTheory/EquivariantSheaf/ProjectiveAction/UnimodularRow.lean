/-
Rows of Laurent polynomials that are locally multiples of unimodular rows.
-/
import Canon.Lemmas.LaurentPolynomial.GaussLemma
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.Tame.Laurent

/-!
# Unimodular rows of Laurent polynomials

Let `A` be an integrally closed domain.  A row of elements of the field of fractions of the Laurent
polynomials over `A` which at each prime is a multiple of a unimodular row, and at `T = 1` a
multiple of a unimodular row of `A`, is a multiple of a unimodular row of Laurent polynomials.  So a
line bundle on the product of the spectrum of `A` with the multiplicative group is trivial if it is
so at `T = 1`.

## Main result

* `FurtherTheory.EquivariantSheaf.exists_unimodular_row`
-/

open LaurentPolynomial

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- In a principal ideal domain a row that is not zero is a multiple of a unimodular row. -/
theorem exists_eq_mul_unimodular {L I : Type*} [CommRing L] [IsDomain L] [IsPrincipalIdealRing L]
    [Fintype I] {b : I → L} (hb : b ≠ 0) :
    ∃ (d : L) (p c : I → L), d ≠ 0 ∧ (∀ k, b k = d * p k) ∧ ∑ k, c k * p k = 1 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range b))).principal
  have h (k) : d ∣ b k := Ideal.mem_span_singleton.1 (hd.le (Ideal.subset_span ⟨k, rfl⟩))
  choose p hp using h
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
    (hd.ge (Ideal.mem_span_singleton_self d) : d ∈ Ideal.span (Set.range b))
  have hd0 : d ≠ 0 := fun h => hb (funext fun k => by rw [hp, h, zero_mul, Pi.zero_apply])
  refine ⟨d, p, c, hd0, hp, mul_left_cancel₀ hd0 ?_⟩
  rw [mul_one, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun k _ => by rw [hp]; ring).trans hc

/-- The value at `T = 1` is compatible with maps of the coefficients. -/
theorem eval₂_one_mapRingHom {A K : Type*} [CommRing A] [CommRing K] (g : A →+* K) (f : A[T;T⁻¹]) :
    eval₂ (RingHom.id K) 1 (AddMonoidAlgebra.mapRingHom ℤ g f) = g (eval₂ (RingHom.id A) 1 f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, single_eq_C_mul_T,
      single_eq_C_mul_T, eval₂_C_mul_T, eval₂_C_mul_T]
    simp

/-- **Unimodular rows**: a row of fractions of Laurent polynomials over an integrally closed domain
which at each prime is a multiple of a unimodular row, and at `T = 1` a multiple of a row of the
domain with an entry one, is a multiple of a unimodular row of Laurent polynomials with this value
at `T = 1`. -/
theorem exists_unimodular_row {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    {F : Type} [Field F] [Algebra A[T;T⁻¹] F] [IsFractionRing A[T;T⁻¹] F] {I : Type} [Finite I]
    (v : I → F) (w : I → A) {j : I} (hw : w j = 1)
    (h : ∀ P : PrimeSpectrum A[T;T⁻¹], ∃ i, ∃ s ∉ P.asIdeal, ∃ q : I → A[T;T⁻¹], ∀ k,
      algebraMap _ F s * v k = algebraMap _ F (q k) * v i)
    (h1 : ∃ i s, ∃ q : I → A[T;T⁻¹], v i ≠ 0 ∧ eval₂ (RingHom.id A) 1 s ≠ 0 ∧ ∀ k,
      algebraMap _ F s * v k = algebraMap _ F (q k) * v i ∧
        eval₂ (RingHom.id A) 1 s * w k = eval₂ (RingHom.id A) 1 (q k) * w i) :
    ∃ (p : I → A[T;T⁻¹]) (c : F), c ≠ 0 ∧ (∀ k, v k = c * algebraMap _ F (p k)) ∧
      Ideal.span (Set.range p) = ⊤ ∧ ∀ k, eval₂ (RingHom.id A) 1 (p k) = w k := by
  have := Fintype.ofFinite I
  let K := FractionRing A
  let φ : A[T;T⁻¹] →+* K[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (algebraMap A K)
  have hφ : Function.Injective φ := AddMonoidAlgebra.map_injective _ (IsFractionRing.injective A K)
  have hrange {f : K[T;T⁻¹]} (hf : ∀ n, f.coeff n ∈ (algebraMap A K).range) : ∃ g, φ g = f :=
    (AddMonoidAlgebra.range_map _).ge hf
  let ev : K[T;T⁻¹] →+* K := eval₂ (RingHom.id K) 1
  have hev (f) : ev (φ f) = algebraMap A K (eval₂ (RingHom.id A) 1 f) := eval₂_one_mapRingHom _ f
  have := Skein.isPrincipalIdealRing_laurentPolynomial K
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A[T;T⁻¹]) v
  choose α hα using hb
  have hb0 : algebraMap A[T;T⁻¹] F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  simp only [Algebra.smul_def] at hα
  have hrel {d : K[T;T⁻¹]} {p : I → K[T;T⁻¹]} (hd : d ≠ 0) (hp : ∀ k, φ (α k) = d * p k) {i : I}
      {s : A[T;T⁻¹]} {q : I → A[T;T⁻¹]}
      (hs : ∀ k, algebraMap _ F s * v k = algebraMap _ F (q k) * v i) (k : I) :
      φ s * p k = φ (q k) * p i := by
    have h2 : s * α k = q k * α i := IsFractionRing.injective A[T;T⁻¹] F (by
      rw [map_mul, map_mul, hα, hα, mul_left_comm, hs, mul_left_comm])
    refine mul_left_cancel₀ hd ?_
    rw [mul_left_comm, ← hp, ← map_mul, h2, map_mul, hp, mul_left_comm]
  obtain ⟨d, p, c, hd, hp, hc, hw'⟩ : ∃ (d : K[T;T⁻¹]) (p c : I → K[T;T⁻¹]), d ≠ 0 ∧
      (∀ k, φ (α k) = d * p k) ∧ ∑ k, c k * p k = 1 ∧ ∀ k, ev (p k) = algebraMap A K (w k) := by
    obtain ⟨i, s, q, hi, hs, hq⟩ := h1
    have hα0 : (fun k => φ (α k)) ≠ 0 := fun h => by
      have h2 := hα i
      rw [hφ ((congrFun h i).trans (map_zero φ).symm), map_zero] at h2
      exact mul_ne_zero hb0 hi h2.symm
    obtain ⟨d, p, c, hd, hp, hc⟩ := exists_eq_mul_unimodular hα0
    have hw0 : algebraMap A K (w i) ≠ 0 := fun h => hs (by
      have h2 := (hq j).2
      rwa [(map_eq_zero_iff _ (IsFractionRing.injective A K)).1 h, mul_zero, hw, mul_one] at h2)
    have hs' : algebraMap A K (eval₂ (RingHom.id A) 1 s) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hs
    let e := ev (p i) / algebraMap A K (w i)
    have he (k) : ev (p k) = e * algebraMap A K (w k) := by
      have h2 := congrArg ev (hrel hd hp (fun k => (hq k).1) k)
      have h3 := congrArg (algebraMap A K) (hq k).2
      rw [map_mul, map_mul, hev, hev] at h2
      rw [map_mul, map_mul] at h3
      refine mul_left_cancel₀ hs' ?_
      rw [h2, mul_left_comm, h3, mul_left_comm, div_mul_cancel₀ _ hw0]
    have he0 : e ≠ 0 := fun h => by
      have h2 := congrArg ev hc
      simp [map_sum, he, h] at h2
    have hC : (C e * C e⁻¹ : K[T;T⁻¹]) = 1 := by rw [← map_mul, mul_inv_cancel₀ he0, map_one]
    refine ⟨d * C e, fun k => C e⁻¹ * p k, fun k => C e * c k, ?_, fun k => ?_, ?_, fun k => ?_⟩
    · exact mul_ne_zero hd (left_ne_zero_of_mul_eq_one hC)
    · rw [mul_assoc, ← mul_assoc (C e), hC, one_mul, hp]
    · rw [← hc]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_mul_mul_comm, hC, one_mul]
    · rw [map_mul, he, ← mul_assoc]
      simp [ev, he0]
  let : Algebra A[T;T⁻¹] K[T;T⁻¹] := φ.toAlgebra
  have hcoeff (k : I) (n : ℤ) : C ((p k).coeff n) ∈ Submodule.span A[T;T⁻¹] (Set.range p) := by
    by_contra hn
    let J : Ideal A[T;T⁻¹] := (Submodule.span A[T;T⁻¹] (Set.range p)).comap
      (LinearMap.toSpanSingleton A[T;T⁻¹] K[T;T⁻¹] (C ((p k).coeff n)))
    have hJ : J ≠ ⊤ := fun h => hn (by
      simpa [J] using (h.ge trivial : (1 : A[T;T⁻¹]) ∈ J))
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨i, s, hs, q, hq⟩ := h ⟨m, hm.isPrime⟩
    have hpq := hrel hd hp hq
    let g := ∑ l, c l * φ (q l)
    have hg : g * p i = φ s := by
      rw [Finset.sum_mul, ← mul_one (φ s), ← hc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, ← hpq, mul_left_comm]
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs m.zero_mem
    have hgk : p k * g = φ (q k) := by
      refine mul_left_cancel₀ ((map_ne_zero_iff _ hφ).2 hs0) ?_
      rw [← mul_assoc, hpq, mul_assoc, mul_comm (p i), hg, mul_comm]
    obtain ⟨r, hr⟩ : ∃ r, φ r = C ((p k).coeff n) * g := hrange fun e => by
      rw [← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      exact coeff_mul_coeff_mem_range (fun l => ⟨(q k).coeff l, by
        rw [hgk, AddMonoidAlgebra.coeff_mapRingHom]⟩) n e
    refine hs (hJm ?_)
    change φ s * C ((p k).coeff n) ∈ Submodule.span A[T;T⁻¹] (Set.range p)
    rw [← hg, mul_comm, ← mul_assoc, ← hr]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
  have hP (k) : ∃ P, φ P = p k := hrange fun n => by
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hcoeff k n)
    refine ⟨∑ l, eval₂ (RingHom.id A) 1 (r l) * w l, ?_⟩
    have h2 := congrArg ev hr
    simp only [map_sum, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, hev, hw'] at h2
    simpa [map_sum, map_mul, ev] using h2
  choose P hP using hP
  have hev' (k) : eval₂ (RingHom.id A) 1 (P k) = w k :=
    IsFractionRing.injective A K ((hev (P k)).symm.trans ((congrArg ev (hP k)).trans (hw' k)))
  obtain ⟨i, -, -, hi, -, -⟩ := h1
  have hmul (k) : v k * algebraMap _ F (P i) = v i * algebraMap _ F (P k) := by
    have h2 : α k * P i = α i * P k := hφ (by rw [map_mul, map_mul, hp, hp, hP, hP]; ring)
    have h3 := congrArg (algebraMap _ F) h2
    rw [map_mul, map_mul, hα, hα, mul_assoc, mul_assoc] at h3
    exact mul_left_cancel₀ hb0 h3
  have hPi : algebraMap _ F (P i) ≠ 0 := fun h => by
    have h2 := hmul j
    rw [h, mul_zero, zero_eq_mul, or_iff_right hi,
      map_eq_zero_iff _ (IsFractionRing.injective A[T;T⁻¹] F)] at h2
    exact zero_ne_one (by rw [← hw, ← hev', h2, map_zero])
  refine ⟨P, v i / algebraMap _ F (P i), div_ne_zero hi hPi, fun k => ?_, ?_, hev'⟩
  · rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ hPi]
  · have h2 : (1 : K[T;T⁻¹]) ∈ Submodule.span A[T;T⁻¹] (Set.range p) := by
      have h3 : (1 : K[T;T⁻¹]) = C (ev (p j)) := by rw [hw', hw, map_one, map_one]
      rw [h3, eval₂_one_eq_sum, Finsupp.sum, map_sum]
      exact Submodule.sum_mem _ fun n _ => hcoeff j n
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h2
    refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨r, hφ ?_⟩)
    rw [map_one, ← hr, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hP]; rfl

end FurtherTheory.EquivariantSheaf

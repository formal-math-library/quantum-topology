/-
Orders of modules and the substitution of a power of the variable.
-/
import Canon.Lemmas.LaurentPolynomial.Units
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderBaseChange
import Canon.Lemmas.RingTheory.ModuleOrderProd
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.Integral

/-!
# Orders and the substitution `T ↦ T ^ q`

An ideal of `ℤ[T;T⁻¹]` that lies in no principal ideal but the whole ring contains a non-zero
integer: over `ℚ` it is principal, and by Gauss's lemma a primitive generator divides it.  So a
greatest common divisor of an ideal stays one when `T ^ q`, `q ≠ 0`, is substituted for `T`, and
substituting in a presentation matrix substitutes in the order.  For the same reason a module
whose order is a unit is killed by a non-zero integer.

## Main results

* `LaurentPolynomial.exists_intCast_mem_of_forall_le_span_isUnit`
* `LaurentPolynomial.coeff_expandHom_mul`
* `Module.IsPresentationMatrix.isOrder_map_expandHom`
* `Module.IsOrderB.exists_intCast_smul_eq_zero`
-/

open LaurentPolynomial

noncomputable section

namespace LaurentPolynomial

/-- The substitution of `T ^ q` for `T`. -/
def expandHom (q : ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft q)

/-- The substitution sends `T ^ n` to `T ^ (q n)`. -/
@[simp] theorem expandHom_T (q n : ℤ) : expandHom q (T n) = T (q * n) :=
  AddMonoidAlgebra.mapDomain_single

/-- The coefficient of `T ^ (q n)` after the substitution is that of `T ^ n`. -/
theorem coeff_expandHom_mul {q : ℤ} (hq : q ≠ 0) (f : ℤ[T;T⁻¹]) (n : ℤ) :
    (expandHom q f).coeff (q * n) = f.coeff n := by
  rw [expandHom, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  exact Finsupp.mapDomain_apply (fun a b h => mul_left_cancel₀ hq h) f.coeff n

/-- The substitution is injective. -/
theorem expandHom_injective {q : ℤ} (hq : q ≠ 0) : Function.Injective (expandHom q) := by
  intro f g h
  ext n
  rw [← coeff_expandHom_mul hq, h, coeff_expandHom_mul hq]

/-- An integer times a Laurent polynomial multiplies the coefficients. -/
theorem coeff_intCast_mul (c : ℤ) (f : ℤ[T;T⁻¹]) (n : ℤ) :
    ((c : ℤ[T;T⁻¹]) * f).coeff n = c * f.coeff n := by
  rw [← zsmul_eq_mul]
  exact (congrArg (fun x : ℤ →₀ ℤ => x n) (map_zsmul AddMonoidAlgebra.coeffAddEquiv c f)).trans
    (by simp)

/-- An integer divides a Laurent polynomial when it divides all its coefficients. -/
theorem intCast_dvd_iff {c : ℤ} {f : ℤ[T;T⁻¹]} :
    (c : ℤ[T;T⁻¹]) ∣ f ↔ ∀ n, c ∣ f.coeff n := by
  refine ⟨fun ⟨g, hg⟩ n => ⟨g.coeff n, by rw [hg, coeff_intCast_mul]⟩, fun h => ?_⟩
  refine ⟨AddMonoidAlgebra.ofCoeff (f.coeff.mapRange (· / c) (Int.zero_ediv _)), ?_⟩
  ext n
  rw [coeff_intCast_mul, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply,
    Int.mul_ediv_cancel' (h n)]

/-- The coefficients of an integer. -/
theorem coeff_intCast (n : ℤ) : (n : ℤ[T;T⁻¹]).coeff = Finsupp.single 0 n := by
  rw [show (n : ℤ[T;T⁻¹]) = (C : ℤ →+* ℤ[T;T⁻¹]) n from (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) n).symm,
    ← mul_one ((C : ℤ →+* ℤ[T;T⁻¹]) n), ← T_zero, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single]

/-- A non-zero integer is a non-zero Laurent polynomial. -/
theorem intCast_ne_zero {n : ℤ} (hn : n ≠ 0) : (n : ℤ[T;T⁻¹]) ≠ 0 := fun h => hn (by
  have := congrArg (fun x : ℤ[T;T⁻¹] => x.coeff 0) h
  simpa [coeff_intCast] using this)

/-- A divisor of a non-zero integer is an integer times a power of `T`. -/
theorem exists_eq_intCast_mul_T_of_dvd {e : ℤ[T;T⁻¹]} {n : ℤ} (hn : n ≠ 0)
    (h : e ∣ (n : ℤ[T;T⁻¹])) : ∃ c k : ℤ, c ∣ n ∧ e = (c : ℤ[T;T⁻¹]) * T k := by
  have hn' := intCast_ne_zero hn
  obtain ⟨f, hf⟩ := h
  have he : e ≠ 0 := fun h0 => hn' (by rw [hf, h0, zero_mul])
  have hf0 : f ≠ 0 := fun h0 => hn' (by rw [hf, h0, mul_zero])
  have hC := coeff_intCast n
  obtain ⟨r, s, hrs, hr, hs, hmem, hb⟩ := exists_extremes_breadth he
  have h0 : breadth (n : ℤ[T;T⁻¹]) = ((0 : ℕ) : WithBot ℕ) :=
    (breadth_eq_of_extremes (f := (n : ℤ[T;T⁻¹])) (r := 0) (s := 0) (by simp [hC, hn])
      (by simp [hC, hn]) fun m hm => by
        by_contra hcon
        apply hm
        rw [hC, Finsupp.single_apply, if_neg]
        omega).trans (by simp)
  obtain ⟨r', s', -, -, -, -, hb'⟩ := exists_extremes_breadth hf0
  rw [hf, breadth_mul he hf0, hb, hb', ← Nat.cast_add] at h0
  have hsr : s = r := by
    have := Nat.cast_injective h0
    omega
  have hsingle : e = (e.coeff r : ℤ[T;T⁻¹]) * T r := by
    rw [show (e.coeff r : ℤ[T;T⁻¹]) = (C : ℤ →+* ℤ[T;T⁻¹]) (e.coeff r) from
      (map_intCast (C : ℤ →+* ℤ[T;T⁻¹]) _).symm,
      ← single_eq_C_mul_T]
    ext m
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hm
    · rw [hm]
    · by_contra hne
      have := hmem m hne
      omega
  refine ⟨e.coeff r, r, ?_, hsingle⟩
  have hd : ((e.coeff r : ℤ) : ℤ[T;T⁻¹]) ∣ (n : ℤ[T;T⁻¹]) :=
    (Dvd.intro _ hsingle.symm).trans (Dvd.intro _ hf.symm)
  have := intCast_dvd_iff.1 hd 0
  rwa [hC, Finsupp.single_eq_same] at this

open Polynomial in
/-- An ideal of `ℤ[T;T⁻¹]` in no proper principal ideal contains a non-zero integer. -/
theorem exists_intCast_mem_of_forall_le_span_isUnit {J : Ideal ℤ[T;T⁻¹]}
    (hJ : ∀ e : ℤ[T;T⁻¹], J ≤ Ideal.span {e} → IsUnit e) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : ℤ[T;T⁻¹]) ∈ J := by
  set J₀ : Ideal ℤ[X] := J.comap Polynomial.toLaurent with hJ₀
  set JQ : Ideal ℚ[X] := J₀.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) with hJQ
  -- the elements of the extended ideal have integer multiples in the ideal
  have key : ∀ x ∈ JQ, ∃ n : ℤ, n ≠ 0 ∧ ∃ j ∈ J₀,
      Polynomial.map (Int.castRingHom ℚ) j = Polynomial.C (n : ℚ) * x := by
    intro x hx
    rw [hJQ, Ideal.map] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact ⟨1, one_ne_zero, j, hj, by simp⟩
    | zero => exact ⟨1, one_ne_zero, 0, J₀.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨n, hn, j, hj, hj'⟩ := hy
      obtain ⟨m, hm, i, hi, hi'⟩ := hz
      refine ⟨n * m, mul_ne_zero hn hm, Polynomial.C m * j + Polynomial.C n * i,
        J₀.add_mem (J₀.mul_mem_left _ hj) (J₀.mul_mem_left _ hi), ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hj', hi']
      push_cast
      simp only [map_mul, eq_intCast]
      ring
    | smul r y _ hy =>
      obtain ⟨n, hn, j, hj, hj'⟩ := hy
      obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
      refine ⟨b * n, mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.1 hb0) hn,
        IsLocalization.integerNormalization (nonZeroDivisors ℤ) r * j, J₀.mul_mem_left _ hj, ?_⟩
      rw [← algebraMap_int_eq ℚ] at hj' ⊢
      rw [Polynomial.map_mul, hb, hj', zsmul_eq_mul, smul_eq_mul]
      push_cast
      simp only [map_mul, ← Polynomial.C_eq_intCast]
      ring
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal JQ).principal
  rw [← Ideal.span] at hg
  -- a primitive integral generator
  obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  replace hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 hb0
  set g₁ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g with hg₁
  set g₀ := g₁.primPart with hg₀
  have hg₁' : g₁ = Polynomial.C g₁.content * g₀ := g₁.eq_C_content_mul_primPart
  have hle : J ≤ Ideal.span {Polynomial.toLaurent g₀} := by
    intro x hx
    obtain ⟨k, x₀, hx₀⟩ := exists_T_pow x
    have hx₀J : x₀ ∈ J₀ := by
      rw [hJ₀, Ideal.mem_comap, hx₀]
      exact J.mul_mem_right _ hx
    have hxg : g ∣ Polynomial.map (Int.castRingHom ℚ) x₀ := by
      rw [← Ideal.mem_span_singleton, ← hg, hJQ]
      exact Ideal.mem_map_of_mem _ hx₀J
    have hd : g₀ ∣ x₀ := by
      refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
        g₁.isPrimitive_primPart).2 ?_
      refine Dvd.dvd.trans ?_ hxg
      have h1 : Polynomial.map (Int.castRingHom ℚ) g₀ ∣
          Polynomial.map (Int.castRingHom ℚ) g₁ := by
        rw [hg₁', Polynomial.map_mul]
        exact dvd_mul_left _ _
      have h2 : Polynomial.map (Int.castRingHom ℚ) g₁ = Polynomial.C (b : ℚ) * g := by
        rw [← algebraMap_int_eq ℚ, hb, zsmul_eq_mul]
        simp
      rw [h2] at h1
      exact ((Polynomial.isUnit_C).2 (Int.cast_ne_zero.2 hb0).isUnit).dvd_mul_left.1 h1
    have hxx : x = Polynomial.toLaurent x₀ * T (-(k : ℤ)) := by
      rw [hx₀, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    rw [Ideal.mem_span_singleton, hxx]
    exact (_root_.map_dvd _ hd).mul_right _
  obtain ⟨k, hk⟩ := (int_isUnit_iff.1 (hJ _ hle))
  have hk0 : ∃ (m : ℕ) (u : ℤ), u ≠ 0 ∧ g₀ = Polynomial.C u * X ^ m := by
    have hkn : 0 ≤ k := by
      by_contra hcon
      have h1 : (Polynomial.toLaurent g₀).coeff k = 0 := by
        rw [Polynomial.toLaurent_apply, AddMonoidAlgebra.coeff_mapDomain]
        exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨a, ha⟩ => hcon (ha ▸ Int.natCast_nonneg a))
      rcases hk with hk | hk <;> rw [hk] at h1 <;>
        simp [-single_eq_C_mul_T, LaurentPolynomial.T, AddMonoidAlgebra.coeff_neg] at h1
    lift k to ℕ using hkn
    rcases hk with hk | hk
    · exact ⟨k, 1, one_ne_zero, Polynomial.toLaurent_injective (by rw [hk]; simp)⟩
    · exact ⟨k, -1, by decide, Polynomial.toLaurent_injective (by rw [hk]; simp)⟩
  obtain ⟨m, u, hu, hgu⟩ := hk0
  have hmem : Polynomial.map (Int.castRingHom ℚ) g₁ ∈ JQ := by
    rw [← algebraMap_int_eq ℚ, hb, hg, zsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self g)
  obtain ⟨n, hn, j, hj, hjx⟩ := key _ hmem
  rw [hg₁', hgu, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_X] at hjx
  have hcont : g₁.content ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hg₁'
    have hJQ0 : JQ = ⊥ := by
      rw [hg, Ideal.span_singleton_eq_bot]
      have h2 := hb
      rw [hg₁', Polynomial.map_zero, eq_comm, zsmul_eq_mul, mul_eq_zero] at h2
      exact h2.resolve_left (Int.cast_ne_zero.2 hb0)
    refine not_isUnit_zero (hJ 0 fun x hx => ?_)
    obtain ⟨k, x₀, hx₀⟩ := exists_T_pow x
    have h1 : Polynomial.map (Int.castRingHom ℚ) x₀ = 0 := by
      rw [← Ideal.mem_bot, ← hJQ0, hJQ]
      exact Ideal.mem_map_of_mem _ (by rw [hJ₀, Ideal.mem_comap, hx₀]; exact J.mul_mem_right _ hx)
    rw [Polynomial.map_eq_zero_iff Int.cast_injective] at h1
    rw [h1, map_zero, eq_comm, mul_eq_zero] at hx₀
    rw [hx₀.resolve_right (isUnit_T _).ne_zero]
    exact Submodule.zero_mem _
  have hj' : j = Polynomial.C (n * (g₁.content * u)) * X ^ m := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hjx]
    simp only [map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp only [eq_intCast]
    ring
  refine ⟨n * (g₁.content * u), mul_ne_zero hn (mul_ne_zero hcont hu), ?_⟩
  rw [hj', hJ₀, Ideal.mem_comap, Polynomial.toLaurent_C_mul_X_pow] at hj
  have := J.mul_mem_right (T (-(m : ℤ))) hj
  rwa [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one, eq_intCast] at this

/-- If an ideal lies in no proper principal ideal, a common divisor of the images of its elements
under the substitution `T ↦ T ^ q`, `q ≠ 0`, times a factor `x` divides `x`. -/
theorem dvd_of_forall_dvd_mul_expandHom {q : ℤ} (hq : q ≠ 0) {J : Ideal ℤ[T;T⁻¹]}
    (hJ : ∀ e : ℤ[T;T⁻¹], J ≤ Ideal.span {e} → IsUnit e) {e x : ℤ[T;T⁻¹]}
    (h : ∀ j ∈ J, e ∣ x * expandHom q j) : e ∣ x := by
  obtain ⟨_⟩ := LaurentPolynomial.nonempty_gcdMonoid_int
  obtain ⟨n, hn, hnJ⟩ := exists_intCast_mem_of_forall_le_span_isUnit hJ
  have h' := _root_.Module.dvd_mul_of_forall_mem_dvd_mul (J := J.map (expandHom q)) (d' := 1)
    (e := e) (x := x) ?_ ?_
  · rwa [mul_one] at h'
  · intro e' he'
    have h1 : e' ∣ (n : ℤ[T;T⁻¹]) := by
      have := he' (Ideal.mem_map_of_mem _ hnJ)
      rwa [map_intCast, Ideal.mem_span_singleton] at this
    obtain ⟨c, k, -, rfl⟩ := exists_eq_intCast_mul_T_of_dvd hn h1
    have hc : IsUnit (c : ℤ[T;T⁻¹]) := hJ _ fun j hj => Ideal.mem_span_singleton.2 <|
      intCast_dvd_iff.2 fun m => by
        have h2 : (c : ℤ[T;T⁻¹]) ∣ expandHom q j :=
          (dvd_mul_right _ _).trans (Ideal.mem_span_singleton.1 (he' (Ideal.mem_map_of_mem _ hj)))
        rw [← coeff_expandHom_mul hq j m]
        exact intCast_dvd_iff.1 h2 _
    exact (hc.mul (isUnit_T k)).dvd
  · intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy => obtain ⟨j, hj, rfl⟩ := hy; exact h j hj
    | zero => rw [mul_zero]; exact dvd_zero _
    | add y z _ _ hy hz => rw [mul_add]; exact dvd_add hy hz
    | smul r y _ hy => rw [smul_eq_mul, mul_left_comm]; exact hy.mul_left r

end LaurentPolynomial

namespace Module

variable {M : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- The maximal minors of a matrix have a greatest common divisor `d` exactly when it is an order
of the module it presents; divided by `d` they lie in no proper principal ideal. -/
theorem IsOrderB.forall_le_span_isUnit {d : ℤ[T;T⁻¹]} (hd : IsOrderB ℤ[T;T⁻¹] M d) (hd0 : d ≠ 0)
    {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]} (hP : IsPresentationMatrix ℤ[T;T⁻¹] M P)
    (e : ℤ[T;T⁻¹])
    (he : Submodule.comap (LinearMap.mulLeft ℤ[T;T⁻¹] d)
      (Ideal.span {x | ∃ c : Fin s ↪ Fin r, x = (P.submatrix id c).det}) ≤ Ideal.span {e}) :
    IsUnit e := by
  have h1 : DvdMinors ℤ[T;T⁻¹] M (d * e) := by
    rw [dvdMinors_iff_of_isPresentationMatrix P hP]
    intro c
    obtain ⟨x, hx⟩ := hd.1 s r P hP c
    have hx' : x ∈ Ideal.span {e} := he (by
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← hx]
      exact Ideal.subset_span ⟨c, rfl⟩)
    rw [hx]
    exact mul_dvd_mul_left d (Ideal.mem_span_singleton.1 hx')
  have h2 : d * e ∣ d * 1 := by
    rw [mul_one]
    exact hd.2 _ h1
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hd0).1 h2)

/-- Substituting `T ^ q` for `T` in a presentation matrix substitutes it in the order. -/
theorem IsPresentationMatrix.isOrder_map_expandHom {N : Type*} [AddCommGroup N]
    [_root_.Module ℤ[T;T⁻¹] N] {q : ℤ} (hq : q ≠ 0) {d : ℤ[T;T⁻¹]}
    (hd : IsOrderB ℤ[T;T⁻¹] M d) (hd0 : d ≠ 0) {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : IsPresentationMatrix ℤ[T;T⁻¹] M P)
    (hN : IsPresentationMatrix ℤ[T;T⁻¹] N (P.map (LaurentPolynomial.expandHom q))) :
    IsOrderB ℤ[T;T⁻¹] N (LaurentPolynomial.expandHom q d) := by
  have hdet : ∀ c : Fin s ↪ Fin r, ((P.map (LaurentPolynomial.expandHom q)).submatrix id c).det =
      LaurentPolynomial.expandHom q (P.submatrix id c).det := fun c => by
    rw [RingHom.map_det]
    rfl
  refine ⟨(dvdMinors_iff_of_isPresentationMatrix _ hN _).2 fun c => ?_, fun e he => ?_⟩
  · rw [hdet]
    exact map_dvd _ (hd.1 s r P hP c)
  · refine LaurentPolynomial.dvd_of_forall_dvd_mul_expandHom hq
      (hd.forall_le_span_isUnit hd0 hP) fun j hj => ?_
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hj
    rw [← map_mul]
    have h2 : LaurentPolynomial.expandHom q (d * j) ∈
        Ideal.map (LaurentPolynomial.expandHom q) (Ideal.span _) := Ideal.mem_map_of_mem _ hj
    rw [← span_minors_map] at h2
    refine Ideal.mem_span_singleton.1 (Ideal.span_le.2 ?_ h2)
    rintro _ ⟨c, rfl⟩
    exact Ideal.mem_span_singleton.2 ((dvdMinors_iff_of_isPresentationMatrix _ hN _).1 he c)

/-- A module whose order is a unit is killed by a non-zero integer. -/
theorem IsOrderB.exists_intCast_smul_eq_zero {d : ℤ[T;T⁻¹]} (hd : IsOrderB ℤ[T;T⁻¹] M d)
    (hu : IsUnit d) : ∃ n : ℤ, n ≠ 0 ∧ ∀ x : M, n • x = 0 := by
  obtain ⟨s, r, P, hP⟩ : ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]),
      IsPresentationMatrix ℤ[T;T⁻¹] M P := exists_isPresentationMatrix_iff.2 (by
    by_contra hcon
    exact hu.ne_zero (zero_dvd_iff.1 ((isOrder_zero_of_not_finitePresentation hcon).dvd_dvd hd).1))
  obtain ⟨n, hn, hmem⟩ := LaurentPolynomial.exists_intCast_mem_of_forall_le_span_isUnit
    (hd.forall_le_span_isUnit hu.ne_zero hP)
  refine ⟨n, hn, fun x => ?_⟩
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hmem
  generalize hy : d * (n : ℤ[T;T⁻¹]) = y at hmem
  have h2 : (d * (n : ℤ[T;T⁻¹])) • x = 0 := by
    rw [hy]
    clear hy
    induction hmem using Submodule.span_induction with
    | mem y hy => obtain ⟨c, rfl⟩ := hy; exact hP.det_smul_eq_zero c x
    | zero => exact zero_smul _ _
    | add y z _ _ hy hz => rw [add_smul, hy, hz, add_zero]
    | smul a y _ hy => rw [smul_eq_mul, mul_smul, hy, smul_zero]
  rw [mul_smul] at h2
  have h3 := hu.smul_eq_zero.1 h2
  rwa [Int.cast_smul_eq_zsmul] at h3

end Module

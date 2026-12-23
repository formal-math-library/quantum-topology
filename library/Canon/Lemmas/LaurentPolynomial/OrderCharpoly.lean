import Canon.Lemmas.LaurentPolynomial.CharmatrixPresentation
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The order of a module over `ℤ[T;T⁻¹]` as a characteristic polynomial

Let `M` be a module over the integral Laurent polynomial ring `ℤ[T;T⁻¹]` with a nonzero order
`Δ` (so `M` is finitely presented and a torsion module). Then the rational vector space
`V = M ⊗ ℚ` is finite dimensional, and `Δ` is, up to a unit of `ℚ[T;T⁻¹]`, the characteristic
polynomial of the automorphism of `V` induced by multiplication by `T`
(`LaurentPolynomial.associated_mapRingHom_toLaurent_charpoly`). For the Alexander module of a
knot this is the description of the Alexander polynomial as the characteristic polynomial of a
generating deck transformation on the rational homology of the infinite cyclic covering.

The proof compares two presentation matrices of the module `V` over `ℚ[T;T⁻¹]`: the image of a
presentation matrix of `M`, whose maximal minors have the image of `Δ` as a greatest common
divisor by Gauss's lemma, and the characteristic matrix `T • 1 - A`.

The file first collects the two general ingredients: presentation matrices are preserved by
the passage to a ring of fractions (`Module.IsPresentationMatrix.map_of_fractions`, stated in
terms of elements so that no instance of `IsLocalization` or `IsLocalizedModule` is needed), and
Gauss's lemma for Laurent polynomials (`LaurentPolynomial.exists_int_associated_and_dvd`): every
nonzero rational Laurent polynomial is associated to the image of an integral one by which
divisibility can be tested over the rationals.

## Main results

* `Module.IsOrderB.exists_det_ne_zero`: a module with a nonzero order has a presentation matrix
  with a nonzero maximal minor.
* `LaurentPolynomial.isOrder_mapRingHom_intCast`: the order survives the passage from
  `ℤ[T;T⁻¹]` to `ℚ[T;T⁻¹]`.
* `LaurentPolynomial.finite_of_isOrder_ne_zero`: finite dimensionality of `M ⊗ ℚ`.
* `LaurentPolynomial.isOrder_toLaurent_charpoly_mulT`: the characteristic polynomial of
  multiplication by `T` is an order.
* `LaurentPolynomial.moduleOfLinearEquiv`: the module structure over `k[T;T⁻¹]` defined by a
  linear automorphism.
* `LaurentPolynomial.rank_lt_aleph0_and_exists_associated_toLaurent`: a module over `ℤ[T;T⁻¹]`
  with a nonzero order `Δ` has finite rank as an abelian group, and `Δ` is associated over `ℚ` to
  a polynomial with nonzero constant coefficient whose degree is that rank.
* `LaurentPolynomial.aleph0_le_rank_of_not_isTorsion`: a module over `ℤ[T;T⁻¹]` that is not a
  torsion module has infinite rank as an abelian group.
-/

namespace Module

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A module with a nonzero order has a presentation matrix with a nonzero maximal minor. -/
theorem IsOrderB.exists_det_ne_zero {d : R} (hd : IsOrderB R M d) (h0 : d ≠ 0) :
    ∃ (s r : ℕ) (P : Matrix (Fin s) (Fin r) R), IsPresentationMatrix R M P ∧
      ∃ c : Fin s ↪ Fin r, (P.submatrix id c).det ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h0
  have h : DvdMinors R M 0 := by
    intro s r P hP c
    rw [hcon s r P hP c]
  exact zero_dvd_iff.mp (hd.2 0 h)

/-- A finite family of elements of a ring `S`, each of which becomes the image of an element of
`R` after multiplication by the image of an element of a submonoid `W` of `R`, has a common
such multiplier. -/
theorem exists_common_multiplier {S : Type*} [CommRing S] (ι : R →+* S) (W : Submonoid R)
    (hS : ∀ a : S, ∃ w ∈ W, ∃ x : R, ι w * a = ι x) {s : ℕ} (f : Fin s → S) :
    ∃ w ∈ W, ∃ x : Fin s → R, ∀ i, ι w * f i = ι (x i) := by
  choose w hw x hx using fun i => hS (f i)
  refine ⟨∏ i, w i, Submonoid.prod_mem W fun i _ => hw i,
    fun i => (∏ k ∈ Finset.univ.erase i, w k) * x i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i), map_mul, map_mul, ← hx i]
  ring

/-- Passing to fractions preserves presentation matrices. Let `ι : R → S` be a ring
homomorphism and `W` a submonoid of `R` whose elements become units of `S`, such that every
element of `S` is a fraction with numerator in `R` and denominator in `W`. Let `j : M → V` be an
additive map from an `R`-module to an `S`-module that is semilinear over `ι`, whose image spans
`V` up to denominators in `W`, and whose kernel consists of `W`-torsion elements. Then the image
under `ι` of a presentation matrix of `M` is a presentation matrix of `V`. -/
theorem IsPresentationMatrix.map_of_fractions
    {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
    (ι : R →+* S) (W : Submonoid R) (hW : ∀ w ∈ W, IsUnit (ι w))
    (hS : ∀ a : S, ∃ w ∈ W, ∃ x : R, ι w * a = ι x)
    (j : M →+ V) (hj : ∀ (a : R) (m : M), j (a • m) = ι a • j m)
    (hsurj : ∀ v : V, ∃ w ∈ W, ∃ m : M, ι w • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ w ∈ W, w • m = 0)
    {s r : ℕ} {P : Matrix (Fin s) (Fin r) R} (hP : IsPresentationMatrix R M P) :
    IsPresentationMatrix S V (P.map ι) := by
  obtain ⟨p, hp, hkerp⟩ := hP
  let π : (Fin s → S) →ₗ[S] V := Fintype.linearCombination S fun i => j (p (Pi.single i 1))
  have hπ : ∀ x : Fin s → R, π (fun i => ι (x i)) = j (p x) := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin s → R) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp only [π, Fintype.linearCombination_apply, map_sum, map_smul, hj]
  refine ⟨π, ?_, le_antisymm ?_ ?_⟩
  · intro v
    obtain ⟨w, hw, m, hm⟩ := hsurj v
    obtain ⟨x, rfl⟩ := hp m
    obtain ⟨u, hu⟩ := hW w hw
    refine ⟨(↑u⁻¹ : S) • fun i => ι (x i), ?_⟩
    rw [map_smul, hπ, ← hm, ← hu, smul_smul, Units.inv_mul, one_smul]
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    obtain ⟨w, hw, x, hx⟩ := exists_common_multiplier ι W hS f
    have h1 : π (fun i => ι (x i)) = 0 := by
      have : (fun i => ι (x i)) = ι w • f := by
        ext i
        simp [hx i]
      rw [this, map_smul, hf, smul_zero]
    rw [hπ] at h1
    obtain ⟨w', hw', h2⟩ := hker _ h1
    rw [← map_smul] at h2
    have h3 : w' • x ∈ LinearMap.range P.mulVecLin := by
      rw [← hkerp]
      exact h2
    obtain ⟨y, hy⟩ := h3
    obtain ⟨u, hu⟩ := hW w hw
    obtain ⟨u', hu'⟩ := hW w' hw'
    refine ⟨(↑(u'⁻¹ * u⁻¹) : S) • fun l => ι (y l), ?_⟩
    rw [map_smul]
    have h4 : (P.map ι).mulVecLin (fun l => ι (y l)) = fun i => ι ((w' • x) i) := by
      ext i
      rw [← hy]
      exact (RingHom.map_mulVec ι P y i).symm
    rw [h4]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← hx i, ← hu, ← hu']
    rw [Units.val_mul]
    calc (↑u'⁻¹ * ↑u⁻¹ : S) * (↑u' * (↑u * f i)) = (↑u'⁻¹ * ↑u') * ((↑u⁻¹ * ↑u) * f i) := by ring
      _ = f i := by rw [Units.inv_mul, Units.inv_mul, one_mul, one_mul]
  · rw [LinearMap.range_le_ker_iff]
    apply LinearMap.pi_ext'
    intro l
    ext
    simp only [LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply,
      LinearMap.zero_comp, LinearMap.zero_apply]
    have h5 : (P.map ι).mulVecLin (Pi.single l 1) = fun i => ι (P.mulVec (Pi.single l 1) i) := by
      ext i
      simp
    rw [h5, hπ]
    have h6 : P.mulVec (Pi.single l 1) ∈ LinearMap.ker p := by
      rw [hkerp]
      exact ⟨_, rfl⟩
    rw [LinearMap.mem_ker.mp h6, map_zero]

end Module

namespace LaurentPolynomial

open scoped Polynomial

/-- Changing coefficients commutes with the inclusion of polynomials into Laurent
polynomials. -/
theorem mapRingHom_toLaurent {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : R[X]) :
    AddMonoidAlgebra.mapRingHom ℤ f (Polynomial.toLaurent p) =
      Polynomial.toLaurent (p.map f) := by
  have h : (AddMonoidAlgebra.mapRingHom ℤ f).comp Polynomial.toLaurent =
      (Polynomial.toLaurent).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.toLaurent_C, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      exact AddMonoidAlgebra.mapRingHom_single f 0 a
    · simp only [RingHom.comp_apply, Polynomial.toLaurent_X, Polynomial.coe_mapRingHom,
        Polynomial.map_X]
      have := AddMonoidAlgebra.mapRingHom_single f (1 : ℤ) (1 : R)
      rw [map_one] at this
      exact this
  exact congrArg (fun g : R[X] →+* S[T;T⁻¹] => g p) h

/-- Changing coefficients sends the monomial `T ^ n` to the monomial `T ^ n`. -/
theorem mapRingHom_T {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ f (T n : R[T;T⁻¹]) = T n := by
  have := AddMonoidAlgebra.mapRingHom_single f n (1 : R)
  rw [map_one] at this
  exact this

/-- The inclusion of polynomials into Laurent polynomials reflects divisibility up to a power
of the variable. -/
theorem exists_dvd_X_pow_mul_of_toLaurent_dvd {R : Type*} [CommRing R] {a b : R[X]}
    (h : Polynomial.toLaurent a ∣ Polynomial.toLaurent b) : ∃ k : ℕ, a ∣ b * Polynomial.X ^ k := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨k, q₀, hq₀⟩ := exists_T_pow q
  refine ⟨k, q₀, ?_⟩
  apply Polynomial.toLaurent_injective
  rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, hq, hq₀, mul_assoc]

/-- **Gauss's lemma for Laurent polynomials.** Every nonzero Laurent polynomial with rational
coefficients is, up to a unit, the image of a Laurent polynomial `g` with integer coefficients
with the following property: an integral Laurent polynomial is divisible by `g` as soon as its
image is divisible by the image of `g` over the rationals. -/
theorem exists_int_associated_and_dvd (h : ℚ[T;T⁻¹]) (hh : h ≠ 0) :
    ∃ g : ℤ[T;T⁻¹], Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) g) h ∧
      ∀ f : ℤ[T;T⁻¹], AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) g ∣
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) f → g ∣ f := by
  obtain ⟨n, h₀, hh₀⟩ := exists_T_pow h
  have hh₀0 : h₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hh₀
    exact hh ((isUnit_T (R := ℚ) n).mul_left_eq_zero.mp hh₀.symm)
  obtain ⟨b, hb, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) h₀
  set p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h₀ with hpdef
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hp0 : p ≠ 0 := by
    intro hp0
    rw [hp0, Polynomial.map_zero] at hp
    exact hh₀0 ((smul_eq_zero.mp hp.symm).resolve_left hb0)
  have hc0 : p.content ≠ 0 := fun hc => hp0 (Polynomial.content_eq_zero_iff.mp hc)
  set g₀ := p.primPart with hg₀
  have hprim : g₀.IsPrimitive := Polynomial.isPrimitive_primPart p
  -- the image of `g₀` is a constant multiple of `h₀`
  have hg₀map : Polynomial.C ((p.content : ℤ) : ℚ) * g₀.map (Int.castRingHom ℚ) =
      Polynomial.C ((b : ℤ) : ℚ) * h₀ := by
    have h1 : p.map (Int.castRingHom ℚ) =
        Polynomial.C ((p.content : ℤ) : ℚ) * g₀.map (Int.castRingHom ℚ) := by
      conv_lhs => rw [Polynomial.eq_C_content_mul_primPart p]
      rw [Polynomial.map_mul, Polynomial.map_C]
      rfl
    rw [← h1]
    have h2 : p.map (Int.castRingHom ℚ) = b • h₀ := hp
    rw [h2, ← Int.cast_smul_eq_zsmul ℚ b h₀, Polynomial.smul_eq_C_mul]
  have hassoc₀ : Associated (g₀.map (Int.castRingHom ℚ)) h₀ := by
    have hu1 : IsUnit (Polynomial.C ((p.content : ℤ) : ℚ)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hc0))
    have hu2 : IsUnit (Polynomial.C ((b : ℤ) : ℚ)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hb0))
    have e1 : Associated (g₀.map (Int.castRingHom ℚ))
        (Polynomial.C ((p.content : ℤ) : ℚ) * g₀.map (Int.castRingHom ℚ)) :=
      associated_unit_mul_right (g₀.map (Int.castRingHom ℚ)) _ hu1
    have e2 : Associated (Polynomial.C ((b : ℤ) : ℚ) * h₀) h₀ :=
      (associated_unit_mul_right h₀ _ hu2).symm
    rw [hg₀map] at e1
    exact e1.trans e2
  refine ⟨Polynomial.toLaurent g₀, ?_, ?_⟩
  · rw [mapRingHom_toLaurent]
    have e1 : Associated (Polynomial.toLaurent (g₀.map (Int.castRingHom ℚ)))
        (Polynomial.toLaurent h₀) :=
      hassoc₀.map (Polynomial.toLaurent : ℚ[X] →+* ℚ[T;T⁻¹])
    have e2 : Associated (Polynomial.toLaurent h₀) h := by
      rw [hh₀]
      exact associated_mul_unit_left h _ (isUnit_T n)
    exact e1.trans e2
  · intro f hf
    obtain ⟨m, f₀, hf₀⟩ := exists_T_pow f
    have h1 : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (Polynomial.toLaurent g₀) ∣
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (Polynomial.toLaurent f₀) := by
      rw [hf₀, map_mul]
      exact hf.mul_right _
    rw [mapRingHom_toLaurent, mapRingHom_toLaurent] at h1
    obtain ⟨k, hk⟩ := exists_dvd_X_pow_mul_of_toLaurent_dvd h1
    have h2 : g₀.map (Int.castRingHom ℚ) ∣ (f₀ * Polynomial.X ^ k).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      exact hk
    have h3 : g₀ ∣ f₀ * Polynomial.X ^ k :=
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast g₀ _ hprim).mpr h2
    have h4 : Polynomial.toLaurent g₀ ∣ f * (T (m : ℤ) * T (k : ℤ)) := by
      have := map_dvd (Polynomial.toLaurent : ℤ[X] →+* ℤ[T;T⁻¹]) h3
      rwa [map_mul, hf₀, Polynomial.toLaurent_X_pow, mul_assoc] at this
    exact (((isUnit_T (R := ℤ) (m : ℤ)).mul (isUnit_T (k : ℤ))).dvd_mul_right).mp h4

/-- The map from integral to rational Laurent polynomials is injective. -/
theorem mapRingHom_intCast_injective :
    Function.Injective (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)) := by
  intro x y hxy
  ext n
  have h := congrArg (fun z : ℚ[T;T⁻¹] => z.coeff n) hxy
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at h
  exact Int.cast_injective h

/-- Changing coefficients sends a constant Laurent polynomial to the corresponding constant. -/
theorem mapRingHom_C {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (a : R) :
    AddMonoidAlgebra.mapRingHom ℤ f (C a : R[T;T⁻¹]) = C (f a) :=
  AddMonoidAlgebra.mapRingHom_single f 0 a

/-- Every rational Laurent polynomial becomes integral after multiplication by a nonzero
integer. -/
theorem exists_int_mul_eq_mapRingHom (a : ℚ[T;T⁻¹]) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : ℤ[T;T⁻¹],
      C (n : ℚ) * a = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) x := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, hn, x, hx⟩ := hp
    obtain ⟨m, hm, y, hy⟩ := hq
    refine ⟨n * m, mul_ne_zero hn hm, C m * x + C n * y, ?_⟩
    rw [map_add, map_mul, map_mul, ← hx, ← hy, mapRingHom_C, mapRingHom_C, eq_intCast,
      eq_intCast, Int.cast_mul, map_mul]
    ring
  | C_mul_T k c =>
    refine ⟨c.den, Int.natCast_ne_zero.mpr c.den_ne_zero, C c.num * T k, ?_⟩
    rw [map_mul, mapRingHom_C, mapRingHom_T, ← mul_assoc, ← map_mul]
    congr 2
    simp

section Fractions

variable {M V : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup V]
  [Module ℚ[T;T⁻¹] V]

/-- Passing from integral to rational Laurent polynomials preserves presentation matrices. Let
`j : M → V` be an additive map from a module over `ℤ[T;T⁻¹]` to a module over `ℚ[T;T⁻¹]` that
is semilinear over the inclusion of `ℤ[T;T⁻¹]` into `ℚ[T;T⁻¹]`, whose image spans `V` up to
integer denominators and whose kernel consists of elements killed by a nonzero integer (so `V`
is `M` tensored with `ℚ`). Then the image of a presentation matrix of `M` is a presentation
matrix of `V`. -/
theorem isPresentationMatrix_map_intCast (j : M →+ V)
    (hj : ∀ (a : ℤ[T;T⁻¹]) (m : M),
      j (a • m) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a • j m)
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (C (n : ℚ) : ℚ[T;T⁻¹]) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ (C n : ℤ[T;T⁻¹]) • m = 0)
    {s r : ℕ} {P : Matrix (Fin s) (Fin r) ℤ[T;T⁻¹]}
    (hP : Module.IsPresentationMatrix ℤ[T;T⁻¹] M P) :
    Module.IsPresentationMatrix ℚ[T;T⁻¹] V
      (P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))) := by
  refine Module.IsPresentationMatrix.map_of_fractions
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))
    (Submonoid.map (C : ℤ →+* ℤ[T;T⁻¹]) (nonZeroDivisors ℤ)) ?_ ?_ j hj ?_ ?_ hP
  · rintro _ ⟨n, hn, rfl⟩
    rw [mapRingHom_C]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))).map C
  · intro a
    obtain ⟨n, hn, x, hx⟩ := exists_int_mul_eq_mapRingHom a
    refine ⟨C n, ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩, x, ?_⟩
    rw [mapRingHom_C]
    exact hx
  · intro v
    obtain ⟨n, hn, m, hm⟩ := hsurj v
    refine ⟨C n, ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩, m, ?_⟩
    rw [mapRingHom_C]
    exact hm
  · intro m hm
    obtain ⟨n, hn, h⟩ := hker m hm
    exact ⟨C n, ⟨n, mem_nonZeroDivisors_of_ne_zero hn, rfl⟩, h⟩

/-- The order of a module over `ℤ[T;T⁻¹]` survives the passage to rational coefficients: if
`Δ ≠ 0` is an order of `M` and `V` is `M` tensored with `ℚ` (through a semilinear map
`j : M → V` as in `LaurentPolynomial.isPresentationMatrix_map_intCast`), then the image of `Δ`
is an order of the module `V` over `ℚ[T;T⁻¹]`. -/
theorem isOrder_mapRingHom_intCast (j : M →+ V)
    (hj : ∀ (a : ℤ[T;T⁻¹]) (m : M),
      j (a • m) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a • j m)
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (C (n : ℚ) : ℚ[T;T⁻¹]) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ (C n : ℤ[T;T⁻¹]) • m = 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    Module.IsOrderB ℚ[T;T⁻¹] V (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) := by
  obtain ⟨s, r, P, hP, -⟩ := hΔ.exists_det_ne_zero h0
  have hPV := isPresentationMatrix_map_intCast j hj hsurj hker hP
  have hdet : ∀ c : Fin s ↪ Fin r,
      ((P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).submatrix id c).det =
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P.submatrix id c).det := by
    intro c
    rw [RingHom.map_det]
    rfl
  have hΔP := (Module.isOrder_iff_of_isPresentationMatrix P hP Δ).mp hΔ
  rw [Module.isOrder_iff_of_isPresentationMatrix _ hPV]
  refine ⟨fun c => ?_, fun e he => ?_⟩
  · rw [hdet]
    exact map_dvd _ (hΔP.1 c)
  · by_cases he0 : e = 0
    · exfalso
      apply h0
      refine zero_dvd_iff.mp (hΔP.2 0 fun c => ?_)
      have h1 := he c
      rw [he0, zero_dvd_iff, hdet] at h1
      rw [mapRingHom_intCast_injective (h1.trans (map_zero _).symm)]
    · obtain ⟨g, hg, hgdvd⟩ := exists_int_associated_and_dvd e he0
      have h2 : g ∣ Δ := by
        refine hΔP.2 g fun c => hgdvd _ ?_
        rw [← hdet]
        exact hg.dvd.trans (he c)
      exact hg.symm.dvd.trans (map_dvd _ h2)

variable [Module ℚ V] [IsScalarTower ℚ ℚ[T;T⁻¹] V]

/-- If a module `M` over `ℤ[T;T⁻¹]` has a nonzero order, then `M` tensored with `ℚ` is a finite
dimensional rational vector space. -/
theorem finite_of_isOrder_ne_zero (j : M →+ V)
    (hj : ∀ (a : ℤ[T;T⁻¹]) (m : M),
      j (a • m) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a • j m)
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (C (n : ℚ) : ℚ[T;T⁻¹]) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ (C n : ℤ[T;T⁻¹]) • m = 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    Module.Finite ℚ V := by
  obtain ⟨s, r, P, hP, c, hc⟩ := hΔ.exists_det_ne_zero h0
  have hPV := isPresentationMatrix_map_intCast j hj hsurj hker hP
  have hdet : ((P.map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).submatrix id c).det =
        AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P.submatrix id c).det := by
    rw [RingHom.map_det]
    rfl
  have hfin : Module.Finite ℚ[T;T⁻¹] V := by
    obtain ⟨π, hπ, -⟩ := hPV
    exact Module.Finite.of_surjective π hπ
  refine finite_of_smul_eq_zero
    (a := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (P.submatrix id c).det) ?_ ?_
  · intro h
    exact hc (mapRingHom_intCast_injective (h.trans (map_zero _).symm))
  · intro v
    rw [← hdet]
    exact hPV.det_smul_eq_zero c v

/-- A module over the Laurent polynomial ring `k[T;T⁻¹]` that is free of finite rank over `k`
has the characteristic polynomial of multiplication by `T` as an order. -/
theorem isOrder_toLaurent_charpoly_mulT (k : Type*) [CommRing k] [Nontrivial k] (W : Type*)
    [AddCommGroup W] [Module k W] [Module k[T;T⁻¹] W] [IsScalarTower k k[T;T⁻¹] W]
    [Module.Free k W] [Module.Finite k W] :
    Module.IsOrderB k[T;T⁻¹] W (Polynomial.toLaurent (LinearMap.charpoly (mulT k W))) := by
  have h := Module.isOrder_det_of_isPresentationMatrix _
    (isPresentationMatrix_laurentCharmatrix (Module.finBasis k W))
  rwa [det_laurentCharmatrix, LinearMap.charpoly_toMatrix] at h

/-- Let `M` be a module over `ℤ[T;T⁻¹]` with a nonzero order `Δ`, and let `V` be `M` tensored
with `ℚ`, a module over `ℚ[T;T⁻¹]`. Then `V` is a finite dimensional rational vector space, and
the image of `Δ` in `ℚ[T;T⁻¹]` is associated to the characteristic polynomial of multiplication
by `T` on `V`. -/
theorem associated_mapRingHom_toLaurent_charpoly_mulT (j : M →+ V)
    (hj : ∀ (a : ℤ[T;T⁻¹]) (m : M),
      j (a • m) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a • j m)
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (C (n : ℚ) : ℚ[T;T⁻¹]) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ (C n : ℤ[T;T⁻¹]) • m = 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    ∃ _ : Module.Finite ℚ V,
      Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
        (Polynomial.toLaurent (LinearMap.charpoly (mulT ℚ V))) := by
  have hfin : Module.Finite ℚ V := finite_of_isOrder_ne_zero j hj hsurj hker hΔ h0
  exact ⟨hfin, (isOrder_mapRingHom_intCast j hj hsurj hker hΔ h0).associated
    (isOrder_toLaurent_charpoly_mulT ℚ V)⟩

end Fractions


section OfLinearEquiv

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (τ : V ≃ₗ[k] V)

/-- The module structure over the Laurent polynomial ring `k[T;T⁻¹]` on a `k`-module with a
linear automorphism `τ`, in which the variable `T` acts as `τ`. -/
noncomputable abbrev moduleOfLinearEquiv : Module k[T;T⁻¹] V :=
  Module.compHom V (AddMonoidAlgebra.lift k (Module.End k V) ℤ
    ((Units.coeHom (Module.End k V)).comp
      (zpowersHom _ (LinearMap.GeneralLinearGroup.ofLinearEquiv τ)))).toRingHom

/-- In the module structure defined by a linear automorphism `τ`, the variable `T` acts as
`τ`. -/
theorem moduleOfLinearEquiv_T_smul (v : V) :
    letI := moduleOfLinearEquiv τ
    (T 1 : k[T;T⁻¹]) • v = τ v := by
  change (AddMonoidAlgebra.lift k (Module.End k V) ℤ _) (AddMonoidAlgebra.single 1 1) v = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  simp

/-- In the module structure defined by a linear automorphism `τ`, constants act as scalars. -/
theorem moduleOfLinearEquiv_isScalarTower :
    letI := moduleOfLinearEquiv τ
    IsScalarTower k k[T;T⁻¹] V := by
  refine @IsScalarTower.mk k k[T;T⁻¹] V _ (moduleOfLinearEquiv τ).toSMul _ fun c a v => ?_
  change (AddMonoidAlgebra.lift k (Module.End k V) ℤ _) (c • a) v =
    c • (AddMonoidAlgebra.lift k (Module.End k V) ℤ _) a v
  rw [map_smul]
  rfl

end OfLinearEquiv

/-- **The order of a module over `ℤ[T;T⁻¹]` as a characteristic polynomial.** Let `M` be a
module over `ℤ[T;T⁻¹]` with a nonzero order `Δ`. Let `V` be a rational vector space with a
linear automorphism `τ` and `j : M → V` an additive map that carries multiplication by `T` to
`τ`, whose image spans `V` up to integer denominators and whose kernel consists of the elements
killed by a nonzero integer (so `V` is `M` tensored with `ℚ`, and `τ` is induced by `T`). Then
`V` is finite dimensional, and the image of `Δ` in `ℚ[T;T⁻¹]` is associated to the
characteristic polynomial of `τ`. -/
theorem associated_mapRingHom_toLaurent_charpoly {M V : Type*} [AddCommGroup M]
    [Module ℤ[T;T⁻¹] M] [AddCommGroup V] [Module ℚ V] (τ : V ≃ₗ[ℚ] V) (j : M →+ V)
    (hjT : ∀ m : M, j ((T 1 : ℤ[T;T⁻¹]) • m) = τ (j m))
    (hsurj : ∀ v : V, ∃ n : ℤ, n ≠ 0 ∧ ∃ m : M, (n : ℚ) • v = j m)
    (hker : ∀ m : M, j m = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • m = 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    ∃ _ : Module.Finite ℚ V,
      Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
        (Polynomial.toLaurent (LinearMap.charpoly (τ : V →ₗ[ℚ] V))) := by
  let _ : Module ℚ[T;T⁻¹] V := moduleOfLinearEquiv τ
  have _ : IsScalarTower ℚ ℚ[T;T⁻¹] V := moduleOfLinearEquiv_isScalarTower τ
  have hT : ∀ v : V, (T 1 : ℚ[T;T⁻¹]) • v = τ v := moduleOfLinearEquiv_T_smul τ
  have hmulT : mulT ℚ V = (τ : V →ₗ[ℚ] V) := by
    ext v
    exact hT v
  -- the map `j` commutes with multiplication by `T⁻¹`
  have hTneg : ∀ m : M, j ((T (-1) : ℤ[T;T⁻¹]) • m) = (T (-1) : ℚ[T;T⁻¹]) • j m := by
    intro m
    have h1 := hjT ((T (-1) : ℤ[T;T⁻¹]) • m)
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul, ← hT] at h1
    rw [h1, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  have hTn : ∀ (n : ℤ) (m : M), j ((T n : ℤ[T;T⁻¹]) • m) = (T n : ℚ[T;T⁻¹]) • j m := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      intro m
      rw [T_zero, T_zero, one_smul, one_smul]
    | succ i ih =>
      intro m
      rw [add_comm, T_add, T_add, mul_smul, mul_smul, hjT, ih, hT]
    | pred i ih =>
      intro m
      rw [sub_eq_add_neg, add_comm, T_add, T_add, mul_smul, mul_smul, hTneg, ih]
  have hj : ∀ (a : ℤ[T;T⁻¹]) (m : M),
      j (a • m) = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) a • j m := by
    intro a m
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
    | C_mul_T n c =>
      have hC : (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := by simp
      rw [mul_smul, hC, Int.cast_smul_eq_zsmul, map_zsmul, hTn, map_mul, map_intCast,
        mapRingHom_T, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨hfin, h⟩ := associated_mapRingHom_toLaurent_charpoly_mulT j hj
    (fun v => by
      obtain ⟨n, hn, m, hm⟩ := hsurj v
      exact ⟨n, hn, m, by rw [C_smul_eq_smul, hm]⟩)
    (fun m hm => by
      obtain ⟨n, hn, h⟩ := hker m hm
      refine ⟨n, hn, ?_⟩
      have hC : (C n : ℤ[T;T⁻¹]) = (n : ℤ[T;T⁻¹]) := by simp
      rw [hC, Int.cast_smul_eq_zsmul, h]) hΔ h0
  rw [hmulT] at h
  exact ⟨hfin, h⟩

section Rank

open scoped TensorProduct

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

/-- **The rank of a module with a nonzero order.** Let `M` be a module over `ℤ[T;T⁻¹]` with a
nonzero order `Δ`. Then the abelian group `M` has finite rank, and the image of `Δ` in
`ℚ[T;T⁻¹]` is associated to a polynomial with nonzero constant coefficient whose degree is the
rank of `M`, namely the characteristic polynomial of multiplication by `T` on `ℚ ⊗ M`. So the
highest exponent of `Δ` minus its lowest exponent is the rank of `M`. -/
theorem rank_lt_aleph0_and_exists_associated_toLaurent {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] M Δ) (h0 : Δ ≠ 0) :
    Module.rank ℤ M < Cardinal.aleph0 ∧ ∃ p : ℚ[X], p.coeff 0 ≠ 0 ∧
      p.natDegree = Module.finrank ℤ M ∧
      Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
        (Polynomial.toLaurent p) := by
  -- multiplication by `T` as an automorphism of the abelian group `M`
  let e : M ≃ₗ[ℤ] M :=
    { toFun := fun m => (T 1 : ℤ[T;T⁻¹]) • m
      invFun := fun m => (T (-1) : ℤ[T;T⁻¹]) • m
      map_add' := fun a b => smul_add _ a b
      map_smul' := fun n a => smul_comm _ n a
      left_inv := fun m => by
        change (T (-1) : ℤ[T;T⁻¹]) • (T 1 : ℤ[T;T⁻¹]) • m = m
        rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      right_inv := fun m => by
        change (T 1 : ℤ[T;T⁻¹]) • (T (-1) : ℤ[T;T⁻¹]) • m = m
        rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] }
  let τ : ℚ ⊗[ℤ] M ≃ₗ[ℚ] ℚ ⊗[ℤ] M :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) e
  obtain ⟨hfin, hassoc⟩ := associated_mapRingHom_toLaurent_charpoly τ
    (TensorProduct.mk ℤ ℚ M 1).toAddMonoidHom (fun m => rfl)
    (fun v => by
      obtain ⟨⟨m, c⟩, hc⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
        (TensorProduct.mk ℤ ℚ M 1) v
      refine ⟨c, nonZeroDivisors.coe_ne_zero c, m, ?_⟩
      rw [Int.cast_smul_eq_zsmul]
      exact hc)
    (fun m hm => by
      obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
        (TensorProduct.mk ℤ ℚ M 1)).mp hm
      exact ⟨c, nonZeroDivisors.coe_ne_zero c, hc⟩) hΔ h0
  have hbc : IsBaseChange ℚ (TensorProduct.mk ℤ ℚ M 1) := TensorProduct.isBaseChange ℤ M ℚ
  refine ⟨?_, LinearMap.charpoly (τ : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] M), fun h => ?_, ?_, hassoc⟩
  · rw [← hbc.rank_eq]
    exact Module.rank_lt_aleph0 ℚ (ℚ ⊗[ℤ] M)
  · have h1 := LinearMap.det_eq_sign_charpoly_coeff (τ : ℚ ⊗[ℤ] M →ₗ[ℚ] ℚ ⊗[ℤ] M)
    rw [h, mul_zero] at h1
    exact (LinearEquiv.isUnit_det' τ).ne_zero h1
  · rw [LinearMap.charpoly_natDegree, hbc.finrank_eq]

/-- A module over `ℤ[T;T⁻¹]` that is not a torsion module has infinite rank as an abelian group:
if no nonzero Laurent polynomial kills `m`, the elements `Tⁿ • m` are linearly independent over
`ℤ`. -/
theorem aleph0_le_rank_of_not_isTorsion (h : ¬ Module.IsTorsion ℤ[T;T⁻¹] M) :
    Cardinal.aleph0 ≤ Module.rank ℤ M := by
  obtain ⟨m, hm⟩ : ∃ m : M, ∀ a : ℤ[T;T⁻¹], a • m = 0 → a = 0 := by
    by_contra hcon
    push Not at hcon
    refine h fun {m} => ?_
    obtain ⟨a, ha, ha0⟩ := hcon m
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, ha⟩
  have hli : LinearIndependent ℤ fun n : ℤ => (T n : ℤ[T;T⁻¹]) • m := by
    rw [linearIndependent_iff]
    intro l hl
    have h1 : ∀ l : ℤ →₀ ℤ,
        Finsupp.linearCombination ℤ (fun n : ℤ => (T n : ℤ[T;T⁻¹]) • m) l =
          (AddMonoidAlgebra.ofCoeff l : ℤ[T;T⁻¹]) • m := by
      intro l
      induction l using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => rw [map_add, hf, hg, ← add_smul]; rfl
      | single n c =>
        rw [Finsupp.linearCombination_single]
        have h2 : (AddMonoidAlgebra.ofCoeff (Finsupp.single n c) : ℤ[T;T⁻¹]) = C c * T n := by
          rw [← single_eq_C_mul_T]
          rfl
        have hC : (C c : ℤ[T;T⁻¹]) = (c : ℤ[T;T⁻¹]) := by simp
        rw [h2, mul_smul, hC, Int.cast_smul_eq_zsmul]
    rw [h1] at hl
    exact congrArg AddMonoidAlgebra.coeff (hm _ hl)
  exact hli.aleph0_le_rank

end Rank

/-- The ring of Laurent polynomials over a noetherian commutative ring is noetherian: it is the
localisation of the polynomial ring at the powers of the variable. -/
theorem isNoetherianRing (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing R[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial R)) R[T;T⁻¹]
    inferInstance

end LaurentPolynomial

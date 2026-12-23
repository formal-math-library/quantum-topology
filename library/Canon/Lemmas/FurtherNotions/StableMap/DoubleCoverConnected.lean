import Canon.Lemmas.FurtherNotions.StableMap.DoubleCover
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unramified double covers

## Main results

* `FurtherNotions.StableMap.not_connectedSpace_doubleCover`: an unramified double cover of the
  projective line is not connected.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open LaurentPolynomial (invert)
open scoped QuadraticAlgebra

namespace FurtherNotions.StableMap

/-- An idempotent function on a connected scheme vanishes everywhere or nowhere. -/
theorem mem_asIdeal_iff_of_isIdempotentElem {X : Scheme.{u}} [PreconnectedSpace X] {S : Type u}
    [CommRing S] (f : X ⟶ Spec (.of S)) {e : S} (he : IsIdempotentElem e) (x y : X) :
    e ∈ (f x).asIdeal ↔ e ∈ (f y).asIdeal := by
  have h : IsClopen (f ⁻¹' (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum S))) :=
    (PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩).preimage f.continuous
  have key (z : X) :
      z ∈ f ⁻¹' (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum S)) ↔ e ∉ (f z).asIdeal := Iff.rfl
  rw [← not_iff_not, ← key, ← key]
  obtain h | h := preconnectedSpace_iff_clopen.1 inferInstance _ h <;> simp only [h, Set.mem_univ,
    Set.mem_empty_iff_false]

/-- An unramified double cover of the projective line is not connected. -/
theorem not_connectedSpace_doubleCover {b : ℂ[X]} (hb : b.natDegree ≤ 2 * 0) (hb0 : b ≠ 0) :
    ¬ConnectedSpace (doubleCover ℂ hb).glued := by
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hb)
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hb0
  intro h
  let D := doubleCover ℂ hb
  let g (i : Fin 2) : SqrtAlgebra ℂ (r ^ 2) →ₐ[ℂ] D.A i :=
    SqrtAlgebra.map (u := 1) (Algebra.ofId ℂ ℂ[X]) (by
      fin_cases i
      · simp [Algebra.ofId_apply]
      · change C (r ^ 2) = (C (r ^ 2)).reflect (2 * 0) * 1 ^ 2
        rw [reflect_C, mul_zero, pow_zero, mul_one, one_pow, mul_one])
  have hg : (D.res 0).comp (g 0) = (D.res 1).comp (g 1) := by
    refine SqrtAlgebra.hom_ext (fun p => ?_) (QuadraticAlgebra.ext ?_ ?_)
    · exact (((D.res 0).comp (g 0)).commutes p).trans (((D.res 1).comp (g 1)).commutes p).symm
    · change toLaurent (Algebra.ofId ℂ ℂ[X] 0) = invert (toLaurent (Algebra.ofId ℂ ℂ[X] 0))
      simp
    · change toLaurent (Algebra.ofId ℂ ℂ[X] 1 * 1) * 1 =
        invert (toLaurent (Algebra.ofId ℂ ℂ[X] 1 * 1)) * LaurentPolynomial.T (-(0 : ℕ))
      simp
  let e : SqrtAlgebra ℂ (r ^ 2) := ⟨2⁻¹, (2 * r)⁻¹⟩
  have he : IsIdempotentElem e := by
    refine QuadraticAlgebra.ext ?_ ?_
    · change 2⁻¹ * 2⁻¹ + r ^ 2 * (2 * r)⁻¹ * (2 * r)⁻¹ = 2⁻¹
      field_simp
      norm_num
    · rw [QuadraticAlgebra.im_mul]
      field_simp
      norm_num
  let ev (s : ℂ) (hs : s ^ 2 = r ^ 2) : SqrtAlgebra ℂ[X] (C (r ^ 2)) →ₐ[ℂ] ℂ :=
    SqrtAlgebra.lift (aeval 0) s (by simpa using hs)
  let x (s : ℂ) (hs : s ^ 2 = r ^ 2) : D.glued :=
    D.chart 0 (PrimeSpectrum.comap (ev s hs).toRingHom ⊥)
  have hx (s : ℂ) (hs : s ^ 2 = r ^ 2) :
      e ∈ (D.toSpec g hg (x s hs)).asIdeal ↔ 2⁻¹ + (2 * r)⁻¹ * s = 0 := by
    have hy : D.toSpec g hg (x s hs) = Spec.map (CommRingCat.ofHom (g 0).toRingHom)
        (PrimeSpectrum.comap (ev s hs).toRingHom ⊥) :=
      congrArg (fun m : Spec (.of (D.A 0)) ⟶ _ => m _) (D.chart_toSpec g hg 0)
    rw [hy]
    change aeval 0 (C 2⁻¹) + aeval 0 (C (2 * r)⁻¹ * 1) * s = 0 ↔ _
    simp
  have := (hx r rfl).symm.trans ((mem_asIdeal_iff_of_isIdempotentElem _ he _ _).trans
    (hx (-r) (neg_sq r)))
  have h1 : (2 * r)⁻¹ * r = 2⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hr, mul_one]
  rw [mul_neg, h1] at this
  norm_num at this

end FurtherNotions.StableMap

import Canon.Published2.QuantumTorus.SymmetricBasis
import Canon.Lemmas.Skein.TorusPowerBasis

/-!
# The two bases of the symmetric part of the quantum torus

The nonzero vectors of `ℤ × ℤ` up to sign are represented by the half-plane `IsRep` of the vectors
`(p, q)` with `p > 0`, or `p = 0` and `q > 0`.

## Main results

* `Published2.QuantumTorus.exists_basis_threaded`: the unit and the symmetrised monomials of the
  half-plane form a basis, and the set of its vectors is `symmetricBasis`.
* `Published2.QuantumTorus.exists_algEquiv_skeinAlgebra`: the isomorphism of Frohman and Gelca sends
  the class of `g` parallel copies of a simple closed curve to the element `curvePower`.
* `Published2.QuantumTorus.exists_basis_curvePower`: the unit and the elements `curvePower` of the
  half-plane form a basis, and the set of its vectors is `powerBasis`.
-/

namespace Published2.QuantumTorus

open Skein Skein.QuantumTorus Skein.TorusProductToSum

variable {R : Type*} [CommRing R] (t : Rˣ)

/-- The labels `v` and `-v` give the same element `curvePower`. -/
theorem curvePower_neg (v : ℤ × ℤ) : curvePower (R := R) t (-v) = curvePower t v := by
  have h1 : Int.gcd (-v).1 (-v).2 = Int.gcd v.1 v.2 := by
    rw [Prod.fst_neg, Prod.snd_neg, Int.neg_gcd, Int.gcd_neg]
  have h2 : ((-v).1 / (Int.gcd v.1 v.2 : ℤ), (-v).2 / (Int.gcd v.1 v.2 : ℤ)) =
      -(v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)) := by
    rw [Prod.fst_neg, Prod.snd_neg, Int.neg_ediv_of_dvd (Int.gcd_dvd_left _ _),
      Int.neg_ediv_of_dvd (Int.gcd_dvd_right _ _)]
    rfl
  rw [curvePower, h1, h2, threaded_neg, curvePower]

/-- The unit and the symmetrised monomials of the half-plane form a basis of the symmetric part of
the quantum torus, over every commutative ring. The set of its vectors is `symmetricBasis`. -/
theorem exists_basis_threaded :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R (symmetricSubalgebra t detForm),
      b none = 1 ∧ (∀ v, b (some v) = threaded t detForm v.1) ∧ Set.range b = symmetricBasis t := by
  obtain ⟨b, hb⟩ := exists_basis_symmetricSubalgebra (R := R) t detForm
  refine ⟨b, hb none, fun v => hb (some v), Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_ | ⟨v, hv⟩, rfl⟩
    · exact Or.inl (hb none)
    · exact Or.inr ⟨v, fun h => not_isRep_zero (h ▸ hv), hb (some ⟨v, hv⟩)⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨none, hb none⟩
    · rcases eq_zero_or_isRep_or_isRep_neg v with h | h | h
      · exact absurd h hv
      · exact ⟨some ⟨v, h⟩, hb (some ⟨v, h⟩)⟩
      · exact ⟨some ⟨-v, h⟩, (hb (some ⟨-v, h⟩)).trans (threaded_neg v)⟩

/-- The isomorphism of Frohman and Gelca from the skein algebra of the torus onto the symmetric part
of the quantum torus: the class of the curve of slope `(p, q)`, for coprime `p` and `q`, goes to
`e (p, q) + e (-p, -q)`, and the class of the link of `g` parallel copies of a curve, which is the
power `g` of the class of the curve, to the element `curvePower`. -/
theorem exists_algEquiv_skeinAlgebra :
    ∃ Υ : SkeinModule (thickenedOrientation Surface.torusOrientation) R t ≃ₐ[R]
        symmetricSubalgebra (R := R) t detForm,
      (∀ p q : ℤ, IsCoprime p q → Υ (curveClass Surface.torusOrientation R t (torusCurve p q)) =
        threaded t detForm (p, q)) ∧
      ∀ v : ℤ × ℤ, v ≠ 0 → Υ (curveClass Surface.torusOrientation R t
        (torusCurve (v.1 / Int.gcd v.1 v.2) (v.2 / Int.gcd v.1 v.2)) ^ Int.gcd v.1 v.2) =
        curvePower t v := by
  obtain ⟨⟨Υ, hΥ, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R t
  refine ⟨Υ, hΥ.1, fun v hv => ?_⟩
  have hg : 0 < Int.gcd v.1 v.2 := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
    exact fun h => hv (Prod.ext h.1 h.2)
  have hc : IsCoprime (v.1 / (Int.gcd v.1 v.2 : ℤ)) (v.2 / (Int.gcd v.1 v.2 : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg)
  rw [map_pow, curvePower]
  exact congrArg (· ^ Int.gcd v.1 v.2) (hΥ.1 _ _ hc)

/-- The unit and the elements `curvePower` of the half-plane form a basis of the symmetric part of
the quantum torus, over every commutative ring. The set of its vectors is `powerBasis`. -/
theorem exists_basis_curvePower :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R (symmetricSubalgebra t detForm),
      b none = 1 ∧ (∀ v, b (some v) = curvePower t v.1) ∧ Set.range b = powerBasis t := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R t
  obtain ⟨Υ, -, hΥ⟩ := exists_algEquiv_skeinAlgebra (R := R) t
  have h0 : curvePower (R := R) t 0 = 1 := pow_zero _
  have h1 : (b.map Υ.toLinearEquiv) none = 1 := by
    rw [Module.Basis.map_apply, hb]
    exact map_one Υ
  have h2 : ∀ v, (b.map Υ.toLinearEquiv) (some v) = curvePower t v.1 := by
    rintro ⟨v, hv⟩
    rw [Module.Basis.map_apply, hb]
    exact hΥ v fun h => not_isRep_zero (h ▸ hv)
  refine ⟨b.map Υ.toLinearEquiv, h1, h2, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_ | v, rfl⟩
    · exact ⟨0, h0.trans h1.symm⟩
    · exact ⟨v.1, (h2 v).symm⟩
  · rintro ⟨v, rfl⟩
    rcases eq_zero_or_isRep_or_isRep_neg v with rfl | h | h
    · exact ⟨none, h1.trans h0.symm⟩
    · exact ⟨some ⟨v, h⟩, h2 ⟨v, h⟩⟩
    · exact ⟨some ⟨-v, h⟩, (h2 ⟨-v, h⟩).trans (curvePower_neg t v)⟩

end Published2.QuantumTorus

/-
Khovanov homology of a framed link with the Kirby colour on a part of its components.
-/
import Canon.Lemmas.FurtherNotions.SublinkValue
import Canon.Lemmas.FurtherNotions.UnknotHomology

/-!
# Kirby-coloured homology of a split link

The homology `Kh(L₁ ∪ L₂^ω)` of a framed link with one strand on the components of a sublink `L₁`
and the Kirby colour on the others is the sum, over the parities that are odd on `L₁`, of the
homologies coloured by one strand and the halves of the Kirby colour.  With one strand on an unknot
of framing zero it is the homology of the unknot.

## Main results

* `FoamCat.KirbyColour.IsKirbySatelliteKhR.exists_parities`: the sum over the parities.
* `FoamCat.KirbyColour.IsKirbySatelliteKhR.finrank_unknot`: the ranks of the unknot.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- **The sum over the parities**: in each bidegree the homology is the sum, over the parities of
the numbers of parallels, odd on `L₁`, of the homologies coloured by one strand on `L₁` and the
halves of the Kirby colour of these parities elsewhere. -/
theorem IsKirbySatelliteKhR.exists_parities {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L₁ : Finset (Fin n)} (hH : IsKirbySatelliteKhR A L H L₁) :
    ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      (∀ a, IsColouredKhR A L (sublinkLabels k L₁ a) (G a)) ∧
      ∀ p, Nonempty (H p ≃ₗ[k] ((a : {a : Fin n → Fin 2 // IsSublinkParity L₁ a}) → G a.1 p)) := by
  obtain ⟨K, T, hK, hf, Φ, Ψ, hΦ, hc, hΨ, hp⟩ := hH
  exact ⟨fun a => Ψ.obj (sublinkLabels k L₁ a),
    fun a => ⟨K, T, hK, hf, Φ, Ψ, hΦ, hc, hΨ, fun _ => ⟨Iso.refl _⟩⟩, fun p =>
    ⟨(hp p).some.toLinearEquiv.trans
      (FurtherNotions.KirbyColour.nonempty_sublinkValue_equiv hΨ p L₁).some⟩⟩

/-- **One strand on the unknot of framing zero** has a line in each of the bidegrees `(0, 1)` and
`(0, -1)` and nothing in the others. -/
theorem IsKirbySatelliteKhR.finrank_unknot (hA : A.IsKhRTwo)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hH : IsKirbySatelliteKhR A L H Finset.univ) (hL : L.toLink.IsotopicB Knot.unknot.toSphere)
    (hf : L.framing 0 = 0) (p : ℤ × ℤ) :
    Module.finrank k (H p) = if p = (0, 1) ∨ p = (0, -1) then 1 else 0 := by
  obtain ⟨Φ, Ψ, hr, hΨ, hp⟩ := FurtherNotions.KirbyColour.exists_hasUnknotRanks hA hH hL hf
  obtain ⟨r⟩ := hΨ.restriction
  simp only [Finset.mem_univ, ↓reduceIte] at hp
  have e := (hp p).some.toLinearEquiv.finrank_eq.trans ((GradedObject.eval p).mapIso
    (r.app (powers k (fun _ => 0) fun _ => 1))).toLinearEquiv.finrank_eq
  have h := hr.finrank_eq 0 1 p
  obtain ⟨i, j⟩ := p
  refine Nat.cast_injective (R := ℤ) ((congrArg _ e).trans (h.trans ?_))
  simp only [LaurentPolynomial.T_zero, one_mul, pow_one, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, LaurentPolynomial.T_apply]
  grind

end FoamCat.KirbyColour

end

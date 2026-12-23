/-
The degree of a closed foam of Khovanov.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovSpace

/-!
# The degree of a closed foam

The evaluation of a closed foam is zero unless its degree is zero, that is, unless it has as many
dots as its Euler characteristic.

## Main results

* `KhovanovFoam.IsComplex.eulerChar_eq`: the Euler characteristic of a closed foam in terms of the
  genera of its facets.
* `KhovanovFoam.Foam.degree_eq_zero`: a closed foam whose value is not zero has degree zero.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

noncomputable local instance : Fintype (Facet vertex) := Fintype.ofFinite _

theorem sum_eq_three_of_thetaValue_ne_zero {n : Fin 3 → ℕ} (h : thetaValue n ≠ 0) :
    n 0 + n 1 + n 2 = 3 := by
  unfold thetaValue at h
  split_ifs at h with h₁ h₁
  · rcases h₁ with rfl | rfl | rfl <;> rfl
  · rcases h₁ with rfl | rfl | rfl <;> rfl
  · exact absurd rfl h

theorem eq_of_surfaceValue_ne_zero {g d : ℕ} (h : surfaceValue g d ≠ 0) :
    (d : ℤ) = 2 * (1 - (g : ℤ)) := by
  unfold surfaceValue at h
  split_ifs at h <;> omega

/-- A pre-foam whose value is not zero has as many dots as its Euler characteristic. -/
theorem PreFoam.sum_dots {P : PreFoam} (h : P.value ≠ 0) :
    ∑ f, (P.dots f : ℤ) = 2 * ∑ f, (1 - (P.genus f : ℤ)) - 3 * Nat.card P.Circle := by
  classical
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hC : ∀ C, ∑ i, (2 - (n C i : ℕ)) = 3 := fun C => by
    have h₁ := sum_eq_three_of_thetaValue_ne_zero
      (neg_ne_zero.1 (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hn) C (Finset.mem_univ C)))
    have h₂ := fun i => (n C i).isLt
    have := h₂ 0; have := h₂ 1; have := h₂ 2
    rw [Fin.sum_univ_three]
    omega
  have hcut : ∑ f, P.cutDots n f = 3 * Nat.card P.Circle := by
    unfold cutDots
    rw [Finset.sum_comm, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => by simp).trans (hC C)
  have hf : ∀ f, (P.dots f : ℤ) + P.cutDots n f = 2 * (1 - (P.genus f : ℤ)) := fun f => by
    rw [← eq_of_surfaceValue_ne_zero (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hn) f
      (Finset.mem_univ f))]
    push_cast
    rfl
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun f _ => hf f, Finset.sum_add_distrib]
  have := congrArg (Nat.cast (R := ℤ)) hcut
  push_cast at this
  rw [this]
  ring

open Classical in
/-- The Euler characteristic of a closed foam in terms of the genera of its facets. -/
theorem IsComplex.eulerChar_eq (h : IsComplex vertex)
    (hc : ∀ s, ¬ IsBoundary vertex s) (dots : Fin T → ℕ) :
    eulerChar vertex Finset.univ = 2 * ∑ f, (1 - ((preFoam vertex dots).genus f : ℤ)) -
      3 * Nat.card (SingularCurve vertex) := by
  obtain ⟨l, hl⟩ := h.exists_isLabelling hc
  have hU : (Finset.univ : Finset (Fin T)) =
      (Finset.univ : Finset (Facet vertex)).biUnion fun f => facetTriangles vertex f := by
    ext t
    simp [IsComplex.mem_facetTriangles]
  rw [hU, IsLabelling.eulerChar_biUnion h hc, Finset.mul_sum, Finset.sum_congr rfl fun f _ =>
    hl.two_mul_one_sub_genus h hc dots f, Finset.sum_add_distrib, eq_sub_iff_add_eq]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv
    fun x : SingularCurve vertex × Fin 3 => annulus vertex x.1 x.2), Nat.card_prod, Nat.card_fin]
  push_cast
  ring

/-- A closed foam whose value is not zero has degree zero. -/
theorem Foam.degree_eq_zero {U : Foam Web.empty Web.empty} (h : value U.vertex U.dots ≠ 0) :
    U.degree = 0 := by
  have h₁ := PreFoam.sum_dots h
  have h₂ := U.isComplex.eulerChar_eq U.not_isBoundary U.dots
  have h₃ : ∑ f, ((preFoam U.vertex U.dots).dots f : ℤ) = ∑ t, (U.dots t : ℤ) := by
    classical
    rw [← Finset.sum_fiberwise Finset.univ (facetOf U.vertex)]
    push_cast
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp [IsComplex.mem_facetTriangles]
  have h₄ : Web.empty.eulerChar = 0 := by
    have : IsEmpty (Fin Web.empty.numEdges) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Web.eulerChar, Finset.univ_eq_empty]
    rfl
  rw [KhovanovFoam.Foam.degree, ← h₃, h₁, h₂, h₄]
  simp

end KhovanovFoam

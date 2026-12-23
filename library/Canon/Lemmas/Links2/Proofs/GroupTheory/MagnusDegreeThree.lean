import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SecondJohnsonQuotient
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Canon.Published2.MagnusCoefficient

/-!
# Coefficients of degree at most three of the Magnus expansion

The homomorphism `FiniteTypeFoundations.tripleReading` from a free group to the upper unitriangular
matrices of size four reads three functions of the generators.  The entries of the matrix of a word
are sums of the coefficients of its Magnus expansion, weighted by the functions.  If the functions
are the indicator functions of the generators `p`, `q`, `r`, the entries are the coefficients of the
monomials `X_p`, `X_q`, `X_r`, `X_p X_q`, `X_q X_r` and `X_p X_q X_r`.

## Main results

* `Published2.Links.MagnusDegreeThree.tripleReading_eq_sum`: any three functions.
* `Published2.Links.MagnusDegreeThree.tripleReading_single`: the indicator functions.
-/

noncomputable section

namespace Published2.Links.MagnusDegreeThree

open FiniteTypeFoundations

variable (R : Type*) [CommRing R] {X : Type*}

/-- The coefficients of a product: the monomial is cut in two in all possible ways. -/
theorem magnusCoefficient_mul (w w' : FreeGroup X) (v : List X) :
    magnusCoefficient R (w * w') v = ∑ i ∈ Finset.range (v.length + 1),
      magnusCoefficient R w (v.take i) * magnusCoefficient R w' (v.drop i) := by
  have h := FreeAlgebra.wordCoeffL_mul (R := R) (FreeMonoid.ofList v)
    (FreeGroup.magnus R X w) (FreeGroup.magnus R X w')
  rw [← Units.val_mul, ← map_mul] at h
  exact h

/-- The Magnus expansion of a generator `x` is `1 + X_x`. -/
theorem magnusCoefficient_of [DecidableEq X] (x : X) (v : List X) :
    magnusCoefficient R (FreeGroup.of x) v =
      (if v = [] then 1 else 0) + if v = [x] then 1 else 0 := by
  let _ : Decidable (FreeMonoid.ofList v = 1) := inferInstanceAs (Decidable (v = []))
  let _ : Decidable (FreeMonoid.ofList v = FreeMonoid.of x) := inferInstanceAs (Decidable (v = [x]))
  have h := (FreeAlgebra.wordCoeffL R (FreeMonoid.ofList v)).map_add 1 (FreeGroup.magnusVar R X x)
  rw [← FreeGroup.magnus_of, FreeAlgebra.wordCoeffL_one, FreeAlgebra.wordCoeffL_magnusVar] at h
  exact h

/-- The constant term of a Magnus expansion is `1`. -/
theorem magnusCoefficient_nil (w : FreeGroup X) : magnusCoefficient R w [] = 1 := by
  classical
  have h1 : magnusCoefficient R (1 : FreeGroup X) [] = 1 := by
    rw [magnusCoefficient, map_one, Units.val_one]
    exact (FreeAlgebra.wordCoeffL_one R (FreeMonoid.ofList ([] : List X))).trans (if_pos rfl)
  induction w using FreeGroup.induction_on with
  | C1 => exact h1
  | of x => simp [magnusCoefficient_of]
  | inv_of x h =>
    have h2 := magnusCoefficient_mul R (FreeGroup.of x) (FreeGroup.of x)⁻¹ []
    simpa [h1, magnusCoefficient_of] using h2.symm
  | mul u v hu hv => simp [magnusCoefficient_mul, hu, hv]

variable {R} in
/-- **The reading of three functions.**  For any three functions `α`, `β` and `γ` of the generators
the entries of the matrix of a word `w` are the coefficients of its Magnus expansion, summed with
the values of the functions as weights.  The sums are finite: only generators that occur in `w`
contribute. -/
theorem tripleReading_eq_sum (α β γ : X → R) (w : FreeGroup X) :
    ∃ s : Finset X, ∀ t : Finset X, s ⊆ t → tripleReading α β γ w =
      ⟨∑ p ∈ t, α p * magnusCoefficient R w [p], ∑ p ∈ t, β p * magnusCoefficient R w [p],
        ∑ p ∈ t, γ p * magnusCoefficient R w [p],
        ∑ p ∈ t, ∑ q ∈ t, α p * β q * magnusCoefficient R w [p, q],
        ∑ p ∈ t, ∑ q ∈ t, β p * γ q * magnusCoefficient R w [p, q],
        ∑ p ∈ t, ∑ q ∈ t, ∑ r ∈ t, α p * β q * γ r * magnusCoefficient R w [p, q, r]⟩ := by
  classical
  let φ : Finset X → FreeGroup X →* Unitriangular R := fun t => MonoidHom.mk'
    (fun w => ⟨∑ p ∈ t, α p * magnusCoefficient R w [p], ∑ p ∈ t, β p * magnusCoefficient R w [p],
        ∑ p ∈ t, γ p * magnusCoefficient R w [p],
        ∑ p ∈ t, ∑ q ∈ t, α p * β q * magnusCoefficient R w [p, q],
        ∑ p ∈ t, ∑ q ∈ t, β p * γ q * magnusCoefficient R w [p, q],
        ∑ p ∈ t, ∑ q ∈ t, ∑ r ∈ t, α p * β q * γ r * magnusCoefficient R w [p, q, r]⟩) fun u v => by
      rw [Unitriangular.mul_eq]
      ext <;> simp only [Finset.sum_mul] <;>
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib] <;>
        (repeat refine Finset.sum_congr rfl fun _ _ => ?_) <;>
        simp [magnusCoefficient_mul, Finset.sum_range_succ, magnusCoefficient_nil] <;> ring
  have hφ : ∀ t x, x ∈ t → φ t (FreeGroup.of x) = tripleReading α β γ (FreeGroup.of x) :=
    fun t x hx => by
      ext <;> simp [φ, tripleReading, magnusCoefficient_of, hx]
  suffices h : ∃ s : Finset X, ∀ t, s ⊆ t → tripleReading α β γ w = φ t w from h
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨∅, fun t _ => by rw [map_one, map_one]⟩
  | of x => exact ⟨{x}, fun t ht => (hφ t x (ht (Finset.mem_singleton_self x))).symm⟩
  | inv_of x h =>
    obtain ⟨s, hs⟩ := h
    exact ⟨s, fun t ht => by rw [map_inv, map_inv, hs t ht]⟩
  | mul u v hu hv =>
    obtain ⟨s, hs⟩ := hu
    obtain ⟨s', hs'⟩ := hv
    exact ⟨s ∪ s', fun t ht => by
      rw [map_mul, map_mul, hs t (Finset.union_subset_left ht),
        hs' t (Finset.union_subset_right ht)]⟩

variable {R} in
/-- **The reading of three generators.**  For the indicator functions of the generators `p`, `q` and
`r` the matrix of a word has the coefficients of the Magnus expansion as its entries: above the
diagonal those of `X_p`, `X_q`, `X_r`, then those of `X_p X_q` and `X_q X_r`, and in the corner that
of `X_p X_q X_r`. -/
theorem tripleReading_single [DecidableEq X] (p q r : X) (w : FreeGroup X) :
    tripleReading (Pi.single p (1 : R)) (Pi.single q 1) (Pi.single r 1) w =
      ⟨magnusCoefficient R w [p], magnusCoefficient R w [q], magnusCoefficient R w [r],
        magnusCoefficient R w [p, q], magnusCoefficient R w [q, r],
        magnusCoefficient R w [p, q, r]⟩ := by
  obtain ⟨s, hs⟩ := tripleReading_eq_sum (Pi.single p (1 : R)) (Pi.single q 1) (Pi.single r 1) w
  rw [hs _ (Finset.subset_union_left (s₂ := {p, q, r}))]
  simp [Pi.single_apply]

/-- The coefficient `FiniteTypeFoundations.coefficientThree` of `p ⊗ q ⊗ r` in the term of degree
three of a word is the coefficient of `X_p X_q X_r` in its Magnus expansion over the rationals, for
all generators `p`, `q`, `r` and all words in a symplectic basis. -/
theorem coefficientThree_eq {g : ℕ} (p q r : Fin g ⊕ Fin g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    coefficientThree p q r w = magnusCoefficient ℚ w [p, q, r] := by
  rw [coefficientThree, tripleReading_single]

end Published2.Links.MagnusDegreeThree

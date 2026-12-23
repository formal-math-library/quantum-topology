import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeFit
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal

/-!
# The evaluation has the degree of the foam

With homogeneous decorations every summand of the evaluation of a closed foam is a homogeneous
rational function of the degree of the foam, the variables having degree two.

* `GlFoam.DecoratedFoam.two_mul_degree_eq_of_mem_support`: so are the monomials of the evaluation.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation MvPolynomial

variable {α : Type} [DecidableEq α]

section Degrees

variable {σ : Type*}

/-- A rational function is zero or a quotient of homogeneous polynomials whose degrees differ by
`m`. -/
def HasDegree (x : FractionRing (MvPolynomial σ ℤ)) (m : ℤ) : Prop :=
  x = 0 ∨ ∃ (A B : MvPolynomial σ ℤ) (a b : ℕ), A.IsHomogeneous a ∧ B.IsHomogeneous b ∧ B ≠ 0 ∧
    x * algebraMap _ (FractionRing (MvPolynomial σ ℤ)) B = algebraMap _ _ A ∧
      (a : ℤ) - b = m

/-- A homogeneous polynomial has its degree. -/
theorem hasDegree_algebraMap {A : MvPolynomial σ ℤ} {a : ℕ} (hA : A.IsHomogeneous a) :
    HasDegree (algebraMap _ (FractionRing (MvPolynomial σ ℤ)) A) a :=
  Or.inr ⟨A, 1, a, 0, hA, isHomogeneous_one σ ℤ, one_ne_zero, by simp, by simp⟩

/-- Degrees add up under multiplication. -/
theorem HasDegree.mul {x y : FractionRing (MvPolynomial σ ℤ)} {m k : ℤ} (hx : HasDegree x m)
    (hy : HasDegree y k) : HasDegree (x * y) (m + k) := by
  rcases hx with rfl | ⟨A, B, a, b, hA, hB, hB0, hAB, hm⟩
  · exact Or.inl (zero_mul y)
  rcases hy with rfl | ⟨A', B', a', b', hA', hB', hB0', hAB', hk⟩
  · exact Or.inl (mul_zero x)
  refine Or.inr ⟨A * A', B * B', a + a', b + b', hA.mul hA', hB.mul hB', mul_ne_zero hB0 hB0', ?_,
    by omega⟩
  rw [map_mul, map_mul, ← hAB, ← hAB']
  exact mul_mul_mul_comm _ _ _ _

/-- Rational functions of one degree have sums of that degree. -/
theorem HasDegree.add {x y : FractionRing (MvPolynomial σ ℤ)} {m : ℤ} (hx : HasDegree x m)
    (hy : HasDegree y m) : HasDegree (x + y) m := by
  rcases hx with rfl | ⟨A, B, a, b, hA, hB, hB0, hAB, hm⟩
  · rwa [zero_add]
  rcases hy with rfl | ⟨A', B', a', b', hA', hB', hB0', hAB', hk⟩
  · rw [add_zero]
    exact Or.inr ⟨A, B, a, b, hA, hB, hB0, hAB, hm⟩
  refine Or.inr ⟨A * B' + A' * B, B * B', a + b', b + b', (hA.mul hB').add ?_, hB.mul hB',
    mul_ne_zero hB0 hB0', ?_, by omega⟩
  · rw [show a + b' = a' + b by omega]
    exact hA'.mul hB
  · rw [map_add, map_mul, map_mul, map_mul, ← hAB, ← hAB']
    ring

/-- A finite sum of rational functions of one degree. -/
theorem HasDegree.sum {ι : Type*} (s : Finset ι) {f : ι → FractionRing (MvPolynomial σ ℤ)} {m : ℤ}
    (h : ∀ i ∈ s, HasDegree (f i) m) : HasDegree (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A finite product of rational functions with degrees. -/
theorem HasDegree.prod {ι : Type*} (s : Finset ι) {f : ι → FractionRing (MvPolynomial σ ℤ)}
    {m : ι → ℤ} (h : ∀ i ∈ s, HasDegree (f i) (m i)) :
    HasDegree (∏ i ∈ s, f i) (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using hasDegree_algebraMap (isHomogeneous_one σ ℤ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An integral power of a difference of two variables. -/
theorem hasDegree_zpow_diagonal {a b : σ} (hab : a ≠ b) (n : ℤ) :
    HasDegree (diagonal ℤ a b ^ n) n := by
  have h1 : (X a - X b : MvPolynomial σ ℤ).IsHomogeneous 1 :=
    (isHomogeneous_X ℤ a).sub (isHomogeneous_X ℤ b)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, diagonal, ← map_pow]
    simpa using hasDegree_algebraMap (h1.pow k)
  · refine Or.inr ⟨1, (X a - X b) ^ k, 0, 1 * k, isHomogeneous_one σ ℤ, h1.pow k,
      pow_ne_zero _ fun e => diagonal_ne_zero (R := ℤ) hab (by rw [diagonal, e, map_zero]), ?_,
      by simp⟩
    rw [map_pow, map_one, zpow_neg, zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero _ (diagonal_ne_zero hab))

/-- A polynomial of degree `m` as a rational function has its monomials in degree `m`. -/
theorem HasDegree.degree_eq_of_mem_support {p : MvPolynomial σ ℤ} {m : ℤ}
    (h : HasDegree (algebraMap _ (FractionRing (MvPolynomial σ ℤ)) p) m) {d : σ →₀ ℕ}
    (hd : d ∈ p.support) : (d.degree : ℤ) = m := by
  have hinj := IsFractionRing.injective (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))
  rcases h with h | ⟨A, B, a, b, hA, hB, hB0, hAB, hm⟩
  · rw [hinj (h.trans (map_zero _).symm), support_zero] at hd
    exact absurd hd (Finset.notMem_empty d)
  rw [← map_mul] at hAB
  have hpB : p * B = A := hinj hAB
  by_contra hne
  have hn : a ≠ d.degree + b := by omega
  have h1 : homogeneousComponent (d.degree + b) (p * B) = 0 := by
    rw [hpB, homogeneousComponent_of_mem hA, if_neg (Ne.symm hn)]
  conv_lhs at h1 => rw [← sum_homogeneousComponent p, Finset.sum_mul, map_sum]
  have h2 : ∀ i ∈ Finset.range (p.totalDegree + 1),
      homogeneousComponent (d.degree + b) (homogeneousComponent i p * B) =
        if i = d.degree then homogeneousComponent i p * B else 0 := fun i _ => by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i p).mul hB)]
    by_cases e : i = d.degree
    · simp [e]
    · rw [if_neg (by omega), if_neg e]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq'] at h1
  have hmem : d.degree ∈ Finset.range (p.totalDegree + 1) := by
    have := le_totalDegree hd
    simp only [Finset.mem_range, Finsupp.degree_apply, Finsupp.sum] at this ⊢
    omega
  rw [if_pos hmem, mul_eq_zero] at h1
  have h3 : coeff d (homogeneousComponent d.degree p) = coeff d p := by
    simp [coeff_homogeneousComponent]
  rw [h1.resolve_right hB0, coeff_zero] at h3
  exact mem_support_iff.1 hd h3.symm

end Degrees

namespace DecoratedFoam

variable {N : ℕ} (F : DecoratedFoam α)

/-- A summand of the evaluation has the degree of the foam. -/
theorem hasDegree_colourValue (hF : F.toFoam.IsClosed) (hh : F.IsHomogeneous)
    (c : Colouring N F.toFoam) :
    ∃ m, 2 * m = F.degree N ∧ HasDegree (F.colourValue c) m := by
  let : Fintype (Facet F.vertex) := Fintype.ofFinite _
  let deg : Facet F.vertex → ℕ := fun f => (F.decoration f).1.totalDegree
  let P : Finset (Fin N × Fin N) := pigmentPairs N
  refine ⟨(∑ f, (deg f : ℤ)) + -∑ p ∈ P, eulerChar F.vertex (c.bichrome p.1 p.2) / 2, ?_, ?_⟩
  · have heven : ∀ p : Fin N × Fin N, 2 * (eulerChar F.vertex (c.bichrome p.1 p.2) / 2) =
        eulerChar F.vertex (c.bichrome p.1 p.2) := fun p => by
      refine Int.two_mul_ediv_two_of_even ?_
      rw [← c.selection_pairWeight p.1 p.2]
      exact Foam.IsUnitCycle.even_eulerChar hF (c.isUnitCycle_sub p.1 p.2)
    rw [DecoratedFoam.degree, finsum_eq_sum_of_fintype, mul_add, mul_neg, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_congr rfl fun p _ => heven p, c.sum_eulerChar_bichrome hF]
    ring
  unfold colourValue
  have hsign : HasDegree ((-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ c.sign) 0 := by
    have h1 : (1 : MvPolynomial (Fin N) ℤ).IsHomogeneous 0 := isHomogeneous_one _ _
    rcases Int.even_or_odd (c.sign) with e | e
    · rw [e.neg_one_zpow]
      simpa using hasDegree_algebraMap h1
    · rw [e.neg_one_zpow]
      simpa using hasDegree_algebraMap h1.neg
  rw [← zero_add ((∑ f, (deg f : ℤ)) + -∑ p ∈ P, eulerChar F.vertex (c.bichrome p.1 p.2) / 2),
    div_eq_mul_inv]
  refine hsign.mul (HasDegree.mul ?_ ?_)
  · unfold numerator
    rw [map_prod]
    refine HasDegree.prod _ fun f _ => hasDegree_algebraMap ?_
    obtain ⟨d, hd⟩ := hh f
    by_cases h0 : (F.decoration f).1 = 0
    · rw [h0, map_zero]; exact isHomogeneous_zero _ _ _
    · rw [show deg f = d from hd.totalDegree h0]
      exact hd.rename_isHomogeneous
  · rw [Colouring.denominator, ← Finset.prod_inv_distrib, ← Finset.sum_neg_distrib]
    refine HasDegree.prod _ fun p hp => ?_
    rw [← zpow_neg]
    exact hasDegree_zpow_diagonal (Finset.mem_filter.1 hp).2.ne _

/-- **The evaluation is homogeneous of the degree of the foam.** -/
theorem two_mul_degree_eq_of_mem_support (hF : F.toFoam.IsClosed) (hh : F.IsHomogeneous)
    {p : MvPolynomial (Fin N) ℤ}
    (hp : algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
      F.evaluation N)
    {d : Fin N →₀ ℕ} (hd : d ∈ p.support) : 2 * (d.degree : ℤ) = F.degree N := by
  rcases isEmpty_or_nonempty (Colouring N F.toFoam) with hC | ⟨⟨c₀⟩⟩
  · rw [evaluation, Finset.univ_eq_empty, Finset.sum_empty] at hp
    rw [IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (hp.trans (map_zero _).symm), support_zero] at hd
    exact absurd hd (Finset.notMem_empty d)
  obtain ⟨m, hm, -⟩ := F.hasDegree_colourValue hF hh c₀
  have key : HasDegree (F.evaluation N) m := HasDegree.sum _ fun c _ => by
    obtain ⟨m', hm', hc⟩ := F.hasDegree_colourValue hF hh c
    rwa [show m = m' by omega]
  rw [← hp] at key
  rw [key.degree_eq_of_mem_support hd, hm]

end DecoratedFoam

end GlFoam

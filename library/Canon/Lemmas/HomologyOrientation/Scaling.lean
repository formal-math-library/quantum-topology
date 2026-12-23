/-
Rescaling the vectors of a graded basis that determines a homology orientation.
-/
import Canon.Lemmas.HomologyOrientation.Positive

/-!
# Homology orientations and rescaled graded bases

If the vectors of a graded basis of the real homology of a space are multiplied by real numbers,
the new graded basis determines the same homology orientation when the product of the factors is
positive, and the opposite one when the product is negative.

## Main results

* `AlgebraicTopology.HomologyOrientation.det_dfinsuppBasis_of_smul`: the determinant of the
  rescaled basis with respect to the original one is the product of the factors.
* `AlgebraicTopology.HomologyOrientation.IsPositive.of_smul`,
  `AlgebraicTopology.HomologyOrientation.IsPositive.neg_of_smul`: the vectors are multiplied by
  factors with positive, respectively negative, product.
* `AlgebraicTopology.HomologyOrientation.IsPositive.of_smul_smul`,
  `AlgebraicTopology.HomologyOrientation.IsPositive.neg_of_smul_smul`: two vectors of different
  degrees are multiplied by factors with positive, respectively negative, product, and the
  others are kept.
* `AlgebraicTopology.HomologyOrientation.card_eq_of_bases`: two graded bases of the same graded
  space have the same numbers of vectors.
-/

namespace AlgebraicTopology.HomologyOrientation

universe u

open CategoryTheory DirectSum

/-- Two graded bases of the same graded real vector space have the same number of vectors in
every degree. -/
theorem card_eq_of_bases {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {k k' : ℕ → ℕ} (h : ∀ i, Module.Basis (Fin (k i)) ℝ (V i))
    (h' : ∀ i, Module.Basis (Fin (k' i)) ℝ (V i)) : k = k' :=
  funext fun i => by
    have h1 := (Module.finrank_eq_card_basis (h i)).symm.trans
      (Module.finrank_eq_card_basis (h' i))
    simpa using h1

variable {X : Type u} [TopologicalSpace X] {k : ℕ → ℕ}
  {h h' : ∀ i, Module.Basis (Fin (k i)) ℝ (((singularHomologyFunctor (ModuleCat.{u} ℝ) i).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of X))}
  {ω : HomologyOrientation X}

/-- The determinant, with respect to the basis of the total homology formed by a graded basis,
of the basis formed by the same vectors multiplied by real factors is the product of the
factors. -/
theorem det_dfinsuppBasis_of_smul [DecidableEq ℕ] [Fintype (Σ i : ℕ, Fin (k i))]
    [DecidableEq (Σ i : ℕ, Fin (k i))]
    (w : (Σ i : ℕ, Fin (k i)) → ℝ) (hw : ∀ i j, h' i j = w ⟨i, j⟩ • h i j) :
    (DFinsupp.basis h).det (DFinsupp.basis h') = ∏ x, w x := by
  have hv : ⇑(DFinsupp.basis h') = fun x => w x • DFinsupp.basis h x := by
    funext ⟨i, j⟩
    rw [dfinsuppBasis_apply, dfinsuppBasis_apply, hw, DFinsupp.single_smul]
  rw [hv]
  have h1 := MultilinearMap.map_smul_univ (DFinsupp.basis h).det.toMultilinearMap w
    (DFinsupp.basis h)
  have h2 : (DFinsupp.basis h).det (fun x => w x • DFinsupp.basis h x) =
      (∏ x, w x) • (DFinsupp.basis h).det (DFinsupp.basis h) := h1
  rw [h2, Module.Basis.det_self, smul_eq_mul, mul_one]

/-- A graded basis whose vectors are those of a graded basis determining `ω`, multiplied by real
factors with positive product, determines `ω`. -/
theorem IsPositive.of_smul (hω : ω.IsPositive h) [Fintype (Σ i : ℕ, Fin (k i))]
    (w : (Σ i : ℕ, Fin (k i)) → ℝ) (hw : ∀ i j, h' i j = w ⟨i, j⟩ • h i j)
    (hpos : 0 < ∏ x, w x) : ω.IsPositive h' := by
  classical
  rw [IsPositive.iff_det_pos hω, det_dfinsuppBasis_of_smul w hw]
  exact hpos

/-- A graded basis whose vectors are those of a graded basis determining `ω`, multiplied by real
factors with negative product, determines the opposite homology orientation `-ω`. -/
theorem IsPositive.neg_of_smul (hω : ω.IsPositive h) [Fintype (Σ i : ℕ, Fin (k i))]
    (w : (Σ i : ℕ, Fin (k i)) → ℝ) (hw : ∀ i j, h' i j = w ⟨i, j⟩ • h i j)
    (hneg : ∏ x, w x < 0) : (-ω).IsPositive h' := by
  classical
  rcases isPositive_or_isPositive_neg h' hω.finite ω with h1 | h1
  · rw [IsPositive.iff_det_pos hω, det_dfinsuppBasis_of_smul w hw] at h1
    exact absurd h1 (not_lt.2 hneg.le)
  · exact h1

/-- The index set of a graded basis that determines a homology orientation is finite. -/
theorem IsPositive.finite_sigma (hω : ω.IsPositive h) : Finite (Σ i : ℕ, Fin (k i)) := by
  have : Fintype {i | k i ≠ 0} := hω.finite.fintype
  exact Finite.of_injective
    (fun x : Σ i : ℕ, Fin (k i) =>
      (⟨⟨x.1, fun h0 : k x.1 = 0 => (Fin.cast h0 x.2).elim0⟩, x.2⟩ :
        Σ i : {i | k i ≠ 0}, Fin (k i)))
    (by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hij
      simp only [Sigma.mk.injEq, Subtype.mk.injEq] at hij
      obtain ⟨rfl, hj⟩ := hij
      rw [eq_of_heq hj])

/-- Multiplying two vectors of different degrees of a graded basis by `a₁` and `a₂` and keeping
the other vectors is the multiplication of the vectors by factors whose product is `a₁ a₂`. -/
theorem exists_factors_of_smul_smul [Fintype (Σ i : ℕ, Fin (k i))] {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    (j₁ : Fin (k i₁)) (j₂ : Fin (k i₂)) {a₁ a₂ : ℝ}
    (h1 : h' i₁ j₁ = a₁ • h i₁ j₁) (h2 : h' i₂ j₂ = a₂ • h i₂ j₂)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₁, j₁⟩ → x ≠ ⟨i₂, j₂⟩ → h' x.1 x.2 = h x.1 x.2) :
    ∃ w : (Σ i : ℕ, Fin (k i)) → ℝ, (∀ i j, h' i j = w ⟨i, j⟩ • h i j) ∧
      ∏ x, w x = a₁ * a₂ := by
  classical
  have hx : (⟨i₁, j₁⟩ : Σ i : ℕ, Fin (k i)) ≠ ⟨i₂, j₂⟩ := fun e => hne (congrArg Sigma.fst e)
  refine ⟨fun x => if x = ⟨i₁, j₁⟩ then a₁ else if x = ⟨i₂, j₂⟩ then a₂ else 1,
    fun i j => ?_, ?_⟩
  · beta_reduce
    by_cases e1 : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) = ⟨i₁, j₁⟩
    · rw [if_pos e1]
      obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 e1
      rw [eq_of_heq hj, h1]
    · rw [if_neg e1]
      by_cases e2 : (⟨i, j⟩ : Σ i : ℕ, Fin (k i)) = ⟨i₂, j₂⟩
      · rw [if_pos e2]
        obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 e2
        rw [eq_of_heq hj, h2]
      · rw [if_neg e2, one_smul]
        exact hoff ⟨i, j⟩ e1 e2
  · beta_reduce
    rw [Finset.prod_eq_mul (⟨i₁, j₁⟩ : Σ i : ℕ, Fin (k i)) ⟨i₂, j₂⟩ hx
      (fun c _ hc => by rw [if_neg hc.1, if_neg hc.2])
      (fun hn => absurd (Finset.mem_univ _) hn) (fun hn => absurd (Finset.mem_univ _) hn),
      if_pos rfl, if_neg hx.symm, if_pos rfl]

/-- A graded basis obtained from a graded basis determining `ω` by multiplying two vectors of
different degrees by real factors `a₁` and `a₂` with `a₁ a₂ > 0`, the other vectors being kept,
determines `ω`. -/
theorem IsPositive.of_smul_smul (hω : ω.IsPositive h) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    (j₁ : Fin (k i₁)) (j₂ : Fin (k i₂)) {a₁ a₂ : ℝ} (ha : 0 < a₁ * a₂)
    (h1 : h' i₁ j₁ = a₁ • h i₁ j₁) (h2 : h' i₂ j₂ = a₂ • h i₂ j₂)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₁, j₁⟩ → x ≠ ⟨i₂, j₂⟩ → h' x.1 x.2 = h x.1 x.2) :
    ω.IsPositive h' := by
  have := hω.finite_sigma
  let _ : Fintype (Σ i : ℕ, Fin (k i)) := Fintype.ofFinite _
  obtain ⟨w, hw, hprod⟩ := exists_factors_of_smul_smul hne j₁ j₂ h1 h2 hoff
  exact hω.of_smul w hw (hprod ▸ ha)

/-- A graded basis obtained from a graded basis determining `ω` by multiplying two vectors of
different degrees by real factors `a₁` and `a₂` with `a₁ a₂ < 0`, the other vectors being kept,
determines the opposite homology orientation `-ω`. -/
theorem IsPositive.neg_of_smul_smul (hω : ω.IsPositive h) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂)
    (j₁ : Fin (k i₁)) (j₂ : Fin (k i₂)) {a₁ a₂ : ℝ} (ha : a₁ * a₂ < 0)
    (h1 : h' i₁ j₁ = a₁ • h i₁ j₁) (h2 : h' i₂ j₂ = a₂ • h i₂ j₂)
    (hoff : ∀ x : Σ i : ℕ, Fin (k i), x ≠ ⟨i₁, j₁⟩ → x ≠ ⟨i₂, j₂⟩ → h' x.1 x.2 = h x.1 x.2) :
    (-ω).IsPositive h' := by
  have := hω.finite_sigma
  let _ : Fintype (Σ i : ℕ, Fin (k i)) := Fintype.ofFinite _
  obtain ⟨w, hw, hprod⟩ := exists_factors_of_smul_smul hne j₁ j₂ h1 h2 hoff
  exact hω.neg_of_smul w hw (hprod ▸ ha)

end AlgebraicTopology.HomologyOrientation

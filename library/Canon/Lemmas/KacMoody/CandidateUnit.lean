/-
The relations that invert Rouquier's map `ρ_{i,λ}`, in the language of the bicategory.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.KacMoody.SameColour
import Canon.Lemmas.KacMoody.RankOne

/-!
# The inverse of Rouquier's map `ρ_{i,λ}`, entry by entry

In a 2-category presented with the generators of Rouquier's 2-Kac–Moody algebra, whose
relations contain the inversion relations `KacMoody.invRel`, the generators `ψ`, `φ_n` and
`χ_n` are the entries of a two-sided inverse of the map `ρ_{i,λ}` with the entries `σ_ii`,
`x^n ; ε` and `η ; x^n`. This file states these relations for the classes of the diagrams
between any 1-morphisms `e`, `f`, `g` from the weight `λ` to itself with the words `1`,
`E_i F_i` and `F_i E_i`, written with `KacMoody.Presented.cellOf`:

* `KacMoody.cellOf_sigma_comp_psi_add_sum`, `KacMoody.cellOf_psi_comp_sigma_add_sum`: the two
  composites of `ρ_{i,λ}` and its inverse are the identities of `E_i F_i 1_λ` and
  `F_i E_i 1_λ`;
* `KacMoody.cellOf_phi_comp_sigma`, `KacMoody.cellOf_phi_comp_dotCounit_self`,
  `KacMoody.cellOf_phi_comp_dotCounit_of_ne`, `KacMoody.cellOf_psi_comp_dotCounit`: the entries
  of the composite on the sum of `F_i E_i 1_λ` and the copies of `1_λ`, for `⟨h_i, λ⟩ > 0`;
* `KacMoody.cellOf_sigma_comp_chi`, `KacMoody.cellOf_unitDot_comp_psi`,
  `KacMoody.cellOf_unitDot_comp_chi_self`, `KacMoody.cellOf_unitDot_comp_chi_of_ne`: the
  entries of the composite on the sum of `E_i F_i 1_λ` and the copies of `1_λ`, for
  `⟨h_i, λ⟩ < 0`;
* `KacMoody.cellOf_smul`: the class of a scalar multiple of a span of diagrams.

It also records the values of the rank-one model `KacMoody.RankOne.characterA` that the tests
of the candidate unit `η̂` need.
-/

universe u v w w'

open CategoryTheory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Cells

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- A counit preceded by `n` dots on the strand `E_i` is a span of diagrams from `E_i F_i` to
the empty word. -/
theorem dot_pow_mul_counit_mem_cells (lam : X) (i : I) (n : ℕ) :
    gen k α lam [] (Gen.dot i) [(-1, i)] ^ n * gen k α lam [] (Gen.counit i) [] ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam [(1, i), (-1, i)] [] :=
  mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) n)
    (gen_counit_mem_cells lam [] i [])

/-- A unit followed by `n` dots on the strand `E_i` is a span of diagrams from the empty word
to `F_i E_i`. -/
theorem unit_mul_dot_pow_mem_cells (lam : X) (i : I) (n : ℕ) :
    gen k α lam [] (Gen.unit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [] ^ n ∈
      cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam [] [(-1, i), (1, i)] :=
  mul_mem_cells (gen_unit_mem_cells lam [] i [])
    (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) n)

/-- The class of a scalar multiple of a span of diagrams between the two words is the scalar
multiple of its class. -/
theorem cellOf_smul
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    {f g : a ⟶ b} (c : k) {m : PreCell k (Letter I) (Gen I X Ex)}
    (hm : m ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) a.as f.1 g.1) :
    Presented.cellOf f g (c • m) = c • Presented.cellOf f g m := by
  rw [Presented.cellOf_eq_cell hm, Presented.cellOf_eq_cell (Submodule.smul_mem _ c hm)]
  rfl

end Cells

section InverseEntries

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) {i : I}
  {a : PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
    (Gen.cod (invCod h)) R} {e f g : a ⟶ a}
  (he : e.1 = []) (hf : f.1 = [(1, i), (-1, i)]) (hg : g.1 = [(-1, i), (1, i)])

include hR he hf hg

/-- The entry `ψ` of the inverse of `ρ_{i,λ}` followed by the entry `x^n ; ε` of `ρ_{i,λ}` is
zero, for `n < ⟨h_i, λ⟩`. -/
theorem cellOf_psi_comp_dotCounit (n : Fin (h i a.as).toNat) :
    Presented.cellOf g f (psi k h a.as i i) ≫
      Presented.cellOf f e
        (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) =
          0 := by
  have h1 : psi k h a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 f.1 := by
    rw [hg, hf]
    exact psi_mem_cells h a.as i i
  have h2 : (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 e.1 := by
    rw [hf, he]
    exact dot_pow_mul_counit_mem_cells a.as i n
  have hmem : psi k h a.as i i * gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
    gen k α a.as [] (Gen.counit i) [] ∈
      invRel k α h a.as [(-1, i), (1, i)] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, hg, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

/-- The entry `φ_n` of the inverse of `ρ_{i,λ}` followed by the entry `σ_ii` of `ρ_{i,λ}` is
zero. -/
theorem cellOf_phi_comp_sigma (n : Fin (h i a.as).toNat) :
    Presented.cellOf e f (phi k h a.as i n) ≫
      Presented.cellOf f g (sigma k α a.as i i) = 0 := by
  have h1 : phi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 f.1 := by
    rw [he, hf]
    exact phi_mem_cells h a.as i n
  have h2 : sigma k α a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 g.1 := by
    rw [hf, hg]
    exact sigma_mem_cells a.as i i
  have hmem : phi k h a.as i n * sigma k α a.as i i ∈
      invRel k α h a.as [] [(-1, i), (1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩)))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, he, hg]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

omit hg in
/-- The entry `φ_n` of the inverse of `ρ_{i,λ}` followed by the entry `x^m ; ε` of `ρ_{i,λ}` is
zero for `m ≠ n`. -/
theorem cellOf_phi_comp_dotCounit_of_ne {m n : Fin (h i a.as).toNat} (hmn : m ≠ n) :
    Presented.cellOf e f (phi k h a.as i n) ≫
      Presented.cellOf f e
        (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) * gen k α a.as [] (Gen.counit i) []) =
          0 := by
  have h1 : phi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 f.1 := by
    rw [he, hf]
    exact phi_mem_cells h a.as i n
  have h2 : (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) * gen k α a.as [] (Gen.counit i) []) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 e.1 := by
    rw [hf, he]
    exact dot_pow_mul_counit_mem_cells a.as i m
  have hmem : phi k h a.as i n * gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
    gen k α a.as [] (Gen.counit i) [] ∈
      invRel k α h a.as [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

omit hg in
/-- The entry `φ_n` of the inverse of `ρ_{i,λ}` followed by the entry `x^n ; ε` of `ρ_{i,λ}` is
the identity of `1_λ`. -/
theorem cellOf_phi_comp_dotCounit_self (n : Fin (h i a.as).toNat) :
    Presented.cellOf e f (phi k h a.as i n) ≫
      Presented.cellOf f e
        (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) = 𝟙
          e := by
  have h1 : phi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 f.1 := by
    rw [he, hf]
    exact phi_mem_cells h a.as i n
  have h2 : (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 e.1 := by
    rw [hf, he]
    exact dot_pow_mul_counit_mem_cells a.as i n
  have hmem : phi k h a.as i n * gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
    gen k α a.as [] (Gen.counit i) [] - 1 ∈
      invRel k α h a.as [] [] :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩)))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell, id_eq_cell,
    cell_eq_cell_iff, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

/-- The entry `σ_ii` of `ρ_{i,λ}` followed by the entry `χ_n` of its inverse is zero. -/
theorem cellOf_sigma_comp_chi (n : Fin (-h i a.as).toNat) :
    Presented.cellOf f g (sigma k α a.as i i) ≫
      Presented.cellOf g e (chi k h a.as i n) = 0 := by
  have h1 : sigma k α a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 g.1 := by
    rw [hf, hg]
    exact sigma_mem_cells a.as i i
  have h2 : chi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 e.1 := by
    rw [hg, he]
    exact chi_mem_cells h a.as i n
  have hmem : sigma k α a.as i i * chi k h a.as i n ∈
      invRel k α h a.as [(1, i), (-1, i)] [] :=
    Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩))))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, hf, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

/-- The entry `η ; x^n` of `ρ_{i,λ}` followed by the entry `ψ` of its inverse is zero, for
`n < -⟨h_i, λ⟩`. -/
theorem cellOf_unitDot_comp_psi (n : Fin (-h i a.as).toNat) :
    Presented.cellOf e g
        (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) ≫
      Presented.cellOf g f (psi k h a.as i i) = 0 := by
  have h1 : (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 g.1 := by
    rw [he, hg]
    exact unit_mul_dot_pow_mem_cells a.as i n
  have h2 : psi k h a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 f.1 := by
    rw [hg, hf]
    exact psi_mem_cells h a.as i i
  have hmem : gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) *
    psi k h a.as i i ∈
      invRel k α h a.as [] [(1, i), (-1, i)] :=
    Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩)))))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, he, hf]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

omit hf in
/-- The entry `η ; x^m` of `ρ_{i,λ}` followed by the entry `χ_n` of its inverse is zero for
`m ≠ n`. -/
theorem cellOf_unitDot_comp_chi_of_ne {m n : Fin (-h i a.as).toNat} (hmn : m ≠ n) :
    Presented.cellOf e g
        (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (m : ℕ)) ≫
      Presented.cellOf g e (chi k h a.as i n) = 0 := by
  have h1 : (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (m : ℕ)) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 g.1 := by
    rw [he, hg]
    exact unit_mul_dot_pow_mem_cells a.as i m
  have h2 : chi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 e.1 := by
    rw [hg, he]
    exact chi_mem_cells h a.as i n
  have hmem : gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) *
    chi k h a.as i n ∈
      invRel k α h a.as [] [] :=
    Or.inr (Or.inr
      (Or.inr (Or.inr
        (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell,
    cell_eq_zero_iff, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

omit hf in
/-- The entry `η ; x^n` of `ρ_{i,λ}` followed by the entry `χ_n` of its inverse is the identity
of `1_λ`. -/
theorem cellOf_unitDot_comp_chi_self (n : Fin (-h i a.as).toNat) :
    Presented.cellOf e g
        (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) ≫
      Presented.cellOf g e (chi k h a.as i n) = 𝟙 e := by
  have h1 : (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 g.1 := by
    rw [he, hg]
    exact unit_mul_dot_pow_mem_cells a.as i n
  have h2 : chi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 e.1 := by
    rw [hg, he]
    exact chi_mem_cells h a.as i n
  have hmem : gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) *
    chi k h a.as i n - 1 ∈
      invRel k α h a.as [] [] :=
    Or.inr (Or.inr
      (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨i, n, rfl, rfl, rfl⟩)))))))))))
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell, id_eq_cell,
    cell_eq_cell_iff, he]
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  simpa only [mul_assoc] using h5

/-- The composite of `ρ_{i,λ}` and its inverse on `E_i F_i 1_λ` is the identity:
`σ ; ψ + ∑_n x^n ; ε ; φ_n = 1`. The sum is empty when `⟨h_i, λ⟩ ≤ 0`. -/
theorem cellOf_sigma_comp_psi_add_sum :
    Presented.cellOf f g (sigma k α a.as i i) ≫
        Presented.cellOf g f (psi k h a.as i i) +
      ∑ n : Fin (h i a.as).toNat, Presented.cellOf f e
        (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) ≫
        Presented.cellOf e f (phi k h a.as i n) = 𝟙 f := by
  have h1 : sigma k α a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 g.1 := by
    rw [hf, hg]
    exact sigma_mem_cells a.as i i
  have h2 : psi k h a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 f.1 := by
    rw [hg, hf]
    exact psi_mem_cells h a.as i i
  have h3 : ∀ n : Fin (h i a.as).toNat,
    (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 e.1 := by
    intro n
    rw [hf, he]
    exact dot_pow_mul_counit_mem_cells a.as i n
  have h4 : ∀ n : Fin (h i a.as).toNat, phi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 f.1 := by
    intro n
    rw [he, hf]
    exact phi_mem_cells h a.as i n
  have hmem : sigma k α a.as i i * psi k h a.as i i +
        ∑ n : Fin (h i a.as).toNat, gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α a.as [] (Gen.counit i) [] * phi k h a.as i n - 1 ∈
      invRel k α h a.as [(1, i), (-1, i)] [(1, i), (-1, i)] :=
    Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell]
  simp only [Presented.cellOf_eq_cell (h3 _), Presented.cellOf_eq_cell (h4 _), cell_comp_cell]
  rw [← cell_sum Finset.univ
    (fun n : Fin (h i a.as).toNat =>
      (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) * gen k α a.as [] (Gen.counit i) []) *
        phi k h a.as i n)
    (fun n => mul_mem_cells (h3 n) (h4 n)), ← cell_add, id_eq_cell, cell_eq_cell_iff, hf]
  simpa only [mul_assoc] using h5

/-- The composite of the inverse of `ρ_{i,λ}` and `ρ_{i,λ}` on `F_i E_i 1_λ` is the identity:
`ψ ; σ + ∑_n χ_n ; η ; x^n = 1`. The sum is empty when `⟨h_i, λ⟩ ≥ 0`. -/
theorem cellOf_psi_comp_sigma_add_sum :
    Presented.cellOf g f (psi k h a.as i i) ≫
        Presented.cellOf f g (sigma k α a.as i i) +
      ∑ n : Fin (-h i a.as).toNat, Presented.cellOf g e (chi k h a.as i n) ≫
        Presented.cellOf e g
        (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) = 𝟙
          g := by
  have h1 : psi k h a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 f.1 := by
    rw [hg, hf]
    exact psi_mem_cells h a.as i i
  have h2 : sigma k α a.as i i ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as f.1 g.1 := by
    rw [hf, hg]
    exact sigma_mem_cells a.as i i
  have h3 : ∀ n : Fin (-h i a.as).toNat, chi k h a.as i n ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as g.1 e.1 := by
    intro n
    rw [hg, he]
    exact chi_mem_cells h a.as i n
  have h4 : ∀ n : Fin (-h i a.as).toNat,
    (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        a.as e.1 g.1 := by
    intro n
    rw [he, hg]
    exact unit_mul_dot_pow_mem_cells a.as i n
  have hmem : psi k h a.as i i * sigma k α a.as i i +
        ∑ n : Fin (-h i a.as).toNat, chi k h a.as i n * gen k α a.as [] (Gen.unit i) [] *
          gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
      invRel k α h a.as [(-1, i), (1, i)] [(-1, i), (1, i)] :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  have h5 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  rw [Presented.cellOf_eq_cell h1, Presented.cellOf_eq_cell h2, cell_comp_cell]
  simp only [Presented.cellOf_eq_cell (h3 _), Presented.cellOf_eq_cell (h4 _), cell_comp_cell]
  rw [← cell_sum Finset.univ
    (fun n : Fin (-h i a.as).toNat => chi k h a.as i n *
      (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ)))
    (fun n => mul_mem_cells (h3 n) (h4 n)), ← cell_add, id_eq_cell, cell_eq_cell_iff, hg]
  simpa only [mul_assoc] using h5

end InverseEntries

end KacMoody

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category C] [Preadditive C] {ι : Type*} [Fintype ι]

/-- Composing with the identity minus a finite sum of composites. -/
theorem comp_id_sub_sum {X Y Z : C} (w : X ⟶ Y) (χ : ι → (Y ⟶ Z)) (u : ι → (Z ⟶ Y)) :
    w ≫ (𝟙 Y - ∑ n, χ n ≫ u n) = w + ∑ j, (-(w ≫ χ j)) ≫ u j := by
  simp [comp_sum, sub_eq_add_neg, Finset.sum_neg_distrib]

/-- If `σ` has the retraction `ψ`, which kills the morphisms `u j`, then a morphism `η` whose
composite with `σ` is `a` plus a combination of the `u j` is `a ≫ ψ`. -/
theorem eq_comp_of_comp_eq_add_sum {W X Y Z : C} {σ : Y ⟶ Z} {ψ : Z ⟶ Y} (hσψ : σ ≫ ψ = 𝟙 Y)
    {u : ι → (W ⟶ Z)} (hu : ∀ j, u j ≫ ψ = 0) {η : X ⟶ Y} {a : X ⟶ Z} {c : ι → (X ⟶ W)}
    (hη : η ≫ σ = a + ∑ j, c j ≫ u j) : η = a ≫ ψ := by
  have h1 := congrArg (· ≫ ψ) hη
  simpa [hσψ, add_comp, sum_comp, hu] using h1

/-- If `σ` has the retraction `ψ`, which kills the morphisms `u j`, then a morphism `η` whose
composite with `σ` is a combination of the `u j` is zero. -/
theorem eq_zero_of_comp_eq_sum {W X Y Z : C} {σ : Y ⟶ Z} {ψ : Z ⟶ Y} (hσψ : σ ≫ ψ = 𝟙 Y)
    {u : ι → (W ⟶ Z)} (hu : ∀ j, u j ≫ ψ = 0) {η : X ⟶ Y} {c : ι → (X ⟶ W)}
    (hη : η ≫ σ = ∑ j, c j ≫ u j) : η = 0 := by
  have h1 := congrArg (· ≫ ψ) hη
  simpa [hσψ, sum_comp, hu] using h1

/-- A sum over an empty index type can be left out. -/
theorem eq_of_add_sum_eq_of_isEmpty [IsEmpty ι] {X Y : C} {a b : X ⟶ Y} {f : ι → (X ⟶ Y)}
    (hab : a + ∑ n, f n = b) : a = b := by
  simpa using hab

end CategoryTheory.Preadditive

namespace KacMoody

namespace RankOne

variable {k : Type*} [CommRing k] (Q : Unit → Unit → MvPolynomial (Fin 2) k) (ξ : k)

/-- The form `characterA` on the class of a span of diagrams between supported words is the
value of the scalars of the rank-one model on the span. -/
theorem characterA_cellOf {a b : A k root coroot Q} (f g : a ⟶ b)
    (hf : Supported (act root) support a.as f.1) (hg : Supported (act root) support a.as g.1)
    {m : PreCell k (Letter Unit) (Gen Unit ℤ (InvGen coroot))}
    (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) a.as f.1 g.1) :
    characterA Q ξ f g (Presented.cellOf f g m) =
      charHom (act root) (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot)) support
        (val ξ valInv) a.as m := by
  rw [Presented.cellOf_eq_cell hm]
  exact character_cell (charHom_A Q ξ) hf hg hm

/-- The form `characterA` sends the identity of a supported 1-morphism to `1`. -/
theorem characterA_id {a b : A k root coroot Q} (f : a ⟶ b)
    (hf : Supported (act root) support a.as f.1) : characterA Q ξ f f (𝟙 f) = 1 :=
  character_id (charHom_A Q ξ) hf

end RankOne

end KacMoody

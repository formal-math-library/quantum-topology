/-
The sideways crossing in 2-categories presented by the common relations: its class, its
invertibility under the inversion relations, and its value in the two-colour model.
-/
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.Bicategory.PresentedCell
import Canon.Lemmas.Bicategory.PresentedCharacter
import Canon.Lemmas.KacMoody.TwoColour
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The sideways crossing of a 2-category with the common relations

The diagram `KacMoody.sigma k α lam i j` has three layers: a unit of `j`, the crossing `τ_ji`
and a counit of `j`. This file collects what is needed about it in a 2-category presented with
the generators `KacMoody.Gen`.

* `KacMoody.sideways_comp_eq_cell`: the composite of the unit, the crossing and the counit in
  the language of the bicategory is the class of this diagram.
* `KacMoody.whiskerLeft_dot_pow_comp_counit_eq_cellOf`,
  `KacMoody.unit_comp_dot_pow_whiskerRight_eq_cellOf`: the counit preceded by dots and the
  unit followed by dots, the other entries of Rouquier's maps `ρ_{i,μ}`, are classes of
  diagrams.
* `KacMoody.isIso_cell_sigma_of_ne`, `KacMoody.isIso_cell_sigma_self`: where the relations
  contain the inversion relations of Rouquier, the class of the sideways crossing is invertible
  for two different colours, and for equal colours over the weights `μ` with `⟨h_i, μ⟩ = 0`.
* `KacMoody.TwoColour.charHom_sigma`: in the two-colour model the sideways crossing of two
  different colours `i`, `j` at the weight `(-1, -1) + α_j` has the scalar `s j i` of the
  crossing `τ_ji`.
* `KacMoody.TwoColour.charHom_dot_pow_mul_counit`, `KacMoody.TwoColour.charHom_unit_mul_dot_pow`:
  in the two-colour model a counit preceded by `n` dots of colour `i`, and a unit followed by
  `n` dots, have the scalar `ξ i ^ n`.
* `KacMoody.TwoColour.characterCore`: the linear forms of the two-colour model on the
  2-morphisms of the 2-category presented by the common relations alone.
* `KacMoody.prod_map_ι_notMem_cells`: a product of layers that is not a diagram between two
  words is not a span of diagrams between them.
-/

universe u v w w'

open CategoryTheory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}

section Cells

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

open Bicategory in
/-- The sideways crossing `σ_ij` over the weight `λ + α_j` as a composite in the bicategory,
for 1-morphisms given by one-letter words between named weights: the unit of `j` at
`λ + α_i` whiskered by `E_i F_j`, then the crossing `τ_ji` at `λ` whiskered by `F_j` on both
sides, then the counit of `j` at `λ + α_j` whiskered by `F_j E_i`. -/
theorem sideways_comp_eq_cell (i j : I) (lam : X)
    (h₁ : wordAct (act α) [(-1, j)] (lam + α j) = lam)
    (h₂ : wordAct (act α) [(1, i)] lam = lam + α i)
    (h₃ : wordAct (act α) [(1, j)] (lam + α i) = lam + α i + α j)
    (h₄ : wordAct (act α) [(-1, j)] (lam + α i + α j) = lam + α i)
    (h₅ : wordAct (act α) [(1, j)] lam = lam + α j)
    (h₆ : wordAct (act α) [(1, i)] (lam + α j) = lam + α i + α j) :
    (ρ_ ((homMk [(-1, j)] h₁ : (mk (lam + α j) : PresentedBicategory k (act α) (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ≫
        (homMk [(1, i)] h₂ : mk lam ⟶ mk (lam + α i)))).inv ≫
      (_ ◁ Presented.cellOf (𝟙 (mk (lam + α i)))
        ((homMk [(1, j)] h₃ : mk (lam + α i) ⟶ mk (lam + α i + α j)) ≫
          (homMk [(-1, j)] h₄ : mk (lam + α i + α j) ⟶ mk (lam + α i)))
        (gen k α (lam + α i) [] (Gen.unit j) [])) ⊗≫
      ((homMk [(-1, j)] h₁ : mk (lam + α j) ⟶ mk lam) ◁
        Presented.cellOf
          ((homMk [(1, i)] h₂ : mk lam ⟶ mk (lam + α i)) ≫
            (homMk [(1, j)] h₃ : mk (lam + α i) ⟶ mk (lam + α i + α j)))
          ((homMk [(1, j)] h₅ : mk lam ⟶ mk (lam + α j)) ≫
            (homMk [(1, i)] h₆ : mk (lam + α j) ⟶ mk (lam + α i + α j)))
          (gen k α lam [] (Gen.cross j i) []) ▷
        (homMk [(-1, j)] h₄ : mk (lam + α i + α j) ⟶ mk (lam + α i))) ⊗≫
      (Presented.cellOf
          ((homMk [(-1, j)] h₁ : mk (lam + α j) ⟶ mk lam) ≫
            (homMk [(1, j)] h₅ : mk lam ⟶ mk (lam + α j)))
          (𝟙 (mk (lam + α j))) (gen k α (lam + α j) [] (Gen.counit j) []) ▷ _) ≫
      (λ_ _).hom =
    Presented.cellOf
      ((homMk [(-1, j)] h₁ : (mk (lam + α j) : PresentedBicategory k (act α) (Gen.reg regEx)
        (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ≫
        (homMk [(1, i)] h₂ : mk lam ⟶ mk (lam + α i)))
      ((homMk [(1, i)] h₆ : mk (lam + α j) ⟶ mk (lam + α i + α j)) ≫
        (homMk [(-1, j)] h₄ : mk (lam + α i + α j) ⟶ mk (lam + α i)))
      (sigma k α (lam + α j) i j) := by
  have hu := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := 𝟙 (mk (lam + α i)))
    (g := (homMk [(1, j)] h₃ : mk (lam + α i) ⟶ mk (lam + α i + α j)) ≫
      (homMk [(-1, j)] h₄ : mk (lam + α i + α j) ⟶ mk (lam + α i)))
    (m := gen k α (lam + α i) [] (Gen.unit j) []) (gen_unit_mem_cells (lam + α i) [] j [])
  have hx := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(1, i)] h₂ : mk lam ⟶ mk (lam + α i)) ≫
      (homMk [(1, j)] h₃ : mk (lam + α i) ⟶ mk (lam + α i + α j)))
    (g := (homMk [(1, j)] h₅ : mk lam ⟶ mk (lam + α j)) ≫
      (homMk [(1, i)] h₆ : mk (lam + α j) ⟶ mk (lam + α i + α j)))
    (m := gen k α lam [] (Gen.cross j i) []) (gen_cross_mem_cells lam [] j i [])
  have hc := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(-1, j)] h₁ : mk (lam + α j) ⟶ mk lam) ≫
      (homMk [(1, j)] h₅ : mk lam ⟶ mk (lam + α j)))
    (g := 𝟙 (mk (lam + α j))) (m := gen k α (lam + α j) [] (Gen.counit j) [])
    (gen_counit_mem_cells (lam + α j) [] j [])
  have hs := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(-1, j)] h₁ : mk (lam + α j) ⟶ mk lam) ≫
      (homMk [(1, i)] h₂ : mk lam ⟶ mk (lam + α i)))
    (g := (homMk [(1, i)] h₆ : mk (lam + α j) ⟶ mk (lam + α i + α j)) ≫
      (homMk [(-1, j)] h₄ : mk (lam + α i + α j) ⟶ mk (lam + α i)))
    (m := sigma k α (lam + α j) i j) (sigma_mem_cells (lam + α j) i j)
  rw [hu, hx, hc, hs]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Iso.symm_hom, id_whiskerRight,
    Category.id_comp, Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [associator_hom_eq_cell, associator_inv_eq_cell, leftUnitor_hom_eq_cell,
    rightUnitor_inv_eq_cell, whiskerLeft_cell, id_eq_cell]
  refine cell_congr ?_
  simp [sigma, gen, wordAct, act, mul_assoc]

open Bicategory in
/-- The counit of `i` preceded by `n` dots on the strand `E_i`, as a composite in the
bicategory, is the class of the diagram with `n` layers of dots and one counit. -/
theorem whiskerLeft_dot_pow_comp_counit_eq_cellOf (i : I)
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (h₁ : wordAct (act α) [(-1, i)] a.as = b.as) (h₂ : wordAct (act α) [(1, i)] b.as = a.as)
    (n : ℕ) :
    (homMk [(-1, i)] h₁ : a ⟶ b) ◁
        (End.of (Presented.cellOf (homMk [(1, i)] h₂ : b ⟶ a) (homMk [(1, i)] h₂)
          (gen k α b.as [] (Gen.dot i) [])) ^ n) ≫
      Presented.cellOf ((homMk [(-1, i)] h₁ : a ⟶ b) ≫ (homMk [(1, i)] h₂ : b ⟶ a)) (𝟙 a)
        (gen k α a.as [] (Gen.counit i) []) =
    Presented.cellOf ((homMk [(-1, i)] h₁ : a ⟶ b) ≫ (homMk [(1, i)] h₂ : b ⟶ a)) (𝟙 a)
      (gen k α a.as [] (Gen.dot i) [(-1, i)] ^ n * gen k α a.as [] (Gen.counit i) []) := by
  have hd := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(1, i)] h₂ : b ⟶ a)) (g := homMk [(1, i)] h₂)
    (m := gen k α b.as [] (Gen.dot i) []) (id (gen_dot_mem_cells b.as [] i []))
  have hc := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(-1, i)] h₁ : a ⟶ b) ≫ (homMk [(1, i)] h₂ : b ⟶ a)) (g := 𝟙 a)
    (m := gen k α a.as [] (Gen.counit i) []) (gen_counit_mem_cells a.as [] i [])
  have hr := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(-1, i)] h₁ : a ⟶ b) ≫ (homMk [(1, i)] h₂ : b ⟶ a)) (g := 𝟙 a)
    (m := gen k α a.as [] (Gen.dot i) [(-1, i)] ^ n * gen k α a.as [] (Gen.counit i) [])
    (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells a.as [] i [(-1, i)]) n)
      (gen_counit_mem_cells a.as [] i []))
  rw [hd, hc, hr, cell_pow, whiskerLeft_cell]
  erw [cell_comp_cell]
  refine cell_congr ?_
  simp [gen, ← h₁]

open Bicategory in
/-- The unit of `i` followed by `n` dots on the strand `E_i`, as a composite in the bicategory,
is the class of the diagram with one unit and `n` layers of dots. -/
theorem unit_comp_dot_pow_whiskerRight_eq_cellOf (i : I)
    {a b : PresentedBicategory k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R}
    (h₁ : wordAct (act α) [(1, i)] a.as = b.as) (h₂ : wordAct (act α) [(-1, i)] b.as = a.as)
    (n : ℕ) :
    Presented.cellOf (𝟙 a) ((homMk [(1, i)] h₁ : a ⟶ b) ≫ (homMk [(-1, i)] h₂ : b ⟶ a))
        (gen k α a.as [] (Gen.unit i) []) ≫
      (End.of (Presented.cellOf (homMk [(1, i)] h₁ : a ⟶ b) (homMk [(1, i)] h₁)
        (gen k α a.as [] (Gen.dot i) [])) ^ n) ▷ (homMk [(-1, i)] h₂ : b ⟶ a) =
    Presented.cellOf (𝟙 a) ((homMk [(1, i)] h₁ : a ⟶ b) ≫ (homMk [(-1, i)] h₂ : b ⟶ a))
      (gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ n) := by
  have hd := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := (homMk [(1, i)] h₁ : a ⟶ b)) (g := homMk [(1, i)] h₁)
    (m := gen k α a.as [] (Gen.dot i) []) (id (gen_dot_mem_cells a.as [] i []))
  have hu := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := 𝟙 a) (g := (homMk [(1, i)] h₁ : a ⟶ b) ≫ (homMk [(-1, i)] h₂ : b ⟶ a))
    (m := gen k α a.as [] (Gen.unit i) []) (gen_unit_mem_cells a.as [] i [])
  have hr := Presented.cellOf_eq_cell (regEx := regEx) (domEx := domEx) (codEx := codEx) (R := R)
    (f := 𝟙 a) (g := (homMk [(1, i)] h₁ : a ⟶ b) ≫ (homMk [(-1, i)] h₂ : b ⟶ a))
    (m := gen k α a.as [] (Gen.unit i) [] * gen k α a.as [(-1, i)] (Gen.dot i) [] ^ n)
    (mul_mem_cells (gen_unit_mem_cells a.as [] i [])
      (pow_mem_cells (gen_dot_mem_cells a.as [(-1, i)] i []) n))
  rw [hd, hu, hr, cell_pow, cell_whiskerRight]
  erw [cell_comp_cell]
  refine cell_congr ?_
  simp [gen]

end Cells

section Inverse

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the class of
the sideways crossing `σ_ij` of two different colours, between any two 1-morphisms with the
words `E_i F_j` and `F_j E_i`, is invertible. -/
theorem isIso_cell_sigma_of_ne (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) {i j : I}
    (hij : i ≠ j)
    {a b : PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R} {f g : a ⟶ b} (hf : f.1 = [(1, i), (-1, j)])
    (hg : g.1 = [(-1, j), (1, i)])
    (hm : sigma k α a.as i j ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) a.as f.1 g.1) :
    IsIso (cell f g (sigma k α a.as i j) hm) := by
  refine ⟨cell g f (psi k h a.as i j) (by rw [hf, hg]; exact psi_mem_cells h a.as i j), ?_, ?_⟩
  · rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff, hf]
    have hmem : sigma k α a.as i j * psi k h a.as i j - 1 ∈
        invRel k α h a.as [(1, i), (-1, j)] [(1, i), (-1, j)] :=
      Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩
    exact mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
  · rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff, hg]
    have hmem : psi k h a.as i j * sigma k α a.as i j - 1 ∈
        invRel k α h a.as [(-1, j), (1, i)] [(-1, j), (1, i)] :=
      Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)
    exact mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)

/-- In a 2-category whose relations contain the inversion relations of Rouquier, the class of
the sideways crossing `σ_ii` over a weight `μ` with `⟨h_i, μ⟩ = 0`, between any two 1-morphisms
with the words `E_i F_i` and `F_i E_i`, is invertible: there `ρ_{i,μ} = σ_ii`. -/
theorem isIso_cell_sigma_self (hR : ∀ lam x y, invRel k α h lam x y ⊆ R lam x y) {i : I}
    {a b : PresentedBicategory k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R} (hd : h i a.as = 0) {f g : a ⟶ b}
    (hf : f.1 = [(1, i), (-1, i)]) (hg : g.1 = [(-1, i), (1, i)])
    (hm : sigma k α a.as i i ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) a.as f.1 g.1) :
    IsIso (cell f g (sigma k α a.as i i) hm) := by
  have hN : (h i a.as).toNat = 0 := by omega
  have hN' : (-h i a.as).toNat = 0 := by omega
  have : IsEmpty (Fin (h i a.as).toNat) := by rw [hN]; infer_instance
  have : IsEmpty (Fin (-h i a.as).toNat) := by rw [hN']; infer_instance
  refine ⟨cell g f (psi k h a.as i i) (by rw [hf, hg]; exact psi_mem_cells h a.as i i), ?_, ?_⟩
  · rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff, hf]
    have hmem : sigma k α a.as i i * psi k h a.as i i +
        ∑ n : Fin (h i a.as).toNat, gen k α a.as [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
          gen k α a.as [] (Gen.counit i) [] * phi k h a.as i n - 1 ∈
        invRel k α h a.as [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa using h1
  · rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff, hg]
    have hmem : psi k h a.as i i * sigma k α a.as i i +
        ∑ n : Fin (-h i a.as).toNat, chi k h a.as i n * gen k α a.as [] (Gen.unit i) [] *
          gen k α a.as [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h a.as [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := mem_ideal_of_mem (hR _ _ _ hmem) (invRel_subset_cells h _ _ _ hmem)
    simpa using h1

end Inverse

namespace TwoColour

variable {K : Type*} [Field K] {Ex : Type*}

/-- In the two-colour model the sideways crossing `σ_ij` of two different colours at the weight
`(-1, -1) + α_j` has the scalar `s j i` of its crossing `τ_ji`; the unit and the counit
contribute `1`. -/
theorem charHom_sigma (ξ : Bool → K) (s : Bool → Bool → K) (valEx : Ex → K)
    (domEx codEx : Ex → List (Letter Bool)) (i j : Bool) (hij : i ≠ j) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ s valEx)
      ((-1, -1) + root j) (sigma K root ((-1, -1) + root j) i j) = s j i := by
  revert hij
  cases i <;> cases j <;>
    simp [sigma, gen, layerVal, Gen.dom, Gen.cod, Gen.cross, Gen.unit, Gen.counit, act, root,
      support, val, wordAct]

/-- For `i ≠ j` the word `E_i F_j` is supported at the weight `(-1, -1) + α_j`. -/
theorem supported_EF (i j : Bool) (hij : i ≠ j) :
    Supported (act root) support ((-1, -1) + root j) [(1, i), (-1, j)] := by
  revert hij
  cases i <;> cases j <;> simp [wordAct, act, root, support]

/-- For `i ≠ j` the word `F_j E_i` is supported at the weight `(-1, -1) + α_j`. -/
theorem supported_FE (i j : Bool) (hij : i ≠ j) :
    Supported (act root) support ((-1, -1) + root j) [(-1, j), (1, i)] := by
  revert hij
  cases i <;> cases j <;> simp [wordAct, act, root, support]

/-- For every colour `i` the word `E_i F_i` is supported at the weight `(-1, -1) + α_i`. -/
theorem supported_EF_self (i : Bool) :
    Supported (act root) support ((-1, -1) + root i) [(1, i), (-1, i)] := by
  cases i <;> simp [wordAct, act, root, support]

/-- For every colour `i` the word `F_i E_i` is supported at the weight `(-1, -1)`. -/
theorem supported_FE_self (i : Bool) :
    Supported (act root) support (-1, -1) [(-1, i), (1, i)] := by
  cases i <;> simp [wordAct, act, root, support]

/-- For every colour `i` the empty word is supported at the weight `(-1, -1) + α_i`. -/
theorem supported_nil_add_root (i : Bool) :
    Supported (act root) support ((-1, -1) + root i) [] := by
  cases i <;> simp [root, support]

/-- The empty word is supported at the weight `(-1, -1)`. -/
theorem supported_nil_neg_one : Supported (act root) support (-1, -1) [] := by
  simp [support]

/-- In the two-colour model the counit of colour `i` at the weight `(-1, -1) + α_i`, preceded
by `n` dots on the strand `E_i`, has the scalar `ξ i ^ n`. -/
theorem charHom_dot_pow_mul_counit (ξ : Bool → K) (s : Bool → Bool → K) (valEx : Ex → K)
    (domEx codEx : Ex → List (Letter Bool)) (i : Bool) (n : ℕ) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ s valEx)
      ((-1, -1) + root i)
      (gen K root ((-1, -1) + root i) [] (Gen.dot i) [(-1, i)] ^ n *
        gen K root ((-1, -1) + root i) [] (Gen.counit i) []) = ξ i ^ n := by
  cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.dot, Gen.counit, act, root, support, val, wordAct]

/-- In the two-colour model the unit of colour `i` at the weight `(-1, -1)`, followed by `n`
dots on the strand `E_i`, has the scalar `ξ i ^ n`. -/
theorem charHom_unit_mul_dot_pow (ξ : Bool → K) (s : Bool → Bool → K) (valEx : Ex → K)
    (domEx codEx : Ex → List (Letter Bool)) (i : Bool) (n : ℕ) :
    charHom (act root) (Gen.dom domEx) (Gen.cod codEx) support (val ξ s valEx) (-1, -1)
      (gen K root (-1, -1) [] (Gen.unit i) [] *
        gen K root (-1, -1) [(-1, i)] (Gen.dot i) [] ^ n) = ξ i ^ n := by
  cases i <;>
    simp [gen, layerVal, Gen.dom, Gen.cod, Gen.dot, Gen.unit, act, root, support, val, wordAct]

section Character

variable (ξ : Bool → K) (s : Bool → Bool → K) (t : K) (hs : s false true * s true false = t)

include hs in
/-- The scalars of the two-colour model vanish on the common relations between supported
words, in the form that `PresentedBicategory.character` asks for. -/
theorem charHom_core (b : ℤ × ℤ) (x y : List (Letter Bool))
    (ρ : PreCell K (Letter Bool) (Gen Bool (ℤ × ℤ) PEmpty.{1}))
    (hρ : ρ ∈ coreRel K root (Q t) b x y)
    (_ : ρ ∈ cells K (act root) (Gen.reg (PEmpty.elim : PEmpty.{1} → ℤ × ℤ))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) b x y)
    (hx : Supported (act root) support b x) (hy : Supported (act root) support b y) :
    charHom (act root) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) support
      (val ξ s (PEmpty.elim : PEmpty.{1} → K)) b ρ = 0 :=
  charHom_coreRel ξ s t hs _ _ _ b x y hρ hx hy

/-- The linear forms of the two-colour model on the 2-morphisms of the 2-category of `sl₂ × sl₂`
presented by the common relations alone: the class of a span of diagrams between words
supported on the four weights `(±1, ±1)` goes to the scalar obtained by replacing a dot of
colour `i` by `ξ i`, a crossing `τ_ij` by `s i j`, and the units and counits by `1`. -/
noncomputable def characterCore
    {a b : PresentedBicategory K (act root) (Gen.reg (PEmpty.elim : PEmpty.{1} → ℤ × ℤ))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) (coreRel K root (Q t))} (f g : a ⟶ b) :
    (f ⟶ g) →ₗ[K] K :=
  character (charHom_core ξ s t hs) f g

/-- The form `characterCore` sends the class of a span of diagrams between supported words to
its scalar. -/
theorem characterCore_cell
    {a b : PresentedBicategory K (act root) (Gen.reg (PEmpty.elim : PEmpty.{1} → ℤ × ℤ))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) (coreRel K root (Q t))} {f g : a ⟶ b}
    (hf : Supported (act root) support a.as f.1) (hg : Supported (act root) support a.as g.1)
    {m : PreCell K (Letter Bool) (Gen Bool (ℤ × ℤ) PEmpty.{1})}
    (hm : m ∈ cells K (act root) (Gen.reg PEmpty.elim) (Gen.dom PEmpty.elim)
      (Gen.cod PEmpty.elim) a.as f.1 g.1) :
    characterCore ξ s t hs f g (cell f g m hm) =
      charHom (act root) (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) support
        (val ξ s (PEmpty.elim : PEmpty.{1} → K)) a.as m :=
  character_cell (charHom_core ξ s t hs) hf hg hm

/-- The form `characterCore` vanishes on the zero 2-morphism. -/
theorem characterCore_zero
    {a b : PresentedBicategory K (act root) (Gen.reg (PEmpty.elim : PEmpty.{1} → ℤ × ℤ))
      (Gen.dom PEmpty.elim) (Gen.cod PEmpty.elim) (coreRel K root (Q t))} (f g : a ⟶ b) :
    characterCore ξ s t hs f g 0 = 0 :=
  map_zero _

end Character

end TwoColour

section NotCells

variable {Y : Type*} {L : Type*} {G : Type*} {act : L → Y → Y} {reg : G → Y}
  {dom cod : G → List L}

/-- Over a non-trivial ring, the product of a list of layers that is not a diagram between two
words is not a span of diagrams between them. -/
theorem prod_map_ι_notMem_cells [Nontrivial k] {a : Y} {x y : List L} {d : List (Layer L G)}
    (h : ¬IsDiag act reg dom cod a x y d) :
    (d.map (FreeAlgebra.ι k)).prod ∉ cells k act reg dom cod a x y := fun hm => by
  classical
  have h0 := monomialCoeff_eq_zero_of_mem_cells (k := k) h hm
  rw [monomialCoeff_prod, if_pos rfl] at h0
  exact one_ne_zero h0

end NotCells

end KacMoody

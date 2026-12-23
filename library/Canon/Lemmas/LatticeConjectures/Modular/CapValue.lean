/-
The value of three capped bundles after their projection onto the vacuum.
-/
import Canon.Lemmas.LatticeConjectures.Modular.KillVertex

/-!
# Capped bundles projected onto the vacuum

A sheeted word of three bundles that is a product of morphisms out of the unit has as value under
caps the product of the values of the factors. So if each projection onto vacuum summands is
written as a sum of bent chains followed backwards and forwards, the value of three projected
bundles under caps is a sum over the chains of the coefficients of the word times the values of
the chains under the caps.

## Main results

* `LatticeConjectures.Modular.cap_product`: one cap of a product.
* `LatticeConjectures.Modular.cap_product_three`: three caps of a product.
* `LatticeConjectures.Modular.qtrace_caps_vacuumPair`: the value of the projected bundles.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u w

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A cap on the first factor of a product word is the value of that factor, then the rest. -/
theorem cap_product {k q : C × C} (p : 𝟙_ (C × C) ⟶ k) (r : 𝟙_ (C × C) ⟶ q)
    (κ : (tensor C).obj k ⟶ 𝟙_ C) :
    ε (tensor C) ≫ (tensor C).map ((λ_ _).inv ≫ (p ⊗ₘ r)) ≫ δ (tensor C) k q ≫
        κ ▷ _ ≫ (λ_ _).hom =
      (ε (tensor C) ≫ (tensor C).map p ≫ κ) ≫ ε (tensor C) ≫ (tensor C).map r := by
  rw [Functor.map_comp, Category.assoc, ← δ_natural_assoc, tensorHom_def', Category.assoc,
    ← comp_whiskerRight_assoc]
  have h : (tensor C).map (λ_ (𝟙_ (C × C))).inv ≫ δ (tensor C) (𝟙_ (C × C)) (𝟙_ (C × C)) =
      (λ_ _).inv ≫ ε (tensor C) ▷ _ := by
    rw [← left_unitality_inv, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ]
    simp
  have h' : ε (tensor C) ≫ (λ_ _).inv ≫
      (ε (tensor C) ≫ (tensor C).map p ≫ κ) ▷ _ ≫ (λ_ _).hom =
      (ε (tensor C) ≫ (tensor C).map p ≫ κ) ≫ ε (tensor C) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      whiskerRight_id]
    monoidal
  rw [reassoc_of% h, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, reassoc_of% h']
  simp only [Category.assoc]

/-- Three caps on a product word give the product of the values of its factors. -/
theorem cap_product_three {K₀ K₁ K₂ : C × C} (p₀ : 𝟙_ (C × C) ⟶ K₀) (p₁ : 𝟙_ (C × C) ⟶ K₁)
    (p₂ : 𝟙_ (C × C) ⟶ K₂) (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C)
    (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C) (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) :
    ε (tensor C) ≫ (tensor C).map ((λ_ _).inv ≫ (p₀ ⊗ₘ ((λ_ _).inv ≫ (p₁ ⊗ₘ p₂)))) ≫
        δ (tensor C) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫
          δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂ =
      (ε (tensor C) ≫ (tensor C).map p₀ ≫ κ₀) ≫ (ε (tensor C) ≫ (tensor C).map p₁ ≫ κ₁) ≫
        ε (tensor C) ≫ (tensor C).map p₂ ≫ κ₂ := by
  have h0 := cap_product p₀ ((λ_ _).inv ≫ (p₁ ⊗ₘ p₂)) κ₀
  have h1 := cap_product p₁ p₂ κ₁
  calc _ = (ε (tensor C) ≫ (tensor C).map ((λ_ _).inv ≫ (p₀ ⊗ₘ ((λ_ _).inv ≫ (p₁ ⊗ₘ p₂)))) ≫
        δ (tensor C) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom) ≫
          δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂ := by simp
    _ = (ε (tensor C) ≫ (tensor C).map p₀ ≫ κ₀) ≫
          (ε (tensor C) ≫ (tensor C).map ((λ_ _).inv ≫ (p₁ ⊗ₘ p₂)) ≫
            δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom) ≫ κ₂ := by rw [h0]; simp
    _ = _ := by rw [h1]; simp

end Braided

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Scalars leave the left factor of a product of morphisms. -/
theorem smul_tensorHom {W X Y Z : T.Obj} (k : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (k • f) ⊗ₘ g = k • (f ⊗ₘ g) := by
  simp [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- Scalars leave the right factor of a product of morphisms. -/
theorem tensorHom_smul {W X Y Z : T.Obj} (k : ℂ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (k • g) = k • (f ⊗ₘ g) := by
  simp [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The quantum trace is multiplicative on endomorphisms of the unit. -/
theorem qtrace_comp_unit (f g : 𝟙_ T.Obj ⟶ 𝟙_ T.Obj) : qtrace (f ≫ g) = qtrace f * qtrace g := by
  conv_lhs => rw [eq_qtrace_smul_id f, Linear.smul_comp, Category.id_comp, qtrace_smul]

/-- The value under caps of three bundles projected onto their vacuum summands, the projections
being written through morphisms out of the unit: a sum over those morphisms of the coefficients
of the word in the lower and in the upper sheet times the values of the three caps. -/
theorem qtrace_caps_vacuumPair (B : T.Braiding) {K₀ K₁ K₂ : T.Obj × T.Obj}
    {β₀ γ₀ β₁ γ₁ β₂ γ₂ : Type w} [Fintype β₀] [Fintype γ₀] [Fintype β₁] [Fintype γ₁]
    [Fintype β₂] [Fintype γ₂]
    (u₀ : β₀ → ℂ) (s₀ : β₀ → (𝟙_ T.Obj ⟶ K₀.1))
    (h₀ : vacuumProjection K₀.1 = ∑ i, u₀ i • (adjointHom (s₀ i) ≫ s₀ i))
    (v₀ : γ₀ → ℂ) (t₀ : γ₀ → (𝟙_ T.Obj ⟶ K₀.2))
    (h₀' : vacuumProjection K₀.2 = ∑ i, v₀ i • (adjointHom (t₀ i) ≫ t₀ i))
    (u₁ : β₁ → ℂ) (s₁ : β₁ → (𝟙_ T.Obj ⟶ K₁.1))
    (h₁ : vacuumProjection K₁.1 = ∑ i, u₁ i • (adjointHom (s₁ i) ≫ s₁ i))
    (v₁ : γ₁ → ℂ) (t₁ : γ₁ → (𝟙_ T.Obj ⟶ K₁.2))
    (h₁' : vacuumProjection K₁.2 = ∑ i, v₁ i • (adjointHom (t₁ i) ≫ t₁ i))
    (u₂ : β₂ → ℂ) (s₂ : β₂ → (𝟙_ T.Obj ⟶ K₂.1))
    (h₂ : vacuumProjection K₂.1 = ∑ i, u₂ i • (adjointHom (s₂ i) ≫ s₂ i))
    (v₂ : γ₂ → ℂ) (t₂ : γ₂ → (𝟙_ T.Obj ⟶ K₂.2))
    (h₂' : vacuumProjection K₂.2 = ∑ i, v₂ i • (adjointHom (t₂ i) ≫ t₂ i))
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ K₀ ⊗ K₁ ⊗ K₂)
    (κ₀ : K₀.1 ⊗ K₀.2 ⟶ 𝟙_ T.Obj) (κ₁ : K₁.1 ⊗ K₁.2 ⟶ 𝟙_ T.Obj)
    (κ₂ : K₂.1 ⊗ K₂.2 ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    qtrace (ε (tensor T.Obj) ≫
        (tensor T.Obj).map (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)) ≫
          δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫
            δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂) =
      ∑ b : β₀ × β₁ × β₂, ∑ c : γ₀ × γ₁ × γ₂,
        (u₀ b.1 * u₁ b.2.1 * u₂ b.2.2 * (v₀ c.1 * v₁ c.2.1 * v₂ c.2.2)) *
        (qtrace (n.1 ≫ (adjointHom (s₀ b.1) ⊗ₘ ((adjointHom (s₁ b.2.1) ⊗ₘ
            adjointHom (s₂ b.2.2)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom) *
          qtrace (n.2 ≫ (adjointHom (t₀ c.1) ⊗ₘ ((adjointHom (t₁ c.2.1) ⊗ₘ
            adjointHom (t₂ c.2.2)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom)) *
        (qtrace ((λ_ _).inv ≫ (s₀ b.1 ⊗ₘ t₀ c.1) ≫ κ₀) *
          qtrace ((λ_ _).inv ≫ (s₁ b.2.1 ⊗ₘ t₁ c.2.1) ≫ κ₁) *
          qtrace ((λ_ _).inv ≫ (s₂ b.2.2 ⊗ₘ t₂ c.2.2) ≫ κ₂)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have expand : ∀ {X₀ X₁ X₂ : T.Obj} (m : 𝟙_ T.Obj ⟶ X₀ ⊗ X₁ ⊗ X₂)
      (g₀ : 𝟙_ T.Obj ⟶ X₀) (g₁ : 𝟙_ T.Obj ⟶ X₁) (g₂ : 𝟙_ T.Obj ⟶ X₂),
      m ≫ ((adjointHom g₀ ≫ g₀) ⊗ₘ ((adjointHom g₁ ≫ g₁) ⊗ₘ (adjointHom g₂ ≫ g₂))) =
        qtrace (m ≫ (adjointHom g₀ ⊗ₘ ((adjointHom g₁ ⊗ₘ adjointHom g₂) ≫ (λ_ _).hom)) ≫
          (λ_ _).hom) • ((λ_ _).inv ≫ (g₀ ⊗ₘ ((λ_ _).inv ≫ (g₁ ⊗ₘ g₂)))) := by
    intro X₀ X₁ X₂ m g₀ g₁ g₂
    conv_rhs => rw [← Category.id_comp ((λ_ (𝟙_ T.Obj)).inv ≫ _), ← Linear.smul_comp,
      ← eq_qtrace_smul_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  have m1 : (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)).1 =
      ∑ b : β₀ × β₁ × β₂, (u₀ b.1 * u₁ b.2.1 * u₂ b.2.2 *
        qtrace (n.1 ≫ (adjointHom (s₀ b.1) ⊗ₘ ((adjointHom (s₁ b.2.1) ⊗ₘ
            adjointHom (s₂ b.2.2)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom)) •
        ((λ_ _).inv ≫ (s₀ b.1 ⊗ₘ ((λ_ _).inv ≫ (s₁ b.2.1 ⊗ₘ s₂ b.2.2)))) := by
    change n.1 ≫ (vacuumProjection K₀.1 ⊗ₘ (vacuumProjection K₁.1 ⊗ₘ vacuumProjection K₂.1)) = _
    rw [h₀, h₁, h₂]
    simp only [tensor_sum, sum_tensor, smul_tensorHom, tensorHom_smul, Preadditive.comp_sum,
      Linear.comp_smul, smul_smul, expand, Fintype.sum_prod_type]
    refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_))
    congr 1
    ring
  have m2 : (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)).2 =
      ∑ c : γ₀ × γ₁ × γ₂, (v₀ c.1 * v₁ c.2.1 * v₂ c.2.2 *
        qtrace (n.2 ≫ (adjointHom (t₀ c.1) ⊗ₘ ((adjointHom (t₁ c.2.1) ⊗ₘ
            adjointHom (t₂ c.2.2)) ≫ (λ_ _).hom)) ≫ (λ_ _).hom)) •
        ((λ_ _).inv ≫ (t₀ c.1 ⊗ₘ ((λ_ _).inv ≫ (t₁ c.2.1 ⊗ₘ t₂ c.2.2)))) := by
    change n.2 ≫ (vacuumProjection K₀.2 ⊗ₘ (vacuumProjection K₁.2 ⊗ₘ vacuumProjection K₂.2)) = _
    rw [h₀', h₁', h₂']
    simp only [tensor_sum, sum_tensor, smul_tensorHom, tensorHom_smul, Preadditive.comp_sum,
      Linear.comp_smul, smul_smul, expand, Fintype.sum_prod_type]
    refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => ?_))
    congr 1
    ring
  rw [show (tensor T.Obj).map (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)) =
    (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)).1 ⊗ₘ
      (n ≫ (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)).2 from rfl, m1, m2]
  simp only [sum_tensor, tensor_sum, smul_tensorHom, tensorHom_smul, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp, qtrace_sum, qtrace_smul, smul_smul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_)
  have h := (congrArg qtrace (cap_product_three (C := T.Obj) ((s₀ b.1, t₀ c.1) : _ ⟶ K₀)
    ((s₁ b.2.1, t₁ c.2.1) : _ ⟶ K₁) ((s₂ b.2.2, t₂ c.2.2) : _ ⟶ K₂) κ₀ κ₁ κ₂)).trans
    ((qtrace_comp_unit _ _).trans (congrArg (_ * ·) (qtrace_comp_unit _ _)))
  refine (congrArg _ h).trans ?_
  ring_nf
  rfl

end LatticeConjectures.Modular

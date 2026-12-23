/-
Killing at an open vertex without strands on its three sides.
-/
import Canon.Lemmas.LatticeConjectures.Modular.Kill
import Canon.Lemmas.LatticeConjectures.Modular.OpenVertex

/-!
# Killing at an open vertex

An open vertex whose root side and two leg sides carry no strands is an endomorphism of the
product of the two legs. Closing both legs with the weights of their dimensions projects the
three corner bundles onto their vacuum summands times `D⁴`.

## Main results

* `LatticeConjectures.Modular.openVertex_closedSides`: the endomorphism of the legs.
* `LatticeConjectures.Modular.sum_qdim_mul_closeLabel_openVertex`: killing at an open vertex.
* `LatticeConjectures.Modular.sum_qdim_mul_qtrace_openVertex`: the same as a quantum trace.
-/

open CategoryTheory MonoidalCategory FusionTheory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {K₀ K₁ K₂ : C × C}

/-- An empty first factor of a word is dropped. -/
theorem split_unit_comp (q : C × C) {a X : C} (f : (tensor C).obj q ⊗ a ⟶ X) :
    split (𝟙_ (C × C)) q a ≫ (η (tensor C) ⊗ₘ f) ≫ (λ_ X).hom =
      (tensor C).map (λ_ q).hom ▷ a ≫ f := by
  rw [split, tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality,
    ← associator_naturality_left_assoc, leftUnitor_tensor_hom]
  simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Category.assoc]
  rw [left_unitality_hom]

/-- A passage behind an empty first factor is the passage of the rest. -/
theorem passFirst_unit_comp (q : C × C) (a b : C) {X : C} (Y : (tensor C).obj q ⊗ b ⟶ X) :
    passFirst (𝟙_ (C × C)) q a b ≫ ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ Y) =
      (tensor C).map (λ_ q).hom ▷ (a ⊗ b) ≫ (α_ _ a b).inv ≫ (half q a).hom ▷ b ≫
        (α_ a _ b).hom ≫ a ◁ Y := by
  rw [← split_unit_comp, passFirst, Category.assoc, Category.assoc]
  congr 1
  calc _ = (tensor C).obj (𝟙_ (C × C)) ◁ ((α_ _ a b).inv ≫ (half q a).hom ▷ b ≫ (α_ a _ b).hom) ≫
        (η (tensor C) ⊗ₘ (a ◁ Y)) ≫ (λ_ _).hom := by
        congr 1
        simp only [tensorHom_def]
        monoidal
    _ = _ := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
          Category.assoc]

/-- A cap behind an empty first factor is a cap of the rest. -/
theorem capLast_unit_comp {k : C × C} (κ : (tensor C).obj k ⟶ 𝟙_ C) (b : C) :
    capLast (𝟙_ (C × C)) κ b ≫ η (tensor C) ▷ b ≫ (λ_ b).hom =
      (tensor C).map (λ_ k).hom ▷ b ≫ passCap κ b := by
  rw [← split_unit_comp, capLast, Category.assoc, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rfl

/-- A cap on the first factor acts on the word alone. -/
theorem capFirst_eq_whiskerRight {k : C × C} (κ : (tensor C).obj k ⟶ 𝟙_ C) (q : C × C) (a : C) :
    capFirst κ q a = (δ (tensor C) k q ≫ κ ▷ _ ≫ (λ_ _).hom) ▷ a := by
  rw [capFirst, split]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- A change of the rest commutes with a cap on the first factor. -/
theorem cap_comp_map {k q q' : C × C} (κ : (tensor C).obj k ⟶ 𝟙_ C) (g : q ⟶ q') :
    δ (tensor C) k q ≫ κ ▷ _ ≫ (λ_ _).hom ≫ (tensor C).map g =
      (tensor C).map (k ◁ g) ≫ δ (tensor C) k q' ≫ κ ▷ _ ≫ (λ_ _).hom := by
  rw [← δ_natural_right_assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]

/-- An open vertex without strands on its sides is the creation of the corner bundles, capped
before, between and behind the legs. -/
theorem openVertex_closedSides
    (n : 𝟙_ (C × C) ⟶ 𝟙_ (C × C) ⊗ (K₀ ⊗ (𝟙_ (C × C) ⊗ (K₁ ⊗ (𝟙_ (C × C) ⊗ K₂)))))
    (κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C) (κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C)
    (κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C) (a b : C) :
    openVertex n κ₀ κ₁ κ₂ a b ≫
        (η (tensor C) ⊗ₘ ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ (η (tensor C) ▷ b ≫ (λ_ b).hom))) ≫
          (λ_ (a ⊗ b)).hom =
      (((λ_ a).inv ≫
          ((ε (tensor C) ≫
            (tensor C).map (n ≫ (λ_ _).hom ≫ K₀ ◁ ((λ_ _).hom ≫ K₁ ◁ (λ_ K₂).hom)) ≫
            δ (tensor C) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom) ▷ a) ≫
          (half (K₁ ⊗ K₂) a).hom ≫ (a ◁ (δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom))) ▷ b) ≫
        (α_ a (K₂.1 ⊗ K₂.2) b).hom ≫ (a ◁ passCap κ₂ b) := by
  have h₁ : openVertex n κ₀ κ₁ κ₂ a b ≫
      (η (tensor C) ⊗ₘ ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ (η (tensor C) ▷ b ≫ (λ_ b).hom))) ≫
        (λ_ (a ⊗ b)).hom =
      create n (a ⊗ b) ≫ (tensor C).map (λ_ _).hom ▷ (a ⊗ b) ≫
        vertexBody κ₀ (𝟙_ (C × C)) κ₁ (𝟙_ (C × C)) κ₂ a b ≫
          ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ (η (tensor C) ▷ b ≫ (λ_ b).hom)) := by
    rw [openVertex, Category.assoc, Category.assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, split_unit_comp]
  rw [h₁, vertexBody, Category.assoc, Category.assoc]
  have h₂ : ((tensor C).obj (𝟙_ (C × C)) ⊗ a) ◁
        (capFirst κ₁ (𝟙_ (C × C) ⊗ K₂) b ≫ capLast (𝟙_ (C × C)) κ₂ b) ≫
      ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ (η (tensor C) ▷ b ≫ (λ_ b).hom)) =
      ((η (tensor C) ▷ a ≫ (λ_ a).hom) ⊗ₘ
        (((tensor C).map (K₁ ◁ (λ_ K₂).hom) ≫
          δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom) ▷ b ≫ passCap κ₂ b)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc,
      capLast_unit_comp, capFirst_eq_whiskerRight, ← comp_whiskerRight_assoc, Category.assoc,
      Category.assoc, cap_comp_map]
  rw [h₂, passFirst_unit_comp, capFirst_eq_whiskerRight, create]
  have h₃ : (half (K₁ ⊗ (𝟙_ (C × C) ⊗ K₂)) a).hom ≫
      a ◁ ((tensor C).map (K₁ ◁ (λ_ K₂).hom) ≫ δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom) =
      (tensor C).map (K₁ ◁ (λ_ K₂).hom) ▷ a ≫ (half (K₁ ⊗ K₂) a).hom ≫
        a ◁ (δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom) := by
    rw [whiskerLeft_comp, ← half_naturality_left_assoc]
  have h₄ : (ε (tensor C) ≫ (tensor C).map n ≫ (tensor C).map (λ_ _).hom) ≫
      (δ (tensor C) K₀ _ ≫ κ₀ ▷ _ ≫ (λ_ _).hom) ≫
        (tensor C).map (λ_ _).hom ≫ (tensor C).map (K₁ ◁ (λ_ K₂).hom) =
      ε (tensor C) ≫
        (tensor C).map (n ≫ (λ_ _).hom ≫ K₀ ◁ ((λ_ _).hom ≫ K₁ ◁ (λ_ K₂).hom)) ≫
        δ (tensor C) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom := by
    simp only [Category.assoc]
    rw [← Functor.map_comp, cap_comp_map]
    simp only [Functor.map_comp, Category.assoc]
  rw [← h₄]
  simp only [Category.assoc]
  calc _ = (λ_ (a ⊗ b)).inv ≫ (ε (tensor C) ≫ (tensor C).map n ≫ (tensor C).map (λ_ _).hom ≫
        (δ (tensor C) K₀ _ ≫ κ₀ ▷ _ ≫ (λ_ _).hom) ≫ (tensor C).map (λ_ _).hom) ▷ (a ⊗ b) ≫
        (α_ _ a b).inv ≫ ((half (K₁ ⊗ (𝟙_ (C × C) ⊗ K₂)) a).hom ≫
          a ◁ ((tensor C).map (K₁ ◁ (λ_ K₂).hom) ≫ δ (tensor C) K₁ K₂ ≫ κ₁ ▷ _ ≫
            (λ_ _).hom)) ▷ b ≫ (α_ a _ b).hom ≫ a ◁ passCap κ₂ b := by
        monoidal
    _ = _ := by
        rw [h₃]
        monoidal

end Braided

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- Killing at an open vertex without strands on its sides: closing both legs with the weights of
their dimensions projects the three corner bundles onto their vacuum summands times `D⁴`. -/
theorem sum_qdim_mul_closeLabel_openVertex (hB : B.IsNondegenerate) {K₀ K₁ K₂ : T.Obj × T.Obj}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ 𝟙_ (T.Obj × T.Obj) ⊗
      (K₀ ⊗ (𝟙_ (T.Obj × T.Obj) ⊗ (K₁ ⊗ (𝟙_ (T.Obj × T.Obj) ⊗ K₂)))))
    (κ₀ : K₀.1 ⊗ K₀.2 ⟶ 𝟙_ T.Obj) (κ₁ : K₁.1 ⊗ K₁.2 ⟶ 𝟙_ T.Obj)
    (κ₂ : K₂.1 ⊗ K₂.2 ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ a, ∑ b, ((T.qdim a : ℂ) * T.qdim b) • closeLabel a ((λ_ (simpleObj T a)).hom ≫
        closeLabel b (openVertex n κ₀ κ₁ κ₂ (simpleObj T a) (simpleObj T b) ≫
          (η (tensor T.Obj) ⊗ₘ ((η (tensor T.Obj) ▷ simpleObj T a ≫ (λ_ _).hom) ⊗ₘ
            (η (tensor T.Obj) ▷ simpleObj T b ≫ (λ_ _).hom))) ≫
              (λ_ (simpleObj T a ⊗ simpleObj T b)).hom) ≫ (λ_ (simpleObj T a)).inv) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)) •
        (ε (tensor T.Obj) ≫
          (tensor T.Obj).map ((n ≫ (λ_ _).hom ≫ K₀ ◁ ((λ_ _).hom ≫ K₁ ◁ (λ_ K₂).hom)) ≫
            (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)) ≫
            δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫
              δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  simp only [openVertex_closedSides]
  exact sum_qdim_mul_closeLabel_vertex B hB _ κ₀ κ₁ κ₂

/-- Killing at an open vertex as a quantum trace: the traces of the endomorphisms of the legs,
weighted by the dimensions, give `D⁴` times the corner bundles paired through their vacuum
summands. -/
theorem sum_qdim_mul_qtrace_openVertex (hB : B.IsNondegenerate) {K₀ K₁ K₂ : T.Obj × T.Obj}
    (n : 𝟙_ (T.Obj × T.Obj) ⟶ 𝟙_ (T.Obj × T.Obj) ⊗
      (K₀ ⊗ (𝟙_ (T.Obj × T.Obj) ⊗ (K₁ ⊗ (𝟙_ (T.Obj × T.Obj) ⊗ K₂)))))
    (κ₀ : K₀.1 ⊗ K₀.2 ⟶ 𝟙_ T.Obj) (κ₁ : K₁.1 ⊗ K₁.2 ⟶ 𝟙_ T.Obj)
    (κ₂ : K₂.1 ⊗ K₂.2 ⟶ 𝟙_ T.Obj) :
    letI := B.braidedCategory
    ∑ a, ∑ b, ((T.qdim a : ℂ) * T.qdim b) *
        qtrace (openVertex n κ₀ κ₁ κ₂ (simpleObj T a) (simpleObj T b) ≫
          (η (tensor T.Obj) ⊗ₘ ((η (tensor T.Obj) ▷ simpleObj T a ≫ (λ_ _).hom) ⊗ₘ
            (η (tensor T.Obj) ▷ simpleObj T b ≫ (λ_ _).hom))) ≫
              (λ_ (simpleObj T a ⊗ simpleObj T b)).hom) =
      (((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) * ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ)) *
        qtrace (ε (tensor T.Obj) ≫
          (tensor T.Obj).map ((n ≫ (λ_ _).hom ≫ K₀ ◁ ((λ_ _).hom ≫ K₁ ◁ (λ_ K₂).hom)) ≫
            (vacuumPair K₀ ⊗ₘ vacuumPair K₁ ⊗ₘ vacuumPair K₂)) ≫
            δ (tensor T.Obj) K₀ (K₁ ⊗ K₂) ≫ κ₀ ▷ _ ≫ (λ_ _).hom ≫
              δ (tensor T.Obj) K₁ K₂ ≫ κ₁ ▷ _ ≫ (λ_ _).hom ≫ κ₂) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  rw [← qtrace_smul, ← sum_qdim_mul_closeLabel_openVertex B hB n κ₀ κ₁ κ₂]
  simp only [qtrace_sum, qtrace_smul, qtrace_closeLabel]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  conv_rhs => rw [qtrace_comp_comm]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, qtrace_closeLabel]

end LatticeConjectures.Modular

/-
The relations of the dotted Temperley–Lieb category in a linear monoidal category.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLUniversal

/-!
# What the relations of the dotted Temperley–Lieb category say

The relations of the dotted Temperley–Lieb category are combinations of diagrams.  For an object of
a linear monoidal category that is its own dual, and an endomorphism of it, they say the three
relations of the source; that a dot slides along cups and caps follows.

* `FoamCat.DottedTL.forall_relation_iff`: the relations in a linear monoidal category.
-/

noncomputable section

open CategoryTheory MonoidalCategory PresentedBicategory

namespace FoamCat.DottedTL

universe u v

variable {k : Type} [CommRing k] {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D]
  [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] (V : D) [ExactPairing V V] (x : V ⟶ V)

/-- The relations are combinations of diagrams between their words. -/
theorem relation_mem_cells {w w' : List Unit} {ρ : PreCell k Unit DottedTLGen}
    (h : Relation k w w' ρ) : ρ ∈ cells k (fun (_ _ : Unit) => ()) (fun _ : DottedTLGen => ())
      source target () w w' := by
  cases h
  · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)
  · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (one_mem_cells _ _)
  · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact sub_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (Submodule.smul_mem _ _ (one_mem_cells _ _))
  · exact prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact sub_mem (sub_mem (add_mem (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩)
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl⟩))
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (prod_mem_cells ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- **The relations of the dotted Temperley–Lieb category.**  Let `V` be an object of a linear
monoidal category that is its own dual, and `x` an endomorphism of `V`.  The values of all relations
are zero exactly if a circle is `2`, two dots are zero, and the sum of the dots on two strands is
the sum of the dotted cap above the cup and of the cap above the dotted cup. -/
theorem forall_relation_iff :
    (∀ ⦃w w' : List Unit⦄ ⦃ρ : PreCell k Unit DottedTLGen⦄, Relation k w w' ρ →
      (model V x k).eval (𝟙_ D) w w' ρ = 0) ↔
    η_ V V ≫ ε_ V V = (2 : k) • 𝟙 (𝟙_ D) ∧ x ≫ x = 0 ∧
      x ▷ V + V ◁ x = x ▷ V ≫ ε_ V V ≫ η_ V V + ε_ V V ≫ η_ V V ≫ x ▷ V := by
  refine ⟨fun h => ?_, fun ⟨h2, hxx, hn⟩ w w' ρ hρ =>
    satisfiesRelations h2 hxx hn () w w' ρ hρ (relation_mem_cells hρ)⟩
  have d₀ := hasValue_dot (k := k) x (V := V)
  have d₁ : HasValue (k := k) V x 2 2 (FreeAlgebra.ι k (layer 1 .dot 0)) ((𝟙_ D ◁ x) ▷ V) :=
    hasValue_layer 1 0 .dot rfl rfl (heq_of_eq congr($(app_dot V x _) ▷ V))
  have c₀ := hasValue_cup (k := k) x (V := V) 0
  have e₀ := hasValue_cap (k := k) x (V := V) 0
  have h₁ (a) : diagram k [a] = FreeAlgebra.ι k a := mul_one _
  have h₂ (a b) : diagram k [a, b] = FreeAlgebra.ι k a * FreeAlgebra.ι k b := by simp [diagram]
  have h₃ (a b c) : diagram k [a, b, c] =
      FreeAlgebra.ι k a * (FreeAlgebra.ι k b * FreeAlgebra.ι k c) := by simp [diagram]
  have key {n m : ℕ} {ρ : PreCell k Unit DottedTLGen} {f} (hρ : Relation k (word n) (word m) ρ)
    (hf : HasValue V x n m ρ f) : f = 0 := hf.2.symm.trans (h hρ)
  have hx : x ▷ V ≫ ε_ V V = V ◁ x ≫ ε_ V V := by
    have h := sub_eq_zero.1 (key .dotCap (by rw [h₂, h₂]; exact ((d₀ 1).mul e₀).sub (d₁.mul e₀)))
    calc x ▷ V ≫ ε_ V V = (λ_ V).inv ▷ V ≫ (𝟙_ D ◁ x) ▷ V ≫ capAt V (𝟙_ D) := by
          simp only [capAt]; monoidal
      _ = (λ_ V).inv ▷ V ≫ (𝟙_ D ⊗ V) ◁ x ≫ capAt V (𝟙_ D) := congrArg (_ ≫ ·) h.symm
      _ = _ := by simp only [capAt]; monoidal
  refine ⟨?_, ?_, ?_⟩
  · have h := sub_eq_zero.1 (key .circle (by
      rw [h₂]
      exact (c₀.mul e₀).sub ((hasValue_one 0).smul 2)))
    refine Eq.trans ?_ h
    simp only [cupAt, capAt]
    monoidal
  · have h : 𝟙_ D ◁ x ≫ 𝟙_ D ◁ x = 0 := key .dotSq (by rw [h₂]; exact (d₀ 0).mul (d₀ 0))
    calc x ≫ x = (λ_ V).inv ≫ (𝟙_ D ◁ x ≫ 𝟙_ D ◁ x) ≫ (λ_ V).hom := by monoidal
      _ = _ := by rw [h]; simp
  · have h : (𝟙_ D ⊗ V) ◁ x + (𝟙_ D ◁ x) ▷ V - (𝟙_ D ⊗ V) ◁ x ≫ capAt V (𝟙_ D) ≫ cupAt V (𝟙_ D) -
        capAt V (𝟙_ D) ≫ cupAt V (𝟙_ D) ≫ (𝟙_ D ⊗ V) ◁ x = 0 := key .neck (by
      rw [h₁, h₁, h₃, h₃]
      exact (((d₀ 1).add d₁).sub ((d₀ 1).mul (e₀.mul c₀))).sub (e₀.mul (c₀.mul (d₀ 1))))
    rw [sub_sub, sub_eq_zero] at h
    calc x ▷ V + V ◁ x
      _ = (λ_ V).inv ▷ V ≫ ((𝟙_ D ⊗ V) ◁ x + (𝟙_ D ◁ x) ▷ V) ≫ (λ_ V).hom ▷ V := by
        rw [Preadditive.add_comp, Preadditive.comp_add, add_comm]
        congr 1 <;> monoidal
      _ = V ◁ x ≫ ε_ V V ≫ η_ V V + ε_ V V ≫ η_ V V ≫ V ◁ x := by
        rw [h, Preadditive.add_comp, Preadditive.comp_add]
        simp only [capAt, cupAt]
        congr 1 <;> monoidal
      _ = _ := by rw [← reassoc_of% hx, coevaluation_slide V x hx]

end FoamCat.DottedTL

end

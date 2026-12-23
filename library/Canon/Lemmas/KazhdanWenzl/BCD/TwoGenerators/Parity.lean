/-
Two one-box labellings of one braided category: parities and double braidings of the generators.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.InvertibleTwist
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.BoxParity
import Canon.Lemmas.TensorCat.FusionMultiplicity

/-!
# The generators of two one-box labellings

Let the simple objects of a semisimple braided tensor category be labelled under the one-box rule in
two ways.

* `TubaWenzl.odd_card_of_iso`: the object of one box of the second labelling is the object of a
  diagram with an odd number of boxes in the first one.
* `TubaWenzl.finrank_end_tensor_ne_one`: the product of a simple object with the object of one box
  is not simple, if the braiding of the simple object with itself has two eigenvalues with different
  squares.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory BraidedCategory TensorCat Module KazhdanWenzl

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  {S S' : Set YoungDiagram} {X Y : YoungDiagram → C}

variable (k) in
include k in
/-- If the object of one box of a second labelling is the object of a diagram in the first, this
diagram has an odd number of boxes. -/
theorem odd_card_of_iso (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S)
    (h' : IsBoxRuleLabelling S' Y) (hS' : IsConnectedBelow S') {lam : YoungDiagram} (hl : lam ∈ S)
    (e : Y oneBox ≅ X lam) : Odd lam.card := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := IsLocallyFinite.finite_hom
  have := h.2.2.2.1 oneBox h.2.1
  obtain ⟨γ, hγ⟩ := exists_parityGrading k h hS
  by_contra hodd
  have h1 : boxParity lam = 1 := by
    rw [boxParity, (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 hodd), ofAdd_zero]
  have h2 : ∀ n, γ.component 1 (lpow (Y oneBox) n) := fun n => by
    induction n with
    | zero => exact γ.unit_mem
    | succ n ih => exact mul_one (1 : Multiplicative (ZMod 2)) ▸
        γ.tensor_mem ih (γ.of_iso e.symm (h1 ▸ hγ lam hl))
  obtain ⟨n, ⟨r⟩⟩ := exists_retract_lpow k h' hS' (X oneBox) inferInstance
  exact Simple.not_isZero (X oneBox) (γ.isZero_of_mem_of_mem (by decide)
    (γ.of_retract r.i r.r r.retract (h2 n)) (hγ oneBox h.2.1))

/-- The product of a simple object with the object of one box is not simple, if the braiding of the
simple object with itself has two eigenvalues with different squares. -/
theorem finrank_end_tensor_ne_one (h : IsBoxRuleLabelling S X) (hS : IsConnectedBelow S) {y T E : C}
    [Simple y] {a b c : k} (he : HasEigenvalues y T E a b c) (hab : a ^ 2 ≠ b ^ 2) :
    finrank k (y ⊗ X oneBox ⟶ y ⊗ X oneBox) ≠ 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := IsLocallyFinite.finite_hom
  intro h1
  have := simple_of_finrank_end_eq_one k (y ⊗ X oneBox) h1
  obtain ⟨m, hm⟩ := endomorphism_simple_eq_smul_id k
    ((β_ y (X oneBox)).hom ≫ (β_ (X oneBox) y).hom)
  have h2 : ∀ n, ∃ m : k, (β_ y (lpow (X oneBox) n)).hom ≫ (β_ (lpow (X oneBox) n) y).hom =
      m • 𝟙 _ := fun n => by
    induction n with
    | zero => exact ⟨1, double_braiding_unit⟩
    | succ n ih => exact ⟨_, double_braiding_tensor ih.choose_spec hm.symm⟩
  obtain ⟨n, ⟨r⟩⟩ := exists_retract_lpow k h hS y inferInstance
  obtain ⟨m', hm'⟩ := h2 n
  have h3 : (β_ y y).hom ≫ (β_ y y).hom = m' • 𝟙 _ := by
    calc (β_ y y).hom ≫ (β_ y y).hom
        = y ◁ r.i ≫ ((β_ y (lpow (X oneBox) n)).hom ≫ (β_ (lpow (X oneBox) n) y).hom) ≫
            y ◁ r.r := by
          rw [Category.assoc, braiding_naturality_right_assoc, braiding_naturality_left_assoc,
            ← MonoidalCategory.whiskerLeft_comp, r.retract, MonoidalCategory.whiskerLeft_id,
            Category.comp_id]
      _ = m' • 𝟙 _ := by
          rw [hm']
          simp [← MonoidalCategory.whiskerLeft_comp]
  have h4 : ∀ {U : C} {d : k}, Nontrivial (U ⟶ y ⊗ y) ∧ rSymbol k y y U = d • LinearMap.id →
      d ^ 2 = m' := fun {U d} ⟨hn, hd⟩ => by
    obtain ⟨f, hf⟩ := exists_ne (0 : U ⟶ y ⊗ y)
    refine smul_left_injective k hf ?_
    have h5 : f ≫ (β_ y y).hom = d • f := by
      simpa [rSymbol] using LinearMap.congr_fun hd f
    calc d ^ 2 • f = f ≫ (β_ y y).hom ≫ (β_ y y).hom := by
          rw [← Category.assoc, h5, Linear.smul_comp, h5, smul_smul, sq]
      _ = m' • f := by rw [h3, Linear.comp_smul, Category.comp_id]
  exact hab ((h4 he.1).trans (h4 he.2.1).symm)

end TubaWenzl

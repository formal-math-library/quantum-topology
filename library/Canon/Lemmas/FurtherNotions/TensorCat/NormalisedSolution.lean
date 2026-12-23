import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitary

/-!
# Normalised solutions of the conjugate equations in C*-tensor categories

Let `C` be a C*-tensor category whose unit object has only the scalars as endomorphisms, with no
further finiteness. An object with the same property is called irreducible here.

* `FurtherNotions.NormalisedSolution.norm_eq_of_hom`: normalised solutions of the conjugate equations of
  isomorphic irreducible objects have the same squared norm.
* `FurtherNotions.NormalisedSolution.exists_one_le_norm`: it is a real number and at least `1`.
* `FurtherNotions.NormalisedSolution.comp_dagger_sum`: squared norms add in orthogonal sums.
* `FurtherNotions.NormalisedSolution.sum_eq_sum_of_isometries`: a sum of weights over the summands of an
  isometric decomposition into irreducible objects depends on the object alone.
-/

universe v u

namespace FurtherNotions.NormalisedSolution

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

section Category

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [IsCStarCategory C]

/-- For a morphism `f` out of an irreducible object `f ≫ f†` is a non-negative multiple of the
identity. -/
theorem exists_nonneg_comp_dagger {S Y : C} (hS : Function.Bijective (algebraMap ℂ (End S)))
    (f : S ⟶ Y) : ∃ r : ℝ, 0 ≤ r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S := by
  obtain ⟨g, hg⟩ := IsCStarCategory.cstarPositive (C := C) f
  obtain ⟨c, rfl⟩ := exists_smul_id_eq hS g
  refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
  rw [hg, dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
    Complex.mul_conj]

/-- For a non-zero morphism `f` between irreducible objects, `f ≫ f†` and `f† ≫ f` are the same
positive multiple of the identity. -/
theorem exists_pos_comp_dagger {S T : C} (hS : Function.Bijective (algebraMap ℂ (End S)))
    (hT : Function.Bijective (algebraMap ℂ (End T))) {f : S ⟶ T} (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ f ≫ dagger f = (r : ℂ) • 𝟙 S ∧ dagger f ≫ f = (r : ℂ) • 𝟙 T := by
  obtain ⟨r, hr, h⟩ := exists_nonneg_comp_dagger hS f
  obtain ⟨s, -, h'⟩ := exists_nonneg_comp_dagger hT (dagger f)
  rw [dagger_dagger] at h'
  have hrs : (r : ℂ) = s := by
    by_contra hne
    refine hf ((smul_eq_zero.1 (?_ : ((r : ℂ) - s) • f = 0)).resolve_left (sub_ne_zero.2 hne))
    have e := Category.assoc f (dagger f) f
    rw [h, h', Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at e
    rw [sub_smul, e, sub_self]
  refine ⟨r, hr.lt_of_ne' fun h0 => hf ?_, h, hrs ▸ h'⟩
  rw [← hrs, h0, Complex.ofReal_zero, zero_smul] at h'
  exact IsCStarCategory.eq_zero_of_dagger_comp_self C f h'

/-- A sum of weights over the summands of an isometric decomposition into irreducible objects
depends on the object alone, when isomorphic summands have equal weights. -/
theorem sum_eq_sum_of_isometries {X : C} {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ι → C}
    {T : κ → C} (hS : ∀ i, Function.Bijective (algebraMap ℂ (End (S i))))
    (hT : ∀ j, Function.Bijective (algebraMap ℂ (End (T j)))) (v : ∀ i, S i ⟶ X)
    (w : ∀ j, T j ⟶ X) (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (S i))
    (hw : ∀ j, w j ≫ dagger (w j) = 𝟙 (T j)) (hvs : ∑ i, dagger (v i) ≫ v i = 𝟙 X)
    (hws : ∑ j, dagger (w j) ≫ w j = 𝟙 X) (a : ι → ℂ) (b : κ → ℂ)
    (hab : ∀ i j (f : S i ⟶ T j), f ≠ 0 → a i = b j) : ∑ i, a i = ∑ j, b j := by
  have hf : ∀ i j, ∃ r : ℂ, (v i ≫ dagger (w j)) ≫ dagger (v i ≫ dagger (w j)) = r • 𝟙 (S i) ∧
      dagger (v i ≫ dagger (w j)) ≫ v i ≫ dagger (w j) = r • 𝟙 (T j) ∧ r * a i = r * b j := by
    intro i j
    by_cases h : v i ≫ dagger (w j) = 0
    · exact ⟨0, by simp [h], by simp [h], by simp⟩
    · obtain ⟨r, -, h1, h2⟩ := exists_pos_comp_dagger (hS i) (hT j) h
      exact ⟨r, h1, h2, by rw [hab i j _ h]⟩
  choose n h1 h2 h3 using hf
  have e1 : ∀ i, ∑ j, n i j = 1 := by
    intro i
    refine smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap (hS i)) ?_
    beta_reduce
    rw [Finset.sum_smul, one_smul]
    simp only [← h1, dagger_comp, dagger_dagger, Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, hws, Category.id_comp, hv]
  have e2 : ∀ j, ∑ i, n i j = 1 := by
    intro j
    refine smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap (hT j)) ?_
    beta_reduce
    rw [Finset.sum_smul, one_smul]
    simp only [← h2, dagger_comp, dagger_dagger, Category.assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc]
    rw [← Preadditive.sum_comp, hvs, Category.id_comp, hw]
  calc ∑ i, a i = ∑ i, ∑ j, n i j * a i :=
        Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, e1, one_mul]
    _ = ∑ j, ∑ i, n i j * b j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h3 i j
    _ = ∑ j, b j := Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, e2, one_mul]

end Category

section Tensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsCStarTensorCategory C]

/-- In a C*-tensor category the dagger commutes with whiskering on the left. -/
theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : dagger (X ◁ f) = X ◁ dagger f := by
  rw [← id_tensorHom, IsCStarTensorCategory.dagger_tensorHom, dagger_id, id_tensorHom]

/-- In a C*-tensor category the dagger commutes with whiskering on the right. -/
theorem dagger_whiskerRight {Y Z : C} (f : Y ⟶ Z) (X : C) : dagger (f ▷ X) = dagger f ▷ X := by
  rw [← tensorHom_id, IsCStarTensorCategory.dagger_tensorHom, dagger_id, tensorHom_id]

/-- Normalised solutions of the conjugate equations of isomorphic irreducible objects have the
same squared norm. -/
theorem norm_eq_of_hom (hone : 𝟙 (𝟙_ C) ≠ 0) {S S' T T' : C}
    (hS : Function.Bijective (algebraMap ℂ (End S)))
    (hS' : Function.Bijective (algebraMap ℂ (End S')))
    (hT : Function.Bijective (algebraMap ℂ (End T)))
    (hT' : Function.Bijective (algebraMap ℂ (End T'))) {e : S ⟶ S'} (he : e ≠ 0)
    (P : ExactPairing S T) (P' : ExactPairing S' T') {c c' : ℂ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = c • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = c • 𝟙 (𝟙_ C))
    (h1' : P'.coevaluation' ≫ dagger P'.coevaluation' = c' • 𝟙 (𝟙_ C))
    (h2' : dagger P'.evaluation' ≫ P'.evaluation' = c' • 𝟙 (𝟙_ C)) : c = c' := by
  have : MonoidalPreadditive C := IsCStarTensorCategory.monoidalPreadditive
  have : MonoidalLinear ℂ C := IsCStarTensorCategory.monoidalLinear
  let _ := P
  let _ := P'
  let u : T' ⟶ T := Pivotal.rightMate S T S' T' e
  have hu : u ≠ 0 := fun h => he ((Pivotal.rightMateEquiv S T S' T').injective
    (h.trans CenterInduction.rightMate_zero.symm))
  obtain ⟨r, hr, he1, he2⟩ := exists_pos_comp_dagger hS hS' he
  obtain ⟨s, hs, hu1, hu2⟩ := exists_pos_comp_dagger hT' hT hu
  have e1 : P'.coevaluation' ≫ S' ◁ u = P.coevaluation' ≫ e ▷ T :=
    Pivotal.coevaluation_rightMate S T S' T' e
  have e2 : u ▷ S ≫ P.evaluation' = T' ◁ e ≫ P'.evaluation' :=
    Pivotal.rightMate_evaluation S T S' T' e
  have k1 : (s : ℂ) * c' = r * c := by
    refine smul_id_injective ℂ hone ?_
    have l1 : (P'.coevaluation' ≫ S' ◁ u) ≫ dagger (P'.coevaluation' ≫ S' ◁ u) =
        ((s : ℂ) * c') • 𝟙 (𝟙_ C) := by
      rw [dagger_comp, dagger_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc, hu1,
        MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, h1', smul_smul]
    have l2 : (P.coevaluation' ≫ e ▷ T) ≫ dagger (P.coevaluation' ≫ e ▷ T) =
        ((r : ℂ) * c) • 𝟙 (𝟙_ C) := by
      rw [dagger_comp, dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, he1,
        MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, h1, smul_smul]
    beta_reduce
    rw [← l1, ← l2, e1]
  have k2 : (s : ℂ) * c = r * c' := by
    refine smul_id_injective ℂ hone ?_
    have l1 : dagger (u ▷ S ≫ P.evaluation') ≫ u ▷ S ≫ P.evaluation' =
        ((s : ℂ) * c) • 𝟙 (𝟙_ C) := by
      rw [dagger_comp, dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, hu2,
        MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, h2, smul_smul]
    have l2 : dagger (T' ◁ e ≫ P'.evaluation') ≫ T' ◁ e ≫ P'.evaluation' =
        ((r : ℂ) * c') • 𝟙 (𝟙_ C) := by
      rw [dagger_comp, dagger_whiskerLeft, Category.assoc, ← whiskerLeft_comp_assoc, he2,
        MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, h2', smul_smul]
    beta_reduce
    rw [← l1, ← l2, e2]
  have hrs : (r : ℂ) + s ≠ 0 := by exact_mod_cast (add_pos hr hs).ne'
  refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : ((r : ℂ) + s) * (c - c') = 0)).resolve_left hrs)
  linear_combination k2 - k1

/-- A normalised solution of the conjugate equations of an irreducible object has a squared norm
that is a real number and at least `1`. -/
theorem exists_one_le_norm {S T : C} (hS : Function.Bijective (algebraMap ℂ (End S)))
    (P : ExactPairing S T) {c : ℂ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = c • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = c • 𝟙 (𝟙_ C)) : ∃ r : ℝ, 1 ≤ r ∧ c = r := by
  have : MonoidalPreadditive C := IsCStarTensorCategory.monoidalPreadditive
  have : MonoidalLinear ℂ C := IsCStarTensorCategory.monoidalLinear
  have hl : dagger (λ_ S).inv = (λ_ S).hom := by
    rw [← IsCStarTensorCategory.dagger_leftUnitor, dagger_dagger]
  let a : S ⟶ (S ⊗ T) ⊗ S := (λ_ S).inv ≫ P.coevaluation' ▷ S
  let b : (S ⊗ T) ⊗ S ⟶ S := (α_ S T S).hom ≫ S ◁ P.evaluation' ≫ (ρ_ S).hom
  have hab : a ≫ b = 𝟙 S := by
    simp only [a, b, Category.assoc]
    rw [← Category.assoc (α_ S T S).hom, ← Category.assoc (P.coevaluation' ▷ S),
      P.evaluation_coevaluation']
    simp
  have haa : a ≫ dagger a = c • 𝟙 S := by
    simp only [a]
    rw [dagger_comp, dagger_whiskerRight, hl, Category.assoc, ← comp_whiskerRight_assoc, h1,
      MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Iso.inv_hom_id]
  have hbb : dagger b ≫ b = c • 𝟙 S := by
    simp only [b]
    rw [dagger_comp, dagger_comp, dagger_whiskerLeft, IsCStarTensorCategory.dagger_associator,
      IsCStarTensorCategory.dagger_rightUnitor, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, h2, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  have hba : dagger b ≫ dagger a = 𝟙 S := by rw [← dagger_comp, hab, dagger_id]
  obtain ⟨s, hs, hg⟩ := exists_nonneg_comp_dagger hS (a - dagger b)
  have h : (2 * c - 2) • 𝟙 S = (s : ℂ) • 𝟙 S := by
    rw [← hg, map_sub, dagger_dagger, Preadditive.sub_comp, Preadditive.comp_sub,
      Preadditive.comp_sub, haa, hab, hba, hbb]
    module
  have h' := smul_id_injective ℂ (id_ne_zero_of_bijective_algebraMap hS) h
  refine ⟨1 + s / 2, by linarith, ?_⟩
  push_cast
  linear_combination h' / 2

/-- The squared norm of an orthogonal sum of morphisms out of the unit object is the sum of the
squared norms. -/
theorem comp_dagger_sum {X Y : C} {ι : Type*} [Fintype ι] {S T : ι → C}
    (a : ∀ i, 𝟙_ C ⟶ S i ⊗ T i) (f : ∀ i, S i ⟶ X) (g : ∀ i, T i ⟶ Y) (c : ι → ℂ)
    (ha : ∀ i, a i ≫ dagger (a i) = c i • 𝟙 (𝟙_ C)) (hf : ∀ i, f i ≫ dagger (f i) = 𝟙 (S i))
    (hf0 : ∀ i j, i ≠ j → f i ≫ dagger (f j) = 0) (hg : ∀ i, g i ≫ dagger (g i) = 𝟙 (T i)) :
    (∑ i, a i ≫ (f i ⊗ₘ g i)) ≫ dagger (∑ i, a i ≫ (f i ⊗ₘ g i)) =
      (∑ i, c i) • 𝟙 (𝟙_ C) := by
  classical
  have : MonoidalPreadditive C := IsCStarTensorCategory.monoidalPreadditive
  rw [map_sum, Preadditive.sum_comp, Finset.sum_smul]
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [dagger_comp, IsCStarTensorCategory.dagger_tensorHom, Category.assoc,
      ← Category.assoc (f i ⊗ₘ g i), tensorHom_comp_tensorHom, hf, hg, id_tensorHom_id,
      Category.id_comp, ha]
  · intro j _ hj
    rw [dagger_comp, IsCStarTensorCategory.dagger_tensorHom, Category.assoc,
      ← Category.assoc (f i ⊗ₘ g i), tensorHom_comp_tensorHom, hf0 i j hj.symm,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Tensor

end FurtherNotions.NormalisedSolution

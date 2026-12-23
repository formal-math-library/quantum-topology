/-
Categories labelled by all Young diagrams are determined by the eigenvalues on marked summands.
-/
import Canon.Lemmas.StatementNotions.TubaWenzl.GenericClassified
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.PowerCategory

/-!
# Determination by the eigenvalues for the formal group `O(∞)`

* `FurtherNotions.sq_eq_sq_of_isFormalTriple`: two of the eigenvalues of a category labelled by all
  Young diagrams agree only in the exceptional case of Tuba and Wenzl.
* `FurtherNotions.determines_of_univ`: two categorifications of a ring labelled by all Young diagrams
  are braided equivalent if the braidings of the objects of one box have the same eigenvalues on
  matching summands of the tensor squares and, in the exceptional case, these objects have the same
  self-duality scalar.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TubaWenzl StatementNotions

namespace FurtherNotions

universe w v u

/-- Two of the three eigenvalues of `O(∞)` agree only if the first two have the same square. -/
theorem sq_eq_sq_of_isFormalTriple {q r γ : ℂ} (h : IsFormalTriple q r γ)
    (he : γ * q = -γ * q⁻¹ ∨ γ * q = γ * r⁻¹ ∨ -γ * q⁻¹ = γ * r⁻¹) :
    (γ * q) ^ 2 = (-γ * q⁻¹) ^ 2 := by
  obtain ⟨hq, -, hγ, rfl | rfl | hfin, hqr⟩ := h
  · simp
  · simp
  have hγ0 : γ ≠ 0 := by rcases hγ with rfl | rfl <;> simp
  obtain ⟨h, -⟩ | ⟨-, h⟩ := hqr
  · exact (hfin h).elim
  rcases he with he | he | he
  · refine (hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, ?_⟩)).elim
    have : q ^ 2 = -1 := by
      field_simp at he
      linear_combination he
    linear_combination (q ^ 2 - 1) * this
  · refine ((h (-1)).1 ?_).elim
    rw [zpow_neg_one, ← inv_inv r, mul_left_cancel₀ hγ0 he]
  · refine ((h 1).2 ?_).elim
    have : -q⁻¹ = r⁻¹ := mul_left_cancel₀ hγ0 (by linear_combination he)
    rw [zpow_one, ← inv_inv r, ← this, inv_neg, inv_inv]

variable {A : Type w} [Ring A] {B : Set A}

/-- **Marked summands for `O(∞)`.** Let a categorification be labelled by all Young diagrams, with
`X` at one box, and let `X'` match `X` in another one. If the braidings act by the same scalars on
matching summands of the squares of `X` and `X'`, then `X` has its self-duality scalar, and the two
are braided equivalent, provided that `X` and `X'` have the same self-duality scalar if the scalars
on the two summands other than the unit object have the same square. -/
theorem determines_of_univ (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B)
    {L : YoungDiagram → 𝒞.C} (hL : IsBoxRuleLabelling Set.univ L) {X : 𝒞.C} {X' : 𝒞'.C}
    [Simple X'] (e : L oneBox ≅ X)
    (hXX' : 𝒞.iso.1.symm (GrothendieckRing.mk X) = 𝒞'.iso.1.symm (GrothendieckRing.mk X'))
    (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ)
    (hs : Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
      IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z)))
    (hs' : Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
      IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z')))
    (hY : 𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y'))
    (hZ : 𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z'))
    (ha : rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id) (hb : rSymbol ℂ X X Y = b • LinearMap.id)
    (hc : rSymbol ℂ X X Z = c • LinearMap.id)
    (ha' : rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id)
    (hb' : rSymbol ℂ X' X' Y' = b • LinearMap.id)
    (hc' : rSymbol ℂ X' X' Z' = c • LinearMap.id) :
    (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
      (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
        ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
    ((b ^ 2 = c ^ 2 → ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X')) := by
  have := 𝒞.isTensor.toIsMultitensor
  have := 𝒞'.isTensor.toIsMultitensor
  have := hL.2.2.2.1 oneBox hL.2.1
  have : Simple X := Simple.of_iso e.symm
  obtain ⟨sY, sZ, dYZ, dY, dZ, ⟨d⟩⟩ := hs
  obtain ⟨sY', sZ', dYZ', dY', dZ', ⟨d'⟩⟩ := hs'
  have h := HasThreeSummandSquare.of_decomposition sY sZ dYZ dY dZ d
  have he := h.hasEigenvalues ℂ ha hb hc
  have he' := (HasThreeSummandSquare.of_decomposition sY' sZ' dYZ' dY' dZ' d').hasEigenvalues ℂ
    ha' hb' hc'
  refine ⟨h.exists_loop_of_zigzag ℂ he, fun hd => ?_⟩
  have key : ∀ {Y Z : 𝒞.C} {Y' Z' : 𝒞'.C} {b c : ℂ}, Nonempty (Y ≅ L twoRow) →
      Nonempty (Z ≅ L twoCol) →
      𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') →
      𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') →
      HasEigenvalues X Y Z b c a → HasEigenvalues X' Y' Z' b c a →
      (b ^ 2 = c ^ 2 → ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
      ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
        IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X') := by
    rintro Y Z Y' Z' b c ⟨i⟩ ⟨j⟩ hY hZ he he' hd
    have hm : HasMarks 𝒞 (𝒞.iso.1.symm (GrothendieckRing.mk X),
        𝒞.iso.1.symm (GrothendieckRing.mk Y), 𝒞.iso.1.symm (GrothendieckRing.mk Z)) X Y Z := by
      simp [HasMarks]
    have hL' : HasMarks 𝒞 (𝒞.iso.1.symm (GrothendieckRing.mk X),
        𝒞.iso.1.symm (GrothendieckRing.mk Y), 𝒞.iso.1.symm (GrothendieckRing.mk Z))
        (L oneBox) (L twoRow) (L twoCol) := by
      simp [HasMarks, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_eq_of_iso i,
        GrothendieckRing.mk_eq_of_iso j]
    refine generic_uniqueness (fun _ h => h.hasPowerCategory) hL hL' 𝒞 X Y Z 𝒞' X' Y' Z' b c a hm
      (by simp [HasMarks, hXX', hY, hZ]) he he' fun h => hd ?_
    obtain ⟨q, r, γ, ht, ht'⟩ := generic_parameters hL hL' 𝒞 X Y Z hm
    obtain ⟨rfl, rfl, rfl⟩ := he.unique ht'
    exact sq_eq_sq_of_isFormalTriple ht h
  rcases h.summands_eq_labels ℂ hL (Set.mem_univ _) (Set.mem_univ _) e with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact key hi hj hY hZ he he' hd
  · exact key hj hi hZ hY ⟨he.2.1, he.1, he.2.2⟩ ⟨he'.2.1, he'.1, he'.2.2⟩ fun h => hd h.symm

end FurtherNotions

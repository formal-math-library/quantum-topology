/-
The marked classes of the representation rings of the orthogonal and symplectic groups, at the
diagrams of one and of two boxes.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxSquare
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Reductive
import Canon.Lemmas.PolynomialRep.ExteriorSquare
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The marks of a classical ring

In a labelled category in which the braiding of the one-box object with itself acts by `1`, `-1`
and `c = ±1` on the diagrams `[2]`, `[1, 1]` and the unit, the part of the square on which the
braiding is `-1` is `[1, 1]`, and also the unit if `c = -1`.

* `TubaWenzl.IsBoxRuleLabelling.mk_antisymmetric`: the class of that part.
* `TubaWenzl.marks_polynomial`: so the polynomial representations, labelled with these
  eigenvalues and the vector representation at one box, have at the diagrams of one and two boxes
  the marked classes of the classification, for either sign.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsTensor k C] [IsSemisimple C]
  {S : Set YoungDiagram} {Y : YoungDiagram → C}

namespace IsBoxRuleLabelling

/-- If the braiding of the one-box object acts by `1`, `-1`, `c` on `[2]`, `[1, 1]`, `𝟙`, a
summand of the square cut out by half the difference of the identity and the braiding has the
class of `[1, 1]` if `c = 1`, and of `[1, 1]` and the unit if `c = -1`. -/
theorem mk_antisymmetric (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    {c : k} (h2 : (2 : k) ≠ 0) {V E : C} (e : Y oneBox ≅ V)
    (heig : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) 1 (-1) c)
    (i : E ⟶ V ⊗ V) (p : V ⊗ V ⟶ E) (hip : i ≫ p = 𝟙 E)
    (hpi : (2 : k) • (p ≫ i) = 𝟙 _ - (β_ V V).hom) :
    GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk (Y twoCol) - 1 =
        (GrothendieckRing.mk (Y twoRow) : GrothendieckRing C) ∧
      (c = 1 → (GrothendieckRing.mk E : GrothendieckRing C) = GrothendieckRing.mk (Y twoCol)) ∧
      (c = -1 → (GrothendieckRing.mk E : GrothendieckRing C) =
        GrothendieckRing.mk (Y twoCol) + 1) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hsq := h.hasThreeSummandSquare k h₂ h₁₁
  refine ⟨?_, ?_⟩
  · rw [← GrothendieckRing.mk_eq_of_iso e, ← GrothendieckRing.mk_tensor, hsq.mk_sq]
    abel
  obtain ⟨sA, rA, sB, rB, s, r, hA, hB, hU, hAB, hAU, hBA, hBU, hUA, hUB, hsum⟩ :=
    hsq.exists_retracts k
  have heig' : ∀ {T : C} {a : k}, rSymbol k (Y oneBox) (Y oneBox) T = a • LinearMap.id →
      ∀ t : T ⟶ Y oneBox ⊗ Y oneBox,
        t ≫ (e.hom ⊗ₘ e.hom) ≫ (β_ V V).hom = a • (t ≫ (e.hom ⊗ₘ e.hom)) := fun {T a} ha t => by
    rw [BraidedCategory.braiding_naturality, ← Category.assoc,
      show t ≫ (β_ (Y oneBox) (Y oneBox)).hom = a • t by
        simpa [rSymbol] using LinearMap.congr_fun ha t, Linear.smul_comp]
  have hπ : ∀ {T : C} {a d : k}, rSymbol k (Y oneBox) (Y oneBox) T = a • LinearMap.id →
      1 - a = 2 * d → ∀ t : T ⟶ Y oneBox ⊗ Y oneBox,
        t ≫ (e.hom ⊗ₘ e.hom) ≫ p ≫ i = d • (t ≫ (e.hom ⊗ₘ e.hom)) := fun {T a d} ha had t => by
    refine smul_right_injective _ h2 ?_
    dsimp only
    rw [show (2 : k) • (t ≫ (e.hom ⊗ₘ e.hom) ≫ p ≫ i) =
        t ≫ (e.hom ⊗ₘ e.hom) ≫ ((2 : k) • (p ≫ i)) by simp, hpi, Preadditive.comp_sub,
      Preadditive.comp_sub, Category.comp_id, heig' ha, smul_smul, ← had, sub_smul, one_smul]
  obtain ⟨⟨-, hA'⟩, ⟨-, hB'⟩, -, hU'⟩ := heig
  set fA := sA ≫ (e.hom ⊗ₘ e.hom) with hfA
  set fB := sB ≫ (e.hom ⊗ₘ e.hom) with hfB
  set fU := s ≫ (e.hom ⊗ₘ e.hom) with hfU
  set gA := (e.inv ⊗ₘ e.inv) ≫ rA with hgA
  set gB := (e.inv ⊗ₘ e.inv) ≫ rB with hgB
  set gU := (e.inv ⊗ₘ e.inv) ≫ r with hgU
  have hee : ∀ {T T' : C} (t : T ⟶ Y oneBox ⊗ Y oneBox) (u : Y oneBox ⊗ Y oneBox ⟶ T'),
      (t ≫ (e.hom ⊗ₘ e.hom)) ≫ (e.inv ⊗ₘ e.inv) ≫ u = t ≫ u := fun t u => by simp
  have hone : gA ≫ fA + gB ≫ fB + gU ≫ fU = 𝟙 (V ⊗ V) := by
    simp only [hgA, hgB, hgU, hfA, hfB, hfU, Category.assoc]
    rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← Category.assoc rA,
      ← Category.assoc rB, ← Category.assoc r, ← Preadditive.add_comp, ← Preadditive.add_comp,
      hsum, Category.id_comp]
    simp
  have pA : fA ≫ p ≫ i = 0 := by
    simpa [hfA] using hπ hA' (by ring : (1 : k) - 1 = 2 * 0) sA
  have pB : fB ≫ p ≫ i = fB := by
    simpa [hfB] using hπ hB' (by ring : (1 : k) - -1 = 2 * 1) sB
  have fpA : fA ≫ p = 0 := by
    have := congrArg (· ≫ p) pA
    simpa [hip] using this
  constructor <;> intro hc <;> subst hc
  · have pU : fU ≫ p ≫ i = 0 := by
      simpa [hfU] using hπ hU' (by ring : (1 : k) - 1 = 2 * 0) s
    have fpU : fU ≫ p = 0 := by
      have := congrArg (· ≫ p) pU
      simpa [hip] using this
    refine GrothendieckRing.mk_eq_of_iso ⟨i ≫ gB, fB ≫ p, ?_, ?_⟩
    · calc (i ≫ gB) ≫ fB ≫ p = i ≫ (gA ≫ fA + gB ≫ fB + gU ≫ fU) ≫ p := by
            simp [fpA, fpU]
        _ = 𝟙 E := by rw [hone, Category.id_comp, hip]
    · rw [Category.assoc, ← Category.assoc p i, ← Category.assoc fB, pB, hfB, hgB, hee, hB]
  · have pU : fU ≫ p ≫ i = fU := by
      simpa [hfU] using hπ hU' (by ring : (1 : k) - -1 = 2 * 1) s
    let F : Fin 2 → C := ![Y twoCol, 𝟙_ C]
    let to' : ∀ j, E ⟶ F j := Fin.cons (i ≫ gB) (Fin.cons (i ≫ gU) finZeroElim)
    let of' : ∀ j, F j ⟶ E := Fin.cons (fB ≫ p) (Fin.cons (fU ≫ p) finZeroElim)
    have hEF : ∀ j l, of' j ≫ to' l = biproduct.ι F j ≫ biproduct.π F l := by
      have k₁ : (fB ≫ p) ≫ i ≫ gB = 𝟙 _ := by
        rw [Category.assoc, ← Category.assoc p i, ← Category.assoc fB, pB, hfB, hgB, hee, hB]
      have k₂ : (fU ≫ p) ≫ i ≫ gU = 𝟙 _ := by
        rw [Category.assoc, ← Category.assoc p i, ← Category.assoc fU, pU, hfU, hgU, hee, hU]
      have k₃ : (fB ≫ p) ≫ i ≫ gU = 0 := by
        rw [Category.assoc, ← Category.assoc p i, ← Category.assoc fB, pB, hfB, hgU, hee, hBU]
      have k₄ : (fU ≫ p) ≫ i ≫ gB = 0 := by
        rw [Category.assoc, ← Category.assoc p i, ← Category.assoc fU, pU, hfU, hgB, hee, hUB]
      intro j l
      fin_cases j <;> fin_cases l
      · exact k₁.trans (biproduct.ι_π_self F 0).symm
      · exact k₃.trans (biproduct.ι_π_ne F (j := 0) (j' := 1) (by decide)).symm
      · exact k₄.trans (biproduct.ι_π_ne F (j := 1) (j' := 0) (by decide)).symm
      · exact k₂.trans (biproduct.ι_π_self F 1).symm
    have iso : E ≅ ⨁ F :=
      { hom := biproduct.lift to'
        inv := biproduct.desc of'
        hom_inv_id := by
          rw [biproduct.lift_desc, Fin.sum_univ_two]
          change (i ≫ gB) ≫ fB ≫ p + (i ≫ gU) ≫ fU ≫ p = 𝟙 E
          calc _ = i ≫ (gA ≫ fA + gB ≫ fB + gU ≫ fU) ≫ p := by simp [fpA]
            _ = 𝟙 E := by rw [hone, Category.id_comp, hip]
        inv_hom_id := by
          refine biproduct.hom_ext' _ _ fun j => biproduct.hom_ext _ _ fun l => ?_
          simp [hEF] }
    rw [GrothendieckRing.mk_eq_of_iso iso]
    change (GrothendieckRing.mk (biproduct.bicone F).pt : GrothendieckRing C) = _
    rw [GrothendieckRing.mk_eq_sum_of_bicone _ (biproduct.isBilimit _), Fin.sum_univ_two,
      ← GrothendieckRing.mk_unit]
    rfl

end IsBoxRuleLabelling

section PolynomialRep

variable {G : Type} [Group G] {n : Type} [Fintype n] [DecidableEq n] {ι : G →* Matrix n n ℂ}

/-- The polynomial representations, labelled with the vector representation at one box so that
the flip acts by `1`, `-1`, `c` at `[2]`, `[1, 1]`, `∅`, have at the diagrams of one and of two
boxes the marked classes of the orthogonal (`c = 1`) and of the symplectic (`c = -1`) ring. -/
theorem marks_polynomial
    [IsTensor ℂ (FDRep.IsPolynomial ι).FullSubcategory]
    [IsSemisimple (FDRep.IsPolynomial ι).FullSubcategory] {S : Set YoungDiagram}
    {Y : YoungDiagram → (FDRep.IsPolynomial ι).FullSubcategory}
    (h : IsBoxRuleLabelling S Y) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (e : Y oneBox ≅ polyVector ι) {c : ℂ}
    (heig : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) 1 (-1) c) :
    let V := polyVector ι
    let E : (FDRep.IsPolynomial ι).FullSubcategory :=
      ⟨(FDRep.vector ι).exteriorPower 2, (FDRep.isPolynomial_vector ι).exteriorPower 2⟩
    (c = 1 →
      GrothendieckRing.mk V = GrothendieckRing.mk (Y oneBox) ∧
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E - 1 =
          GrothendieckRing.mk (Y twoRow) ∧
        GrothendieckRing.mk E = GrothendieckRing.mk (Y twoCol)) ∧
    (c = -1 →
      GrothendieckRing.mk V = GrothendieckRing.mk (Y oneBox) ∧
        GrothendieckRing.mk V * GrothendieckRing.mk V - GrothendieckRing.mk E =
          GrothendieckRing.mk (Y twoRow) ∧
        GrothendieckRing.mk E - 1 = GrothendieckRing.mk (Y twoCol)) := by
  intro V E
  obtain ⟨i, p, hip, hpi⟩ :=
    FDRep.exists_exteriorSquare_splitting (two_ne_zero (α := ℂ)) (FDRep.vector ι)
  obtain ⟨hrow, hone, hneg⟩ := h.mk_antisymmetric h₂ h₁₁ (two_ne_zero (α := ℂ)) e heig
    (E := E) (ObjectProperty.homMk i) (ObjectProperty.homMk p) (ObjectProperty.hom_ext _ hip)
    (ObjectProperty.hom_ext _ hpi)
  have he : GrothendieckRing.mk V = GrothendieckRing.mk (Y oneBox) :=
    (GrothendieckRing.mk_eq_of_iso e).symm
  refine ⟨fun hc => ⟨he, ?_, hone hc⟩, fun hc => ⟨he, ?_, ?_⟩⟩
  · rw [hone hc]; exact hrow
  · rw [hneg hc, ← hrow]; abel
  · rw [hneg hc]; abel

end PolynomialRep

end TubaWenzl

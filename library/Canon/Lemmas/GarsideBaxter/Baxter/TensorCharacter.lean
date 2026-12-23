import Canon.Lemmas.GarsideBaxter.Baxter.LCharacterRing
import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensionalWeights
import Canon.Lemmas.GarsideBaxter.Baxter.TensorList
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.QChar.GrothendieckMul

/-!
# The q-character of a finite tensor product

The formal sums of ℓ-weights are a commutative monoid under their product. Finite tensor products
exist in category `O`, and `χ_q` sends them to products in this monoid, in whatever order.

## Main statements

* `GarsideBaxter.Baxter.lCharacterCommMonoid`
* `GarsideBaxter.Baxter.exists_isTensorProduct_categoryO`
* `GarsideBaxter.Baxter.qCharacter_eq_prod`
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open GarsideBaxter.Borel (lClass lCharacterMul lCharacterGroup)

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

omit [Fintype I] [DecidableEq I] in
/-- The trivial ℓ-weight is rational. -/
theorem isRationalLWeight_one : IsRationalLWeight (1 : I → PowerSeries ℂ) := fun _ =>
  ⟨by simp, 1, 1, by simp, by simp⟩

/-- The commutative monoid of formal sums of ℓ-weights, under their product. -/
@[reducible]
noncomputable def lCharacterCommMonoid (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    CommMonoid (lCharacterGroup C q) where
  mul x y := ⟨lCharacterMul x.1 y.1, lCharacterMul_mem hC hq x.2 y.2⟩
  mul_assoc x y z := Subtype.ext (lCharacterMul_assoc hC hq x.2 y.2 z.2)
  one := ⟨lClass 1, lClass_mem isRationalLWeight_one⟩
  one_mul x := Subtype.ext (lClass_one_mul x.1)
  mul_one x := Subtype.ext ((lCharacterMul_comm _ _).trans (lClass_one_mul x.1))
  mul_comm x y := Subtype.ext (lCharacterMul_comm x.1 y.1)

variable (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hfin hind hq

/-- An empty tensor product is the one-dimensional module `[1]`. -/
theorem isSimpleOfLWeight_one_of_isTensorProduct {M : Fin 0 → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} (hT : QuantumAffine.Borel.IsTensorProduct C q M T) :
    Module.finrank ℂ T = 1 ∧ IsSimpleOfLWeight C q T (constantLWeight 1) := by
  simpa using isSimpleOfLWeight_constant_tensor hfin hind hq (ω := fun _ => 1)
    (fun r => r.elim0) (fun r => r.elim0) hT

/-- **Finite tensor products exist in category `O`.** -/
theorem exists_isTensorProduct_categoryO (n : ℕ) (M : Fin n → ModuleCat.{0} (borel C q))
    (hM : ∀ r, IsCategoryO C q (M r)) :
    ∃ T, QuantumAffine.Borel.IsTensorProduct C q M T ∧ IsCategoryO C q T := by
  refine exists_isTensorProduct_of_binary _ (fun M => ?_) (fun A B hA hB => ?_) n M hM
  · obtain ⟨T, hT, -⟩ := Borel.exists_isTensorProduct_zero M
    obtain ⟨h1, hsimple⟩ := isSimpleOfLWeight_one_of_isTensorProduct hfin hind hq hT
    exact ⟨T, hT, isCategoryO_of_finrank_eq_one h1 (weightSpace_ne_bot_of_constant hsimple)⟩
  · obtain ⟨T, hT⟩ := Borel.exists_tensorProduct hfin hind hq ![A, B]
    exact ⟨T, hT, QChar.isCategoryO_tensorProduct hfin hq hA hB hT⟩

/-- A tensor product of objects of category `O` is an object. -/
theorem isCategoryO_tensor {n : ℕ} {M : Fin n → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} (hM : ∀ r, IsCategoryO C q (M r))
    (hT : QuantumAffine.Borel.IsTensorProduct C q M T) : IsCategoryO C q T := by
  obtain ⟨T', hT', hO⟩ := exists_isTensorProduct_categoryO hfin hind hq n M hM
  obtain ⟨e⟩ := nonempty_equiv_of_isTensorProduct hT hT'
  exact QChar.isCategoryO_of_equiv hO e.symm

/-- **`χ_q` of a finite tensor product is the product**, in the monoid of formal sums. -/
theorem qCharacter_eq_prod
    (f : ModuleCat.{0} (borel C q) → lCharacterGroup C q)
    (l : List (ModuleCat.{0} (borel C q)))
    (hl : ∀ M ∈ l, IsCategoryO C q M ∧ (f M).1 = Borel.qCharacter C q M)
    {T : ModuleCat.{0} (borel C q)} (hT : QuantumAffine.Borel.IsTensorProduct C q l.get T) :
    letI := lCharacterCommMonoid hfin hq
    Borel.qCharacter C q T = ((l.map f).prod).1 := by
  classical
  let := lCharacterCommMonoid hfin hq
  set g : ModuleCat.{0} (borel C q) → lCharacterGroup C q := fun V =>
    if h : IsCategoryO C q V then ⟨_, QChar.qCharacter_mem hfin hind hq h⟩ else 1
  have hO : ∀ r, IsCategoryO C q (l.get r) := fun r => (hl _ (List.get_mem l r)).1
  have hg : ∀ {A B : ModuleCat.{0} (borel C q)}, Nonempty (A ≃ₗ[borel C q] B) → g A = g B := by
    rintro A B ⟨e⟩
    by_cases hA : IsCategoryO C q A
    · have hB : IsCategoryO C q B :=
        QChar.isCategoryO_of_injective hA (f := e.symm.toLinearMap) e.symm.injective
      simp only [g, dif_pos hA, dif_pos hB]
      exact Subtype.ext (QChar.qCharacter_congr hfin hind hq hB e)
    · have hB : ¬ IsCategoryO C q B := fun hB =>
        hA (QChar.isCategoryO_of_injective hB (f := e.toLinearMap) e.injective)
      simp only [g, dif_neg hA, dif_neg hB]
  have hg0 : ∀ (M : Fin 0 → ModuleCat.{0} (borel C q)) (T : ModuleCat.{0} (borel C q)),
      QuantumAffine.Borel.IsTensorProduct C q M T → g T = 1 := by
    intro M T hT
    obtain ⟨h1, hsimple⟩ := isSimpleOfLWeight_one_of_isTensorProduct hfin hind hq hT
    have hTO := isCategoryO_of_finrank_eq_one h1 (weightSpace_ne_bot_of_constant hsimple)
    simp only [g, dif_pos hTO]
    refine Subtype.ext ((qCharacter_of_finrank_eq_one h1 hsimple.2).trans (congrArg lClass ?_))
    funext i
    simp [constantLWeight]
  have hg2 : ∀ A B T : ModuleCat.{0} (borel C q), IsCategoryO C q A → IsCategoryO C q B →
      QuantumAffine.Borel.IsTensorProduct C q ![A, B] T → g T = g A * g B := by
    intro A B T hA hB hT
    have hTO := QChar.isCategoryO_tensorProduct hfin hq hA hB hT
    simp only [g, dif_pos hA, dif_pos hB, dif_pos hTO]
    exact Subtype.ext (QChar.qCharacter_of_isTensorProduct hfin hind hq hA hB hT)
  have hfg : ∀ M ∈ l, g M = f M := fun M hM => by
    obtain ⟨hMO, hf⟩ := hl M hM
    simp only [g, dif_pos hMO]
    exact Subtype.ext hf.symm
  have hTO := isCategoryO_tensor hfin hind hq hO hT
  have key := eq_prod_of_isTensorProduct (IsCategoryO C q ·) g hg
    (fun M => exists_isTensorProduct_categoryO hfin hind hq 0 M fun r => r.elim0) hg0
    (fun A B hA hB => exists_isTensorProduct_categoryO hfin hind hq 2 ![A, B]
      fun r => by fin_cases r <;> assumption) hg2 _ l.get T hO hT
  rw [← List.map_congr_left hfg,
    show Borel.qCharacter C q T = (g T).1 by simp only [g, dif_pos hTO], key, ← List.prod_ofFn]
  change _ = ((List.map g l).prod).1
  rw [show List.map g l = List.map g (List.ofFn l.get) by rw [List.ofFn_get], List.map_ofFn]
  rfl

end GarsideBaxter.Baxter

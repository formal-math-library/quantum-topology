import Canon.Lemmas.FurtherTheory.AGS.FactorProduct
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.PatternMap

/-!
# The algebra of a gluing pattern is the ordered product of its factors

## Main results

* `FurtherNotions.ModuliAlgebra.eq_orderedMap`: a multiplicative map out of a tensor power is the
  ordered product of its restrictions to the factors.
* `FurtherNotions.ModuliAlgebra.orderedMap_factorIncl`: the ordered product of the factors of the
  algebra of a gluing pattern is the identity.
-/

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace FurtherNotions.ModuliAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A multiplicative map out of a tensor power is the ordered product of its restrictions. -/
theorem eq_orderedMap {E B : C} [MonObj B] {u : 𝟙_ C ⟶ E} {p : E ⊗ E ⟶ E}
    (hη : u ▷ E ≫ p = (λ_ E).hom) (hη' : E ◁ u ≫ p = (ρ_ E).hom)
    (hμ : p ▷ E ≫ p = (α_ E E E).hom ≫ E ◁ p ≫ p) (c : ℕ → ℕ → (E ⊗ E ⟶ E ⊗ E)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing u p u p (c i j)) →
      (∀ i j l, i < j → j < l → l < k → GluingPattern.IsBraided (c i j) (c i l) (c j l)) →
      ∀ f : GluingPattern.tensorPow E k ⟶ B, GluingPattern.tensorPowUnit u k ≫ f = η[B] →
        GluingPattern.tensorPowMul (fun _ => p) c k ≫ f = (f ⊗ₘ f) ≫ μ[B] →
        ∀ y : ℕ → (E ⟶ B), (∀ i : Fin k, y i = AGS.factorIncl u k i ≫ f) → f = orderedMap y k
  | 0, _, _, f, h, _, _, _ => (Category.id_comp f).symm.trans h
  | k + 1, hc, hb, f, h, hm, y, hy => by
    obtain ⟨f', h', hm', hi, hf⟩ := FurtherTheory.AGS.exists_hom_init hη hη' hμ c k hc hb f h hm
    have e := eq_orderedMap hη hη' hμ c k (fun i j hij hj => hc i j hij (by omega))
      (fun i j l hij hjl hl => hb i j l hij hjl (by omega)) f' h' hm' y
      fun i => (hy i.castSucc).trans (hi i).symm
    rw [hf, orderedMap, ← e, ← hy (Fin.last k)]
    rfl

variable [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The ordered product of the factors of the algebra of a gluing pattern is the identity. -/
theorem orderedMap_factorIncl {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C)
    {y : ℕ → (F.X ⟶ (GluingPattern.algebra P F).X)}
    (hy : ∀ i : Fin n, y i = AGS.factorIncl F.one n i) :
    orderedMap y n = 𝟙 (GluingPattern.algebra P F).X := by
  refine (eq_orderedMap F.one_mul F.mul_one F.mul_assoc
    (P.crossing F.linkedCrossing F.nestedCrossing) n
    (fun i j hij hj => GluingPattern.isPassing_crossing F P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    (fun i j l hij hjl hl => GluingPattern.isBraided_crossing F P (i := ⟨i, by omega⟩)
      (j := ⟨j, by omega⟩) (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne])
      (by simp [Fin.ext_iff, (hij.trans hjl).ne]) (by simp [Fin.ext_iff, hjl.ne]))
    (𝟙 (GluingPattern.algebra P F).X) (Category.comp_id _) ?_ y
    fun i => (hy i).trans (Category.comp_id _).symm).symm
  exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans
    (congrArg (· ≫ μ[(GluingPattern.algebra P F).X]) (id_tensorHom_id _ _).symm))

end FurtherNotions.ModuliAlgebra

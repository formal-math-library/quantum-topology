/-
The Jucys–Murphy elements of a power tower away from `q = ±1`.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.JucysMurphy
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence

/-!
# The Jucys–Murphy elements and the monodromy

In a power tower of an object `X` of a braided category `1 + η jm n` is a multiple of the
monodromy of the `n`-th power of `X` with `X`, which is natural. So `jm n` commutes with all
endomorphisms of the `n`-th power when `η ≠ 0`, without any hypothesis of generation.

* `TubaWenzl.Tower.IsPowerTower.exists_jmUnit_eq`: the multiple.
* `TubaWenzl.Tower.IsPowerTower.commute_jm_incl`: the commutation.
-/

open CategoryTheory MonoidalCategory BraidedCategory KazhdanWenzl

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

omit [Preadditive C] [Linear k C] in
/-- The monodromy with one more strand. -/
theorem monodromy_tensor (Z X : C) :
    (β_ (Z ⊗ X) X).hom ≫ (β_ X (Z ⊗ X)).hom =
      lastTwo (β_ X X).hom Z ≫ ((β_ Z X).hom ≫ (β_ X Z).hom) ▷ X ≫ lastTwo (β_ X X).hom Z := by
  simp [lastTwo, braiding_tensor_left_hom, braiding_tensor_right_hom]

namespace Tower.IsPowerTower

variable [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {P : Param k}
  {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : k}

/-- `1 + η jm n` is a multiple of the monodromy. -/
theorem exists_jmUnit_eq (hT : T.IsPowerTower p γ) : ∀ n, ∃ c : k,
    (T.jmUnit n : End (lpow X (n + 1))) =
      c • ((β_ (lpow X n) X).hom ≫ (β_ X (lpow X n)).hom)
  | 0 => ⟨1, by
      simp only [jmUnit, Units.val_one, one_smul, braiding_tensorUnit_left,
        braiding_tensorUnit_right, End.one_def]
      simp⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := exists_jmUnit_eq hT n
    refine ⟨γ⁻¹ * c * γ⁻¹, ?_⟩
    rw [T.coe_jmUnit_succ, hc, hT.incl_eq, hT.g_eq, MonoidalLinear.smul_whiskerRight]
    simp only [End.mul_def, Linear.comp_smul, Linear.smul_comp, smul_smul]
    exact congrArg _ (monodromy_tensor _ _).symm

/-- **Away from `q = ±1` the Jucys–Murphy element commutes with the level below.** -/
theorem commute_jm_incl (hT : T.IsPowerTower p γ) (hη : P.eta ≠ 0) (n : ℕ)
    (a : End (lpow X n)) : Commute (T.jm n) (T.incl n a) := by
  obtain ⟨c, hc⟩ := hT.exists_jmUnit_eq n
  have hL : Commute (T.jmUnit n : End (lpow X (n + 1))) (T.incl n a) := by
    rw [Commute, SemiconjBy, hc, hT.incl_eq]
    simp only [End.mul_def, Linear.comp_smul, Linear.smul_comp, Category.assoc]
    rw [← braiding_naturality_right, ← braiding_naturality_left_assoc]
  rw [T.coe_jmUnit] at hL
  have h := hL.sub_left (Commute.one_left (T.incl n a))
  rw [add_sub_cancel_left] at h
  have h2 := h.smul_left P.eta⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hη, one_smul] at h2

end Tower.IsPowerTower

end TubaWenzl

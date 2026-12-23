/-
Two towers with the same parameters close their strands in the same way.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Closing

/-!
# Closing strands in two towers at once

Two power towers with the same parameters are images of one algebra of Birman, Wenzl and Murakami.
Caps and cups around an element of this algebra give the image of one element in both of them.

* `TubaWenzl.Tower.exists_cond_genHom`: the same for the conditional expectations.
* `TubaWenzl.Tower.IsPowerTower.exists_cups_genHom_caps`: caps and cups on the last strands.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl

namespace TubaWenzl.Tower

universe w v u v' u'

section Cond

variable {k : Type w} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A) {A' : ℕ → Type v'} [∀ n, Ring (A' n)]
  [∀ n, Algebra k (A' n)] (T' : Tower P A')

/-- The conditional expectations of two towers with the same parameters agree on the generators. -/
theorem exists_cond_genHom (n : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) (n + 1)) :
    ∃ z : BWMAlgebra k P.r P.d (-P.eta) n, T.cond n (T.genHom (n + 1) x) = T.genHom n z ∧
      T'.cond n (T'.genHom (n + 1) x) = T'.genHom n z := by
  rcases n with _ | n
  · obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl x
    refine ⟨P.d • algebraMap k _ c, ?_, ?_⟩ <;>
    rw [AlgHom.commutes, map_smul, AlgHom.commutes, ← AlgHom.commutes (incl _ 0), cond_incl]
  induction x using BWMAlgebra.induction_last with
  | hone u v =>
    refine ⟨P.d • (u * v), ?_, ?_⟩ <;>
    rw [← map_mul, genHom_incl, cond_incl, map_smul]
  | hg u v =>
    refine ⟨(P.r : k) • (u * v), ?_, ?_⟩ <;>
    rw [map_mul (genHom _ (n + 2)), map_mul (genHom _ (n + 2)), genHom_incl, genHom_incl,
      genHom_gLast, mul_assoc, cond_mul_left, cond_mul_right, cond_g, smul_one_mul, mul_smul_comm,
      ← map_mul, map_smul]
  | he u v =>
    refine ⟨u * v, ?_, ?_⟩ <;>
    rw [map_mul (genHom _ (n + 2)), map_mul (genHom _ (n + 2)), genHom_incl, genHom_incl,
      genHom_eLast, mul_assoc, cond_mul_left, cond_mul_right, cond_e, one_mul, ← map_mul]
  | hadd x y hx hy =>
    obtain ⟨z, h, h'⟩ := hx
    obtain ⟨z₁, h₁, h₁'⟩ := hy
    exact ⟨z + z₁, by rw [map_add, map_add, h, h₁, map_add],
      by rw [map_add, map_add, h', h₁', map_add]⟩
  | hsmul c x hx =>
    obtain ⟨z, h, h'⟩ := hx
    exact ⟨c • z, by rw [map_smul, map_smul, h, map_smul], by rw [map_smul, map_smul, h', map_smul]⟩

end Cond

section Power

variable {k : Type w} [Field k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X : C} {p : ExactPairing X X}
  {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] {V : O} {p' : ExactPairing V V}
  {T' : Tower P fun n => End (lpow V n)}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A square morphism is a multiple of the expectation of the cup over a cap around it. -/
theorem IsPowerTower.smul_eq_cond (hT : T.IsPowerTower p γ) (n : ℕ) (x : End (lpow X (n + 2))) :
    (γ ^ 2 * P.d) • (lastCup p n ≫ x ≫ lastCap p n : End (lpow X n)) =
      T.cond n (T.cond (n + 1) (T.e n * x * T.e n)) := by
  have h : T.e n * x * T.e n =
      γ ^ 2 • (T.e n * T.incl (n + 1) (T.incl n (lastCup p n ≫ x ≫ lastCap p n))) := by
    rw [hT.incl_eq, hT.incl_eq, hT.e_eq_lastCap_comp_lastCup]
    simp only [End.mul_def, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
    rw [← Category.assoc (_ ▷ X ▷ X), ← lastCap_comp]
    simp only [Category.assoc]
  rw [h, map_smul, map_smul, cond_mul_right, cond_e, one_mul, cond_incl, smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive O] [MonoidalLinear k O] in
/-- The last strands of two power towers with the same parameters close in the same way. -/
theorem exists_lastCup_genHom_lastCap (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hγ : γ ≠ 0) (n : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) (n + 2)) :
    ∃ z : BWMAlgebra k P.r P.d (-P.eta) n,
      lastCup p n ≫ T.genHom (n + 2) x ≫ lastCap p n = T.genHom n z ∧
        lastCup p' n ≫ T'.genHom (n + 2) x ≫ lastCap p' n = T'.genHom n z := by
  have hne : γ ^ 2 * P.d ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) P.d_ne
  let e := BWMAlgebra.eLast P.r P.d (-P.eta) n
  obtain ⟨y, h, h'⟩ := exists_cond_genHom T T' (n + 1) (e * x * e)
  obtain ⟨z, hz, hz'⟩ := exists_cond_genHom T T' n y
  refine ⟨(γ ^ 2 * P.d)⁻¹ • z, ?_, ?_⟩
  · rw [map_smul, ← hz, ← h, map_mul (T.genHom (n + 2)), map_mul (T.genHom (n + 2)),
      T.genHom_eLast, ← hT.smul_eq_cond, inv_smul_smul₀ hne]
  · rw [map_smul, ← hz', ← h', map_mul (T'.genHom (n + 2)), map_mul (T'.genHom (n + 2)),
      T'.genHom_eLast, ← hT'.smul_eq_cond, inv_smul_smul₀ hne]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive O] [MonoidalLinear k O] in
/-- The same for any number of caps and cups. -/
theorem exists_cups_genHom_caps (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hγ : γ ≠ 0) {L n : ℕ} {c : lpow X L ⟶ lpow X n} {d : lpow X n ⟶ lpow X L}
    (hc : IsCaps p L n c) (hd : IsCups p L n d) {c' : lpow V L ⟶ lpow V n}
    {d' : lpow V n ⟶ lpow V L} (hc' : IsCaps p' L n c') (hd' : IsCups p' L n d')
    (x : BWMAlgebra k P.r P.d (-P.eta) L) :
    ∃ z : BWMAlgebra k P.r P.d (-P.eta) n, d ≫ T.genHom L x ≫ c = T.genHom n z ∧
      d' ≫ T'.genHom L x ≫ c' = T'.genHom n z := by
  induction hc with
  | refl n =>
    rw [hd.eq (.refl n), hc'.eq (.refl n), hd'.eq (.refl n)]
    exact ⟨x, by simp, by simp⟩
  | @step L n c hc ih =>
    cases hd with
    | refl _ => have := hc.le; omega
    | @step _ _ d hd =>
      cases hc' with
      | refl _ => have := hc.le; omega
      | @step _ _ c' hc' =>
        cases hd' with
        | refl _ => have := hc.le; omega
        | @step _ _ d' hd' =>
          obtain ⟨y, h, h'⟩ := exists_lastCup_genHom_lastCap hT hT' hγ L x
          obtain ⟨z, hz, hz'⟩ := ih hd hc' hd' y
          refine ⟨z, ?_, ?_⟩
          · rw [← hz, ← h]
            simp only [Category.assoc]
          · rw [← hz', ← h']
            simp only [Category.assoc]

end Power

end TubaWenzl.Tower

/-
The Temperley–Lieb case: a generated tower with r = -q³.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowChainOfQuotient
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleSpan

/-!
# A generated power tower with `r = -q ^ 3`

For `r = -q ^ 3` and `d = -(q ^ 2 + q⁻¹ ^ 2)` the combination `g - q - q⁻¹ e` has zero trace
against every word of two strands, so it is zero in a generated tower whose trace kills no right
ideal.

* `TubaWenzl.Tower.IsPowerTower.braiding_eq_bracket`: the braiding is then `q + q⁻¹ e`.
* `TubaWenzl.Tower.IsPowerTower.isScalarTop`: lower powers leave scalars on every power.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- A cup over a cap on neighbouring strands factors through two strands fewer. -/
theorem exists_place_cupcap_factor (p : ExactPairing X X) : ∀ (n : ℕ) (i : Fin (n + 1)),
    ∃ (a : BraidRep.tensorPow X (n + 2) ⟶ BraidRep.tensorPow X n)
      (b : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X (n + 2)),
      BraidRep.place X (p.evaluation' ≫ p.coevaluation') (n + 1) i = a ≫ b := by
  intro n
  induction n with
  | zero =>
    intro i
    rw [Fin.eq_zero i]
    refine ⟨(α_ X X _).inv ≫ p.evaluation' ▷ _ ≫ (λ_ _).hom,
      (λ_ _).inv ≫ p.coevaluation' ▷ _ ≫ (α_ X X _).hom, ?_⟩
    simp [BraidRep.place_zero, BraidRep.onFirstTwo]
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      refine ⟨(α_ X X _).inv ≫ p.evaluation' ▷ _ ≫ (λ_ _).hom,
        (λ_ _).inv ≫ p.coevaluation' ▷ _ ≫ (α_ X X _).hom, ?_⟩
      simp [BraidRep.place_zero, BraidRep.onFirstTwo, comp_whiskerRight]
    | succ j =>
      obtain ⟨a, b, h⟩ := ih j
      refine ⟨X ◁ a, X ◁ b, ?_⟩
      rw [BraidRep.place_succ, h, whiskerLeft_comp]
      rfl

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {P : Param k} {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X}

namespace Tower.IsPowerTower

/-- **The bracket.** With `r = -q ^ 3` the crossing of a generated nondegenerate power tower is
`q + q⁻¹ e`. -/
theorem braiding_eq_bracket (hT : T.IsPowerTower p 1)
    (hnd : ∀ x : End (lpow X 2), (∀ y, T.trace 2 (x * y) = 0) → x = 0)
    (hgen : Function.Surjective (T.genHom 2)) (hr : (P.r : k) = -(P.q : k) ^ 3)
    (hd : P.d = -((P.q : k) ^ 2 + (P.q : k)⁻¹ ^ 2)) :
    (β_ X X).hom =
      (P.q : k) • 𝟙 (X ⊗ X) + (P.q : k)⁻¹ • (p.evaluation' ≫ p.coevaluation') := by
  have hq : (P.q : k) ≠ 0 := P.q.ne_zero
  set x : End (lpow X 2) := (T.g 0 : End (lpow X 2)) - (P.q : k) • 1 - (P.q : k)⁻¹ • T.e 0 with hx
  have hri : (P.r : k)⁻¹ = -((P.q : k)⁻¹ ^ 3) := by rw [hr, inv_neg, inv_pow]
  have hgg : (T.g 0 : End (lpow X 2)) * T.g 0 =
      1 + P.eta • (T.g 0 : End (lpow X 2)) - (P.eta * (P.r : k)⁻¹) • T.e 0 := by
    have h := congrArg ((T.g 0 : End (lpow X 2)) * ·) (T.skein 0)
    simp only [mul_sub, mul_smul_comm, mul_one, T.g_mul_e, smul_sub, smul_smul,
      Units.mul_inv] at h
    rw [eq_add_of_sub_eq h]
    abel
  have hc1 : T.cond 1 1 = P.d • (1 : End (lpow X 1)) := by
    rw [show (1 : End (lpow X 2)) = T.incl 1 1 from (map_one _).symm, T.cond_incl]
  have h1 : T.cond 1 x = 0 := by
    simp only [hx, map_sub, map_smul, T.cond_g, T.cond_e, hc1, smul_smul]
    rw [← sub_smul, ← sub_smul]
    refine (congrArg (· • (1 : End (lpow X 1))) (?_ : _ = (0 : k))).trans (zero_smul k _)
    rw [hr, hd]
    field_simp
    ring
  have h2 : T.cond 1 (x * T.g 0) = 0 := by
    simp only [hx, sub_mul, smul_mul_assoc, one_mul, T.e_mul_g, hgg, smul_smul, map_sub, map_add,
      map_smul, T.cond_g, T.cond_e, hc1]
    simp only [← sub_smul, ← add_smul]
    refine (congrArg (· • (1 : End (lpow X 1))) (?_ : _ = (0 : k))).trans (zero_smul k _)
    rw [Param.eta, hri, hr, hd]
    field_simp
    ring
  have h3 : T.cond 1 (x * T.e 0) = 0 := by
    simp only [hx, sub_mul, smul_mul_assoc, one_mul, T.g_mul_e, T.e_mul_e, smul_smul, map_sub,
      map_smul, T.cond_e]
    rw [← sub_smul, ← sub_smul]
    refine (congrArg (· • (1 : End (lpow X 1))) (?_ : _ = (0 : k))).trans (zero_smul k _)
    rw [hri, hd]
    field_simp
    ring
  have hx0 : x = 0 := hnd x fun y => by
    change T.trace 1 (T.cond 1 (x * y)) = 0
    obtain ⟨z, rfl⟩ := hgen y
    induction z using BWMAlgebra.induction_last with
    | hone u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, mul_one, h1,
        map_zero, smul_zero]
    | hg u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, genHom_gLast, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, h2, map_zero, smul_zero]
    | he u v =>
      obtain ⟨a, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl u
      obtain ⟨b, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) le_rfl v
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, genHom_eLast, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, h3, map_zero, smul_zero]
    | hadd a b ha hb => rw [map_add, mul_add, map_add, map_add, ha, hb, add_zero]
    | hsmul a b hb => rw [map_smul, mul_smul_comm, map_smul, map_smul, hb, smul_zero]
  refine lastTwo_tensorUnit_injective ?_
  have hg := hT.g_eq 0
  rw [inv_one, one_smul] at hg
  have he := hT.e_eq 0
  rw [one_pow, one_smul] at he
  rw [← lastTwoAlgHom_apply k (C := C), ← lastTwoAlgHom_apply k (C := C)]
  erw [map_add, map_smul, map_smul, map_one]
  rw [lastTwoAlgHom_apply, lastTwoAlgHom_apply]
  change lastTwo _ (lpow X 0) = _ • (1 : End (lpow X 2)) + _ • lastTwo _ (lpow X 0)
  rw [← hg, ← he]
  rw [hx, sub_eq_zero, sub_eq_iff_eq_add] at hx0
  rw [hx0, add_comm]

/-- **Lower powers leave scalars.** -/
theorem isScalarTop (hT : T.IsPowerTower p 1) (hgen : ∀ n, Function.Surjective (T.genHom n))
    (hbr : (β_ X X).hom =
      (P.q : k) • 𝟙 (X ⊗ X) + (P.q : k)⁻¹ • (p.evaluation' ≫ p.coevaluation')) :
    IsScalarTop k X := by
  intro n f
  obtain ⟨x, rfl⟩ := toTensorPow_surjective f
  obtain ⟨y, rfl⟩ := hgen n x
  let Good : End (lpow X n) → Prop := fun x => ∃ c : k, ∀ (W : C) (ι : W ⟶ BraidRep.tensorPow X n),
    (∀ m < n, ∀ g : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m, ι ≫ g = 0) →
      ι ≫ toTensorPow x = c • ι
  have hlin : ∀ (s : k) (a : End (lpow X n)), toTensorPow (s • a : lpow X n ⟶ lpow X n) =
      s • toTensorPow (a : lpow X n ⟶ lpow X n) := fun s a => by
    unfold toTensorPow
    erw [Linear.smul_comp, Linear.comp_smul]
  have hone : Good 1 := ⟨1, fun W ι _ => by
    change ι ≫ toTensorPow (𝟙 (lpow X n)) = _
    rw [toTensorPow_id, Category.comp_id, one_smul]⟩
  have hadd : ∀ a b, Good a → Good b → Good (a + b) := fun a b ⟨c, hc⟩ ⟨c', hc'⟩ =>
    ⟨c + c', fun W ι hι => by
      rw [show toTensorPow (a + b : lpow X n ⟶ lpow X n) = toTensorPow a + toTensorPow b by
        unfold toTensorPow
        erw [Preadditive.add_comp, Preadditive.comp_add],
        Preadditive.comp_add, hc W ι hι, hc' W ι hι, add_smul]⟩
  have hsmul : ∀ (s : k) a, Good a → Good (s • a) := fun s a ⟨c, hc⟩ =>
    ⟨s * c, fun W ι hι => by rw [hlin, Linear.comp_smul, hc W ι hι, smul_smul]⟩
  have hmul : ∀ a b, Good a → Good b → Good (a * b) := fun a b ⟨c, hc⟩ ⟨c', hc'⟩ =>
    ⟨c' * c, fun W ι hι => by
      change ι ≫ toTensorPow ((b : lpow X n ⟶ lpow X n) ≫ a) = _
      rw [toTensorPow_comp, ← Category.assoc, hc' W ι hι, Linear.smul_comp, hc W ι hι, smul_smul]⟩
  have hgens : ∀ i : Fin (n - 1), Good (T.gAt n i : End (lpow X n)) ∧ Good (T.eAt n i) := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by have := i.2; omega⟩
    have hi : (i : ℕ) + 2 ≤ m + 2 := by have := i.2; omega
    have he : Good (ePlace (p.evaluation' ≫ p.coevaluation') (m + 2) i) := by
      refine ⟨0, fun W ι hι => ?_⟩
      rw [show toTensorPow (ePlace (p.evaluation' ≫ p.coevaluation') (m + 2)
          (⟨i, by omega⟩ : Fin (m + 1))) = _ from toTensorPow_ePlace _ (m + 1) ⟨i, by omega⟩]
      obtain ⟨a, b, h⟩ := exists_place_cupcap_factor p m ⟨i, by omega⟩
      rw [h, ← Category.assoc, hι m (by omega) a, zero_comp, zero_smul]
    refine ⟨?_, by rw [hT.eAt_eq hi, one_pow, one_smul]; exact he⟩
    rw [hT.gAt_eq hi, inv_one, one_smul, hbr, ← ePlaceAlgHom_apply k X hi]
    erw [map_add, map_smul, map_smul, map_one]
    rw [ePlaceAlgHom_apply]
    exact hadd _ _ (hsmul _ _ hone) (hsmul _ _ he)
  show Good (T.genHom n y)
  induction y using BWMAlgebra.induction with
  | halg s =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact hsmul s _ hone
  | hg i => exact (T.genHom_g n i).symm ▸ (hgens i).1
  | hginv i =>
    rw [BWMAlgebra.g_inv_eq]
    simp only [map_sub, map_smul, map_one, T.genHom_g, T.genHom_e]
    rw [sub_eq_add_neg, ← neg_smul, sub_eq_add_neg (T.eAt n _) 1, ← neg_one_smul k (1 : End (lpow X n))]
    exact hadd _ _ (hgens i).1 (hsmul _ _ (hadd _ _ (hgens i).2 (hsmul _ _ hone)))
  | he i => exact (T.genHom_e n i).symm ▸ (hgens i).2
  | hadd a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | hmul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb

end Tower.IsPowerTower

end TubaWenzl

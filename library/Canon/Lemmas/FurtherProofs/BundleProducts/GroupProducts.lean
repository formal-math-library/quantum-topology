/-
Products of several groups over a scheme.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Products of several groups

Finitely many groups over a scheme have a product, and a product of several groups is the product of
the first and of a product of the others.

## Main results

* `ClassicalLanglands.Bun.exists_tail`: the product of all groups but the first.
* `ClassicalLanglands.Bun.isAffineHom_of_isLimit`: products of affine groups are affine.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}}

/-- A product of several objects from that of all but one. -/
theorem nonempty_isLimit_cases {r : ℕ} {H : Fin (r + 1) → Over B} {P : Over B}
    {p : ∀ i : Fin r, P ⟶ H i.succ} (hp : IsLimit (Fan.mk P p)) :
    Nonempty (IsLimit (Fan.mk (H 0 ⊗ P)
      (Fin.cases (fst _ _) fun i ↦ snd _ _ ≫ p i : ∀ i, H 0 ⊗ P ⟶ H i))) := by
  refine ⟨Fan.IsLimit.mk _
    (fun s ↦ lift (s.proj 0) (hp.lift (Fan.mk s.pt fun i ↦ s.proj i.succ))) ?_ ?_⟩
  · intro s
    refine Fin.cases (lift_fst _ _) fun i ↦ ?_
    exact (lift_snd_assoc _ _ _).trans (hp.fac _ ⟨i⟩)
  · intro s m hm
    refine CartesianMonoidalCategory.hom_ext _ _ ((hm 0).trans (lift_fst _ _).symm) ?_
    refine Eq.trans ?_ (lift_snd _ _).symm
    refine Fan.IsLimit.hom_ext hp _ _ fun i ↦ ?_
    exact ((Category.assoc _ _ _).trans (hm i.succ)).trans
      (hp.fac (Fan.mk s.pt fun i ↦ s.proj i.succ) ⟨i⟩).symm

/-- The empty product. -/
theorem nonempty_isLimit_zero (H : Fin 0 → Over B) :
    Nonempty (IsLimit (Fan.mk (𝟙_ (Over B)) fun i ↦ i.elim0 : Fan H)) :=
  ⟨Fan.IsLimit.mk _ (fun _ ↦ toUnit _) (fun _ i ↦ i.elim0) fun _ _ _ ↦ toUnit_unique _ _⟩

/-- Finitely many groups have a product. -/
theorem exists_groupProduct {r : ℕ} (H : Fin r → Over B) [∀ i, GrpObj (H i)] :
    ∃ (P : Over B) (_ : GrpObj P) (p : ∀ i, P ⟶ H i) (_ : ∀ i, IsMonHom (p i)),
      Nonempty (IsLimit (Fan.mk P p)) := by
  induction r with
  | zero => exact ⟨_, inferInstance, _, fun i ↦ i.elim0, nonempty_isLimit_zero H⟩
  | succ r ih =>
    obtain ⟨P, _, p, _, ⟨hp⟩⟩ := ih fun i ↦ H i.succ
    exact ⟨_, inferInstance, _, Fin.cases (inferInstanceAs (IsMonHom (fst (H 0) P)))
      fun i ↦ inferInstanceAs (IsMonHom (snd (H 0) P ≫ p i)), nonempty_isLimit_cases hp⟩

/-- The structure map of a product of schemes over `B` has every property stable under composition
and base change that those of the factors have. -/
theorem hom_of_isLimit {P : MorphismProperty Scheme.{u}} [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] (h₀ : P (𝟙 B)) {r : ℕ} {G : Over B} {H : Fin r → Over B}
    {p : ∀ i, G ⟶ H i} (hp : IsLimit (Fan.mk G p)) (h : ∀ i, P (H i).hom) : P G.hom := by
  suffices ∃ (G' : Over B) (p' : ∀ i, G' ⟶ H i), Nonempty (IsLimit (Fan.mk G' p')) ∧ P G'.hom by
    obtain ⟨G', p', ⟨hp'⟩, h'⟩ := this
    let e : G ≅ G' := hp.conePointUniqueUpToIso hp'
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget B).map e.hom))
    rw [← Over.w e.hom]
    exact (P.cancel_left_of_respectsIso _ _).2 h'
  clear hp p G
  induction r with
  | zero => exact ⟨_, _, nonempty_isLimit_zero H, h₀⟩
  | succ r ih =>
    obtain ⟨G', p', ⟨hp'⟩, h'⟩ := ih fun i ↦ h i.succ
    exact ⟨_, _, nonempty_isLimit_cases hp', P.comp_mem _ _ (P.pullback_fst _ _ h') (h 0)⟩

/-- A product of affine, flat and finitely presented schemes over `B` is one. -/
theorem isAffineHom_of_isLimit {r : ℕ} {G : Over B} {H : Fin r → Over B} {p : ∀ i, G ⟶ H i}
    (hp : IsLimit (Fan.mk G p)) [∀ i, IsAffineHom (H i).hom] [∀ i, Flat (H i).hom]
    [∀ i, LocallyOfFinitePresentation (H i).hom] :
    IsAffineHom G.hom ∧ Flat G.hom ∧ LocallyOfFinitePresentation G.hom :=
  have : MorphismProperty.IsStableUnderComposition @IsAffineHom :=
    (inferInstance : MorphismProperty.IsMultiplicative @IsAffineHom).toIsStableUnderComposition
  ⟨hom_of_isLimit (P := @IsAffineHom) inferInstance hp inferInstance,
    hom_of_isLimit (P := @Flat) inferInstance hp inferInstance,
    hom_of_isLimit (P := @LocallyOfFinitePresentation) inferInstance hp inferInstance⟩

/-- **A product of several groups** is the product of the first and of a product of the others. -/
theorem exists_tail {r : ℕ} {G : Over B} [GrpObj G] {H : Fin (r + 1) → Over B} [∀ i, GrpObj (H i)]
    (p : ∀ i, G ⟶ H i) [∀ i, IsMonHom (p i)] (hp : IsLimit (Fan.mk G p)) :
    ∃ (G' : Over B) (_ : GrpObj G') (q : G ⟶ G') (_ : IsMonHom q) (p' : ∀ i : Fin r, G' ⟶ H i.succ)
      (_ : ∀ i, IsMonHom (p' i)), Nonempty (IsLimit (Fan.mk G' p')) ∧ (∀ i, q ≫ p' i = p i.succ) ∧
        IsIso (lift (p 0) q) := by
  obtain ⟨G', _, p', _, ⟨hG'⟩⟩ := exists_groupProduct fun i : Fin r ↦ H i.succ
  let q : G ⟶ G' := hG'.lift (Fan.mk G fun i ↦ p i.succ)
  have hq (i : Fin r) : q ≫ p' i = p i.succ := hG'.fac (Fan.mk G fun i ↦ p i.succ) ⟨i⟩
  have hq' : IsMonHom q :=
    { one_hom := Fan.IsLimit.hom_ext hG' _ _ fun i ↦ by
        change (_ ≫ q) ≫ p' i = _ ≫ p' i
        rw [Category.assoc, hq, IsMonHom.one_hom, IsMonHom.one_hom]
      mul_hom := Fan.IsLimit.hom_ext hG' _ _ fun i ↦ by
        change (_ ≫ q) ≫ p' i = (_ ≫ _) ≫ p' i
        rw [Category.assoc, hq, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
          ← Category.assoc, tensorHom_comp_tensorHom, hq] }
  let f (i : Fin (r + 1)) : H 0 ⊗ G' ⟶ H i := Fin.cases (fst _ _) (fun i ↦ snd _ _ ≫ p' i) i
  let s : H 0 ⊗ G' ⟶ G := Fan.IsLimit.lift hp f
  have hs (i : Fin (r + 1)) : s ≫ p i = f i := Fan.IsLimit.fac hp f i
  refine ⟨G', inferInstance, q, hq', p', inferInstance, ⟨hG'⟩, hq, s,
    Fan.IsLimit.hom_ext hp _ _ fun i ↦ ?_, ?_⟩
  · change (lift (p 0) q ≫ s) ≫ p i = 𝟙 _ ≫ p i
    rw [Category.assoc, hs, Category.id_comp]
    cases i using Fin.cases with
    | zero => exact lift_fst _ _
    | succ i => exact (lift_snd_assoc _ _ _).trans (hq i)
  · have h (i : Fin r) : (s ≫ q) ≫ p' i = snd _ _ ≫ p' i := by
      rw [Category.assoc, hq, hs]
      rfl
    rw [comp_lift, hs, Fan.IsLimit.hom_ext hG' _ _ h]
    exact lift_fst_snd

end ClassicalLanglands.Bun

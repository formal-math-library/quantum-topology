/-
Crossings that agree on three strands.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Symmetric.Outside

/-!
# Crossings that agree on three strands

Let `X ⊗ X` be the sum of the unit object and of two simple objects `A` and `B` with different
eigenvalues of the braiding.

* `TubaWenzl.Tower.comp_g_two`: crossings that agree on three strands agree on four.
* `TubaWenzl.Tower.IsPowerTower.exists_comp_ne`: the two crossings of three strands differ on a
  morphism from a simple object other than `X` to the third power of `X`, if the multiplicities are
  those of an orthogonal group. Otherwise all crossings of four strands would agree outside of
  `X ⊗ X`, while they have different eigenvalues on the constituents of `A ⊗ B`.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe w v u

namespace TubaWenzl.Tower

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {P : Param k}
  (T : Tower P fun n => End (lpow X n))

/-- If the first two crossings agree on all morphisms from an object to the fourth power, the last
two do so as well. -/
theorem comp_g_two {Z : C}
    (h : ∀ f : Z ⟶ lpow X 4, f ≫ (T.incl 3 (T.incl 2 (T.g 0)) : End (lpow X 4)) =
      f ≫ (T.incl 3 (T.g 1) : End (lpow X 4))) (f : Z ⟶ lpow X 4) :
    f ≫ (T.g 2 : End (lpow X 4)) = f ≫ (T.incl 3 (T.g 1) : End (lpow X 4)) := by
  set a₁ : End (lpow X 4) := T.incl 3 (T.g 1)
  set a₂ : End (lpow X 4) := (T.g 2).val
  set b₁ : End (lpow X 4) := T.incl 3 (T.g 1)⁻¹.val
  set b₂ : End (lpow X 4) := (T.g 2)⁻¹.val
  have comp (f : Z ⟶ lpow X 4) (a b : End (lpow X 4)) : (f ≫ a) ≫ b = f ≫ (b * a : End _) :=
    Category.assoc ..
  have h1 (f : Z ⟶ lpow X 4) : (f ≫ a₁) ≫ a₂ = (f ≫ a₂) ≫ a₁ := by
    rw [← h, ← h, comp, comp]
    exact congrArg (f ≫ ·) (T.commute_g 2 (T.g 0).val).eq
  have hb₁ : a₁ * b₁ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hb₂ : b₂ * a₂ = 1 := Units.inv_mul _
  have h2 (f : Z ⟶ lpow X 4) : (f ≫ a₁) ≫ a₁ = (f ≫ a₁) ≫ a₂ := by
    have e : ((f ≫ a₁) ≫ a₂) ≫ a₁ = ((f ≫ a₂) ≫ a₁) ≫ a₂ := by
      simp only [comp]
      exact congrArg (f ≫ ·) ((mul_assoc _ _ _).symm.trans ((T.braid 1).trans (mul_assoc _ _ _)))
    rw [← h1, ← h1] at e
    have e' := congrArg (· ≫ b₂) e
    rwa [comp _ a₂ b₂, comp _ a₂ b₂, hb₂, End.one_def, Category.comp_id, Category.comp_id] at e'
  have e := h2 (f ≫ b₁)
  rw [comp _ b₁ a₁, hb₁, End.one_def, Category.comp_id] at e
  exact e.symm

namespace IsPowerTower

variable [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [BraidedCategory C] {T}
  {p : ExactPairing X X} {γ : k} {A B : C}

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] in
/-- The first crossing on a summand of the square. -/
theorem comp_g_zero (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {a : k} {i : A ⟶ X ⊗ X}
    (h : i ≫ (β_ X X).hom = (γ * a) • i) :
    (i ≫ (λ_ X).inv ▷ X : A ⟶ lpow X 2) ≫ (T.g 0 : End (lpow X 2)) =
      a • (i ≫ (λ_ X).inv ▷ X : A ⟶ lpow X 2) := by
  rw [hT.g_eq]
  change (i ≫ (λ_ X).inv ▷ X) ≫ (γ⁻¹ • lastTwo (β_ X X).hom (𝟙_ C)) = _
  rw [Linear.comp_smul, lastTwo_tensorUnit, Category.assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← Category.assoc, h, Linear.smul_comp,
    smul_smul, inv_mul_cancel_left₀ hγ]

/-- **The two crossings of three strands differ** outside of `X`. -/
theorem exists_comp_ne (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) (hq : (P.q : k) ^ 2 ≠ -1)
    (h : HasThreeSummandSquare X A B) {c : k}
    (he : HasEigenvalues X A B (γ * P.q) (-γ * (P.q : k)⁻¹) c)
    (hAA : finrank k (A ⟶ (A ⊗ X) ⊗ X) = 3) (hBA : finrank k (B ⟶ (A ⊗ X) ⊗ X) = 2)
    (hAB : finrank k (A ⟶ (B ⊗ X) ⊗ X) = 2) (hBB : 3 ≤ finrank k (B ⟶ (B ⊗ X) ⊗ X)) :
    ∃ (Z : C) (_ : Simple Z) (_ : IsEmpty (Z ≅ X)) (f : Z ⟶ lpow X 3),
      f ≫ (T.g 1 : End (lpow X 3)) ≠ f ≫ (T.incl 2 (T.g 0) : End (lpow X 3)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := h.simple
  have := h.simple_left
  have := h.simple_right
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  by_contra hno
  push Not at hno
  obtain ⟨Z, hZ, h1, hA, hB, f, hf⟩ := h.exists_hom_tensor_ne_zero k hAA hBA hAB hBB
  obtain ⟨sA, rA, sB, rB, -, -, hsA, hsB, -⟩ := h.exists_retracts k
  -- morphisms to the square vanish
  have h0 (g : Z ⟶ X ⊗ X) : g = 0 := by
    have e := h.finrank_hom k Z
    rw [finrank_hom_simple_eq_zero k h1, finrank_hom_simple_eq_zero k hA,
      finrank_hom_simple_eq_zero k hB] at e
    have := IsLocallyFinite.finite_hom (k := k) Z (X ⊗ X)
    exact (finrank_zero_iff.1 e).elim g 0
  -- so the first two crossings agree on morphisms to the fourth power
  have hE (g : Z ⟶ lpow X 4) : g ≫ (T.incl 3 (T.incl 2 (T.g 0)) : End (lpow X 4)) =
      g ≫ (T.incl 3 (T.g 1) : End (lpow X 4)) := by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨u⟩⟩ := exists_bicone_simple k (lpow X 3)
    have hsum : ∑ j, (u.hom ≫ b.π j) ≫ b.ι j ≫ u.inv = 𝟙 (lpow X 3) := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]
    have hdec (a : End (lpow X 3)) : g ≫ (T.incl 3 a : End (lpow X 4)) =
        ∑ j, (g ≫ (u.hom ≫ b.π j) ▷ X) ≫ ((b.ι j ≫ u.inv) ≫ a) ▷ X := by
      rw [hT.incl_eq]
      calc g ≫ a ▷ X = g ≫ ((∑ j, (u.hom ≫ b.π j) ≫ b.ι j ≫ u.inv) ≫ a) ▷ X := by
            rw [hsum, Category.id_comp]
        _ = _ := by
          rw [Preadditive.sum_comp, sum_whiskerRight, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc, comp_whiskerRight]
    rw [hdec, hdec]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hX : Nonempty (S j ≅ X)
    · obtain ⟨e⟩ := hX
      have h2 := h0 ((g ≫ (u.hom ≫ b.π j) ▷ X) ≫ e.hom ▷ X)
      have h3 : g ≫ (u.hom ≫ b.π j) ▷ X = 0 := by
        have h4 := congrArg (· ≫ e.inv ▷ X) h2
        simpa only [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, Category.comp_id,
          zero_comp] using h4
      rw [h3, zero_comp, zero_comp]
    · exact congrArg (fun a => (g ≫ (u.hom ≫ b.π j) ▷ X) ≫ a ▷ X)
        (hno (S j) (hS j) (not_nonempty_iff.1 hX) (b.ι j ≫ u.inv)).symm
  have hE' (g : Z ⟶ lpow X 4) := (T.comp_g_two hE g).trans (hE g).symm
  -- while they have different eigenvalues on the product of the two summands
  have cA : sA ≫ (β_ X X).hom = (γ * P.q) • sA := by
    simpa [rSymbol] using LinearMap.congr_fun he.1.2 sA
  have cB : sB ≫ (β_ X X).hom = (γ * -(P.q : k)⁻¹) • sB := by
    simpa [rSymbol] using LinearMap.congr_fun he.2.1.2 sB
  obtain ⟨i, hi⟩ : ∃ i : A ⟶ lpow X 2, i = sA ≫ (λ_ X).inv ▷ X := ⟨_, rfl⟩
  have hig : i ≫ (T.g 0 : End (lpow X 2)) = (P.q : k) • i := by
    rw [hi]
    exact hT.comp_g_zero hγ cA
  obtain ⟨j, hj⟩ : ∃ j : A ⊗ B ⟶ lpow X 4, j = (i ⊗ₘ sB) ≫ (α_ (lpow X 2) X X).inv := ⟨_, rfl⟩
  have hjr : j ≫ (α_ (lpow X 2) X X).hom ≫ (((λ_ X).hom ▷ X ≫ rA) ⊗ₘ rB) = 𝟙 (A ⊗ B) := by
    have e : i ≫ (λ_ X).hom ▷ X ≫ rA = 𝟙 A := by
      rw [hi, Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp, hsA]
    rw [hj, Category.assoc, Iso.inv_hom_id_assoc]
    refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
    rw [hsB]
    exact (congrArg (· ⊗ₘ 𝟙 B) e).trans (id_tensorHom_id A B)
  have hjA : j ≫ (T.incl 3 (T.incl 2 (T.g 0)) : End (lpow X 4)) = (P.q : k) • j := by
    rw [hT.incl_eq, hT.incl_eq, hj, Category.assoc]
    change _ ≫ _ ≫ (T.g 0 : End (lpow X 2)) ▷ X ▷ X = _
    rw [← associator_inv_naturality_left, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, hig,
      Category.comp_id, tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.smul_comp]
  have hjB : j ≫ (T.g 2 : End (lpow X 4)) = (-(P.q : k)⁻¹) • j := by
    rw [hT.g_eq]
    change j ≫ (γ⁻¹ • lastTwo (β_ X X).hom (lpow X 2)) = _
    rw [Linear.comp_smul, hj, lastTwo, Category.assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, cB, tensorHom_def, tensorHom_def,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul,
      inv_mul_cancel_left₀ hγ]
  have e := hE' (f ≫ j)
  rw [Category.assoc, Category.assoc, hjA, hjB, Linear.comp_smul, Linear.comp_smul, ← sub_eq_zero,
    ← sub_smul] at e
  rcases smul_eq_zero.1 e with e | e
  · refine hq ?_
    have := P.q.ne_zero
    field_simp at e
    linear_combination -e
  · refine hf ?_
    have := congrArg (· ≫ (α_ (lpow X 2) X X).hom ≫ (((λ_ X).hom ▷ X ≫ rA) ⊗ₘ rB)) e
    simpa only [Category.assoc, hjr, Category.comp_id, zero_comp] using this

end IsPowerTower

end TubaWenzl.Tower

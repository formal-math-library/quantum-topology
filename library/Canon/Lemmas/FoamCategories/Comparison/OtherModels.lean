/-
The Rickard complexes with the blocks in the other order as complexes of blocks.
-/
import Canon.Lemmas.FoamCategories.Invariance.FarModels
import Canon.Lemmas.FoamCategories.Rickard.OtherForm

/-!
# Patterns of the other forms of Rickard complexes

The forms of the Rickard complexes with the blocks in the other order have the patterns of cups
and caps between the blocks in that order.

* `FoamCat.rickardOtherShape`, `FoamCat.rickardInvOtherShape`: the patterns.
* `FoamCat.rickardOtherModel`, `FoamCat.rickardInvOtherModel`: the complexes have them.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)

/-- The scalars of the cups with the blocks in the other order. -/
def cupScalarsOther (i : I) (lam : X) (b : ℕ) : k :=
  cupScale c (-rickardSign (h i lam)) i
    (wordAct (act α) (List.replicate b (-(-rickardSign (h i lam)), i)) lam)

/-- The scalars of the caps with the blocks in the other order. -/
def capScalarsOther (i : I) (lam : X) (b : ℕ) : k :=
  capScale c (-rickardInvSign (h i lam)) i
    (wordAct (act α) (List.replicate b (-(-rickardInvSign (h i lam)), i)) lam)

/-- The pattern of `T_i 1_λ` in the other form for `⟨h_i, λ⟩ = m`, its cups scaled by `r`. -/
def rickardOtherShape (C : QuantumGroup.CartanDatum I) (i : I) (m : ℤ) (r : ℕ → k) :
    BlockShape k α h Q c i where
  word p := twoBlock (-rickardSign m) i p.toNat (m.natAbs + p.toNat)
  qShift p := -((C.d i : ℤ) * p.toNat)
  live p := 0 ≤ p
  span p := sandwichFamily (α := α) (twoBlock (-rickardSign m) i p.toNat (m.natAbs + p.toNat))
    (twoBlock (-rickardSign m) i (p.toNat + 1) (m.natAbs + p.toNat + 1))
    fun μ => r (m.natAbs + p.toNat) •
      cupDiagram k α μ (-rickardSign m) i p.toNat (m.natAbs + p.toNat)
  colour p := by simp [twoBlock]
  mem p q hpq hp _ μ := by
    obtain rfl := hpq
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one, ← add_assoc]
    exact sandwichFamily_mem α (fun ν => Submodule.smul_mem _ _ (by
      simpa only [plainWord_twoBlock] using cupDiagram_mem_cells ν _ i _ _)) μ
  passes p q hpq hp _ a l hl := by
    obtain rfl := hpq
    rw [Int.toNat_add hp zero_le_one, Int.toNat_one, ← add_assoc]
    exact cellPasses_sandwichFamily (h := h) (c := c) (by simp [twoBlock, hl])
      (by simp [twoBlock, hl])
      (((cellPasses_cupDiagram (h := h) (c := c) hl _ _ _).smul _).congr
        (plainWord_twoBlock ..).symm (plainWord_twoBlock ..).symm)

/-- The pattern of `T_i^{-1} 1_λ` in the other form for `⟨h_i, λ⟩ = m`, its caps scaled by
`r`. -/
def rickardInvOtherShape (C : QuantumGroup.CartanDatum I) (i : I) (m : ℤ) (r : ℕ → k) :
    BlockShape k α h Q c i where
  word p := twoBlock (-rickardInvSign m) i (m.natAbs + (-p).toNat) (-p).toNat
  qShift p := (C.d i : ℤ) * (-p).toNat
  live p := p ≤ 0
  span p := sandwichFamily (α := α)
    (twoBlock (-rickardInvSign m) i (m.natAbs + (-(p + 1)).toNat + 1) ((-(p + 1)).toNat + 1))
    (twoBlock (-rickardInvSign m) i (m.natAbs + (-(p + 1)).toNat) (-(p + 1)).toNat)
    fun μ => r (-(p + 1)).toNat • capDiagram k α μ (-rickardInvSign m) i
      (m.natAbs + (-(p + 1)).toNat) (-(p + 1)).toNat
  colour p := by simp [twoBlock]
  mem p q hpq _ hq μ := by
    obtain rfl := hpq
    rw [show (-p).toNat = (-(p + 1)).toNat + 1 by omega, ← add_assoc]
    exact sandwichFamily_mem α (fun ν => Submodule.smul_mem _ _ (by
      simpa only [plainWord_twoBlock] using capDiagram_mem_cells ν _ i _ _)) μ
  passes p q hpq _ hq a l hl := by
    obtain rfl := hpq
    rw [show (-p).toNat = (-(p + 1)).toNat + 1 by omega, ← add_assoc]
    exact cellPasses_sandwichFamily (h := h) (c := c) (by simp [twoBlock, hl])
      (by simp [twoBlock, hl])
      (((cellPasses_capDiagram (h := h) (c := c) hl _ _ _).smul _).congr
        (plainWord_twoBlock ..).symm (plainWord_twoBlock ..).symm)

variable {α h c} [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- The other form of the Rickard complex has its pattern. -/
def rickardOtherModel (i : I) (lam : X) :
    BlockModel
      (rickardOtherShape (Q := Q) α h c C i (h i lam) (cupScalarsOther α h c i lam)) lam
      (lam - h i lam • α i) (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam) where
  weight _ _ := add_wtDiv_twoBlock α h (neg_rickardSign_mul _ _)
  iso
    | .ofNat _, _ => Iso.refl _
    | .negSucc _, hp => absurd hp (Int.negSucc_not_nonneg _).1
  isZero
    | .ofNat _, hp => absurd (Int.natCast_nonneg _) hp
    | .negSucc _, _ => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
  entry := by
    rintro (s | s) q rfl hp _
    · have hd := CochainComplex.of_d (rickardOtherTerm k α h Q c C hα hQ0 hQ i lam)
        (rickardOtherDiff k α h Q c C hα hQ0 hQ i lam) (Int.ofNat s)
      rw [show (rickardComplexOtherForm k α h Q c C hα hQ0 hQ i lam).d (Int.ofNat s)
          (Int.ofNat s + 1) = rickardOtherDiff k α h Q c C hα hQ0 hQ i lam (Int.ofNat s) from hd]
      change divEntry (𝟙 _ ≫ rickardOtherDiff k α h Q c C hα hQ0 hQ i lam (Int.ofNat s) ≫ 𝟙 _) = _
      erw [Category.id_comp, Category.comp_id]
      change blocksCup k α h Q c (-rickardSign (h i lam)) i lam s ((h i lam).natAbs + s)
        (neg_rickardSign_mul _ s) = _
      exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
        (W := twoBlock (-rickardSign (h i lam)) i s ((h i lam).natAbs + s))
        (W₁ := twoBlock (-rickardSign (h i lam)) i (s + 1) ((h i lam).natAbs + s + 1))
        (D := fun μ => cupScalarsOther α h c i lam ((h i lam).natAbs + s) •
          cupDiagram k α μ (-rickardSign (h i lam)) i s ((h i lam).natAbs + s)) _ _ _ _
    · exact absurd hp (Int.negSucc_not_nonneg _).1

/-- The other form of the inverse Rickard complex has its pattern. -/
def rickardInvOtherModel (i : I) (lam : X) :
    BlockModel
      (rickardInvOtherShape (Q := Q) α h c C i (h i lam) (capScalarsOther α h c i lam)) lam
      (lam - h i lam • α i) (rickardComplexInvOtherForm k α h Q c C hα hQ0 hQ i lam) where
  weight _ _ := add_wtDiv_twoBlock α h (neg_rickardInvSign_mul _ _)
  iso
    | .ofNat 0, _ => Iso.refl _
    | .ofNat (n + 1), hp => absurd hp (show ¬ (Int.ofNat (n + 1) ≤ 0) by simp)
    | .negSucc _, _ => Iso.refl _
  isZero
    | .ofNat 0, hp => absurd (le_refl (0 : ℤ)) hp
    | .ofNat (_ + 1), _ => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam
    | .negSucc _, hp => absurd (Int.negSucc_lt_zero _).le hp
  entry := by
    rintro (s | s) q rfl hp hq
    · exact absurd hq (show ¬ (Int.ofNat s + 1 ≤ 0) by simp)
    · have hd := CochainComplex.of_d (rickardInvOtherTerm k α h Q c C hα hQ0 hQ i lam)
        (rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam) (Int.negSucc s)
      rw [show (rickardComplexInvOtherForm k α h Q c C hα hQ0 hQ i lam).d (Int.negSucc s)
          (Int.negSucc s + 1) = rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc s)
        from hd]
      rcases s with - | s
      · change divEntry (𝟙 _ ≫
          rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc 0) ≫ 𝟙 _) = _
        erw [Category.id_comp, Category.comp_id]
        change blocksCap k α h Q c (-rickardInvSign (h i lam)) i lam (h i lam).natAbs 0
          (neg_rickardInvSign_mul _ 0) = _
        exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
          (W := twoBlock (-rickardInvSign (h i lam)) i ((h i lam).natAbs + 0 + 1) (0 + 1))
          (W₁ := twoBlock (-rickardInvSign (h i lam)) i ((h i lam).natAbs + 0) 0)
          (D := fun μ => capScalarsOther α h c i lam 0 •
            capDiagram k α μ (-rickardInvSign (h i lam)) i ((h i lam).natAbs + 0) 0) _ _ _ _
      · change divEntry (𝟙 _ ≫
          rickardInvOtherDiff k α h Q c C hα hQ0 hQ i lam (Int.negSucc (s + 1)) ≫ 𝟙 _) = _
        erw [Category.id_comp, Category.comp_id]
        change blocksCap k α h Q c (-rickardInvSign (h i lam)) i lam
          ((h i lam).natAbs + (s + 1)) (s + 1) (neg_rickardInvSign_mul _ (s + 1)) = _
        exact divIdem_comp_cell_comp_divIdem (R := relU α h Q c) (α := α) (lam := lam)
          (W := twoBlock (-rickardInvSign (h i lam)) i ((h i lam).natAbs + (s + 1) + 1) (s + 1 + 1))
          (W₁ := twoBlock (-rickardInvSign (h i lam)) i ((h i lam).natAbs + (s + 1)) (s + 1))
          (D := fun μ => capScalarsOther α h c i lam (s + 1) •
            capDiagram k α μ (-rickardInvSign (h i lam)) i ((h i lam).natAbs + (s + 1)) (s + 1))
          _ _ _ _

end FoamCat

end

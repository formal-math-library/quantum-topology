import Canon.Lemmas.Links3.FusionCategory.FSymbolSystem
import Canon.Lemmas.Links3.Proofs.Category.FusionBases
import Canon.Published3.FusionCategory.FSymbolsOfBases

/-!
# 6j-symbols are systems of F-symbols

For finitely many labels, all of which have antiparticles, the multiplicity-free 6j-symbols
`Canon.FusionSymbols` are the official systems of F-symbols `Published3.FSymbolSystem`, and bases of
the fusion spaces have the same symbols in both. Without antiparticles the 6j-symbols describe a
monoidal category that is not a fusion category, and they are no official system.

## Main definitions and results

* `Published3.Links.FusionSymbolSystem.HasAntiparticles`: every label has an antiparticle.
* `Published3.Links.FusionSymbolSystem.equiv`: the bijection.
* `Published3.Links.FusionSymbolSystem.equiv_fusionSymbols`: the symbols of bases.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.FusionSymbolSystem

universe v u w

section Numbers

variable {k : Type v} [CommRing k] {L : Type u} [Fintype L] [DecidableEq L]

/-- Every label has an antiparticle: the duality axiom of the official systems. -/
def HasAntiparticles (S : Canon.FusionSymbols k L) : Prop :=
  ∀ a, ∃ b, IsUnit (S.F a b a a S.unit S.unit)

/-- The official system of F-symbols with the unit, the fusion rules and the numbers of given
6j-symbols. -/
noncomputable def toSystem (S : Canon.FusionSymbols k L) (hS : HasAntiparticles S) :
    FSymbolSystem k L where
  N a b c := c ∈ S.fusion a b
  vacuum := S.unit
  F := S.F
  FInv a b c d f e :=
    if e ∈ S.fusion a b ∧ d ∈ S.fusion e c ∧ f ∈ S.fusion b c ∧ d ∈ S.fusion a f then
      S.Finv a b c d f e else 0
  vacuum_left a b := by rw [S.unit_fusion, Finset.mem_singleton, eq_comm]
  vacuum_right a b := by rw [S.fusion_unit, Finset.mem_singleton, eq_comm]
  F_support a b c d e f := not_imp_comm.1 (S.F_eq_zero a b c d e f)
  FInv_support a b c d f e h := by
    by_contra h'
    exact h (if_neg h')
  F_mul_FInv a b c d e e' := by
    by_cases he : e ∈ S.fusion a b ∧ d ∈ S.fusion e c
    · by_cases he' : e' ∈ S.fusion a b ∧ d ∈ S.fusion e' c
      · rw [← Finset.sum_subset (Finset.subset_univ (S.fusion b c)) fun f _ hf => by
          rw [S.F_eq_zero a b c d e f fun h => hf h.2.2.1, zero_mul]]
        refine Eq.trans (Finset.sum_congr rfl fun f hf => ?_)
          ((S.sum_F_mul_Finv he.1 he.2 he'.1 he'.2).trans (by simp [he]))
        by_cases h : d ∈ S.fusion a f
        · rw [if_pos ⟨he'.1, he'.2, hf, h⟩]
        · rw [S.F_eq_zero a b c d e f fun h' => h h'.2.2.2, zero_mul, zero_mul]
      · rw [if_neg fun h : e = e' ∧ _ => he' (h.1 ▸ he)]
        exact Finset.sum_eq_zero fun f _ => by rw [if_neg fun h => he' ⟨h.1, h.2.1⟩, mul_zero]
    · rw [if_neg fun h => he h.2]
      exact Finset.sum_eq_zero fun f _ => by
        rw [S.F_eq_zero a b c d e f fun h => he ⟨h.1, h.2.1⟩, zero_mul]
  FInv_mul_F a b c d f f' := by
    by_cases hf : f ∈ S.fusion b c ∧ d ∈ S.fusion a f
    · by_cases hf' : f' ∈ S.fusion b c ∧ d ∈ S.fusion a f'
      · rw [← Finset.sum_subset (Finset.subset_univ (S.fusion a b)) fun e _ he => by
          rw [S.F_eq_zero a b c d e f' fun h => he h.1, mul_zero]]
        refine Eq.trans (Finset.sum_congr rfl fun e he => ?_)
          ((S.sum_Finv_mul_F hf.1 hf.2 hf'.1 hf'.2).trans (by simp [hf]))
        by_cases h : d ∈ S.fusion e c
        · rw [if_pos ⟨he, h, hf⟩]
        · rw [S.F_eq_zero a b c d e f' fun h' => h h'.2.1, mul_zero, mul_zero]
      · rw [if_neg fun h : f = f' ∧ _ => hf' (h.1 ▸ hf)]
        exact Finset.sum_eq_zero fun e _ => by
          rw [S.F_eq_zero a b c d e f' fun h => hf' h.2.2, mul_zero]
    · rw [if_neg fun h => hf h.2]
      exact Finset.sum_eq_zero fun e _ => by rw [if_neg fun h => hf h.2.2, zero_mul]
  triangle a b c := S.F_unit a b c
  pentagon a b c d e f g l k := by
    rw [S.pentagon]
    exact Finset.sum_subset (Finset.subset_univ _) fun h _ hh => by
      rw [S.F_eq_zero a b c g f h fun h' => hh h'.2.2.1, zero_mul, zero_mul]
  exists_antiparticle := hS

/-- The 6j-symbols with the numbers of an official system of F-symbols. -/
def ofSystem (T : FSymbolSystem k L) : Canon.FusionSymbols k L where
  unit := T.vacuum
  fusion a b := {c | T.N a b c}
  unit_fusion x := by
    ext c
    simp [T.vacuum_left, eq_comm]
  fusion_unit x := by
    ext c
    simp [T.vacuum_right, eq_comm]
  F := T.F
  F_eq_zero x y z w p q h := by
    by_contra h'
    exact h (by simpa using T.F_support _ _ _ _ _ _ h')
  F_unit x z w h := T.triangle x z w (by simpa using h)
  exists_inverse x y z w := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨T.FInv x y z w, fun p p' hp hw _ _ => ?_, fun q q' hq hw _ _ => ?_⟩
    · rw [Finset.sum_filter_of_ne fun q _ h => (T.F_support _ _ _ _ _ _
        (left_ne_zero_of_mul h)).2.2.1, T.F_mul_FInv]
      simp [hp, hw]
    · rw [Finset.sum_filter_of_ne fun p _ h => (T.F_support _ _ _ _ _ _
        (right_ne_zero_of_mul h)).1, T.FInv_mul_F]
      simp [hq, hw]
  pentagon x y z u w p r t s := by
    rw [T.pentagon, Finset.sum_filter_of_ne fun q _ h => (T.F_support _ _ _ _ _ _
      (left_ne_zero_of_mul (left_ne_zero_of_mul h))).2.2.1]

/-- **The numbers.** On finitely many labels, multiplicity-free 6j-symbols with antiparticles are
the official systems of F-symbols with the same unit, fusion rules and values. -/
noncomputable def equiv :
    {S : Canon.FusionSymbols k L // HasAntiparticles S} ≃ FSymbolSystem k L where
  toFun S := toSystem S.1 S.2
  invFun T := ⟨ofSystem T, T.exists_antiparticle⟩
  left_inv S := by
    have h : (ofSystem (toSystem S.1 S.2)).fusion = S.1.fusion := by
      funext a b
      ext c
      exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ c))
    obtain ⟨⟨unit, fusion, h1, h2, F, h3, h4, h5, h6⟩, hS⟩ := S
    simp only [toSystem, ofSystem] at h ⊢
    congr
  right_inv T := FSymbolSystem.eq_of_F_eq (by funext a b c; simp [toSystem, ofSystem]) rfl rfl

end Numbers

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {L : Type*} [Fintype L]
  [DecidableEq L] {fusion : L → L → Finset L} {unit : L}

/-- If the objects have dual objects among them, the 6j-symbols of bases have antiparticles. -/
theorem hasAntiparticles (B : Canon.FusionBases k C fusion unit) (hl : ∀ x, fusion unit x = {x})
    (hr : ∀ x, fusion x unit = {x})
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing ((FusionBases.official B).X a)
      ((FusionBases.official B).X b))) : HasAntiparticles (B.fusionSymbols hl hr) := fun a => by
  obtain ⟨b, hb⟩ := ((FusionBases.official B).fSymbolSystem hB).exists_antiparticle a
  exact ⟨b, (congrArg IsUnit (FusionBases.fSymbol_official B a b a a unit unit)).mp hb⟩

/-- **The symbols of bases.** The 6j-symbols of bases of the fusion spaces are the official system
of F-symbols of these bases. -/
theorem equiv_fusionSymbols (B : Canon.FusionBases k C fusion unit)
    (hl : ∀ x, fusion unit x = {x}) (hr : ∀ x, fusion x unit = {x})
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing ((FusionBases.official B).X a)
      ((FusionBases.official B).X b))) :
    equiv ⟨B.fusionSymbols hl hr, hasAntiparticles B hl hr hB⟩ =
      (FusionBases.official B).fSymbolSystem hB :=
  FSymbolSystem.eq_of_F_eq rfl rfl <| by
    funext x y z w p q
    exact (FusionBases.fSymbol_official B x y z w p q).symm

end Published3.Links.FusionSymbolSystem

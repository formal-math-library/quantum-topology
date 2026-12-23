/-
Combinations of tangles that vanish in a reference category.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Count

/-!
# Tangles that vanish

* `TubaWenzl.Tower.IsPowerTower.genHom_eq_zero`: when all morphisms `𝟙 ⟶ X ^ m` are sums of tangles
  and of tangles after a morphism that no tangle closes, the combinations of tangles that vanish in
  the reference category vanish for `X`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module

namespace TubaWenzl.Tower.IsPowerTower

universe w v u v' u'

variable {k : Type w} [Field k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X : C} {p : ExactPairing X X}
  {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] {V : O} {p' : ExactPairing V V}
  {T' : Tower P fun n => End (lpow V n)}

omit [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] in
/-- A combination of tangles vanishes when it vanishes before all tangles to the unit object from
at least `N` strands. -/
theorem genHom_eq_zero_of_comp (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (N : ℕ) (h : ∀ (m : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) m), N ≤ m → T'.genHom m x = 0 →
      ∀ g : lpow X m ⟶ lpow X 0, IsPadded T p g → T.genHom m x ≫ g = 0)
    {m : ℕ} {x : BWMAlgebra k P.r P.d (-P.eta) m} (hx : T'.genHom m x = 0) :
    T.genHom m x = 0 := by
  have h1 : ∀ (j m : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) m), N ≤ m + 2 * j →
      T'.genHom m x = 0 → ∀ g : lpow X m ⟶ lpow X 0, IsPadded T p g → T.genHom m x ≫ g = 0 := by
    intro j
    induction j with
    | zero => exact fun m x hm => h m x hm
    | succ j ih =>
      intro m x hm hx g hg
      have h2 := ih (m + 2) (BWMAlgebra.ι (BWMAlgebra.ι x)) (by omega)
        (by rw [T'.genHom_incl, T'.genHom_incl, hx, map_zero, map_zero]) (lastCap p m ≫ g)
        (hT.isPadded_comp hγ (hT.isPadded_lastCap hγ m) hg)
      rw [T.genHom_incl, T.genHom_incl, hT.incl_eq, hT.incl_eq, ← Category.assoc,
        ← lastCap_comp, Category.assoc] at h2
      have h3 := congrArg (lastCup p m ≫ ·) h2
      simp only [← Category.assoc, hT.lastCup_lastCap, comp_zero] at h3
      rw [Category.assoc, Linear.smul_comp, Category.id_comp] at h3
      exact (smul_eq_zero.1 h3).resolve_left (div_ne_zero P.d_ne (pow_ne_zero 2 hγ))
  have h2 : ∀ (b m : ℕ) (x : BWMAlgebra k P.r P.d (-P.eta) m), T'.genHom m x = 0 →
      ∀ g : lpow X m ⟶ lpow X b, IsPadded T p g → T.genHom m x ≫ g = 0 := by
    intro b
    induction b with
    | zero => exact fun m x => h1 N m x (by omega)
    | succ b ih =>
      intro m x hx g hg
      have h3 := ih (m + 1) (BWMAlgebra.ι x) (by rw [T'.genHom_incl, hx, map_zero])
        (g ▷ X ≫ lastCap p b) (hT.isPadded_comp hγ (hT.isPadded_whiskerRight hγ hg)
          (hT.isPadded_lastCap hγ b))
      rw [T.genHom_incl, hT.incl_eq, ← Category.assoc, ← comp_whiskerRight] at h3
      have h4 : T.genHom m x ≫ g = lastCup p m ≫ ((T.genHom m x ≫ g) ▷ X ≫ lastCap p b) ▷ X := by
        rw [comp_whiskerRight, ← Category.assoc, ← comp_lastCup, Category.assoc,
          lastCup_lastCap_whiskerRight, Category.comp_id]
      rw [h4, h3, MonoidalPreadditive.zero_whiskerRight, comp_zero]
  have h3 := h2 m m x hx (𝟙 _) (isPadded_of_mem_range (one_mem _))
  rwa [Category.comp_id] at h3

variable [HasKernels C] [IsSemisimple C] [Simple (𝟙_ C)] [HasKernels O] [IsSemisimple O]
  [Simple (𝟙_ O)] {D : O} [Simple D] {N : ℕ} {f : 𝟙_ C ⟶ lpow X N} {i : D ⟶ lpow V N}

/-- **A combination of tangles vanishes if it vanishes in the reference category.** -/
theorem genHom_eq_zero (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (hf : f ≠ 0) (hi : i ≠ 0)
    (hfo : f ∈ orth T p N) (hN : Even N)
    (hχ : ∀ x, ∃ c : k, f ≫ T.genHom N x = c • f ∧ i ≫ T'.genHom N x = c • i)
    [∀ m, Module.Finite k (𝟙_ C ⟶ lpow X m)]
    (hdim : ∀ m, Even m → finrank k (𝟙_ C ⟶ lpow X m) ≤
      finrank k (𝟙_ O ⟶ lpow V m) + finrank k (D ⟶ lpow V m))
    {m : ℕ} {x : BWMAlgebra k P.r P.d (-P.eta) m} (hx : T'.genHom m x = 0) :
    T.genHom m x = 0 := by
  refine hT.genHom_eq_zero_of_comp hγ N (fun m x hm hx g hg => ?_) hx
  obtain ⟨L, c₀, c₁, h₀, h₁, -⟩ := id hg
  have h2 := h₀.le
  have h3 := h₁.le
  have h4 := Nat.even_iff.1 hN
  obtain ⟨c, v, hc, hv⟩ := exists_isCaps (p := p) (n := 0) (m / 2)
  obtain ⟨-, d, -, hd⟩ := exists_isCaps (p := p) (n := N) ((m - N) / 2)
  obtain ⟨c', v', hc', hv'⟩ := exists_isCaps (p := p') (n := 0) (m / 2)
  generalize e₁ : 0 + 2 * (m / 2) = m₁ at c v hc hv c' v' hc' hv'
  generalize e₂ : N + 2 * ((m - N) / 2) = m₂ at d hd
  obtain rfl : m₁ = m := by omega
  obtain rfl : m₂ = m₁ := by omega
  by_contra hne
  obtain ⟨s, hs⟩ := exists_section (S := 𝟙_ C) hne
  have h5 := hT.range_act_sup_range_act hT' hγ hgen (id_nonzero (𝟙_ C)) hf hi hfo hχ
    (hdim m₂ (Nat.even_iff.2 (by omega))) hv hd
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h5 ▸ Submodule.mem_top (x := s))
  obtain ⟨y, rfl⟩ := hT.exists_genHom_comp_caps hγ hc hg
  obtain ⟨z, hz, hz'⟩ := exists_cups_genHom_caps hT hT' hγ hc hv hc' hv' (y * (x * a))
  obtain ⟨t, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) zero_le_one z
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_mul, map_mul, hx, zero_mul, mul_zero,
    zero_comp, comp_zero] at hz'
  have ht : t = 0 := (smul_eq_zero.1 hz'.symm).resolve_right (id_nonzero (𝟙_ O))
  have h6 : T.act v a ≫ T.genHom m₂ x ≫ T.genHom m₂ y ≫ c = 0 := by
    rw [← Category.assoc, act_comp, ← Category.assoc, act_comp, act_apply, Category.assoc, hz, ht,
      map_zero, map_zero]
  have h7 : T.act (f ≫ d) b ≫ T.genHom m₂ x ≫ T.genHom m₂ y ≫ c = 0 :=
    hT.comp_mem_orth hγ (hT.comp_mem_orth hγ hfo (hT.isPadded_cups hγ hd))
      (isPadded_of_mem_range ⟨b, rfl⟩) _
      (hT.isPadded_comp hγ (isPadded_of_mem_range ⟨x, rfl⟩) hg)
  rw [Preadditive.add_comp, h6, h7, add_zero] at hs
  exact id_nonzero (𝟙_ C) hs.symm

end TubaWenzl.Tower.IsPowerTower

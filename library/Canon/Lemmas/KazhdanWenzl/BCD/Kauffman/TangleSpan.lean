/-
Tangle diagrams span the morphisms between the powers of a generated tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TensorPowPlace
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence

/-!
# Tangles span the morphisms of a generated power tower

If the endomorphism algebras of the powers of `X` are reached by the crossings and the cups over
caps, the loop value is not zero and powers of different parity have no morphisms between them,
then tangle diagrams span all morphisms between the powers.

* `TubaWenzl.Tower.IsPowerTower.span_isTangleValue`: this statement.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {X : C} {p : ExactPairing X X}

/-- Composites of combinations of tangles are combinations of tangles. -/
theorem comp_mem_span_isTangleValue {n m l : ℕ}
    {f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m}
    {g : BraidRep.tensorPow X m ⟶ BraidRep.tensorPow X l}
    (hf : f ∈ Submodule.span k {f | IsTangleValue p n m f})
    (hg : g ∈ Submodule.span k {f | IsTangleValue p m l f}) :
    f ≫ g ∈ Submodule.span k {f | IsTangleValue p n l f} := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span (hf.comp hg)
    | zero => simp
    | add g g' _ _ h h' => simpa using add_mem h h'
    | smul c g _ h => simpa using Submodule.smul_mem _ c h
  | zero => simp
  | add f f' _ _ h h' => simpa using add_mem h h'
  | smul c f _ h => simpa using Submodule.smul_mem _ c h

omit [Preadditive C] in
/-- A crossing of neighbouring strands is a tangle. -/
theorem isTangleValue_place_braiding : ∀ (n : ℕ) (i : Fin n),
    IsTangleValue p (n + 1) (n + 1) (BraidRep.place X (β_ X X).hom n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact IsTangleValue.crossing n
    | succ j => exact (isTangleValue_place_braiding n j).strand

omit [Preadditive C] in
/-- A cup over a cap on neighbouring strands is a tangle. -/
theorem isTangleValue_place_cupcap : ∀ (n : ℕ) (i : Fin n),
    IsTangleValue p (n + 1) (n + 1)
      (BraidRep.place X (p.evaluation' ≫ p.coevaluation') n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [BraidRep.place_zero]
      convert IsTangleValue.comp (IsTangleValue.cap (p := p) n)
        (IsTangleValue.cup (p := p) n) using 1
      simp [BraidRep.onFirstTwo, comp_whiskerRight]
    | succ j => exact (isTangleValue_place_cupcap n j).strand

omit [BraidedCategory C] in
/-- A cup and a cap on top of `n` further strands compose to the loop value. -/
theorem cup_comp_cap [MonoidalPreadditive C] [MonoidalLinear k C] {d : k}
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (Y : C) :
    ((λ_ Y).inv ≫ p.coevaluation' ▷ Y ≫ (α_ X X Y).hom) ≫
        ((α_ X X Y).inv ≫ p.evaluation' ▷ Y ≫ (λ_ Y).hom) = d • 𝟙 Y := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hd, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

/-- If tangles span the endomorphisms of all powers, the loop value is not zero and powers of
different parity have no morphisms between them, tangles span all morphisms between powers. -/
theorem span_isTangleValue_of_end [MonoidalPreadditive C] [MonoidalLinear k C] {d : k}
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) (hd0 : d ≠ 0)
    (hend : ∀ n, Submodule.span k {f | IsTangleValue p n n f} = ⊤)
    (hzero : ∀ n m, ¬ n ≡ m [MOD 2] →
      ∀ f : BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X m, f = 0) (n m : ℕ) :
    Submodule.span k {f | IsTangleValue p n m f} = ⊤ := by
  have key : ∀ (j n : ℕ), Submodule.span k {f | IsTangleValue p n (n + 2 * j) f} = ⊤ ∧
      Submodule.span k {f | IsTangleValue p (n + 2 * j) n f} = ⊤ := by
    intro j
    induction j with
    | zero => exact fun n => ⟨hend n, hend n⟩
    | succ j ih =>
      intro n
      have e : n + 2 + 2 * j = n + 2 * (j + 1) := by omega
      obtain ⟨h₁, h₂⟩ := e ▸ ih (n + 2)
      have h := cup_comp_cap (X := X) hd (BraidRep.tensorPow X n)
      refine ⟨eq_top_iff.2 fun f _ => ?_, eq_top_iff.2 fun f _ => ?_⟩
      · rw [show f = d⁻¹ • ((d • 𝟙 (BraidRep.tensorPow X n)) ≫ f) by
            rw [Linear.smul_comp, Category.id_comp, inv_smul_smul₀ hd0], ← h, Category.assoc]
        exact Submodule.smul_mem _ _ (comp_mem_span_isTangleValue
          (Submodule.subset_span (IsTangleValue.cup n)) (h₁.symm ▸ Submodule.mem_top))
      · rw [show f = d⁻¹ • (f ≫ (d • 𝟙 (BraidRep.tensorPow X n))) by
            rw [Linear.comp_smul, Category.comp_id, inv_smul_smul₀ hd0], ← h, ← Category.assoc]
        exact Submodule.smul_mem _ _ (comp_mem_span_isTangleValue
          (h₂.symm ▸ Submodule.mem_top) (Submodule.subset_span (IsTangleValue.cap n)))
  by_cases hp : n ≡ m [MOD 2]
  · rcases le_total n m with hle | hle
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 hp
      obtain rfl : m = n + 2 * j := by omega
      exact (key j n).1
    · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 hp.symm
      obtain rfl : n = m + 2 * j := by omega
      exact (key j m).2
  · exact eq_top_iff.2 fun f _ => by rw [hzero n m hp f]; exact zero_mem _

variable {P : Param k} {T : Tower P fun n => End (lpow X n)} {γ : k}

/-- **Tangles span.** If a power tower is reached by its generators and powers of different parity
have no morphisms between them, tangle diagrams span the morphisms between the powers. -/
theorem Tower.IsPowerTower.span_isTangleValue [MonoidalPreadditive C] [MonoidalLinear k C]
    (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) (hgen : ∀ n, Function.Surjective (T.genHom n))
    (hzero : ∀ n m, ¬ n ≡ m [MOD 2] → ∀ f : lpow X n ⟶ lpow X m, f = 0) (n m : ℕ) :
    Submodule.span k {f | IsTangleValue p n m f} = ⊤ := by
  refine span_isTangleValue_of_end hT.loop (div_ne_zero P.d_ne (pow_ne_zero 2 hγ))
    (fun n => Submodule.eq_top_iff'.2 fun f => ?_) (fun n m h f => ?_) n m
  · obtain ⟨x, rfl⟩ := toTensorPow_surjective f
    obtain ⟨y, rfl⟩ := hgen n x
    let S := Submodule.span k {f | IsTangleValue p n n f}
    let L : End (lpow X n) →ₗ[k] (BraidRep.tensorPow X n ⟶ BraidRep.tensorPow X n) :=
      (Linear.leftComp k _ (lpowTensorPowIso X n).inv).comp
        (Linear.rightComp k _ (lpowTensorPowIso X n).hom)
    have hone : (𝟙 (BraidRep.tensorPow X n)) ∈ S := Submodule.subset_span (IsTangleValue.id n)
    have hone' : L 1 ∈ S := by
      show toTensorPow (𝟙 (lpow X n)) ∈ S
      rwa [toTensorPow_id]
    have hg : ∀ i : Fin (n - 1), L (T.gAt n i : End (lpow X n)) ∈ S ∧ L (T.eAt n i) ∈ S := by
      intro i
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
      have hi : (i : ℕ) + 2 ≤ m + 1 := by have := i.2; omega
      rw [hT.gAt_eq hi, hT.eAt_eq hi, map_smul, map_smul]
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span ?_),
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)⟩
      · show IsTangleValue p _ _ (toTensorPow (ePlace (β_ X X).hom (m + 1) (⟨i, by omega⟩ : Fin m)))
        rw [toTensorPow_ePlace]
        exact isTangleValue_place_braiding m _
      · show IsTangleValue p _ _
          (toTensorPow (ePlace (p.evaluation' ≫ p.coevaluation') (m + 1) (⟨i, by omega⟩ : Fin m)))
        rw [toTensorPow_ePlace]
        exact isTangleValue_place_cupcap m _
    show L (T.genHom n y) ∈ S
    induction y using BWMAlgebra.induction with
    | halg s =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
      exact Submodule.smul_mem S s hone'

    | hg i => exact (T.genHom_g n i).symm ▸ (hg i).1
    | hginv i =>
      rw [BWMAlgebra.g_inv_eq]
      simp only [map_sub, map_smul, map_one, T.genHom_g, T.genHom_e]
      exact sub_mem (hg i).1 (Submodule.smul_mem S _ (sub_mem (hg i).2 hone'))
    | he i => exact (T.genHom_e n i).symm ▸ (hg i).2
    | hadd x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | hmul x y hx hy =>
      rw [map_mul]
      show toTensorPow (_ ≫ _) ∈ S
      rw [toTensorPow_comp]
      exact comp_mem_span_isTangleValue hy hx
  · obtain ⟨g, rfl⟩ := toTensorPow_surjective f
    simp [hzero n m h g, toTensorPow]

end TubaWenzl

/-
The Borel algebra and the right ideal of the lowering generators.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Injective
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.QuantumAffine.Transfer.AffineWords

/-!
# The right ideals of the raising and of the lowering generators

Let `C` be an indecomposable Cartan datum of finite type and `q` not a root of unity.  The Borel
algebra, which the raising generators `e_i` of the affine diagram and the `k_i^{±1}` generate, meets
the right ideal that the lowering generators generate in zero.  Its homogeneous elements of nonzero
weight or degree lie in the right ideal that the raising generators generate.

## Main definitions

* `FurtherNotions.raisingIdeal`: the right ideal of the raising generators.

## Main statements

* `FurtherNotions.mem_raisingIdeal_of_piece`: the homogeneous elements.
* `FurtherNotions.eq_zero_of_flip_mem_raisingIdeal`: the Borel algebra and the lowering generators.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop TensorProduct
open Finsupp (single linearCombination)

namespace FurtherNotions

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable} (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hq hΨ

/-- The parts with a fixed number of lowering generators of a combination that acts by zero
vanish. -/
theorem triangularSum_filter_eq_zero {X : List (Option I) × List (Option I) × (I → ℤ) →₀ ℂ}
    (hX : ∀ V : TypeOneModule C q, V.loopEnd (Ψ (triangularSum q hC hind X)) = 0) (n : ℕ) :
    triangularSum q hC hind (X.filter fun s => s.1.length = n) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ s ∈ X.support, s.1.length < N :=
    ⟨X.support.sup (fun s => s.1.length) + 1, fun s hs =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun s => s.1.length) hs)⟩
  induction N generalizing X with
  | zero =>
    rw [Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun s hs =>
      Nat.not_lt_zero _ (hN s hs)), Finsupp.filter_zero, map_zero]
  | succ N ih =>
    have h0 := triangularSum_leading_eq_zero hq hΨ (fun s hs => Nat.le_of_lt_succ (hN s hs)) hX
    rcases eq_or_ne n N with rfl | hn
    · exact h0
    have hX' := congrArg (triangularSum q hC hind)
      (X.filter_add_filter_not fun s => s.1.length = N)
    rw [map_add, h0, zero_add] at hX'
    have h := ih (X := X.filter fun s => ¬ s.1.length = N) (fun V => by rw [hX', hX]) fun s hs => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hs
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (hN s hs.1)) hs.2
    convert h using 2
    refine Finsupp.ext fun s => ?_
    simp only [Finsupp.filter_apply]
    split_ifs with h1 h2
    exacts [absurd (h1.symm.trans h2) hn, rfl, rfl]

/-- The affine quantum group maps onto the quantum loop algebra. -/
theorem surjective_of_isAffineHom : Function.Surjective Ψ := by
  obtain ⟨c, hc, hc'⟩ := hΨ.map_F_none
  intro y
  obtain ⟨w, rfl⟩ := toLoop_surjective y
  refine (AlgHom.mem_range Ψ).1 (map_mem_of_drinfeldJimbo (S := Ψ.range) toLoop_cHalf hC hind
    (not_isOfFinOrder_qPow hq) hΨ.path (fun s i => ?_) (fun s i => ?_) ⟨_, hΨ.map_E_none⟩ ?_ w)
  · refine (AlgHom.mem_range Ψ).2 ⟨Uq.K ℂ q _ ((s : ℤ) • single (some i) 1), ?_⟩
    rw [hΨ.map_K, map_zsmul, CartanDatum.finiteWeight_single_some, ← Pi.single_smul, smul_eq_mul,
      mul_one, kWeight_single]
    obtain rfl | rfl := Int.units_eq_one_or s
    · rw [Units.val_one, zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  · obtain rfl | rfl := Int.units_eq_one_or s
    exacts [⟨_, hΨ.map_E i⟩, ⟨_, hΨ.map_F i⟩]
  · rw [← inv_smul_smul₀ hc (toLoop C q (fZero C q l j)), ← hc']
    exact Ψ.range.smul_mem ⟨_, rfl⟩ _


/-- Every element of the quantum loop algebra is a combination of triangular monomials. -/
theorem exists_triangularSum (y : QuantumLoop C q) :
    ∃ X, Ψ (triangularSum q hC hind X) = y := by
  obtain ⟨z, rfl⟩ := surjective_of_isAffineHom hq hΨ y
  have hz : z ∈ Submodule.span ℂ (Set.range (triangular q _)) :=
    span_triangular q (RootDatum.rootLattice (C.affineExtension hC hind)) ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨X, hX⟩ := ha
    obtain ⟨Y, hY⟩ := hb
    exact ⟨X + Y, by simp [hX, hY]⟩
  | smul c a _ ha =>
    obtain ⟨X, hX⟩ := ha
    exact ⟨c • X, by simp [hX]⟩
  | mem a ha =>
    obtain ⟨⟨w, w', μ⟩, rfl⟩ := ha
    refine ⟨single (w, w', C.finiteWeight μ) 1, ?_⟩
    simp [triangularSum, triangular, hΨ.map_K, finiteWeight_affineWeight]

/-- **The Borel algebra meets the right ideal of the lowering generators in zero.** -/
theorem eq_zero_of_mem_borel_of_mem_span {b : QuantumLoop C q} (hb : b ∈ borel C q)
    (hb' : b ∈ Submodule.span (QuantumLoop C q)ᵐᵒᵖ (Set.range fun o => Ψ (Uq.F ℂ q _ o))) :
    b = 0 := by
  classical
  obtain ⟨X, hX, rfl⟩ : ∃ X, (∀ s ∈ X.support, s.1.length = 0) ∧
      Ψ (triangularSum q hC hind X) = b := by
    obtain ⟨e₀, f₀, hpair, c, hc⟩ := exists_isNodeZeroPair_of_path hC hind hq hΨ.path
    have hE : ∀ w : List (Option I), ∃ d : ℂ, ((w.map (nodeE C q e₀)).prod : QuantumLoop C q) =
        d • Ψ (w.map (Uq.E ℂ q _)).prod := fun w => by
      induction w with
      | nil => exact ⟨1, by simp⟩
      | cons o w ih =>
        obtain ⟨d, hd⟩ := ih
        obtain ⟨d', hd'⟩ : ∃ d' : ℂ, (nodeE C q e₀ o : QuantumLoop C q) =
            d' • Ψ (Uq.E ℂ q _ o) := by
          cases o with
          | none => exact ⟨c, by rw [hΨ.map_E_none, ← hc]; rfl⟩
          | some i => exact ⟨1, by rw [hΨ.map_E, one_smul]; rfl⟩
        exact ⟨d' * d, by simp [hd, hd', smul_smul, mul_comm]⟩
    suffices h : wordSpan C q e₀ ≤ (Finsupp.supported ℂ ℂ {s | s.1.length = 0}).map
        (Ψ.toLinearMap ∘ₗ triangularSum q hC hind) from h (borel_le_wordSpan hpair hC hq hb)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨w, μ⟩, rfl⟩
    obtain ⟨d, hd⟩ := hE w
    refine ⟨single ([], w, μ) d, Finsupp.single_mem_supported _ _ rfl, ?_⟩
    simp [triangularSum, triangular, hd, hΨ.map_K, finiteWeight_affineWeight]
    rfl
  obtain ⟨Y, hY, hXY⟩ : ∃ Y, (∀ s ∈ Y.support, s.1.length ≠ 0) ∧
      Ψ (triangularSum q hC hind Y) = Ψ (triangularSum q hC hind X) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hb'
    choose Y hY using fun o => exists_triangularSum hq hΨ (c o).unop
    refine ⟨∑ o, (Y o).mapDomain fun s => (o :: s.1, s.2), fun s hs => ?_, ?_⟩
    · obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by simpa using hs : ∑ o, (Y o).mapDomain (fun s => (o :: s.1, s.2)) s ≠ 0)
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ho))
      simp
    · rw [← hc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← MulOpposite.op_unop (c o), op_smul_eq_mul, ← hY, ← map_mul]
      refine congrArg Ψ ?_
      rw [triangularSum, Finsupp.linearCombination_mapDomain]
      simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, triangular, mul_assoc]
  have h := triangularSum_filter_eq_zero hq hΨ (X := X - Y)
    (fun V => by rw [map_sub, map_sub, hXY, sub_self, map_zero]) 0
  rw [Finsupp.filter_sub, (Finsupp.filter_eq_self_iff _ _).2 fun s hs => hX s (by simpa using hs),
    (Finsupp.filter_eq_zero_iff _ _).2 fun s hs => by_contra fun h => hY s (by simpa using h) hs,
    sub_zero] at h
  rw [h, map_zero]


end FurtherNotions

namespace FurtherNotions

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- The right ideal of the quantum loop algebra that the raising generators `e_i` of the nodes of
the affine diagram generate. -/
def raisingIdeal : Submodule (QuantumLoop C q)ᵐᵒᵖ (QuantumLoop C q) :=
  Submodule.span _ {y | (∃ i, y = toLoop C q (x C q 1 i 0)) ∨
    ∃ l j, IsHighestRootPath C l j ∧ y = toLoop C q (eZero C q l j)}

variable {C q}

/-- The ideal is stable under multiplication on the right. -/
theorem mul_mem_raisingIdeal {y : QuantumLoop C q} (hy : y ∈ raisingIdeal C q)
    (a : QuantumLoop C q) : y * a ∈ raisingIdeal C q :=
  (raisingIdeal C q).smul_mem (MulOpposite.op a) hy

/-- The generators of the nodes lie in the ideal. -/
theorem nodeE_mem_raisingIdeal {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hpair : IsNodeZeroPair C q e₀ f₀) (o : Option I) :
    (nodeE C q e₀ o : QuantumLoop C q) ∈ raisingIdeal C q := by
  cases o with
  | none =>
    obtain ⟨l, j, hpath, ⟨c, hc⟩, -, -⟩ := hpair
    show (e₀ : QuantumLoop C q) ∈ _
    rw [hc]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (.inr ⟨l, j, hpath, rfl⟩))
  | some i => exact Submodule.subset_span (.inl ⟨i, rfl⟩)

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **A homogeneous element of the Borel algebra of nonzero weight or degree lies in the ideal of
the raising generators.** -/
theorem mem_raisingIdeal_of_piece {b : QuantumLoop C q} (hb : b ∈ borel C q) {μ : I → ℤ} {n : ℤ}
    (hp : b ∈ piece C q μ n) (h : μ ≠ 0 ∨ n ≠ 0) : b ∈ raisingIdeal C q := by
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind (not_isOfFinOrder_qPow hq)
  obtain ⟨e₀, f₀, hpair, -⟩ := exists_isNodeZeroPair_of_path hC hind hq hpath
  suffices h : Submodule.span ℂ _ ≤ (raisingIdeal C q).restrictScalars ℂ from
    h (mem_span_words hpair hC hq hb hp)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨w, ν⟩, ⟨h1, h2⟩, rfl⟩
  cases w with
  | nil => exact (h.elim (fun h => h h1.symm) fun h => h h2.symm).elim
  | cons o w =>
    simp only [List.map_cons, List.prod_cons, MulMemClass.coe_mul, mul_assoc]
    exact mul_mem_raisingIdeal (nodeE_mem_raisingIdeal hpair o) _

/-- **The Borel algebra meets the right ideal of the lowering generators in zero.** -/
theorem eq_zero_of_flip_mem_raisingIdeal {b : QuantumLoop C q} (hb : b ∈ borel C q)
    (h : Loop.flip C q b ∈ raisingIdeal C q) : b = 0 := by
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind (not_isOfFinOrder_qPow hq)
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  refine eq_zero_of_mem_borel_of_mem_span hq hΨ hb ?_
  rw [← flip_flip b]
  obtain ⟨d, hd, hde⟩ := exists_flip_F hq hΨ
  have hE : ∀ o, Loop.flip C q (Ψ (Uq.E ℂ q _ o)) ∈
      Submodule.span (QuantumLoop C q)ᵐᵒᵖ (Set.range fun o => Ψ (Uq.F ℂ q _ o)) := fun o => by
    rw [← inv_smul_smul₀ (hd o) (Ψ (Uq.E ℂ q _ o)), ← hde, map_smul, Loop.flip_flip]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  generalize Loop.flip C q b = y at h ⊢
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [← MulOpposite.op_unop a, op_smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (MulOpposite.op _) hy
  | mem y hy =>
    obtain ⟨i, rfl⟩ | ⟨l', j', hpath', rfl⟩ := hy
    · rw [← hΨ.map_E]
      exact hE _
    · obtain ⟨c, hc⟩ := eZero_proportional hC hq hpath hpath'
      rw [hc, map_smul, ← hΨ.map_E_none]
      exact Submodule.smul_of_tower_mem _ _ (hE none)

end FurtherNotions

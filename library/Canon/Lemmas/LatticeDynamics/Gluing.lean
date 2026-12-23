/-
Gluing the flows of the terms inside regions along strips around their boundaries.
-/
import Canon.Lemmas.LatticeDynamics.VolumeLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gluing flows along strips

Let the regions `R i` be disjoint, let the strips `S j` be disjoint, and suppose that the products
`√(F a x * F x c)` over sites with `a`, `x` in no common region and `x`, `c` in no common strip have
bounded sums.  The time-one flow of a dominated path is then conjugation by a unitary after the
flow of the terms inside regions, followed by the inverse flow of those inside a region and a strip
and by the flow of those inside strips.  In the interaction picture the terms crossing the regions
differ from those of the strips by summable ones, by the Lieb–Robinson bound.

* `LatticeDynamics.exists_summable_gluing_bound`: the crossing terms that remain are summable.
* `LatticeDynamics.exists_gluing`: the gluing lemma.
-/

open Set Filter Finset MeasureTheory
open scoped Topology CStarAlgebra

namespace LatticeDynamics

/-- In a set inside no member of a disjoint family, every site has a partner in no common
member. -/
theorem exists_mem_forall_not_and {V κ : Type*} {R : κ → Set V}
    (hR : Pairwise (Function.onFun Disjoint R)) {X : Finset V} (hX : ¬∃ i, (X : Set V) ⊆ R i)
    {x : V} (hx : x ∈ X) : ∃ a ∈ X, ∀ i, ¬(a ∈ R i ∧ x ∈ R i) := by
  by_cases h : ∃ i, x ∈ R i
  · obtain ⟨i₀, hi₀⟩ := h
    obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 (not_exists.1 hX i₀)
    refine ⟨a, ha, fun i hi => ha' ?_⟩
    obtain rfl := hR.eq (Set.not_disjoint_iff.2 ⟨x, hi.2, hi₀⟩)
    exact hi.1
  · exact ⟨x, hx, fun i hi => h ⟨i, hi.2⟩⟩

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} {F : V → V → ℝ} {b : Finset V → ℝ}
  {Φ : Finset V → ℝ → A} {κ σ : Type*} {R : κ → Set V} {S : σ → Set V}
  (hR : Pairwise (Function.onFun Disjoint R)) (hS : Pairwise (Function.onFun Disjoint S)) {C : ℝ}
  (hRS : ∀ T : Finset (V × V × V), (∀ p ∈ T, (∀ i, ¬(p.1 ∈ R i ∧ p.2.1 ∈ R i)) ∧
    ∀ j, ¬(p.2.1 ∈ S j ∧ p.2.2 ∈ S j)) → ∑ p ∈ T, √(F p.1 p.2.1 * F p.2.1 p.2.2) ≤ C)

section
include hR hS hRS

open scoped Classical in
/-- The terms inside neither a region nor a strip are summable. -/
theorem summable_crossing (hΦ : IsDominatedPath P F b Φ) :
    Summable fun X : Finset V =>
      if (∃ i, (X : Set V) ⊆ R i) ∨ ∃ j, (X : Set V) ⊆ S j then 0 else b X := by
  obtain ⟨K, hK0, hK⟩ := hΦ.pair
  have hb := hΦ.bound_nonneg
  refine summable_of_sum_le (fun X => by dsimp only; split_ifs <;> [exact le_rfl; exact hb X])
    (c := b ∅ + K * C) fun 𝒳 => ?_
  set U := 𝒳.biUnion id
  set T := (U ×ˢ U ×ˢ U).filter fun p => (∀ i, ¬(p.1 ∈ R i ∧ p.2.1 ∈ R i)) ∧
    ∀ j, ¬(p.2.1 ∈ S j ∧ p.2.2 ∈ S j) with hT'
  set f : Finset V → V × V × V → ℝ := fun X p =>
    if p.1 ∈ X ∧ p.2.1 ∈ X ∧ p.2.2 ∈ X then b X else 0
  have hfnn : ∀ X p, 0 ≤ f X p := fun X p => by
    simp only [f]
    split_ifs <;> [exact hb X; exact le_rfl]
  calc _ ≤ ∑ X ∈ 𝒳, ((if X = ∅ then b X else 0) + ∑ p ∈ T, f X p) := by
        refine sum_le_sum fun X hX => ?_
        split_ifs with hq h h
        · exact add_nonneg (hb X) (sum_nonneg fun p _ => hfnn X p)
        · exact add_nonneg le_rfl (sum_nonneg fun p _ => hfnn X p)
        · exact le_add_of_nonneg_right (sum_nonneg fun p _ => hfnn X p)
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 h
          obtain ⟨hq0, hqS⟩ := not_or.1 hq
          obtain ⟨a, ha, hax⟩ := exists_mem_forall_not_and hR hq0 hx
          obtain ⟨c, hc, hxc⟩ := exists_mem_forall_not_and hS hqS hx
          have hU : ∀ y ∈ X, y ∈ U := Finset.subset_biUnion_of_mem id hX
          have hp : (a, x, c) ∈ T := Finset.mem_filter.2 ⟨Finset.mk_mem_product (hU a ha)
            (Finset.mk_mem_product (hU x hx) (hU c hc)), hax, fun j hj => hxc j ⟨hj.2, hj.1⟩⟩
          refine le_add_of_nonneg_of_le le_rfl
            (le_trans ?_ (single_le_sum (fun p _ => hfnn X p) hp))
          simp [f, ha, hx, hc]
    _ = (∑ X ∈ 𝒳, if X = ∅ then b X else 0) + ∑ p ∈ T, ∑ X ∈ 𝒳, f X p := by
        rw [sum_add_distrib, sum_comm (s := 𝒳) (t := T)]
    _ ≤ b ∅ + ∑ p ∈ T, K * √(F p.1 p.2.1 * F p.2.1 p.2.2) := by
        refine add_le_add ?_ (sum_le_sum fun p _ => ?_)
        · rw [Finset.sum_ite_eq' 𝒳 ∅ b]
          split_ifs <;> [exact le_rfl; exact hb ∅]
        · simp only [f, ← sum_filter]
          set s := ∑ X ∈ 𝒳 with p.1 ∈ X ∧ p.2.1 ∈ X ∧ p.2.2 ∈ X, b X
          have h1 : s ≤ K * F p.1 p.2.1 := hK _ _ _ fun X hX =>
            ⟨(Finset.mem_filter.1 hX).2.1, (Finset.mem_filter.1 hX).2.2.1⟩
          have h2 : s ≤ K * F p.2.1 p.2.2 := hK _ _ _ fun X hX => (Finset.mem_filter.1 hX).2.2
          have hs0 : 0 ≤ s := sum_nonneg fun X _ => hb X
          calc s = √(s * s) := (Real.sqrt_mul_self hs0).symm
            _ ≤ √(K * F p.1 p.2.1 * (K * F p.2.1 p.2.2)) :=
              Real.sqrt_le_sqrt (mul_le_mul h1 h2 hs0 (hs0.trans h1))
            _ = √(K * K * (F p.1 p.2.1 * F p.2.1 p.2.2)) := by ring_nf
            _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hK0]
    _ ≤ b ∅ + K * C := by
        rw [← mul_sum]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hRS T fun p hp => (Finset.mem_filter.1 hp).2) hK0)

open scoped Classical in
/-- The bounds of the terms inside a strip and no region, times those of the terms inside no strip
and their interaction, have bounded sums. -/
theorem exists_sum_crossing_le (hF : IsSummableWeight F) (hΦ : IsDominatedPath P F b Φ) :
    ∃ D, ∀ 𝒳 𝒴 : Finset (Finset V),
      (∀ X ∈ 𝒳, (¬∃ i, (X : Set V) ⊆ R i) ∧ ∃ j, (X : Set V) ⊆ S j) →
      (∀ Y ∈ 𝒴, ¬∃ j, (Y : Set V) ⊆ S j) → ∑ X ∈ 𝒳, ∑ Y ∈ 𝒴, b X *
        (b Y * ((if (Y ∩ X).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X, ∑ y ∈ Y, F x y)) ≤ D := by
  obtain ⟨K, hK0, hK⟩ := hΦ.pair
  obtain ⟨C₁, hC₁, hconv⟩ := hF.convolution
  have hb := hΦ.bound_nonneg
  refine ⟨K * K * (1 + C₁) * C ^ 2, fun 𝒳 𝒴 h𝒳 h𝒴 => ?_⟩
  set U := (𝒳 ∪ 𝒴).biUnion id
  set T := (U ×ˢ U ×ˢ U).filter fun p => (∀ i, ¬(p.1 ∈ R i ∧ p.2.1 ∈ R i)) ∧
    ∀ j, ¬(p.2.1 ∈ S j ∧ p.2.2 ∈ S j) with hT'
  set f : Finset V → V × V × V → ℝ := fun X p => if p.1 ∈ X ∧ p.2.1 ∈ X then b X else 0
  set g : Finset V → V × V × V → ℝ := fun Y p => if p.2.2 ∈ Y then
    b Y * ((if p.2.1 ∈ Y then 1 else 0) + ∑ y ∈ Y, F p.2.1 y) else 0
  have hfnn : ∀ X p, 0 ≤ f X p := fun X p => by
    simp only [f]
    split_ifs <;> [exact hb X; exact le_rfl]
  have hgnn : ∀ Y p, 0 ≤ g Y p := fun Y p => by
    simp only [g]
    split_ifs <;> [skip; skip; exact le_rfl] <;>
      exact mul_nonneg (hb Y) (add_nonneg (by norm_num) (sum_nonneg fun y _ => hF.nonneg _ y))
  have hpt : ∀ X ∈ 𝒳, ∀ Y ∈ 𝒴, b X * (b Y * ((if (Y ∩ X).Nonempty then (1 : ℝ) else 0) +
      ∑ x ∈ X, ∑ y ∈ Y, F x y)) ≤ ∑ p ∈ T, f X p * g Y p := fun X hX Y hY => by
    obtain ⟨hX0, j₀, hj₀⟩ := h𝒳 X hX
    obtain ⟨c, hc, hc'⟩ := Set.not_subset.1 (not_exists.1 (h𝒴 Y hY) j₀)
    rw [Finset.mem_coe] at hc
    choose a ha hax using fun x : X => exists_mem_forall_not_and hR hX0 x.2
    have hmem : ∀ Z ∈ 𝒳 ∪ 𝒴, ∀ z ∈ Z, z ∈ U := fun Z hZ => Finset.subset_biUnion_of_mem id hZ
    have hsub : (X.attach.image fun x => (a x, x.1, c)) ⊆ T := fun p hp => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
      refine Finset.mem_filter.2 ⟨Finset.mk_mem_product (hmem X (mem_union_left _ hX) _ (ha x))
        (Finset.mk_mem_product (hmem X (mem_union_left _ hX) _ x.2)
          (hmem Y (mem_union_right _ hY) _ hc)), hax x, fun j hj => hc' ?_⟩
      obtain rfl := hS.eq (Set.not_disjoint_iff.2 ⟨x, hj.1, hj₀ x.2⟩)
      exact hj.2
    calc b X * (b Y * ((if (Y ∩ X).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X, ∑ y ∈ Y, F x y))
        ≤ b X * (b Y * ∑ x ∈ X, ((if x ∈ Y then 1 else 0) + ∑ y ∈ Y, F x y)) := by
          rw [sum_add_distrib]
          gcongr
          · exact hb X
          · exact hb Y
          split_ifs with h
          · obtain ⟨x, hx⟩ := h
            rw [Finset.mem_inter] at hx
            exact le_trans (by rw [if_pos hx.1]) (single_le_sum
              (f := fun x => if x ∈ Y then (1 : ℝ) else 0)
              (fun x _ => by split_ifs <;> norm_num) hx.2)
          · exact sum_nonneg fun x _ => by split_ifs <;> norm_num
      _ = ∑ p ∈ X.attach.image fun x => (a x, x.1, c), f X p * g Y p := by
          rw [Finset.sum_image fun x _ y _ h => Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).1,
            mul_sum, mul_sum, ← Finset.sum_attach]
          exact sum_congr rfl fun x _ => by simp [f, g, ha x, hc]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hfnn X p) (hgnn Y p)
  calc _ ≤ ∑ X ∈ 𝒳, ∑ Y ∈ 𝒴, ∑ p ∈ T, f X p * g Y p :=
        sum_le_sum fun X hX => sum_le_sum fun Y hY => hpt X hX Y hY
    _ = ∑ p ∈ T, (∑ X ∈ 𝒳, f X p) * ∑ Y ∈ 𝒴, g Y p := by
        simp_rw [sum_mul_sum]
        rw [sum_comm (s := T)]
        exact sum_congr rfl fun X _ => sum_comm
    _ ≤ ∑ p ∈ T, K * F p.1 p.2.1 * (K * (1 + C₁) * F p.2.1 p.2.2) := by
        refine sum_le_sum fun p _ => mul_le_mul ?_ ?_ (sum_nonneg fun Y _ => hgnn Y p)
          (mul_nonneg hK0 (hF.nonneg _ _))
        · simp only [f, ← sum_filter]
          exact hK _ _ _ fun X hX => (Finset.mem_filter.1 hX).2
        set W := 𝒴.biUnion id
        calc ∑ Y ∈ 𝒴, g Y p = ∑ Y ∈ 𝒴, ((if p.2.1 ∈ Y ∧ p.2.2 ∈ Y then b Y else 0) +
              ∑ y ∈ W, F p.2.1 y * if y ∈ Y ∧ p.2.2 ∈ Y then b Y else 0) := by
              refine sum_congr rfl fun Y hY => ?_
              have hW : Y ⊆ W := Finset.subset_biUnion_of_mem id hY
              by_cases hc : p.2.2 ∈ Y
              · simp only [g, hc, if_true, and_true, mul_add, mul_ite, mul_one, mul_zero]
                rw [mul_sum, ← sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.2 hW]
                exact congrArg _ (sum_congr rfl fun y _ => mul_comm _ _)
              · simp [g, hc]
          _ = (∑ Y ∈ 𝒴 with p.2.1 ∈ Y ∧ p.2.2 ∈ Y, b Y) +
              ∑ y ∈ W, F p.2.1 y * ∑ Y ∈ 𝒴 with y ∈ Y ∧ p.2.2 ∈ Y, b Y := by
              rw [sum_add_distrib, sum_comm (s := 𝒴) (t := W)]
              simp only [sum_filter, mul_sum]
          _ ≤ K * F p.2.1 p.2.2 + ∑ y ∈ W, F p.2.1 y * (K * F y p.2.2) :=
              add_le_add (hK _ _ _ fun Y hY => (Finset.mem_filter.1 hY).2)
                (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                  (hK _ _ _ fun Y hY => (Finset.mem_filter.1 hY).2) (hF.nonneg _ _))
          _ ≤ K * F p.2.1 p.2.2 + K * (C₁ * F p.2.1 p.2.2) := by
              refine add_le_add le_rfl (le_trans (le_of_eq ?_)
                (mul_le_mul_of_nonneg_left (hconv _ _ W) hK0))
              rw [mul_sum]
              exact sum_congr rfl fun y _ => by ring
          _ = _ := by ring
    _ = K * K * (1 + C₁) * ∑ p ∈ T, √(F p.1 p.2.1 * F p.2.1 p.2.2) ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [Real.sq_sqrt (mul_nonneg (hF.nonneg _ _) (hF.nonneg _ _))]
        ring
    _ ≤ K * K * (1 + C₁) * (∑ p ∈ T, √(F p.1 p.2.1 * F p.2.1 p.2.2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg fun p _ => Real.sqrt_nonneg _)
          (by positivity)
    _ ≤ K * K * (1 + C₁) * C ^ 2 := by
        gcongr
        exact hRS T fun p hp => (Finset.mem_filter.1 hp).2

open scoped Classical in
/-- **The terms left after subtracting those of the strips are summable**: the evolution of a term
crossing the regions, less, if it is inside a strip, its evolution by the terms inside a strip. -/
theorem exists_summable_gluing_bound (hP : IsLocalNet P) (hF : IsSummableWeight F)
    (hΦ : IsDominatedPath P F b Φ) :
    ∃ d : Finset V → ℝ, Summable d ∧ (∀ X, 0 ≤ d X) ∧ ∀ Λ U₀ US₀,
      IsVolumePropagator (fun X t => if ∃ i, (X : Set V) ⊆ R i then Φ X t else 0) Λ U₀ →
      IsVolumePropagator (fun X t =>
        if (∃ i, (X : Set V) ⊆ R i) ∧ ∃ j, (X : Set V) ⊆ S j then Φ X t else 0) Λ US₀ →
      ∀ X : Finset V, (¬∃ i, (X : Set V) ⊆ R i) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖star (U₀ 0 t) * Φ X t * U₀ 0 t -
          (if ∃ j, (X : Set V) ⊆ S j then star (US₀ 0 t) * Φ X t * US₀ 0 t else 0)‖ ≤ d X := by
  let q₀ : Finset V → Prop := fun X => ∃ i, (X : Set V) ⊆ R i
  let qS : Finset V → Prop := fun X => ∃ j, (X : Set V) ⊆ S j
  have hΨ₀ := hΦ.restrict q₀
  have hΨS := hΦ.restrict fun X => q₀ X ∧ qS X
  obtain ⟨M, hM0, hM⟩ := exists_norm_commutator_conj_le hP hF hΨS
  obtain ⟨D, hD⟩ := exists_sum_crossing_le hR hS hRS hF hΦ
  have hb := hΦ.bound_nonneg
  set w : Finset V → Finset V → ℝ := fun X Y =>
    (if (Y ∩ X).Nonempty then (1 : ℝ) else 0) + ∑ x ∈ X, ∑ y ∈ Y, F x y
  set e : Finset V → Finset V → ℝ := fun X Y => if qS Y then 0 else b Y * w X Y
  have hw : ∀ X Y, 0 ≤ w X Y := fun X Y => add_nonneg (by split_ifs <;> norm_num)
    (sum_nonneg fun x _ => sum_nonneg fun y _ => hF.nonneg x y)
  have he : ∀ X Y, 0 ≤ e X Y := fun X Y => by
    simp only [e]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (hb Y) (hw X Y)]
  have hes : ∀ X, Summable (e X) := fun X =>
    (hΦ.summable_meeting hF X).of_nonneg_of_le (he X) fun Y => by
      show e X Y ≤ b Y * w X Y
      by_cases h : qS Y
      · simpa [e, h] using mul_nonneg (hb Y) (hw X Y)
      · simp [e, h]
  set d₁ : Finset V → ℝ := fun X => if ¬q₀ X ∧ qS X then 2 * M * (b X * ∑' Y, e X Y) else 0
  have hd₁ : ∀ X, 0 ≤ d₁ X := fun X => by
    simp only [d₁]
    split_ifs <;> [exact mul_nonneg (by positivity) (mul_nonneg (hb X) (tsum_nonneg (he X)));
      exact le_rfl]
  set d₂ : Finset V → ℝ := fun X => if q₀ X ∨ qS X then 0 else b X
  have hd₂ : ∀ X, 0 ≤ d₂ X := fun X => by
    simp only [d₂]
    split_ifs <;> [exact le_rfl; exact hb X]
  have hs₁ : Summable d₁ := by
    refine summable_of_sum_le hd₁ (c := 2 * M * D) fun 𝒳 => ?_
    simp only [d₁, ← sum_filter, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun X _ => (hes X).mul_left _]
    refine Real.tsum_le_of_sum_le (fun Y => sum_nonneg fun X _ => mul_nonneg (hb X) (he X Y))
      fun 𝒴 => ?_
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (hD {X ∈ 𝒳 | ¬q₀ X ∧ qS X} {Y ∈ 𝒴 | ¬qS Y}
      (fun X hX => (Finset.mem_filter.1 hX).2) fun Y hY => (Finset.mem_filter.1 hY).2)
    refine sum_congr rfl fun X _ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun Y _ => by by_cases h : qS Y <;> simp [e, w, h]
  refine ⟨fun X => d₁ X + d₂ X, hs₁.add (summable_crossing hR hS hRS hΦ),
    fun X => add_nonneg (hd₁ X) (hd₂ X), fun Λ U₀ US₀ hU₀ hUS₀ X hX t ht => ?_⟩
  by_cases hXS : qS X
  · rw [if_pos hXS]
    refine le_add_of_le_of_nonneg ?_ (hd₂ X)
    simp only [d₁, if_pos (show ¬q₀ X ∧ qS X from ⟨hX, hXS⟩)]
    set B := 2 * M * (b X * ∑' Y, e X Y)
    have hB : 0 ≤ B := mul_nonneg (by positivity) (mul_nonneg (hb X) (tsum_nonneg (he X)))
    refine (norm_conj_sub_le (hΨ₀.continuous_generator Λ) (hΨS.continuous_generator Λ)
      (hΨ₀.isSelfAdjoint_generator Λ) (hΨS.isSelfAdjoint_generator Λ) hU₀.self hU₀.mem_unitary
      hU₀.hasDerivAt hUS₀.self hUS₀.mem_unitary hUS₀.hasDerivAt hUS₀.cocycle (Φ X t) 0 t
      (fun _ => B) continuous_const fun r hr => ?_).trans ?_
    · set Z := star (US₀ r t) * Φ X t * US₀ r t
      have hr' : r ∈ Set.Icc (0 : ℝ) 1 :=
        Set.uIcc_subset_Icc (Set.left_mem_Icc.2 zero_le_one) ht hr
      set f : Finset V → A := fun Y => if q₀ Y ∧ ¬qS Y then Φ Y r else 0 with hf
      have hdiff : (-∑ Y ∈ Λ.powerset, if q₀ Y then Φ Y r else 0) -
          (-∑ Y ∈ Λ.powerset, if q₀ Y ∧ qS Y then Φ Y r else 0) = -∑ Y ∈ Λ.powerset, f Y := by
        rw [← neg_sub', ← sum_sub_distrib]
        refine congrArg _ (sum_congr rfl fun Y _ => ?_)
        by_cases h₀ : q₀ Y <;> by_cases h₁ : qS Y <;> simp [hf, h₀, h₁]
      rw [hdiff]
      calc ‖(-∑ Y ∈ Λ.powerset, f Y) * Z - Z * (-∑ Y ∈ Λ.powerset, f Y)‖
          ≤ ∑ Y ∈ Λ.powerset, ‖f Y * Z - Z * f Y‖ := by
            refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
            rw [← norm_neg]
            congr 1
            simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, neg_mul, mul_neg, neg_sub_neg,
              neg_sub]
        _ ≤ ∑ Y ∈ Λ.powerset, 2 * M * (b X * e X Y) := by
            refine sum_le_sum fun Y _ => ?_
            by_cases h₁ : qS Y
            · simp [hf, e, h₁]
            have hmem : f Y ∈ P Y := by
              simp only [hf]
              split_ifs <;> [exact hΦ.mem Y r; exact zero_mem _]
            have hle : ‖f Y‖ ≤ b Y := by
              simp only [hf]
              split_ifs <;> [exact hΦ.norm_le Y r; simpa using hb Y]
            refine (hM Λ US₀ hUS₀ X _ (hΦ.mem X t) Y _ hmem r hr' t ht).trans ?_
            simp only [e, if_neg h₁]
            calc 2 * ‖Φ X t‖ * M * (‖f Y‖ * w X Y) ≤ 2 * b X * M * (b Y * w X Y) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (hΦ.norm_le X t) two_pos.le) hM0.le)
                    (mul_le_mul_of_nonneg_right hle (hw X Y))
                    (mul_nonneg (norm_nonneg _) (hw X Y))
                    (mul_nonneg (mul_nonneg two_pos.le (hb X)) hM0.le)
              _ = _ := by ring
        _ ≤ B := by
            rw [← mul_sum, ← mul_sum]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((hes X).sum_le_tsum _ fun Y _ => he X Y) (hb X)) (by positivity)
    · rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul, abs_of_nonneg hB, sub_zero,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left hB ht.2
  · rw [if_neg hXS, sub_zero]
    refine le_add_of_nonneg_of_le (hd₁ X) ?_
    simp only [d₂, if_neg (show ¬(q₀ X ∨ qS X) from not_or.2 ⟨hX, hXS⟩)]
    exact (norm_star_mul_mul_le (hU₀.mem_unitary 0 t) _).trans (hΦ.norm_le X t)

end

omit [DecidableEq V] in
/-- Conjugations that converge at the limit of a family converge along the family. -/
theorem tendsto_conj {ι : Type*} {l : Filter ι} {u x : ι → A} {x₀ y : A}
    (hu : ∀ i, u i ∈ unitary A) (hx : Tendsto x l (𝓝 x₀))
    (hy : Tendsto (fun i => star (u i) * x₀ * u i) l (𝓝 y)) :
    Tendsto (fun i => star (u i) * x i * u i) l (𝓝 y) := by
  have h : Tendsto (fun i => star (u i) * (x i - x₀) * u i) l (𝓝 0) :=
    squeeze_zero_norm (fun i => norm_star_mul_mul_le (hu i) _)
      (tendsto_iff_norm_sub_tendsto_zero.1 hx)
  simpa [mul_sub, sub_mul] using h.add hy

open scoped Classical in
/-- **Gluing.**  The flow of all terms is conjugation by a unitary after the flow of the terms
inside regions, followed by the inverse flow of those inside a region and a strip and by the flow
of those inside strips; every endomorphism fixing the terms fixes this unitary. -/
theorem exists_gluing [Countable V] (hP : IsLocalNet P) (hPd : Dense (⋃ X, (P X : Set A)))
    (hF : IsSummableWeight F) (hΦ : IsDominatedPath P F b Φ)
    (hR : Pairwise (Function.onFun Disjoint R)) (hS : Pairwise (Function.onFun Disjoint S))
    (hRS : ∃ C, ∀ T : Finset (V × V × V), (∀ p ∈ T, (∀ i, ¬(p.1 ∈ R i ∧ p.2.1 ∈ R i)) ∧
      ∀ j, ¬(p.2.1 ∈ S j ∧ p.2.2 ∈ S j)) → ∑ p ∈ T, √(F p.1 p.2.1 * F p.2.1 p.2.2) ≤ C)
    {U U₀ US US₀ : Finset V → ℝ → ℝ → A} (hU : ∀ Λ, IsVolumePropagator Φ Λ (U Λ))
    (hU₀ : ∀ Λ,
      IsVolumePropagator (fun X t => if ∃ i, (X : Set V) ⊆ R i then Φ X t else 0) Λ (U₀ Λ))
    (hUS : ∀ Λ,
      IsVolumePropagator (fun X t => if ∃ j, (X : Set V) ⊆ S j then Φ X t else 0) Λ (US Λ))
    (hUS₀ : ∀ Λ, IsVolumePropagator (fun X t =>
      if (∃ i, (X : Set V) ⊆ R i) ∧ ∃ j, (X : Set V) ⊆ S j then Φ X t else 0) Λ (US₀ Λ))
    {τ τ₀ τS τS₀ : A ≃⋆ₐ[ℂ] A}
    (hτ : ∀ a, Tendsto (fun Λ => star (U Λ 0 1) * a * U Λ 0 1) atTop (𝓝 (τ a)))
    (hτ₀ : ∀ a, Tendsto (fun Λ => star (U₀ Λ 0 1) * a * U₀ Λ 0 1) atTop (𝓝 (τ₀ a)))
    (hτS : ∀ a, Tendsto (fun Λ => star (US Λ 0 1) * a * US Λ 0 1) atTop (𝓝 (τS a)))
    (hτS₀ : ∀ a, Tendsto (fun Λ => star (US₀ Λ 0 1) * a * US₀ Λ 0 1) atTop (𝓝 (τS₀ a))) :
    ∃ v ∈ unitary A, (∀ a, τ a = star v * τS (τS₀.symm (τ₀ a)) * v) ∧
      ∀ f : A →⋆ₐ[ℂ] A, (∀ X t, f (Φ X t) = Φ X t) → f v = v := by
  obtain ⟨C, hRS⟩ := hRS
  let q₀ : Finset V → Prop := fun X => ∃ i, (X : Set V) ⊆ R i
  let qS : Finset V → Prop := fun X => ∃ j, (X : Set V) ⊆ S j
  obtain ⟨d, hd, hd0, hdb⟩ := exists_summable_gluing_bound hR hS hRS hP hF hΦ
  have hΨS := hΦ.restrict qS
  have hΨ₀ := hΦ.restrict q₀
  have hΨS₀ := hΦ.restrict fun X => q₀ X ∧ qS X
  have hUS₀' : ∀ Λ, IsVolumePropagator
      (fun X t => if q₀ X then (if qS X then Φ X t else 0) else 0) Λ (US₀ Λ) := fun Λ => by
    simpa only [← ite_and] using hUS₀ Λ
  obtain ⟨α₀, hα₀, -⟩ := exists_volumeFlow hP hPd hF hΨ₀ hU₀
  obtain ⟨αS, hαS, -⟩ := exists_volumeFlow hP hPd hF hΨS hUS
  obtain ⟨αS₀, hαS₀, hinv⟩ := exists_volumeFlow hP hPd hF hΨS₀ hUS₀
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  set W : Finset V → ℝ → A := fun Λ t => star (U₀ Λ 0 t) * U Λ 0 t
  set WS : Finset V → ℝ → A := fun Λ t => star (US₀ Λ 0 t) * US Λ 0 t
  set Z : Finset V → ℝ → A := fun Λ t => star (WS Λ t) * W Λ t
  set D : Finset V → Finset V → ℝ → A := fun Λ X t =>
    if q₀ X then 0 else star (U₀ Λ 0 t) * Φ X t * U₀ Λ 0 t -
      if qS X then star (US₀ Λ 0 t) * Φ X t * US₀ Λ 0 t else 0
  set K : Finset V → ℝ → A := fun Λ t => ∑ X ∈ Λ.powerset, D Λ X t with hKdef
  set H : Finset V → ℝ → A := fun Λ t => star (WS Λ t) * K Λ t * WS Λ t
  have hWu : ∀ Λ t, W Λ t ∈ unitary A := fun Λ t =>
    mul_mem (Unitary.star_mem ((hU₀ Λ).mem_unitary 0 t)) ((hU Λ).mem_unitary 0 t)
  have hWSu : ∀ Λ t, WS Λ t ∈ unitary A := fun Λ t =>
    mul_mem (Unitary.star_mem ((hUS₀ Λ).mem_unitary 0 t)) ((hUS Λ).mem_unitary 0 t)
  have hZu : ∀ Λ t, Z Λ t ∈ unitary A := fun Λ t =>
    mul_mem (Unitary.star_mem (hWSu Λ t)) (hWu Λ t)
  have hsa : ∀ (X : Finset V) t, star (Φ X t) = Φ X t := fun X t => (hΦ.isSelfAdjoint X t).star_eq
  have hKsa : ∀ Λ t, IsSelfAdjoint (K Λ t) := fun Λ t => by
    refine isSelfAdjoint_sum _ fun X _ => ?_
    simp only [D]
    split_ifs <;> simp [isSelfAdjoint_iff, hsa, mul_assoc]
  have hHsa : ∀ Λ t, IsSelfAdjoint (H Λ t) := fun Λ t => (hKsa Λ t).conjugate' _
  have hWSc : ∀ Λ, Continuous (WS Λ) := fun Λ =>
    ((hUS₀ Λ).continuous 0).star.mul ((hUS Λ).continuous 0)
  have hHc : ∀ Λ, Continuous (H Λ) := fun Λ => by
    refine ((hWSc Λ).star.mul (continuous_finsetSum _ fun X _ => ?_)).mul (hWSc Λ)
    simp only [D]
    have hc₀ := (((hU₀ Λ).continuous 0).star.mul (hΦ.continuous X)).mul ((hU₀ Λ).continuous 0)
    split_ifs
    · exact continuous_const
    · exact hc₀.sub ((((hUS₀ Λ).continuous 0).star.mul (hΦ.continuous X)).mul
        ((hUS₀ Λ).continuous 0))
    · exact hc₀.sub continuous_const
  have hZd : ∀ Λ t, HasDerivAt (Z Λ) (Complex.I • (H Λ t * Z Λ t)) t := fun Λ t => by
    have h1 : HasDerivAt (W Λ) _ t := (hU Λ).hasDerivAt_interactionPicture hΦ q₀ (hU₀ Λ) t
    have h2 : HasDerivAt (WS Λ) _ t := (hUS Λ).hasDerivAt_interactionPicture hΨS q₀ (hUS₀' Λ) t
    refine (h2.star.mul h1).congr_deriv ?_
    set G := star (U₀ Λ 0 t) * (∑ X ∈ Λ.powerset, if q₀ X then 0 else Φ X t) * U₀ Λ 0 t
    set GS := star (US₀ Λ 0 t) *
      (∑ X ∈ Λ.powerset, if q₀ X then 0 else if qS X then Φ X t else 0) * US₀ Λ 0 t
    have hK : K Λ t = G - GS := by
      simp only [hKdef, G, GS, mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun X _ => ?_
      by_cases h₀ : q₀ X <;> by_cases h₁ : qS X <;> simp [D, h₀, h₁]
    have hGS : star GS = GS := by
      simp [GS, star_sum, mul_assoc, apply_ite star, hsa]
    have hHZ : H Λ t * Z Λ t = star (WS Λ t) * K Λ t * W Λ t := by
      simp only [H, Z, mul_assoc]
      rw [← mul_assoc (WS Λ t) (star (WS Λ t)), Unitary.mul_star_self_of_mem (hWSu Λ t), one_mul]
    change star (Complex.I • (GS * WS Λ t)) * W Λ t +
      star (WS Λ t) * (Complex.I • (G * W Λ t)) = _
    simp only [hHZ, hK, star_smul, star_mul, hGS, RCLike.star_def, Complex.conj_I, neg_smul,
      neg_mul, smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_assoc]
    abel
  have hDle : ∀ Λ X, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D Λ X t‖ ≤ d X := fun Λ X t ht => by
    simp only [D]
    by_cases h : q₀ X
    · rw [if_pos h, norm_zero]
      exact hd0 X
    · rw [if_neg h]
      exact hdb Λ _ _ (hU₀ Λ) (hUS₀ Λ) X h t ht
  have hlim : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ y, Tendsto (fun Λ => H Λ t) atTop (𝓝 y) := fun t ht => by
    set g : Finset V → A := fun X => if q₀ X then 0 else
      α₀ 0 t (Φ X t) - if qS X then αS₀ 0 t (Φ X t) else 0
    have hterm : ∀ X, Tendsto (fun Λ => if X ⊆ Λ then D Λ X t else 0) atTop (𝓝 (g X)) := fun X => by
      refine Tendsto.congr' ((eventually_ge_atTop X).mono fun Λ hΛ => (if_pos hΛ).symm) ?_
      simp only [D, g]
      split_ifs
      · exact tendsto_const_nhds
      · exact (hα₀ 0 h01 t ht _).sub (hαS₀ 0 h01 t ht _)
      · exact (hα₀ 0 h01 t ht _).sub tendsto_const_nhds
    have hK : Tendsto (fun Λ => K Λ t) atTop (𝓝 (∑' X, g X)) := by
      refine (tendsto_tsum_of_dominated_convergence hd hterm (Eventually.of_forall fun Λ X => ?_))
        |>.congr fun Λ => ?_
      · split_ifs <;> [exact hDle Λ X t ht; simpa using hd0 X]
      · rw [tsum_eq_sum (s := Λ.powerset) fun X hX => if_neg fun h => hX (Finset.mem_powerset.2 h)]
        exact sum_congr rfl fun X hX => if_pos (Finset.mem_powerset.1 hX)
    have h1 := tendsto_conj (fun Λ => (hUS₀ Λ).mem_unitary t 0) hK (hαS₀ t ht 0 h01 _)
    refine ⟨_, (tendsto_conj (fun Λ => (hUS Λ).mem_unitary 0 t) h1 (hαS 0 h01 t ht _)).congr
      fun Λ => ?_⟩
    simp only [H, WS, star_mul, star_star, ← (hUS₀ Λ).star_eq 0 t, mul_assoc]
  have hbound : ∀ Λ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖H Λ t‖ ≤ ∑' X, d X := fun Λ t ht =>
    ((norm_star_mul_mul_le (hWSu Λ t) _).trans (norm_sum_le_of_le _ fun X _ => hDle Λ X t ht)).trans
      (hd.sum_le_tsum _ fun X _ => hd0 X)
  have hint : Tendsto (fun p : Finset V × Finset V => ∫ t in (0 : ℝ)..1, ‖H p.1 t - H p.2 t‖)
      atTop (𝓝 (∫ _ in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 2 * ∑' X, d X)
      (Eventually.of_forall fun p => ((hHc p.1).sub (hHc p.2)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun p => .of_forall fun t ht => ?_) intervalIntegrable_const
      (.of_forall fun t ht => ?_) <;> rw [Set.uIoc_of_le zero_le_one] at ht
    · rw [norm_norm, two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (hbound _ t (Ioc_subset_Icc_self ht)) (hbound _ t (Ioc_subset_Icc_self ht)))
    · obtain ⟨y, hy⟩ := hlim t (Ioc_subset_Icc_self ht)
      rw [← prod_atTop_atTop_eq]
      simpa using ((hy.comp tendsto_fst).sub (hy.comp tendsto_snd)).norm
  obtain ⟨v, hvu, hv⟩ := exists_unitary_tendsto hZu
    (fun Λ => by simp [Z, W, WS, (hU _).self, (hU₀ _).self, (hUS _).self, (hUS₀ _).self]) hZd
    hHsa hHc fun ε hε => by
      obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hint ε hε)
      refine ⟨L.1 ∪ L.2, fun Λ Λ' hΛ hΛ' => ?_⟩
      have h := hL (Λ, Λ') ⟨Finset.subset_union_left.trans hΛ, Finset.subset_union_right.trans hΛ'⟩
      simp only [intervalIntegral.integral_zero, dist_zero_right, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h.le
  refine ⟨v, hvu, fun a => ?_, fun f hf => ?_⟩
  · have hτS₀_symm : ∀ x, τS₀.symm x = αS₀ 1 0 x := fun x => EquivLike.injective τS₀ <| by
      rw [StarAlgEquiv.apply_symm_apply,
        tendsto_nhds_unique (hτS₀ _) (hαS₀ 0 h01 1 h11 _), hinv]
    have h1 := tendsto_conj (fun Λ => (hUS₀ Λ).mem_unitary 1 0) (hτ₀ a) (hαS₀ 1 h11 0 h01 _)
    rw [← hτS₀_symm] at h1
    have h2 := tendsto_conj (fun Λ => (hUS Λ).mem_unitary 0 1) h1 (hτS _)
    refine tendsto_nhds_unique (hτ a) (((hv.star.mul h2).mul hv).congr fun Λ => ?_)
    have e₁ : ∀ x, US Λ 0 1 * (star (US Λ 0 1) * x) = x := fun x => by
      rw [← mul_assoc, Unitary.mul_star_self_of_mem ((hUS Λ).mem_unitary 0 1), one_mul]
    have e₂ : ∀ x, star (US₀ Λ 0 1) * (US₀ Λ 0 1 * x) = x := fun x => by
      rw [← mul_assoc, Unitary.star_mul_self_of_mem ((hUS₀ Λ).mem_unitary 0 1), one_mul]
    have e₃ : ∀ x, U₀ Λ 0 1 * (star (U₀ Λ 0 1) * x) = x := fun x => by
      rw [← mul_assoc, Unitary.mul_star_self_of_mem ((hU₀ Λ).mem_unitary 0 1), one_mul]
    simp only [Z, W, WS, star_mul, star_star, ← (hUS₀ Λ).star_eq 0 1, mul_assoc, e₁, e₂, e₃]
  · refine tendsto_nhds_unique (((map_continuous f).tendsto v).comp hv) (hv.congr fun Λ => ?_)
    have hf' : ∀ (q : Finset V → Prop) [DecidablePred q] (X : Finset V) (t : ℝ),
        f (if q X then Φ X t else 0) = if q X then Φ X t else 0 := fun q _ X t => by
      split_ifs <;> [exact hf X t; exact map_zero f]
    simp only [Function.comp_apply, Z, W, WS, map_mul, map_star,
      hΦ.map_propagator (hU Λ) f hf h11, hΨ₀.map_propagator (hU₀ Λ) f (hf' q₀) h11,
      hΨS.map_propagator (hUS Λ) f (hf' qS) h11,
      hΨS₀.map_propagator (hUS₀ Λ) f (hf' fun X => q₀ X ∧ qS X) h11]

end LatticeDynamics

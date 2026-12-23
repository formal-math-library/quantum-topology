import Canon.Lemmas.Lie.TrigonometricRMatrix.AffineCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Casimir
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Kernel

/-!
# The formula of the tensor of a triple

The operator of the second leg of the tensor of a triple is the kernel of the family of operators
of the triple: the term of a root of `Δ₁` and of an iterate is the contribution of the same power
of the step to the degree of the root, and its flip, by the equation of the form, that to the
opposite degree.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.IsSourceChain`: the chains of roots of `Δ₁`.
* `LieAlgebra.BelavinDrinfeld.chainIndex`: the index set of the terms of the tensor.

## Main results

* `LieAlgebra.BelavinDrinfeld.tensorOperator_comm_trigonometricRMatrix`: the operator.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeldTriple

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
variable (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))

/-- The chain of `k` roots of `Δ₁` that starts at a form. -/
def IsSourceChain (k : ℕ) (x : Dual ℂ H) : Prop :=
  ∀ i < k, ∃ y, T.MapsPow i x y ∧ IsSourceRoot hθ T.source y

/-- The form of a family of coefficients of the labels of `Γ₁`. -/
def sourceSum (c : T.source → ℕ) : Dual ℂ H := ∑ γ, c γ • extendedSimpleRoot b θ hθ γ

/-- The degree of a family of coefficients: its sum. -/
def sourceDegree (c : T.source → ℕ) : ℤ := ∑ γ, (c γ : ℤ)

/-- The lengths and starts of the chains, the index set of the terms of the tensor. -/
def chainIndex : Set (ℕ × (T.source → ℕ)) :=
  {p | 1 ≤ p.1 ∧ (∃ β : H.root, sourceSum T p.2 = (rootSystem H).root β) ∧
    IsSourceChain T p.1 (sourceSum T p.2)}

theorem mem_sourceRootsOfDegree_iff {n : ℤ} {β : H.root} :
    β ∈ sourceRootsOfDegree T n ↔
      ∃ c, (rootSystem H).root β = sourceSum T c ∧ n = sourceDegree T c := by
  classical
  rw [sourceRootsOfDegree, Finset.mem_filter, and_iff_right (Finset.mem_univ β)]
  rfl

/-- Roots of `Δ₁` have positive degree. -/
theorem sourceDegree_pos {β : H.root} {c : T.source → ℕ}
    (hc : (rootSystem H).root β = sourceSum T c) : 0 < sourceDegree T c := by
  obtain ⟨γ, hγ⟩ : ∃ γ, c γ ≠ 0 := by
    by_contra! h
    exact (rootSystem H).ne_zero β (hc.trans (Finset.sum_eq_zero fun γ _ ↦ by rw [h, zero_smul]))
  exact Finset.sum_pos' (fun _ _ ↦ Int.natCast_nonneg _) ⟨γ, Finset.mem_univ _, by omega⟩

section Labels


/-- The coefficients of a root of `Δ₁` are unique. -/
theorem sourceSum_injective : Function.Injective (sourceSum T) := by
  intro c c' h
  have hli := linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source
  have h0 := Fintype.linearIndependent_iff.mp hli (fun γ ↦ (c γ : ℂ) - c' γ) ?_
  · exact funext fun γ ↦ Nat.cast_injective (R := ℂ) (sub_eq_zero.mp (h0 γ))
  simp only [sub_smul, Nat.cast_smul_eq_nsmul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h

/-- The degree of a root of `Δ₁` is congruent to its height. -/
theorem dvd_height_sub_sourceDegree {β : H.root} {c : T.source → ℕ}
    (hc : (rootSystem H).root β = sourceSum T c) :
    (extendedPeriod b θ : ℤ) ∣ b.height β - sourceDegree T c := by
  classical
  obtain ⟨d, -, hd, hdsum⟩ := exists_labelCoeff (b := b) (θ := θ) β 0
  let c' : Option b.support → ℤ := fun o ↦ if h : o ∈ T.source then (c ⟨o, h⟩ : ℤ) else 0
  have hval : labelSum b θ c' = (rootSystem H).root β := by
    rw [hc, sourceSum, labelSum_def (hθ := hθ), ← Finset.sum_subset (Finset.subset_univ T.source)
      (fun o _ ho ↦ by simp [c', ho]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [c']
  have hn' : ∑ o, c' o = sourceDegree T c := by
    rw [sourceDegree, ← Finset.sum_subset (Finset.subset_univ T.source)
      (fun o _ ho ↦ by simp [c', ho]), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [c']
  obtain ⟨a, -, ha, hcd⟩ := exists_eq_mul_of_labelSum_eq_zero hθ (c := c' + -d)
    (by rw [labelSum_add, labelSum_neg, hval, hd, add_neg_cancel])
  have hdiff : ∑ o, (c' + -d) o = sourceDegree T c - b.height β := by
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, hn',
      hdsum]
    ring
  rw [Finset.sum_congr rfl fun o _ ↦ hcd o, ← Finset.mul_sum, ha] at hdiff
  have h1 := one_le_height_highest hθ
  rw [← dvd_neg, neg_sub, ← hdiff, extendedPeriod]
  refine Dvd.intro_left ((c' + -d) none) ?_
  rw [Nat.cast_add_one, Int.toNat_of_nonneg (by omega)]

/-- The chains are finitely many when their length is bounded. -/
theorem finite_chainIndex {M : ℕ}
    (hbound : ∀ k (β : H.root), IsSourceChain T k ((rootSystem H).root β) → k ≤ M) :
    (chainIndex T).Finite := by
  refine ((Set.finite_Iic M).prod
    ((Set.finite_range fun β : H.root ↦ (rootSystem H).root β).preimage
      (sourceSum_injective T).injOn)).subset ?_
  rintro ⟨k, c⟩ ⟨-, ⟨β, hβ⟩, hch⟩
  exact ⟨hbound k β (hβ ▸ hch), ⟨β, hβ.symm⟩⟩

end Labels

variable (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

/-- The operator of the second term of the tensor. -/
def chainOperator (p : ℕ × (T.source → ℕ)) : Module.End ℂ g :=
  (B (e (-sourceSum T p.2))).smulRight (iterateOn ϑ p.1 (e (sourceSum T p.2)))

/-- The operator of the first term of the tensor, the transpose of that of the second. -/
def chainOperatorTranspose (p : ℕ × (T.source → ℕ)) : Module.End ℂ g :=
  (B (iterateOn ϑ p.1 (e (sourceSum T p.2)))).smulRight (e (-sourceSum T p.2))

variable {e}
variable {c : ℂ} (hc : c ≠ 0)
  (hB : ∀ x y, B x y = c * killingForm ℂ g x y) (he : IsNormalisedRootVectors B H e)
  {s : Finset (ℕ × (T.source → ℕ))} (hs : ∀ p, p ∈ s ↔ p ∈ chainIndex T)

open Classical in
include hB he hs in
/-- The chains of a degree give the sum of the positive powers of the step. -/
theorem sum_chainOperator_eq_sum_pow {M : ℕ}
    (hpow : ∀ (n : ℤ) (β : H.root), β ∈ sourceRootsOfDegree T n → ∀ k,
      (tripleStep T e ϑ n ^ k) (e ((rootSystem H).root β)) =
        if IsSourceChain T k ((rootSystem H).root β) then iterateOn ϑ k (e ((rootSystem H).root β))
        else 0)
    (hbound : ∀ k (β : H.root), IsSourceChain T k ((rootSystem H).root β) → k ≤ M) (n : ℤ) :
    (∑ p ∈ s, if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0) =
      ∑ k ∈ Finset.range M, tripleStep T e ϑ n ^ (k + 1) := by
  let := (rootSystem H).indexNeg
  refine linearMap_ext_rootVectors b he.mem_and_ne_zero (fun x hx ↦ ?_) fun β ↦ ?_
  · have hstep : tripleStep T e ϑ n x = 0 := by
      simp only [tripleStep, LinearMap.sum_apply, LinearMap.smulRight_apply]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [← root_neg, (he.form_cartan hB _ hx).1, zero_smul]
    simp only [LinearMap.sum_apply, pow_succ, Module.End.mul_apply, hstep, map_zero,
      Finset.sum_const_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨-, ⟨α, hα⟩, -⟩ := (hs p).mp hp
    split_ifs
    · simp only [chainOperator, LinearMap.smulRight_apply, hα, ← root_neg,
        (he.form_cartan hB _ hx).1, zero_smul]
    · rfl
  have hA : ∀ p ∈ s, (if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0)
      (e ((rootSystem H).root β)) =
      if sourceDegree T p.2 = n ∧ sourceSum T p.2 = (rootSystem H).root β then
        iterateOn ϑ p.1 (e ((rootSystem H).root β)) else 0 := by
    intro p hp
    obtain ⟨-, ⟨α, hα⟩, -⟩ := (hs p).mp hp
    by_cases hn : sourceDegree T p.2 = n
    · simp only [hn, if_true, true_and, chainOperator, LinearMap.smulRight_apply, hα,
        he.form_neg_apply hB, EmbeddingLike.apply_eq_iff_eq]
      split_ifs with h
      · rw [h, one_smul]
      · rw [zero_smul]
    · simp [hn]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_congr rfl hA, ← Finset.sum_filter]
  by_cases hβ : β ∈ sourceRootsOfDegree T n
  · obtain ⟨a, ha, hna⟩ := (mem_sourceRootsOfDegree_iff T).mp hβ
    rw [Finset.sum_congr rfl fun k _ ↦ hpow n β hβ (k + 1), ← Finset.sum_filter]
    refine Finset.sum_bij' (fun p _ ↦ p.1 - 1) (fun k _ ↦ (k + 1, a)) (fun p hp ↦ ?_)
      (fun k hk ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ rfl) (fun p hp ↦ ?_)
    · obtain ⟨hp, -, hR⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, -, hch⟩ := (hs p).mp hp
      have := hbound p.1 β (hR ▸ hch)
      rw [Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel h1, ← hR]
      exact ⟨by omega, hch⟩
    · obtain ⟨-, hch⟩ := Finset.mem_filter.mp hk
      rw [ha] at hch
      exact Finset.mem_filter.mpr
        ⟨(hs _).mpr ⟨Nat.le_add_left 1 k, ⟨β, ha.symm⟩, hch⟩, hna.symm, ha.symm⟩
    · obtain ⟨hp, -, hR⟩ := Finset.mem_filter.mp hp
      exact Prod.ext (Nat.sub_add_cancel ((hs p).mp hp).1)
        (sourceSum_injective T (hR.trans ha)).symm
    · rw [Nat.sub_add_cancel ((hs p).mp (Finset.mem_filter.mp hp).1).1]
  · have hstep : tripleStep T e ϑ n (e ((rootSystem H).root β)) = 0 := by
      simp only [tripleStep, LinearMap.sum_apply, LinearMap.smulRight_apply]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [he.form_neg_apply hB, if_neg (fun h : α = β ↦ hβ (h ▸ hα)), zero_smul]
    rw [Finset.filter_eq_empty_iff.mpr fun {p} _ h ↦ hβ
      ((mem_sourceRootsOfDegree_iff T).mpr ⟨p.2, h.2.symm, h.1.symm⟩), Finset.sum_empty,
      Finset.sum_eq_zero]
    intro k _
    rw [pow_succ, Module.End.mul_apply, hstep, map_zero]

open Classical in
include hc hB he hs in
/-- The chains of a degree only see that degree. -/
theorem sum_chainOperator_mul_gradingProj {N : ℕ} (hN : N = extendedPeriod b θ)
    (hV : IsPeriodicGrading B N (heightPart b N)) (n : ℤ) :
    (∑ p ∈ s, if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0) *
        gradingProj N (heightPart b N) n =
      ∑ p ∈ s, if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0 := by
  let := (rootSystem H).indexNeg
  obtain ⟨hnd, -, -⟩ := nondegenerate_of_eq_mul hc hB
  refine LinearMap.ext fun x ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  split_ifs with hn
  · obtain ⟨-, ⟨α, hα⟩, -⟩ := (hs p).mp hp
    have hmem : e (-sourceSum T p.2) ∈ heightPart b N (-n) := by
      rw [hα, ← root_neg]
      refine mem_heightPart_of_mem_rootSpace N (-α) ?_ (he _).1
      rw [b.height_reflectionPerm_self, sub_neg_eq_add, neg_add_eq_sub, dvd_sub_comm, hN, ← hn]
      exact dvd_height_sub_sourceDegree T hα.symm
    simp only [chainOperator, LinearMap.smulRight_apply]
    congr 1
    rw [← neg_neg n, ← hV.form_gradingProj hnd, hV.gradingProj_apply_self hnd hmem]
  · rfl

section Family

variable (r₀ : H ⊗[ℂ] H)
  (hF : IsLoopCayley B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
    (tripleOperator T e ϑ r₀))
  (hψ : ∀ n, (∑ p ∈ s, if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0) =
    ∑ k ∈ Finset.range (finrank ℂ g), tripleStep T e ϑ n ^ (k + 1))

open Classical in
include hc hB he hs hF hψ in
/-- The corrections of positive degree. -/
theorem loopCorrection_tripleOperator_of_pos {n : ℤ} (hn : 0 < n) :
    loopCorrection (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) n =
      ∑ p ∈ s, if sourceDegree T p.2 = n then chainOperator T e ϑ p else 0 := by
  rw [loopCorrection, if_pos hn.le,
    ← sum_chainOperator_mul_gradingProj T ϑ hc hB he hs rfl hF.grading, hψ, tripleOperator,
    if_pos hn, Finset.sum_range_succ' (fun k ↦ tripleStep T e ϑ n ^ k), pow_zero,
    add_sub_cancel_right]

open Classical in
include hc hB he hs hF hψ in
/-- The corrections of negative degree. -/
theorem loopCorrection_tripleOperator_of_neg {n : ℤ} (hn : n < 0) :
    loopCorrection (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) n =
      -∑ p ∈ s, if sourceDegree T p.2 = -n then chainOperatorTranspose T e ϑ p else 0 := by
  obtain ⟨hnd, hsymm, -⟩ := nondegenerate_of_eq_mul hc hB
  set N := extendedPeriod b θ
  set V := heightPart b N
  have hV := hF.grading
  refine LinearMap.ext fun x ↦ (LinearMap.BilinForm.toDual B hnd).injective
    (LinearMap.ext fun y ↦ ?_)
  change B _ y = B _ y
  set Ψ := ∑ p ∈ s, if sourceDegree T p.2 = -n then chainOperator T e ϑ p else 0 with hΨ
  have htr : B ((∑ p ∈ s,
      if sourceDegree T p.2 = -n then chainOperatorTranspose T e ϑ p else 0) x) y = B x (Ψ y) := by
    simp only [hΨ, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · simp only [chainOperator, chainOperatorTranspose, LinearMap.smulRight_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
      rw [hsymm.eq x]
      ring
    · simp
  have hx := gradingProj_mem N V n x
  have hy := gradingProj_mem N V (-n) y
  have hval : tripleOperator T e ϑ r₀ (-n) (gradingProj N V (-n) y) - gradingProj N V (-n) y =
      Ψ y := by
    rw [hΨ, ← loopCorrection_tripleOperator_of_pos T ϑ hc hB he hs r₀ hF hψ (by omega),
      loopCorrection, if_pos (by omega)]
    rfl
  have h1 := hF.form_map hx hy
  have h2 : B (tripleOperator T e ϑ r₀ n (gradingProj N V n x)) y =
      B (tripleOperator T e ϑ r₀ n (gradingProj N V n x)) (gradingProj N V (-n) y) := by
    rw [← hV.form_gradingProj hnd, hV.gradingProj_apply_self hnd (hF.map_mem hx)]
  have hmem : Ψ y ∈ V (-n) := hval ▸ sub_mem (hF.map_mem hy) hy
  have h3 : B x (Ψ y) = B (gradingProj N V n x) (Ψ y) := by
    rw [hV.form_gradingProj hnd, hV.gradingProj_apply_self hnd hmem]
  rw [LinearMap.neg_apply, map_neg, LinearMap.neg_apply, htr, loopCorrection, if_neg (by omega),
    sub_zero, Module.End.mul_apply, h2, h3, ← hval, map_sub]
  linear_combination h1

include hc hB he hF in
/-- The correction of degree zero. -/
theorem loopCorrection_tripleOperator_zero :
    loopCorrection (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) 0 =
      -B.tensorOperator (TensorProduct.comm ℂ g g
        (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀)) := by
  obtain ⟨hnd, -, -⟩ := nondegenerate_of_eq_mul hc hB
  rw [loopCorrection, if_pos le_rfl, tripleOperator, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
    sub_right_comm, sub_self, zero_sub, neg_mul, neg_inj]
  refine linearMap_ext_rootVectors b he.mem_and_ne_zero (fun x hx ↦ ?_) fun β ↦ ?_
  · rw [Module.End.mul_apply, hF.grading.gradingProj_apply_self hnd (mem_heightPart_zero _ hx)]
  · rw [Module.End.mul_apply, hF.grading.gradingProj_apply hnd
      (mem_heightPart_of_mem_rootSpace _ β (n := b.height β) (by simp) (he β).1),
      ← TensorProduct.map_comm, tensorOperator_map_incl_eq_zero _
        fun a ha ↦ (he.form_cartan hB β ha).2]
    split_ifs
    · exact tensorOperator_map_incl_eq_zero _ fun a ha ↦ (he.form_cartan hB β ha).2
    · simp

open Classical in
include hc hB he hs hF hψ in
/-- The Laurent polynomial of the family of a triple. -/
theorem loopTail_tripleOperator (u : ℂ) :
    loopTail (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) u =
      -B.tensorOperator (TensorProduct.comm ℂ g g
        (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀)) +
      ∑ p ∈ s, (loopExp (extendedPeriod b θ) (sourceDegree T p.2) u • chainOperator T e ϑ p -
        loopExp (extendedPeriod b θ) (-sourceDegree T p.2) u • chainOperatorTranspose T e ϑ p) := by
  set N := extendedPeriod b θ
  set r₁ := B.tensorOperator (TensorProduct.comm ℂ g g
    (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀))
  set d := fun p : ℕ × (T.source → ℕ) ↦ sourceDegree T p.2
  have hd0 : ∀ p ∈ s, 0 < d p := fun p hp ↦ by
    obtain ⟨-, ⟨β, hβ⟩, -⟩ := (hs p).mp hp
    exact sourceDegree_pos T hβ.symm
  have hterm : ∀ n, loopExp N n u • loopCorrection N (heightPart b N) (tripleOperator T e ϑ r₀) n =
      (if n = 0 then -r₁ else 0) + ∑ p ∈ s,
        ((if n = d p then loopExp N (d p) u • chainOperator T e ϑ p else 0) -
          if n = -d p then loopExp N (-d p) u • chainOperatorTranspose T e ϑ p else 0) := by
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [loopCorrection_tripleOperator_of_neg T ϑ hc hB he hs r₀ hF hψ hn, if_neg hn.ne,
        zero_add, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have := hd0 p hp
      rw [if_neg (show n ≠ d p by omega), zero_sub]
      by_cases h : d p = -n
      · rw [if_pos h, if_pos (show n = -d p by omega), show -d p = n by omega]
      · rw [if_neg h, if_neg (show n ≠ -d p by omega), smul_zero]
    · rw [loopCorrection_tripleOperator_zero T ϑ hc hB he r₀ hF, if_pos rfl, Finset.sum_eq_zero,
        add_zero]
      · simp [loopExp, r₁]
      · intro p hp
        have := hd0 p hp
        rw [if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [loopCorrection_tripleOperator_of_pos T ϑ hc hB he hs r₀ hF hψ hn, if_neg hn.ne',
        zero_add, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have := hd0 p hp
      rw [if_neg (show n ≠ -d p by omega), sub_zero]
      by_cases h : d p = n
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h), smul_zero]
  rw [loopTail, finsum_eq_sum_of_support_subset _
    (s := insert 0 (s.image d ∪ s.image fun p ↦ -d p))]
  · rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_insert_self _ _), Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun p hp ↦ ?_)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos, if_pos]
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))
  · intro n hn
    by_contra hns
    simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_union, Set.mem_image, Finset.mem_coe, not_or, not_exists, not_and] at hns
    refine hn ?_
    simp only [hterm, if_neg hns.1, zero_add]
    exact Finset.sum_eq_zero fun p hp ↦ by
      rw [if_neg (Ne.symm (hns.2.1 p hp)), if_neg (Ne.symm (hns.2.2 p hp)), sub_zero]

open Classical in
include hc hB he hF in
/-- The operator of the second leg of the tensor of a triple is the kernel of its family, when
the powers of the step follow the chains of roots. -/
theorem tensorOperator_comm_trigonometricRMatrix
    (hpow : ∀ (n : ℤ) (β : H.root), β ∈ sourceRootsOfDegree T n → ∀ k,
      (tripleStep T e ϑ n ^ k) (e ((rootSystem H).root β)) =
        if IsSourceChain T k ((rootSystem H).root β) then iterateOn ϑ k (e ((rootSystem H).root β))
        else 0)
    (hbound : ∀ k (β : H.root), IsSourceChain T k ((rootSystem H).root β) → k ≤ finrank ℂ g)
    (u : ℂ) :
    B.tensorOperator (TensorProduct.comm ℂ g g (trigonometricRMatrix T e ϑ r₀ u)) =
      loopKernel (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
        (tripleOperator T e ϑ r₀) u := by
  set N := extendedPeriod b θ with hN
  have hS := finite_chainIndex T hbound
  have hs' : ∀ p, p ∈ hS.toFinset ↔ p ∈ chainIndex T := fun p ↦ hS.mem_toFinset
  rw [loopKernel, loopTail_tripleOperator T ϑ hc hB he hs' r₀ hF
    (sum_chainOperator_eq_sum_pow T ϑ hB he hs' hpow hbound), loopPrincipal,
    trigonometricRMatrix]
  change B.tensorOperator (TensorProduct.comm ℂ g g (_ + _ • _ + ∑ᶠ p ∈ chainIndex T, _)) = _
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  simp only [map_add, map_smul, map_sum, map_sub, TensorProduct.comm_tmul]
  rw [sub_add_eq_sub_sub, sub_neg_eq_add]
  refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
  rw [← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [add_comm]
    refine congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) rfl
    refine congrArg₂ (· • ·) ?_ (tensorOperator_comm_coxeterCasimir hc hB he hF.grading j)
    simp only [loopExp, N, extendedPeriod]
    norm_cast
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hd : ((sourceDegree T p.2 : ℤ) : ℂ) = ∑ γ, (p.2 γ : ℂ) := by simp [sourceDegree]
    rw [neg_sub]
    refine congrArg₂ (· - ·) (congrArg₂ (· • ·) ?_ ?_) (congrArg₂ (· • ·) ?_ ?_)
    · simp only [loopExp, extendedPeriod, Int.cast_neg, hd]
      ring_nf
    · exact LinearMap.ext fun x ↦ LinearMap.BilinForm.tensorOperator_tmul ..
    · simp only [loopExp, extendedPeriod, hd]
    · exact LinearMap.ext fun x ↦ LinearMap.BilinForm.tensorOperator_tmul ..

end Family

end LieAlgebra.BelavinDrinfeld

end

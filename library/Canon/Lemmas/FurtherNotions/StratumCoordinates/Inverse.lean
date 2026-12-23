/-
The inverse of the coordinates near a stratum of the compactified configurations.
-/
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Exponential

/-!
# The coordinates near a stratum are a diffeomorphism

The coordinates near a stratum of the compactified configurations have a smooth inverse where the
scales are positive: the centre of a block is its mean, the screens are the normalised projections
of the configuration, and the scales are quotients of the norms of these projections.

## Main results

* `FurtherNotions.StratumCoordinates.screenProjection_stratumDisplacement`: the screens of a
  configuration with given coordinates.
* `FurtherNotions.StratumCoordinates.exists_contDiffOn_inverse`: the inverse.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → E3} {u : ↥𝒮 → Fin m → E3}

/-! ### The screens of a configuration with given coordinates -/

/-- A set of a nested family lies in a block or avoids it. -/
theorem subset_nestedBlock_or_disjoint (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    {T : Finset (Fin m)} (hT : T ∈ 𝒮) (i : Fin m) :
    T ⊆ nestedBlock 𝒮 i ∨ Disjoint T (nestedBlock 𝒮 i) := by
  rw [or_iff_not_imp_right, Finset.not_disjoint_iff]
  rintro ⟨j, hjT, hj⟩ k hk
  simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq] at hj ⊢
  rcases hj with rfl | ⟨R, ⟨hR, hi⟩, hj⟩
  · exact Or.inr ⟨T, ⟨hT, hjT⟩, hk⟩
  rcases hn R hR T hT with h | h | h
  · exact Or.inr ⟨T, ⟨hT, h hi⟩, hk⟩
  · exact Or.inr ⟨R, ⟨hR, hi⟩, h hk⟩
  · exact absurd hjT (Finset.disjoint_left.1 h hj)

/-- The mean of a screen over a set that holds its points or avoids them is zero. -/
theorem blockMean_screen (h : IsStratumPoint 𝒮 x u) (T : ↥𝒮) {A : Finset (Fin m)}
    (hA : T.1 ⊆ A ∨ Disjoint T.1 A) : blockMean A (u T) = 0 := by
  rw [blockMean]
  rcases hA with hA | hA
  · rw [← Finset.sum_subset hA fun i _ hi => h.eq_zero T i hi, h.sum_eq_zero T, smul_zero]
  · rw [Finset.sum_eq_zero fun i hi => h.eq_zero T i (Finset.disjoint_right.1 hA hi), smul_zero]

/-- The screens of different sets are orthogonal. -/
theorem screenProjection_of_ne (h : IsStratumPoint 𝒮 x u) {S T : ↥𝒮} (hne : S ≠ T) (i : Fin m) :
    screenProjection 𝒮 S.1 (u T) i = 0 := by
  have hconst : ∀ a : E3, (∀ j ∈ S.1, u T j = a) → screenProjection 𝒮 S.1 (u T) i = 0 :=
    fun a ha => (screenProjection_smul (v := 0) (κ := 0) (a := a)
      (fun j hj => by rw [zero_smul, add_zero, ha j hj]) i).trans (zero_smul ℝ _)
  have hne' : S.1 ≠ T.1 := fun e => hne (Subtype.ext e)
  rcases h.nested S.1 S.2 T.1 T.2 with hST | hTS | hST
  · obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (h.two_le_card S.1 S.2))
    exact hconst (u T k) fun j hj => h.constant T S.1 S.2 (hST.ssubset_of_ne hne') j hj k hk
  · unfold screenProjection
    split_ifs
    · have hchild : T.1 ⊆ nestedChild 𝒮 S.1 i ∨ Disjoint T.1 (nestedChild 𝒮 S.1 i) :=
        subset_nestedBlock_or_disjoint
          (fun A hA B hB => h.nested A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1)
          (Finset.mem_filter.2 ⟨T.2, hTS.ssubset_of_ne hne'.symm⟩) i
      rw [blockMean_screen h T (Or.inl hTS), blockMean_screen h T hchild, sub_zero]
    · rfl
  · exact hconst 0 fun j hj => h.eq_zero T j (Finset.disjoint_left.1 hST hj)

/-- The configuration with given coordinates. -/
theorem stratumDisplacement_eq (h : IsStratumPoint 𝒮 x u) (t : ↥𝒮 → ℝ) (i : Fin m) :
    stratumDisplacement ((x, u, t) : StratumParameters 𝒮) i =
      x i + ∑ S : ↥𝒮, scaleProduct t S • u S i := by
  have hx : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, x i = x j := fun S hS i hi j hj =>
    (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)
  show blockMean (nestedBlock 𝒮 i) x +
    ∑ S : ↥𝒮, scaleProduct t S • normalisedScreen 𝒮 S.1 (u S) i = _
  rw [blockMean_nestedBlock hx]
  simp only [normalisedScreen_screen h]

/-- The mean over a set of a configuration displaced by multiples of screens is the mean of the
configuration plus these multiples of the means of the screens. -/
theorem blockMean_add_sum (A : Finset (Fin m)) (y : Fin m → E3) (a : ↥𝒮 → ℝ)
    (v : ↥𝒮 → Fin m → E3) :
    blockMean A (fun i => y i + ∑ S : ↥𝒮, a S • v S i) =
      blockMean A y + ∑ S : ↥𝒮, a S • blockMean A (v S) := by
  simp only [blockMean, Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  exact congrArg _ (Finset.sum_comm.trans (Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun i _ => smul_comm _ _ _))

/-- The centre of a block is its mean. -/
theorem blockMean_stratumDisplacement (h : IsStratumPoint 𝒮 x u) (t : ↥𝒮 → ℝ) (i : Fin m) :
    blockMean (nestedBlock 𝒮 i) (stratumDisplacement ((x, u, t) : StratumParameters 𝒮)) = x i := by
  rw [funext (stratumDisplacement_eq h t), blockMean_add_sum, blockMean_nestedBlock
    fun S hS i hi j hj => (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩), add_eq_left]
  exact Finset.sum_eq_zero fun S _ => by
    rw [blockMean_screen h S (subset_nestedBlock_or_disjoint h.nested S.2 i), smul_zero]

/-- The projection of the configuration with given coordinates to a screen is the screen times the
product of the scales. -/
theorem screenProjection_stratumDisplacement (h : IsStratumPoint 𝒮 x u) (t : ↥𝒮 → ℝ) (S : ↥𝒮)
    (i : Fin m) :
    screenProjection 𝒮 S.1 (stratumDisplacement ((x, u, t) : StratumParameters 𝒮)) i =
      scaleProduct t S • u S i := by
  have hsum : screenProjection 𝒮 S.1 (fun j => x j + ∑ T : ↥𝒮, scaleProduct t T • u T j) i =
      screenProjection 𝒮 S.1 x i + ∑ T : ↥𝒮, scaleProduct t T • screenProjection 𝒮 S.1 (u T) i := by
    unfold screenProjection
    split_ifs
    · simp only [blockMean_add_sum, smul_sub, Finset.sum_sub_distrib]
      abel
    · simp
  obtain ⟨k, hk⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (h.two_le_card S.1 S.2))
  have hx : screenProjection 𝒮 S.1 x i = 0 := (screenProjection_smul (v := 0) (κ := 0) (a := x k)
    (fun j hj => by rw [zero_smul, add_zero, (h.eq_iff j k).2 (Or.inr ⟨S.1, S.2, hj, hk⟩)])
      i).trans (zero_smul ℝ _)
  rw [funext (stratumDisplacement_eq h t), hsum, hx, zero_add, Finset.sum_eq_single S
    (fun T _ hT => by rw [screenProjection_of_ne h hT.symm, smul_zero])
      fun e => absurd (Finset.mem_univ _) e, screenProjection_screen h]

/-! ### The inverse -/

/-- Positive scales are determined by their products. -/
theorem eq_of_scaleProduct_eq {s t : ↥𝒮 → ℝ} (hs : ∀ S, 0 < s S)
    (h : ∀ S, scaleProduct s S = scaleProduct t S) (S : ↥𝒮) : s S = t S := by
  classical
  induction hk : (Finset.univ.filter fun T : ↥𝒮 => S.1 ⊂ T.1).card using Nat.strong_induction_on
    generalizing S with
  | _ k ih =>
  have hrest : ∀ T ∈ Finset.univ.erase S,
      (if S.1 ⊆ T.1 then s T else 1) = if S.1 ⊆ T.1 then t T else 1 := by
    intro T hT
    split_ifs with hST
    · have hlt : S.1 ⊂ T.1 := hST.ssubset_of_ne fun e => Finset.ne_of_mem_erase hT
        (Subtype.ext e.symm)
      refine ih _ ?_ T rfl
      rw [← hk]
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun R hR => Finset.mem_filter.2
        ⟨Finset.mem_univ _, hlt.trans (Finset.mem_filter.1 hR).2⟩) |>.2
          ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, fun e =>
            ssubset_irrefl _ (Finset.mem_filter.1 e).2⟩)
    · rfl
  have hS := h S
  rw [scaleProduct, scaleProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ S),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ S), if_pos subset_rfl, if_pos subset_rfl,
    ← Finset.prod_congr rfl hrest] at hS
  refine mul_right_cancel₀ (Finset.prod_pos fun T _ => ?_).ne' hS
  split_ifs
  exacts [hs T, one_pos]

/-- The projections to a screen have sum zero. -/
theorem sum_screenProjection (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (S : Finset (Fin m)) (y : Fin m → E3) : ∑ i ∈ S, screenProjection 𝒮 S y i = 0 := by
  have hn' : ∀ A ∈ 𝒮.filter (· ⊂ S), ∀ B ∈ 𝒮.filter (· ⊂ S), A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
    fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1
  have hcongr : ∀ {i j}, j ∈ nestedChild 𝒮 S i → nestedChild 𝒮 S j = nestedChild 𝒮 S i :=
    fun hj => eq_of_mem_nestedBlock (fun A hA a ha b hb => nestedBlock_congr hn' hA ha hb) hj
  have hself : ∀ i, i ∈ nestedChild 𝒮 S i := fun i => Finset.mem_insert_self _ _
  have hsum : ∑ i ∈ S, blockMean (nestedChild 𝒮 S i) y = ∑ i ∈ S, y i := by
    simp only [blockMean, Finset.smul_sum]
    rw [Finset.sum_comm' (t' := S) (s' := nestedChild 𝒮 S) fun i j => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl fun i hi => by rw [hcongr hi], Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by
          exact_mod_cast Finset.card_ne_zero_of_mem (hself j)), one_smul]
    · constructor
      · rintro ⟨hi, hj⟩
        exact ⟨hcongr hj ▸ hself i, nestedChild_subset hi hj⟩
      · rintro ⟨hi, hj⟩
        exact ⟨nestedChild_subset hj hi, hcongr hi ▸ hself j⟩
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rfl
  have hi : ∀ i ∈ S, screenProjection 𝒮 S y i = blockMean (nestedChild 𝒮 S i) y - blockMean S y :=
    fun i hi => if_pos hi
  rw [Finset.sum_congr rfl hi, Finset.sum_sub_distrib, hsum, Finset.sum_const, blockMean,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hS.card_pos.ne'),
    one_smul, sub_self]

/-- **The coordinates near a stratum are a diffeomorphism.**  The points of an open stratum with a
positive scale for each set of the family are, by a smooth map with a smooth inverse, an open set of
configurations. -/
theorem exists_contDiffOn_inverse (𝒮 : Finset (Finset (Fin m))) :
    ∃ (V : Set (Fin m → E3)) (Θ : (Fin m → E3) → StratumParameters 𝒮), IsOpen V ∧
      ContDiffOn ℝ ∞ Θ V ∧
      (∀ y ∈ V, IsStratumPoint 𝒮 (Θ y).1 (Θ y).2.1 ∧ (∀ S, 0 < (Θ y).2.2 S) ∧
        stratumDisplacement (Θ y) = y) ∧
      ∀ q : StratumParameters 𝒮, IsStratumPoint 𝒮 q.1 q.2.1 → (∀ S, 0 < q.2.2 S) →
        stratumDisplacement q ∈ V ∧ Θ (stratumDisplacement q) = q := by
  classical
  by_cases h𝒮 : (∀ S ∈ 𝒮, 2 ≤ S.card) ∧ ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T
  swap
  · exact ⟨∅, fun _ => 0, isOpen_empty, contDiffOn_empty, fun y hy => hy.elim,
      fun q hq => absurd ⟨hq.two_le_card, hq.nested⟩ h𝒮⟩
  obtain ⟨h2, hn⟩ := h𝒮
  have hne : ∀ S ∈ 𝒮, S.Nonempty := fun S hS =>
    Finset.card_pos.1 (lt_of_lt_of_le two_pos (h2 S hS))
  let n : ↥𝒮 → (Fin m → E3) → ℝ := fun S y => ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 y j‖ ^ 2
  have hnsm : ∀ S, ContDiff ℝ ∞ (n S) := fun S =>
    ContDiff.sum fun j _ => (contDiff_screenProjection S.1 j).norm_sq ℝ
  let V : Set (Fin m → E3) := {y | (∀ S, n S y ≠ 0) ∧
    (∀ i j, ¬ (i = j ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S) →
      blockMean (nestedBlock 𝒮 i) y ≠ blockMean (nestedBlock 𝒮 j) y) ∧
    ∀ (S : ↥𝒮) (i j : Fin m), i ∈ S.1 → j ∈ S.1 →
      ¬ (i = j ∨ ∃ T ∈ 𝒮, T ⊂ S.1 ∧ i ∈ T ∧ j ∈ T) →
        screenProjection 𝒮 S.1 y i ≠ screenProjection 𝒮 S.1 y j}
  have hV : IsOpen V := by
    refine isOpen_iff_eventually.2 fun y hy => (eventually_all.2 fun S =>
      (hnsm S).continuous.continuousAt.eventually_ne (hy.1 S)).and ((eventually_all.2 fun i =>
        eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_).and
          (eventually_all.2 fun S => eventually_all.2 fun i => eventually_all.2 fun j =>
            eventually_imp_distrib_left.2 fun hi => eventually_imp_distrib_left.2 fun hj =>
              eventually_imp_distrib_left.2 fun hij => ?_))
    · exact (ContinuousAt.ne_iff_eventually_ne (contDiff_blockMean _).continuous.continuousAt
        (contDiff_blockMean _).continuous.continuousAt).1 (hy.2.1 i j hij)
    · exact (ContinuousAt.ne_iff_eventually_ne
        (contDiff_screenProjection S.1 i).continuous.continuousAt
        (contDiff_screenProjection S.1 j).continuous.continuousAt).1 (hy.2.2 S i j hi hj hij)
  have hnpos : ∀ S, ∀ y ∈ V, 0 < n S y := fun S y hy =>
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm (hy.1 S))
  have hρ : ∀ S, ContDiffOn ℝ ∞ (fun y => √(n S y)) V := fun S =>
    (hnsm S).contDiffOn.sqrt fun y hy => (hnpos S y hy).ne'
  have hρpos : ∀ S, ∀ y ∈ V, 0 < √(n S y) := fun S y hy => Real.sqrt_pos.2 (hnpos S y hy)
  obtain ⟨σ, hσ, hσpos, hσprod⟩ := exists_scaleProduct_eq hn hne hρ hρpos
  let Θ : (Fin m → E3) → StratumParameters 𝒮 := fun y =>
    (fun i => blockMean (nestedBlock 𝒮 i) y, fun S => normalisedScreen 𝒮 S.1 y, fun S => σ S y)
  have hstratum : ∀ y ∈ V, IsStratumPoint 𝒮 (Θ y).1 (Θ y).2.1 := by
    intro y hy
    refine ⟨h2, hn, fun i j => ⟨fun hij => not_not.1 fun h => hy.2.1 i j h hij, ?_⟩,
      fun S i hi => ?_, fun S => ?_, fun S => ?_, fun S T hT hTS i hi j hj => ?_,
      fun S i hi j hj hij => not_not.1 fun h => hy.2.2 S i j hi hj h ?_⟩
    · rintro (rfl | ⟨S, hS, hi, hj⟩)
      · rfl
      · exact congrArg (blockMean · y) (nestedBlock_congr hn hS hi hj)
    · show (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i = 0
      rw [screenProjection, if_neg hi, smul_zero]
    · show ∑ i ∈ S.1, (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i = 0
      rw [← Finset.smul_sum, sum_screenProjection hn, smul_zero]
    · show ∑ i ∈ S.1, ‖(√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i‖ ^ 2 = 1
      simp only [norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (hnpos S y hy).le]
      exact inv_mul_cancel₀ (hnpos S y hy).ne'
    · show (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i = (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y j
      have hc : nestedChild 𝒮 S.1 i = nestedChild 𝒮 S.1 j :=
        nestedBlock_congr (fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B
          (Finset.mem_filter.1 hB).1) (Finset.mem_filter.2 ⟨hT, hTS⟩) hi hj
      simp only [screenProjection, hTS.subset hi, hTS.subset hj, if_true, hc]
    · exact smul_right_injective E3 (inv_ne_zero (hρpos S y hy).ne') hij
  refine ⟨V, Θ, hV, ?_, fun y hy => ⟨hstratum y hy, fun S => hσpos S y hy, funext fun i => ?_⟩,
    fun q hq hpos => ?_⟩
  · exact (contDiffOn_pi.2 fun i => (contDiff_blockMean _).contDiffOn).prodMk
      ((contDiffOn_pi.2 fun S => contDiffOn_pi.2 fun i =>
        ((hρ S).inv fun y hy => (hρpos S y hy).ne').smul
          (contDiff_screenProjection S.1 i).contDiffOn).prodMk (contDiffOn_pi.2 hσ))
  · rw [show Θ y = ((Θ y).1, (Θ y).2.1, fun S => σ S y) from rfl,
      stratumDisplacement_eq (hstratum y hy), Finset.sum_congr rfl fun S _ => by
        rw [hσprod S y hy], eq_blockMean_add_sum y hn i, ← Finset.sum_coe_sort 𝒮]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    show √(n S y) • (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i = _
    rw [smul_smul, mul_inv_cancel₀ (hρpos S y hy).ne', one_smul]
  · obtain ⟨x, u, t⟩ := q
    change IsStratumPoint 𝒮 x u at hq
    have hs : ∀ S, 0 < scaleProduct t S := fun S => Finset.prod_pos fun T _ => by
      split_ifs
      exacts [hpos T, one_pos]
    set y := stratumDisplacement ((x, u, t) : StratumParameters 𝒮) with hy
    have hP : ∀ S i, screenProjection 𝒮 S.1 y i = scaleProduct t S • u S i :=
      screenProjection_stratumDisplacement hq t
    have hny : ∀ S, n S y = scaleProduct t S ^ 2 := fun S => by
      simp only [n, hP, norm_smul, mul_pow, ← Finset.mul_sum, hq.norm_eq_one S, mul_one,
        Real.norm_eq_abs, sq_abs]
    have hyV : y ∈ V := by
      refine ⟨fun S => by rw [hny]; exact (pow_pos (hs S) 2).ne', fun i j hij he => hij ?_,
        fun S i j hi hj hij he => hij (hq.separates S i hi j hj ?_)⟩
      · rw [blockMean_stratumDisplacement hq, blockMean_stratumDisplacement hq] at he
        exact (hq.eq_iff i j).1 he
      · rw [hP, hP] at he
        exact smul_right_injective E3 (hs S).ne' he
    refine ⟨hyV, Prod.ext (funext (blockMean_stratumDisplacement hq t)) (Prod.ext ?_ ?_)⟩
    · funext S i
      show (√(n S y))⁻¹ • screenProjection 𝒮 S.1 y i = u S i
      rw [hny, Real.sqrt_sq (hs S).le, hP, smul_smul, inv_mul_cancel₀ (hs S).ne', one_smul]
    · funext S
      refine eq_of_scaleProduct_eq (fun T => hσpos T y hyV) (fun T => ?_) S
      rw [hσprod T y hyV, hny, Real.sqrt_sq (hs T).le]

end FurtherNotions.StratumCoordinates

end

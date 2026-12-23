/-
Two grid diagrams with switched `X`s and the homotopy between two variables, for the total level.
-/
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.Concordance.ClusterFamily
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.EmptyRect

/-!
# Switched `X`s and the homotopy between two variables

If two diagrams have the same `O`s, their complexes and Maslov gradings are the same.  If the `X`s
differ by a switch in two adjacent columns and the first diagram has one component more, its
total Alexander function is that of the second or one more.  If two columns lie on one component,
a combination of rectangle counts is a homotopy between their variables that lowers the total
level and the Maslov grading by one and whose images have no constant term at the top state.

* `Grid.Diagram.differential_eq_of_O_eq`, `Grid.Diagram.maslovPiece_eq_of_O_eq`,
  `Grid.Diagram.topCoeff_eq_of_O_eq`: dependence on the `O`s only.
* `Grid.Diagram.totalAlexander_le_of_switch`, `Grid.Diagram.le_totalAlexander_add_one_of_switch`:
  the two bounds for a switch.
* `Grid.Diagram.totalLevel_le_of_forall`: comparison of the levels.
* `Grid.Diagram.exists_totalHomotopy`: the homotopy.
-/

open Finset Equiv

namespace Grid

namespace Diagram

variable {n : ℕ} {G G' : Diagram n}

/-- The differential depends only on the `O`s. -/
theorem differential_eq_of_O_eq (h : G'.O = G.O) :
    G'.differential (ZMod 2) (fun _ => 1) = G.differential (ZMod 2) (fun _ => 1) := by
  simp only [differential, h]

/-- The Maslov pieces depend only on the `O`s. -/
theorem maslovPiece_eq_of_O_eq (h : G'.O = G.O) (d : ℤ) :
    G'.maslovPiece (ZMod 2) d = G.maslovPiece (ZMod 2) d := by
  simp only [maslovPiece, maslov, h]

/-- The coefficient at the top state depends only on the `O`s. -/
theorem topCoeff_eq_of_O_eq (h : G'.O = G.O) : G'.topCoeff = G.topCoeff := by
  simp only [topCoeff, topState, h]

/-- If the total Alexander function grows by at most `δ`, so do the levels. -/
theorem totalLevel_le_of_forall {δ : ℤ}
    (h : ∀ x, G'.totalAlexander x ≤ G.totalAlexander x + δ) {K K' : ℤ} (hK : K + δ ≤ K') :
    G.totalLevel K ≤ G'.totalLevel K' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨x, a, ha, rfl⟩
  exact ⟨x, a, by linarith [h x], rfl⟩

/-- The total Alexander functions of two diagrams whose `X`s are switched in two adjacent
columns. -/
private theorem two_mul_totalAlexander_sub_of_switch {j j' : Fin n} (hj : (j : ℕ) + 1 = j')
    (hO : G'.O = G.O) (hX : G'.X = G.X * Equiv.swap j j')
    (hl : Fintype.card G.Component = Fintype.card G'.Component + 1) (x : Perm (Fin n)) :
    2 * (G'.totalAlexander x - G.totalAlexander x) =
      2 * ((if x j' ≤ G.X j then 1 else 0) - if x j' ≤ G.X j' then 1 else 0) +
        ((if G.X j < G.X j' then 1 else 0) - if G.X j' < G.X j then 1 else 0) - 1 := by
  have hne : j ≠ j' := fun h => by rw [h] at hj; omega
  -- the point counts
  have h1 : ∀ (i a : Fin n), (if i ≤ Equiv.swap j j' a ∧ x i ≤ G.X a then (1 : ℤ) else 0) =
      (if i ≤ a ∧ x i ≤ G.X a then 1 else 0) +
        ((if i = j' then (if a = j then (if x i ≤ G.X a then 1 else 0) else 0) else 0) -
          (if i = j' then (if a = j' then (if x i ≤ G.X a then 1 else 0) else 0) else 0)) := by
    intro i a
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.le_def, Fin.ext_iff] at * <;> omega
  have hx : (pairCount (statePointsB x) (markPoints G'.X univ) : ℤ) =
      pairCount (statePointsB x) (markPoints G.X univ) +
        ((if x j' ≤ G.X j then 1 else 0) - if x j' ≤ G.X j' then 1 else 0) := by
    have h0 : ∀ i : Fin n, (∑ a, if i ≤ a ∧ x i ≤ G'.X a then (1 : ℤ) else 0) =
        ∑ a, if i ≤ Equiv.swap j j' a ∧ x i ≤ G.X a then (1 : ℤ) else 0 := fun i => by
      rw [← Equiv.sum_comp (Equiv.swap j j')]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hX, Perm.mul_apply, Equiv.swap_apply_self]
    rw [pairCount_statePoints_markPoints, pairCount_statePoints_markPoints,
      Finset.sum_congr rfl fun i _ => h0 i]
    simp [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- the counts of the decorations
  have h2 : ∀ a b : Fin n,
      (if Equiv.swap j j' a < Equiv.swap j j' b ∧ G.X a < G.X b then (1 : ℤ) else 0) =
      (if a < b ∧ G.X a < G.X b then 1 else 0) +
        ((if a = j' then (if b = j then (if G.X a < G.X b then 1 else 0) else 0) else 0) -
          (if a = j then (if b = j' then (if G.X a < G.X b then 1 else 0) else 0) else 0)) := by
    intro a b
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  have hXX : (pairCount (markPoints G'.X univ) (markPoints G'.X univ) : ℤ) =
      pairCount (markPoints G.X univ) (markPoints G.X univ) +
        ((if G.X j' < G.X j then 1 else 0) - if G.X j < G.X j' then 1 else 0) := by
    have h0 : (∑ a, ∑ b, if a < b ∧ G'.X a < G'.X b then (1 : ℤ) else 0) =
        ∑ a, ∑ b, if Equiv.swap j j' a < Equiv.swap j j' b ∧ G.X a < G.X b then (1 : ℤ)
          else 0 := by
      rw [← Equiv.sum_comp (Equiv.swap j j')]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (Equiv.swap j j')]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hX, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_self, Equiv.swap_apply_self]
    rw [pairCount_markPoints_markPoints, pairCount_markPoints_markPoints, h0]
    simp [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hA := G.totalAlexander_cast x
  have hA' := G'.totalAlexander_cast x
  rw [G.sum_alexander] at hA
  rw [G'.sum_alexander, hO] at hA'
  have hx' := congrArg (fun z : ℤ => (z : ℚ)) hx
  have hXX' := congrArg (fun z : ℤ => (z : ℚ)) hXX
  have hl' : (Fintype.card G.Component : ℚ) = Fintype.card G'.Component + 1 := by exact_mod_cast hl
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_sub] at hx' hXX'
  rw [← Int.cast_inj (α := ℚ)]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at *
  linarith

/-- **A switch, first bound**: joining two components by a switch of `X`s in adjacent columns
does not raise the total Alexander function. -/
theorem totalAlexander_le_of_switch {j j' : Fin n} (hj : (j : ℕ) + 1 = j') (hO : G'.O = G.O)
    (hX : G'.X = G.X * Equiv.swap j j')
    (hl : Fintype.card G.Component = Fintype.card G'.Component + 1) (x : Perm (Fin n)) :
    G'.totalAlexander x ≤ G.totalAlexander x := by
  have h := two_mul_totalAlexander_sub_of_switch hj hO hX hl x
  split_ifs at h <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega

/-- **A switch, second bound**: splitting a component by a switch of `X`s in adjacent columns
raises the total Alexander function by at most one. -/
theorem le_totalAlexander_add_one_of_switch {j j' : Fin n} (hj : (j : ℕ) + 1 = j')
    (hO : G'.O = G.O) (hX : G'.X = G.X * Equiv.swap j j')
    (hl : Fintype.card G.Component = Fintype.card G'.Component + 1) (x : Perm (Fin n)) :
    G.totalAlexander x ≤ G'.totalAlexander x + 1 := by
  have h := two_mul_totalAlexander_sub_of_switch hj hO hX hl x
  have hne : G.X j ≠ G.X j' := fun e => by
    have := G.X.injective e
    rw [this] at hj
    omega
  rw [Ne, Fin.ext_iff] at hne
  split_ifs at h <;> simp only [Fin.le_def, Fin.lt_def] at * <;> omega

variable (G)

/-- A rectangle that ends at the top state contains an `O`. -/
theorem oExponent_ne_zero_of_tgt_eq_topState {r : EmptyRectB n} (h : r.tgt = G.topState) :
    G.oExponent r.rect ≠ 0 := by
  have ht : r.rect.top = finRotate n (G.O r.rect.left) := by
    rw [← r.tgt_left, h]
    rfl
  have hab := r.rect.left_ne_right
  have hcd := r.rect.bottom_ne_top
  intro h0
  have h1 := DFunLike.congr_fun h0 r.rect.left
  rw [oExponent_apply, Finsupp.zero_apply] at h1
  have hin : InArc r.rect.left r.rect.right r.rect.left ∧
      InArc r.rect.bottom r.rect.top (G.O r.rect.left) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := r.rect.left.isLt; omega⟩
    rw [finRotate_apply, Fin.ext_iff, Fin.val_add_one] at ht
    rw [Ne, Fin.ext_iff] at hab hcd
    unfold InArc
    simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_last] at ht ⊢
    have := r.rect.bottom.isLt
    have := (G.O r.rect.left).isLt
    split_ifs at ht <;> omega
  unfold RectB.chain at h1
  rw [if_pos hin] at h1
  exact absurd h1 (by decide)

/-- An empty rectangle from `x` with the `X` of a column leads one total level lower. -/
private theorem single_tgt_mem_totalLevel (r : EmptyRectB n) (m : Fin n →₀ ℕ) {K : ℤ}
    (hm : G.totalAlexander r.src - ∑ i, (m i : ℤ) ≤ K) (c : Fin n)
    (hc : r.rect.chain (c, G.X c) ≠ 0) :
    Finsupp.single r.tgt (MvPolynomial.monomial (m + G.oExponent r.rect) (1 : ZMod 2)) ∈
      G.totalLevel (K - 1) := by
  refine Submodule.subset_span ⟨r.tgt, _, ?_, rfl⟩
  have h : (G.totalAlexander r.src : ℚ) - G.totalAlexander r.tgt =
      ((∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) : ℤ) : ℚ) := by
    rw [G.totalAlexander_cast, G.totalAlexander_cast, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun cmp _ => G.alexander_src_sub_tgt r cmp, ← Int.cast_sum]
    congr 1
    rw [← Finset.sum_fiberwise univ G.comp
      fun i => r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)]
    rfl
  have h' : G.totalAlexander r.src - G.totalAlexander r.tgt =
      ∑ i, (r.rect.chain (i, G.X i) - r.rect.chain (i, G.O i)) := by exact_mod_cast h
  have h0 : ∀ j, (0 : ℤ) ≤ r.rect.chain (j, G.X j) := fun j => by
    unfold RectB.chain
    split_ifs <;> norm_num
  have h1 : (1 : ℤ) ≤ ∑ i, r.rect.chain (i, G.X i) := by
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ c))
    unfold RectB.chain at hc ⊢
    split_ifs at hc ⊢ <;> simp_all
  rw [Finset.sum_sub_distrib] at h'
  simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, coe_oExponent]
  linarith

/-- The count of the rectangles with the `X` of a column lowers the total level by one. -/
theorem markedDifferential_mem_totalLevel (c : Fin n) {K : ℤ}
    {z : Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hz : z ∈ G.totalLevel K) :
    G.markedDifferential (ZMod 2) c z ∈ G.totalLevel (K - 1) := by
  unfold totalLevel at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, m, hm, rfl⟩ := hz
    rw [markedDifferential_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    by_cases hi : r.rect.chain (c, G.X c) = 0
    · rw [hi, zero_smul]
      exact zero_mem _
    · rw [chainMonomial_chain, MvPolynomial.monomial_mul, mul_one]
      exact zsmul_mem (G.single_tgt_mem_totalLevel r m (by rw [hx]; exact hm) c hi) _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

/-- The count of the rectangles with the `X` of a column lowers the Maslov grading by one. -/
theorem markedDifferential_mem_maslovPiece (c : Fin n) {d : ℤ}
    {z : Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hz : z ∈ G.maslovPiece (ZMod 2) d) :
    G.markedDifferential (ZMod 2) c z ∈ G.maslovPiece (ZMod 2) (d - 1) := by
  unfold maslovPiece at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, m, hd, rfl⟩ := hz
    rw [markedDifferential_single]
    refine Submodule.sum_mem _ fun r hr => ?_
    have hx : r.src = x := (Finset.mem_filter.1 hr).2
    rw [chainMonomial_chain, MvPolynomial.monomial_mul, mul_one]
    refine Submodule.smul_of_tower_mem _ _
      (Submodule.subset_span ⟨r.tgt, m + G.oExponent r.rect, ?_, rfl⟩)
    have h := G.maslov_src r
    subst hx
    simp only [Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, coe_oExponent]
    linarith
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a z _ hz =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ hz

/-- The count of the rectangles with the `X` of a column has no constant term at the top
state. -/
theorem topCoeff_markedDifferential (c : Fin n)
    (z : Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.topCoeff (G.markedDifferential (ZMod 2) c z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single x p =>
    rw [markedDifferential_single, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [map_zsmul]
    by_cases ht : r.tgt = G.topState
    · have h0 : MvPolynomial.constantCoeff (G.chainMonomial (ZMod 2) r.rect.chain) = 0 := by
        rw [chainMonomial_chain, MvPolynomial.constantCoeff_monomial,
          if_neg (G.oExponent_ne_zero_of_tgt_eq_topState ht)]
      simp [topCoeff, ht, h0]
    · simp [topCoeff, Finsupp.single_eq_of_ne (Ne.symm ht)]

/-- **The homotopy**: the variables of two columns of one component are homotopic by a map that
lowers the total level and the Maslov grading by one and whose images have no constant term at
the top state. -/
theorem exists_totalHomotopy {a b : Fin n} (hab : G.comp a = G.comp b) :
    ∃ H : (Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →ₗ[MvPolynomial (Fin n) (ZMod 2)]
        (Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
      (∀ z, G.differential (ZMod 2) (fun _ => 1) (H z) +
          H (G.differential (ZMod 2) (fun _ => 1) z) =
        ((MvPolynomial.X a : MvPolynomial (Fin n) (ZMod 2)) + MvPolynomial.X b) • z) ∧
      (∀ K : ℤ, ∀ z ∈ G.totalLevel K, H z ∈ G.totalLevel (K - 1)) ∧
      (∀ d : ℤ, ∀ z ∈ G.maslovPiece (ZMod 2) d, H z ∈ G.maslovPiece (ZMod 2) (d - 1)) ∧
      ∀ z, G.topCoeff (H z) = 0 := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hab).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.markedDifferential (ZMod 2) ((G.next ^ (s + 1)) a),
    fun z => ?_, fun K z hz => ?_, fun d z hz => ?_, fun z => ?_⟩
  · have h := LinearMap.congr_fun
      (G.differential_comp_sum_markedDifferential_add (ZMod 2) rfl a t) z
    rw [ht] at h
    exact h
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun s _ => G.markedDifferential_mem_totalLevel _ hz
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun s _ => G.markedDifferential_mem_maslovPiece _ hz
  · rw [LinearMap.sum_apply, map_sum]
    exact Finset.sum_eq_zero fun s _ => G.topCoeff_markedDifferential _ z

end Diagram

end Grid

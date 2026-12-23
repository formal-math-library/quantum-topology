import Canon.Lemmas.Lie.TrigonometricRMatrix.Gauge
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopTriple
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley

/-!
# A normalised family is a regrading of the family of its triple

When the partner of each root vector of a label of the first set is the root vector of its image,
and the other labels have no partner, the pairs of all positive coordinates are given by the step
of the triple, by induction along the decompositions of roots into labels. The pairs of negative
coordinates are given by the back step by invariance of the form. So the family and the family of
the triple differ by the grading only.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.pair_tripleStep`,
  `LieAlgebra.BelavinDrinfeld.IsLevelFrame.pair_tripleBackStep`: the pairs.
* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_isRegradingBy`: the regrading.
-/

noncomputable section

open Module Module.End LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {deg : H.root → ℤ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
  {E F' : Option b.support → g} {r₀ : H ⊗[ℂ] H}

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- Finite sums of pairs are pairs. -/
theorem IsLoopPair.sum {n : ℤ} (u v : ℕ → g) (h : ∀ i, IsLoopPair V F n (u i) (v i)) (k : ℕ) :
    IsLoopPair V F n (∑ i ∈ Finset.range k, u i) (∑ i ∈ Finset.range k, v i) := by
  induction k with
  | zero => simpa using IsLoopPair.zero n
  | succ k ih => simpa [Finset.sum_range_succ] using ih.add (h k)

variable (hθ) in
theorem tripleStep_eq_zero_of_period_le {n : ℤ} (hn : (extendedPeriod b θ : ℤ) ≤ n) :
    tripleStep T e ϑ n = 0 := by
  refine tripleStep_eq_zero hθ (Finset.eq_empty_of_forall_notMem fun β hβ ↦ ?_)
  obtain ⟨-, -, -, -, -, -, h⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  omega

variable (hθ) in
theorem tripleBackStep_eq_zero_of_le_neg_period
    {n : ℤ} (hn : n ≤ -(extendedPeriod b θ : ℤ)) : tripleBackStep T e ϑ n = 0 := by
  rw [tripleBackStep, Finset.sum_eq_zero]
  intro β hβ
  obtain ⟨-, -, -, -, -, -, h⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  omega

theorem coordDegree_pushCoeff
    (hD : ∀ γ : T.source, labelDegree b θ N deg (T.map γ) = labelDegree b θ N deg γ)
    {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0) :
    coordDegree b θ N deg (T.pushCoeff c) = coordDegree b θ N deg c := by
  have h1 := T.sum_pushCoeff c (labelDegree b θ N deg)
  have h2 := T.sum_source hc (labelDegree b θ N deg)
  simp only [smul_eq_mul] at h1 h2
  rw [coordDegree, coordDegree, h1, h2]
  exact Finset.sum_congr rfl fun γ _ ↦ by rw [hD]

variable (hθ) (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F' o) = 1)
  (hϑ : IsTripleIsomorphism T E F' ϑ) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
  (hB_inv : B.lieInvariant g) (hL : IsLevelFrame H N V F deg (startLevel b))
  (hF : IsLoopCayley (killingForm ℂ g) N V F)
  (hD : ∀ γ : T.source, labelDegree b θ N deg (T.map γ) = labelDegree b θ N deg γ)
  (hpair : ∀ γ : T.source, IsLoopPair V F (labelDegree b θ N deg γ) (E γ) (E (T.map γ)))
  (hzero : ∀ o ∉ T.source, IsLoopPair V F (labelDegree b θ N deg o) (E o) 0)

include hθ he hEF hϑ hB_symm hB_inv hD in
/-- The step keeps the sum and the degree of coordinates. -/
theorem exists_coord_tripleStep {c : Option b.support → ℤ} (hc : 0 < ∑ o, c o) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    ∃ d : Option b.support → ℤ, ∑ o, d o = ∑ o, c o ∧
      coordDegree b θ N deg d = coordDegree b θ N deg c ∧
      tripleStep T e ϑ (∑ o, c o) x ∈ rootSpace H (labelSum b θ d : H → ℂ) := by
  by_cases hs : ∀ o ∉ T.source, c o = 0
  · obtain ⟨_, -, h⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hs rfl hc hx
    exact ⟨_, T.sum_pushCoeff_eq hs, coordDegree_pushCoeff hD hs, h⟩
  · push Not at hs
    obtain ⟨o, ho, hco⟩ := hs
    refine ⟨c, rfl, rfl, ?_⟩
    rw [tripleStep_apply_of_ne_zero hθ he hB_inv rfl ho hco hx]
    exact zero_mem _

include hθ he hEF hϑ hB hB_symm hB_inv hD in
/-- The back step keeps the sum and the degree of coordinates. -/
theorem exists_coord_tripleBackStep {c : Option b.support → ℤ} (hc : ∑ o, c o < 0) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    ∃ d : Option b.support → ℤ, ∑ o, d o = ∑ o, c o ∧
      coordDegree b θ N deg d = coordDegree b θ N deg c ∧
      tripleBackStep T e ϑ (∑ o, c o) x ∈ rootSpace H (labelSum b θ d : H → ℂ) := by
  by_cases hs : ∀ o ∉ T.target, c o = 0
  · obtain ⟨_, -, h⟩ := tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hs rfl hc hx
    refine ⟨_, T.sum_pullCoeff_eq hs, ?_, h⟩
    rw [← coordDegree_pushCoeff hD (fun o ho ↦ T.pullCoeff_of_notMem c ho),
      T.pushCoeff_pullCoeff hs]
  · push Not at hs
    obtain ⟨o, ho, hco⟩ := hs
    refine ⟨c, rfl, rfl, ?_⟩
    rw [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv rfl ho hco hx]
    exact zero_mem _

include hθ he hEF hϑ hB_symm hB_inv hD in
theorem exists_coord_tripleStep_pow {c : Option b.support → ℤ} (hc : 0 < ∑ o, c o) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (i : ℕ) :
    ∃ d : Option b.support → ℤ, ∑ o, d o = ∑ o, c o ∧
      coordDegree b θ N deg d = coordDegree b θ N deg c ∧
      (tripleStep T e ϑ (∑ o, c o) ^ i) x ∈ rootSpace H (labelSum b θ d : H → ℂ) := by
  induction i with
  | zero => exact ⟨c, rfl, rfl, by simpa using hx⟩
  | succ i ih =>
    obtain ⟨d, hs, hg, hd⟩ := ih
    obtain ⟨d', hs', hg', hd'⟩ :=
      exists_coord_tripleStep hθ he hEF hϑ hB_symm hB_inv hD (hs ▸ hc) hd
    rw [hs] at hs' hd'
    exact ⟨d', hs', hg'.trans hg, by rw [pow_succ', Module.End.mul_apply]; exact hd'⟩

include hθ he hEF hϑ hB hB_symm hB_inv hD in
theorem exists_coord_tripleBackStep_pow {c : Option b.support → ℤ} (hc : ∑ o, c o < 0) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (i : ℕ) :
    ∃ d : Option b.support → ℤ, ∑ o, d o = ∑ o, c o ∧
      coordDegree b θ N deg d = coordDegree b θ N deg c ∧
      (tripleBackStep T e ϑ (∑ o, c o) ^ i) x ∈ rootSpace H (labelSum b θ d : H → ℂ) := by
  induction i with
  | zero => exact ⟨c, rfl, rfl, by simpa using hx⟩
  | succ i ih =>
    obtain ⟨d, hs, hg, hd⟩ := ih
    obtain ⟨d', hs', hg', hd'⟩ :=
      exists_coord_tripleBackStep hθ he hEF hϑ hB hB_symm hB_inv hD (hs ▸ hc) hd
    rw [hs] at hs' hd'
    exact ⟨d', hs', hg'.trans hg, by rw [pow_succ', Module.End.mul_apply]; exact hd'⟩

namespace IsLevelFrame

include hθ he hEF hϑ hB_symm hB_inv hL hF hpair hzero in
/-- The partner of a weight vector of positive coordinates is its step. -/
theorem pair_tripleStep {c : Option b.support → ℤ} (hc : 0 < ∑ o, c o) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    IsLoopPair V F (coordDegree b θ N deg c) x (tripleStep T e ϑ (∑ o, c o) x) := by
  classical
  induction hm : (∑ o, c o).toNat using Nat.strong_induction_on generalizing c x with
  | _ m ih =>
  subst hm
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact IsLoopPair.zero _
  have hM := extendedPeriod_cast (b := b) hθ
  have hh := one_le_height_highest hθ
  have hxV := hL.mem_coord hθ hF hx
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨hs, hg⟩ := coord_zero (deg := deg) (N := N) hθ h0
    rw [hg hL.exists_eq] at hxV ⊢
    have hpos : 0 < c none := by
      by_contra hn
      have : c none * (b.height θ + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hF.grading.ne_zero
    rw [tripleStep_eq_zero_of_period_le hθ (by
      rw [hs, hM]; exact le_mul_of_one_le_left (by omega) hpos), LinearMap.zero_apply]
    refine ⟨by rwa [sub_zero], ?_⟩
    rw [sub_zero]
    exact hL.map_cartan_of_pos hF (by simp) (mul_pos hN hpos)
      ⟨x, mem_cartan_of_labelSum_eq_zero hx h0⟩
  obtain ⟨β, hβ, hxβ⟩ := exists_root_of_mem hx hx0 h0
  obtain ⟨hsum, hdeg⟩ := coord_root (deg := deg) (N := N) hθ hβ
  have hlevel := (startLevel_le_iff hθ hβ).1.mpr hc
  rcases hlevel.lt_or_eq with hlt | heq
  · rw [hdeg hL.exists_eq, tripleStep_eq_zero_of_period_le hθ (n := ∑ o, c o) ?_,
      LinearMap.zero_apply]
    · exact hL.pair_zero_of_lt hF hlt hxβ
    · let := (rootSystem H).indexNeg
      have h1 := hθ (-β)
      rw [b.height_reflectionPerm_self] at h1
      rw [hsum, hM]
      by_cases hp : b.IsPos β
      · rw [startLevel_of_pos b hp] at hlt
        have h2 : 0 < b.height β := (b.isPos_iff).mp hp
        have : 1 * (b.height θ + 1) ≤ c none * (b.height θ + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · rw [startLevel_of_not b hp] at hlt
        have : 2 * (b.height θ + 1) ≤ c none * (b.height θ + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
  have hsingle : ∀ o : Option b.support, labelSum b θ (Pi.single o 1) =
      extendedSimpleRoot b θ hθ o := fun o ↦ by simp [labelSum_def (hθ := hθ), Pi.single_apply]
  have hsingle_sum : ∀ o : Option b.support,
      ∑ p, (Pi.single o 1 : Option b.support → ℤ) p = 1 := fun o ↦ by simp [Pi.single_apply]
  have hsingle_zero : ∀ {o : Option b.support}, o ∈ T.source → ∀ p ∉ T.source,
      (Pi.single o 1 : Option b.support → ℤ) p = 0 := fun ho p hp ↦
    Pi.single_eq_of_ne (by rintro rfl; exact hp ho) _
  have hE : ∀ o, E o ∈ rootSpace H (labelSum b θ (Pi.single o 1) : H → ℂ) := fun o ↦ by
    rw [hsingle]; exact (hEF o).1
  have hstep : ∀ o, IsLoopPair V F (labelDegree b θ N deg o) (E o) (tripleStep T e ϑ 1 (E o)) := by
    intro o
    by_cases ho : o ∈ T.source
    · obtain ⟨hm', h1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv
        (hsingle_zero ho) (hsingle_sum o) one_pos (hE o)
      obtain ⟨⟨_, hh'⟩, -⟩ := hϑ.2.2.2 ⟨o, ho⟩
      rw [h1, hh']
      exact hpair ⟨o, ho⟩
    · rw [tripleStep_apply_of_ne_zero hθ he hB_inv (hsingle_sum o) ho (by simp) (hE o)]
      exact hzero o ho
  by_cases hlab : ∃ o, β = labelIndex b θ o
  · obtain ⟨o, rfl⟩ := hlab
    obtain rfl : c = Pi.single o 1 := labelCoeff_eq_of_none hθ
      (by rw [hβ, root_labelIndex, hsingle]) (by rw [← heq, (startLevel_labelIndex
        (N := N) (deg := deg) hθ o).1])
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
      (mem_rootSpace_labelIndex (hEF o).1) (rootVector_ne_zero hEF o) hxβ
    rw [coordDegree_single, hsingle_sum, map_smul]
    exact (hstep o).smul a
  push Not at hlab
  obtain ⟨γ, l, hsum', hlev⟩ := exists_level_decomposition hθ hlab
  obtain ⟨c', hnone, hc', -⟩ := exists_labelCoeff (b := b) (θ := θ) γ (startLevel b γ)
  have hce : c = c' + Pi.single l 1 := labelCoeff_eq_of_none hθ
    (by rw [hβ, hsum', labelSum_add, hc', root_labelIndex, hsingle])
    (by rw [← heq, hlev, Pi.add_apply, hnone, (startLevel_labelIndex
      (N := N) (deg := deg) hθ l).1])
  have hpos' : 0 < ∑ o, c' o := (startLevel_le_iff hθ hc').1.mp hnone.ge
  have hsum1 : ∑ o, c o = ∑ o, c' o + 1 := by
    rw [hce]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle_sum]
  obtain ⟨y, hy, z, hz, hyz⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root γ)
    (β := (labelIndex b θ l).1) (γ := β.1) (funext fun k ↦ LinearMap.congr_fun hsum' k)
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
    (mem_rootSpace_labelIndex (hEF l).1) (rootVector_ne_zero hEF l) hz
  rw [lie_smul] at hyz
  have hw0 : ⁅y, E l⁆ ≠ 0 := fun h ↦ hyz (by rw [h, smul_zero])
  have hy0 : y ≠ 0 := fun h ↦ hw0 (by rw [h, zero_lie])
  have hy' : y ∈ rootSpace H (labelSum b θ c' : H → ℂ) := by rw [hc']; exact hy
  have hw : ⁅y, E l⁆ ∈ rootSpace H (labelSum b θ c : H → ℂ) := by
    rw [hce]; exact mem_rootSpace_labelSum_add hy' (hE l)
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β)
    (x := ⁅y, E l⁆) (by rw [hβ] at hw; exact hw) hw0 hxβ
  rw [map_smul]
  refine IsLoopPair.smul t ?_
  have hp := (ih _ (by omega) hpos' hy' rfl).lie hF (hstep l)
  rw [← coordDegree_single (b := b) (θ := θ) (N := N) (deg := deg) l, ← coordDegree_add,
    ← hce] at hp
  suffices tripleStep T e ϑ (∑ o, c o) ⁅y, E l⁆ =
      ⁅tripleStep T e ϑ (∑ o, c' o) y, tripleStep T e ϑ 1 (E l)⁆ by rwa [this]
  by_cases hl : l ∈ T.source
  swap
  · rw [tripleStep_apply_of_ne_zero hθ he hB_inv (hsingle_sum l) hl (by simp) (hE l), lie_zero,
      tripleStep_apply_of_ne_zero hθ he hB_inv rfl hl ?_ hw]
    have := labelCoeff_nonneg hθ hy' hy0 hpos' l
    rw [hce, Pi.add_apply, Pi.single_eq_same]
    omega
  by_cases hs : ∀ o ∉ T.source, c' o = 0
  · obtain ⟨h1, e1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hs rfl hpos' hy'
    obtain ⟨h2, e2, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv
      (hsingle_zero hl) (hsingle_sum l) one_pos (hE l)
    obtain ⟨h3, e3, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv
      (c := c) (fun o ho ↦ by rw [hce, Pi.add_apply, hs o ho, hsingle_zero hl o ho, add_zero])
      rfl hc hw
    rw [e1, e2, e3, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie]
    rfl
  · push Not at hs
    obtain ⟨o, ho, hco⟩ := hs
    rw [tripleStep_apply_of_ne_zero hθ he hB_inv rfl ho hco hy', zero_lie,
      tripleStep_apply_of_ne_zero hθ he hB_inv rfl ho ?_ hw]
    rwa [hce, Pi.add_apply, hsingle_zero hl o ho, add_zero]

include hθ he hEF hϑ hB hB_symm hB_inv hL hF hD hpair hzero in
/-- The first entry of the pair of a weight vector of negative coordinates is its back step. -/
theorem pair_tripleBackStep {c : Option b.support → ℤ} (hc : ∑ o, c o < 0) {y : g}
    (hy : y ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    IsLoopPair V F (coordDegree b θ N deg c) (tripleBackStep T e ϑ (∑ o, c o) y) y := by
  classical
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero]; exact IsLoopPair.zero _
  have hyV := hL.mem_coord hθ hF hy
  have hy1 := hL.mem_zero_of_sum_neg hθ hF hy hc
  have hh := one_le_height_highest hθ
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨hs, hg⟩ := coord_zero (deg := deg) (N := N) hθ h0
    rw [hg hL.exists_eq] at hyV ⊢
    have hneg : c none < 0 := by
      by_contra hn
      have : 0 ≤ c none * (b.height θ + 1) := mul_nonneg (by omega) (by omega)
      omega
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hF.grading.ne_zero
    have hle : c none * (b.height θ + 1) ≤ -1 * (b.height θ + 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [tripleBackStep_eq_zero_of_le_neg_period hθ (by
      rw [hs, extendedPeriod_cast hθ]; omega), LinearMap.zero_apply]
    have hpos : 0 < -((N : ℤ) * c none) := by
      have := mul_pos hN (neg_pos.mpr hneg)
      linarith
    have hmap := (hL.dual hF).map_cartan_of_pos hF.dual (by simp) hpos
      ⟨y, mem_cartan_of_labelSum_eq_zero hy h0⟩
    simp only [neg_neg, LinearMap.sub_apply, Module.End.one_apply, sub_eq_self] at hmap
    exact ⟨by rw [zero_sub]; exact neg_mem hyV, by rw [zero_sub, map_neg, hmap, neg_zero]⟩
  obtain ⟨β, -, hyβ⟩ := exists_root_of_mem hy hy0 h0
  set n := coordDegree b θ N deg c
  set φy := tripleBackStep T e ϑ (∑ o, c o) y
  have hy' : y ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n)) (-n) := by
    rw [loopOne, IsLoopCayley.eigen_dual, sub_self, neg_neg]; exact hy1
  obtain ⟨u, hu1, hu⟩ := IsLoopPair.exists_mem_one hF.dual hy'
  have hup : IsLoopPair V F n u y := IsLoopPair.dual_iff.mp hu
  have hu0 : u ∈ loopEigen V F 0 n := by
    rw [loopOne, IsLoopCayley.eigen_dual, sub_self, neg_neg] at hu1; exact hu1
  have huH : ∀ h ∈ H, B u h = 0 := fun h hh' ↦ by
    rcases eq_or_ne u 0 with rfl | hu'
    · simp
    obtain ⟨α, hα, -⟩ := (hL.dual hF).exists_root hF.dual hyβ hu1 hu hu'
    refine form_eq_zero_of_add_ne_zero hB_inv hα (ν := (0 : H → ℂ))
      (by rw [rootSpace_zero_eq]; exact hh') ?_
    rw [add_zero]
    exact fun h ↦ H.isNonZero_coe_root α h
  obtain ⟨c₁, hs₁, hg₁, hc₁⟩ :=
    exists_coord_tripleBackStep hθ he hEF hϑ hB hB_symm hB_inv hD hc hy
  replace hg₁ : coordDegree b θ N deg c₁ = n := hg₁
  have hφV : φy ∈ V n := by rw [← hg₁]; exact hL.mem_coord hθ hF hc₁
  suffices u = φy by rw [← this]; exact hup
  refine sub_eq_zero.mp (hL.eq_zero_of_forall_coord hθ hF hB hB_inv (n := n)
    (sub_mem (hup.mem_left hF) hφV) fun d hd z hz ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hzero' : ∑ o, c o + ∑ o, d o ≠ 0 → B φy z = 0 := fun hne ↦
    hL.form_coord_eq_zero hθ hF hB_inv hc₁ hz (by rw [hg₁, hd, add_neg_cancel]) (by rwa [hs₁])
  obtain ⟨a, ha, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  rcases lt_trichotomy (∑ o, d o) 0 with hneg | hzero0 | hpos
  · rw [hzero' (by omega), hBκ, hF.form_eq_zero_of_add_ne_one (a := 0) (b := 0) (by simp) hu0
      (by rw [← hd]; exact hL.mem_zero_of_sum_neg hθ hF hz hneg), mul_zero]
  · rw [hzero' (by omega)]
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    refine huH z (mem_cartan_of_labelSum_eq_zero hz ?_)
    by_contra h1
    obtain ⟨δ, hδ, -⟩ := exists_root_of_mem hz hz0 h1
    exact (startLevel_le_iff hθ hδ).2 hzero0
  · have hp := hL.pair_tripleStep hθ he hEF hϑ hB_symm hB_inv hF hpair hzero hpos hz
    rw [hd] at hp
    have hform : B u z = B y (tripleStep T e ϑ (∑ o, d o) z) := by
      rw [hBκ, hBκ, hup.form hF hp]
    rw [hform]
    by_cases hcd : ∑ o, c o + ∑ o, d o = 0
    · rw [show ∑ o, d o = -∑ o, c o by omega, hB_symm.eq y, hB_symm.eq φy,
        form_tripleStep T e ϑ hB_symm, neg_neg]
    · rw [hzero' hcd]
      obtain ⟨d₁, hs₂, hg₂, hd₁⟩ :=
        exists_coord_tripleStep hθ he hEF hϑ hB_symm hB_inv hD hpos hz
      exact hL.form_coord_eq_zero hθ hF hB_inv hy hd₁ (by rw [hg₂, hd]; omega) (by rwa [hs₂])

include hθ he hEF hϑ hB hB_symm hB_inv hL hF hD hpair hzero in
/-- The family is the one of the triple after a change of the grading. -/
theorem tripleOperator_apply (hr₀ : ∀ t : H, cartanOperator B r₀ (t : g) = t - F 0 t)
    {c : Option b.support → ℤ} {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    tripleOperator T e ϑ r₀ (∑ o, c o) x = F (coordDegree b θ N deg c) x ∧
      ∀ a : H, (∀ d : Option b.support → ℤ, labelSum b θ d a =
          ((∑ o, d o : ℤ) : ℂ) / extendedPeriod b θ - (coordDegree b θ N deg d : ℂ) / N) →
        ⁅(a : g), tripleOperator T e ϑ r₀ (∑ o, c o) x⁆ =
          (((∑ o, c o : ℤ) : ℂ) / extendedPeriod b θ - (coordDegree b θ N deg c : ℂ) / N) •
            tripleOperator T e ϑ r₀ (∑ o, c o) x := by
  classical
  set m := ∑ o, c o with hm
  set n := coordDegree b θ N deg c with hn
  rcases lt_trichotomy m 0 with hneg | hzero0 | hpos
  · have hG : tripleOperator T e ϑ r₀ m x = -∑ i ∈ Finset.range (finrank ℂ g),
        (tripleBackStep T e ϑ m ^ (i + 1)) x := by
      simp [tripleOperator, not_lt.mpr hneg.le, hneg, LinearMap.sum_apply]
    have hcoord := exists_coord_tripleBackStep_pow hθ he hEF hϑ hB hB_symm hB_inv hD hneg hx
    refine ⟨?_, fun a ha ↦ ?_⟩
    · have hp := IsLoopPair.sum (V := V) (F := F) (n := n)
        (fun i ↦ (tripleBackStep T e ϑ m ^ (i + 1)) x) (fun i ↦ (tripleBackStep T e ϑ m ^ i) x)
        (fun i ↦ by
          obtain ⟨d, hs, hg, hd⟩ := hcoord i
          have := hL.pair_tripleBackStep hθ he hEF hϑ hB hB_symm hB_inv hF hD hpair hzero
            (hs ▸ hneg) hd
          rw [hs, hg] at this
          rw [pow_succ', Module.End.mul_apply]
          exact this) (finrank ℂ g)
      obtain ⟨-, hp⟩ := hp
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub fun i ↦ (tripleBackStep T e ϑ m ^ i) x,
        tripleBackStep_pow_finrank hθ he hEF hϑ hB hB_symm hB_inv, pow_zero,
        LinearMap.zero_apply, Module.End.one_apply, zero_sub, map_neg, ← neg_eq_iff_eq_neg.symm]
        at hp
      rw [hG, hp]
    · rw [hG, lie_neg, smul_neg, neg_inj, lie_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨d, hs, hg, hd⟩ := hcoord (i + 1)
      rw [lie_eq_labelSum_smul hd a, ha, hs, hg]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have h0 : labelSum b θ c = 0 := by
      by_contra h1
      obtain ⟨β, hβ, -⟩ := exists_root_of_mem hx hx0 h1
      exact (startLevel_le_iff hθ hβ).2 (hm ▸ hzero0)
    have hh := one_le_height_highest hθ
    obtain ⟨hs, hg⟩ := coord_zero (deg := deg) (N := N) hθ h0
    have hnone : c none = 0 :=
      (mul_eq_zero.mp (hs.symm.trans (hm ▸ hzero0))).resolve_right (by omega)
    have hn0 : n = 0 := by rw [hn, hg hL.exists_eq, hnone, mul_zero]
    have hxH := mem_cartan_of_labelSum_eq_zero hx h0
    have hG : tripleOperator T e ϑ r₀ m x = F n x := by
      simp only [tripleOperator, hzero0, lt_self_iff_false, if_false, LinearMap.sub_apply,
        Module.End.one_apply, hn0]
      change x - cartanOperator B r₀ x = F 0 x
      rw [hr₀ ⟨x, hxH⟩, sub_sub_cancel]
    refine ⟨hG, fun a ha ↦ ?_⟩
    have hmem : F n x ∈ rootSpace H (labelSum b θ c : H → ℂ) := by
      rw [h0, hn0]
      change F 0 x ∈ rootSpace H (0 : H → ℂ)
      rw [rootSpace_zero_eq]
      exact hL.map_cartan hF ⟨x, hxH⟩
    rw [hG, lie_eq_labelSum_smul hmem a, ha]
  · have hG : tripleOperator T e ϑ r₀ m x = ∑ i ∈ Finset.range (finrank ℂ g + 1),
        (tripleStep T e ϑ m ^ i) x := by
      simp [tripleOperator, hpos, LinearMap.sum_apply]
    have hcoord := exists_coord_tripleStep_pow hθ he hEF hϑ hB_symm hB_inv hD hpos hx
    refine ⟨?_, fun a ha ↦ ?_⟩
    · have hp := IsLoopPair.sum (V := V) (F := F) (n := n)
        (fun i ↦ (tripleStep T e ϑ m ^ i) x) (fun i ↦ (tripleStep T e ϑ m ^ (i + 1)) x)
        (fun i ↦ by
          obtain ⟨d, hs, hg, hd⟩ := hcoord i
          have := hL.pair_tripleStep hθ he hEF hϑ hB_symm hB_inv hF hpair hzero (hs ▸ hpos) hd
          rw [hs, hg] at this
          rw [pow_succ', Module.End.mul_apply]
          exact this) (finrank ℂ g + 1)
      obtain ⟨-, hp⟩ := hp
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' fun i ↦ (tripleStep T e ϑ m ^ i) x,
        pow_succ', tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv, mul_zero, pow_zero,
        LinearMap.zero_apply, Module.End.one_apply, sub_zero] at hp
      rw [hG, hp]
    · rw [hG, lie_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨d, hs, hg, hd⟩ := hcoord i
      rw [lie_eq_labelSum_smul hd a, ha, hs, hg]

include hθ he hEF hϑ hB hB_symm hB_inv hL hF hD hpair hzero in
/-- The family is a regrading of the family of the triple. -/
theorem exists_isRegradingBy (hr₀ : ∀ t : H, cartanOperator B r₀ (t : g) = t - F 0 t) :
    ∃ (a : g) (S : Set g), IsRegradingBy N (extendedPeriod b θ) V
      (heightPart b (extendedPeriod b θ)) F (tripleOperator T e ϑ r₀) a S := by
  obtain ⟨a, ha⟩ := hL.exists_regrading_element hθ hF.grading.ne_zero
  refine ⟨a, ⋃ χ : Weight ℂ H g, (rootSpace H χ : Set g), ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.span_iUnion, eq_top_iff]
    intro x htop
    clear htop
    have hx : x ∈ ⨆ χ : Weight ℂ H g, (rootSpace H χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | mem χ y hy => exact Submodule.mem_iSup_of_mem χ (Submodule.subset_span hy)
  obtain ⟨χ, hχ⟩ := Set.mem_iUnion.mp hx
  have hfamily : ∃ c : ℤ → Option b.support → ℤ, ∀ k : ℤ,
      x ∈ rootSpace H (labelSum b θ (c k) : H → ℂ) ∧
      ∑ o, c k o = ∑ o, c 0 o + extendedPeriod b θ * k ∧
      coordDegree b θ N deg (c k) = coordDegree b θ N deg (c 0) + N * k := by
    have hM := extendedPeriod_cast (b := b) hθ
    by_cases hz : χ.IsZero
    · have h0 : ∀ k : ℤ, labelSum b θ (fun o ↦ o.elim k fun j ↦ k * rootCoef b θ j) = 0 :=
        fun k ↦ by
          rw [labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
          simp [mul_smul, ← Finset.smul_sum]
      refine ⟨fun k o ↦ o.elim k fun j ↦ k * rootCoef b θ j, fun k ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [h0]
        change x ∈ rootSpace H (0 : H → ℂ)
        rw [← hz.eq]; exact hχ
      · rw [(coord_zero (deg := deg) (N := N) hθ (h0 k)).1,
          (coord_zero (deg := deg) (N := N) hθ (h0 0)).1, hM]
        simp [mul_comm]
      · rw [(coord_zero (deg := deg) (N := N) hθ (h0 k)).2 hL.exists_eq,
          (coord_zero (deg := deg) (N := N) hθ (h0 0)).2 hL.exists_eq]
        simp
    · choose c hnone hls hsum using fun k : ℤ ↦ exists_labelCoeff (b := b) (θ := θ)
        (⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩ : H.root) k
      refine ⟨c, fun k ↦ ⟨by rw [hls]; exact hχ, ?_, ?_⟩⟩
      · rw [hsum, hsum, hM]; ring
      · rw [(coord_root (deg := deg) (N := N) hθ (hls k)).2 hL.exists_eq,
          (coord_root (deg := deg) (N := N) hθ (hls 0)).2 hL.exists_eq, hnone, hnone]
        ring
  obtain ⟨c, hc⟩ := hfamily
  refine ⟨coordDegree b θ N deg (c 0), ∑ o, c 0 o, hL.mem_coord hθ hF (hc 0).1,
    rootSpace_labelSum_le_heightPart hθ rfl (hc 0).1, ?_, fun k ↦ ?_⟩
  · rw [lie_eq_labelSum_smul (hc 0).1 a, ha]
  obtain ⟨hxk, hsk, hdk⟩ := hc k
  obtain ⟨heq, hlie⟩ := hL.tripleOperator_apply hθ he hEF hϑ hB hB_symm hB_inv hF hD hpair hzero
    hr₀ hxk
  rw [hsk, hdk] at heq
  refine ⟨heq, ?_⟩
  have h := hlie a ha
  rw [hsk, hdk, heq] at h
  rw [h]
  have hM' : (extendedPeriod b θ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hF.grading.ne_zero
  congr 1
  push_cast
  field_simp
  ring

end IsLevelFrame

end LieAlgebra.BelavinDrinfeld

end

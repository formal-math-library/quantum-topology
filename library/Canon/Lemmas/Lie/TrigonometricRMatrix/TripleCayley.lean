import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPart

/-!
# The operators of a triple satisfy the equations

The pairs `(F x, F x - x)` of the operators of a triple are those with second entry the step of
the first in positive degrees, first entry the back step of the second in negative degrees, and
the pairs of the Cartan part in degree zero. They are closed under the bracket, which is the
equation of the operators.

## Main results

* `LieAlgebra.BelavinDrinfeld.isLoopCayley_tripleOperator`: the equations.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {r₀ : H ⊗[ℂ] H}

/-- The pairs of values of the operators of a degree. -/
def IsTriplePair (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
    (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H) (n : ℤ) (x y : g) :
    Prop :=
  (0 < n → y = tripleStep T e ϑ n x) ∧ (n < 0 → x = tripleBackStep T e ϑ n y) ∧
    (n = 0 → cartanOperator B r₀ (x - y) = -y)

theorem IsTriplePair.zero (n : ℤ) : IsTriplePair T e ϑ r₀ n 0 0 :=
  ⟨fun _ ↦ (map_zero _).symm, fun _ ↦ (map_zero _).symm, fun _ ↦ by simp⟩

theorem IsTriplePair.add {n : ℤ} {x y x' y' : g} (h : IsTriplePair T e ϑ r₀ n x y)
    (h' : IsTriplePair T e ϑ r₀ n x' y') : IsTriplePair T e ϑ r₀ n (x + x') (y + y') :=
  ⟨fun hn ↦ by rw [map_add, ← h.1 hn, ← h'.1 hn],
    fun hn ↦ by rw [map_add, ← h.2.1 hn, ← h'.2.1 hn],
    fun hn ↦ by rw [add_sub_add_comm, map_add, h.2.2 hn, h'.2.2 hn, neg_add]⟩

theorem IsTriplePair.neg {n : ℤ} {x y : g} (h : IsTriplePair T e ϑ r₀ n x y) :
    IsTriplePair T e ϑ r₀ n (-x) (-y) :=
  ⟨fun hn ↦ by rw [map_neg, ← h.1 hn], fun hn ↦ by rw [map_neg, ← h.2.1 hn],
    fun hn ↦ by rw [← neg_sub', map_neg, h.2.2 hn]⟩

/-- A vector of the weight space of coefficients is an eigenvector. -/
theorem lie_eq_labelSum_smul {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (h : H) :
    ⁅(h : g), x⁆ = labelSum b θ c h • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  let χ : Weight ℂ H g := ⟨_, fun hb ↦ hx0 (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  exact lie_eq_smul_of_mem_rootSpace (α := χ) hx h

variable {E F : Option b.support → g}
  (hθ) (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
  (hB_inv : B.lieInvariant g) (hr₀ : IsCompatibleCartanPart T r₀)
include hθ he hEF hϑ hB_symm hB_inv

/-- The step respects brackets in positive degrees. -/
theorem tripleStep_lie {m n : ℤ} (hm : 0 < m) (hn : 0 < n) {x y : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hy : y ∈ heightPart b (extendedPeriod b θ) n) :
    tripleStep T e ϑ (m + n) ⁅x, y⁆ = ⁅tripleStep T e ϑ m x, tripleStep T e ϑ n y⁆ := by
  refine heightPart_induction hθ (p := fun z ↦ tripleStep T e ϑ (m + n) ⁅z, y⁆ =
    ⁅tripleStep T e ϑ m z, tripleStep T e ϑ n y⁆) (by simp)
    (fun u v hu hv ↦ by simp only [add_lie, map_add, hu, hv]) (fun c u hc hu ↦ ?_) hx
  refine heightPart_induction hθ (p := fun z ↦ tripleStep T e ϑ (m + n) ⁅u, z⁆ =
    ⁅tripleStep T e ϑ m u, tripleStep T e ϑ n z⁆) (by simp)
    (fun v w hv hw ↦ by simp only [lie_add, map_add, hv, hw]) (fun d v hd hv ↦ ?_) hy
  have hsum : ∑ o, (c + d) o = m + n := by simp [Finset.sum_add_distrib, hc, hd]
  have huv := mem_rootSpace_labelSum_add hu hv
  by_cases hcs : ∀ o ∉ T.source, c o = 0
  · by_cases hds : ∀ o ∉ T.source, d o = 0
    · obtain ⟨huS, hu1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hcs hc hm hu
      obtain ⟨hvS, hv1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hds hd hn hv
      obtain ⟨huvS, huv1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv
        (c := c + d) (fun o ho ↦ by simp [hcs o ho, hds o ho]) hsum (by omega) huv
      rw [hu1, hv1, huv1, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie]
      rfl
    · push Not at hds
      obtain ⟨o, ho, hdo⟩ := hds
      rw [tripleStep_apply_of_ne_zero hθ he hB_inv hsum ho (by simp [hcs o ho, hdo]) huv,
        tripleStep_apply_of_ne_zero hθ he hB_inv hd ho hdo hv, lie_zero]
  · push Not at hcs
    obtain ⟨o, ho, hco⟩ := hcs
    rw [tripleStep_apply_of_ne_zero hθ he hB_inv hc ho hco hu, zero_lie]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    refine tripleStep_apply_of_ne_zero hθ he hB_inv hsum ho ?_ huv
    have h1 := labelCoeff_nonneg hθ hu hu0 (hc.symm ▸ hm) o
    have h2 := labelCoeff_nonneg hθ hv hv0 (hd.symm ▸ hn) o
    simp only [Pi.add_apply]
    omega

include hB in
/-- The back step respects brackets in negative degrees. -/
theorem tripleBackStep_lie {m n : ℤ} (hm : m < 0) (hn : n < 0) {x y : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hy : y ∈ heightPart b (extendedPeriod b θ) n) :
    tripleBackStep T e ϑ (m + n) ⁅x, y⁆ =
      ⁅tripleBackStep T e ϑ m x, tripleBackStep T e ϑ n y⁆ := by
  refine heightPart_induction hθ (p := fun z ↦ tripleBackStep T e ϑ (m + n) ⁅z, y⁆ =
    ⁅tripleBackStep T e ϑ m z, tripleBackStep T e ϑ n y⁆) (by simp)
    (fun u v hu hv ↦ by simp only [add_lie, map_add, hu, hv]) (fun c u hc hu ↦ ?_) hx
  refine heightPart_induction hθ (p := fun z ↦ tripleBackStep T e ϑ (m + n) ⁅u, z⁆ =
    ⁅tripleBackStep T e ϑ m u, tripleBackStep T e ϑ n z⁆) (by simp)
    (fun v w hv hw ↦ by simp only [lie_add, map_add, hv, hw]) (fun d v hd hv ↦ ?_) hy
  have hsum : ∑ o, (c + d) o = m + n := by simp [Finset.sum_add_distrib, hc, hd]
  have huv := mem_rootSpace_labelSum_add hu hv
  by_cases hct : ∀ o ∉ T.target, c o = 0
  · by_cases hdt : ∀ o ∉ T.target, d o = 0
    · obtain ⟨huT, hu1, -⟩ :=
        tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hct hc hm hu
      obtain ⟨hvT, hv1, -⟩ :=
        tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hdt hd hn hv
      obtain ⟨huvT, huv1, -⟩ := tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv
        (d := c + d) (fun o ho ↦ by simp [hct o ho, hdt o ho]) hsum (by omega) huv
      rw [hu1, hv1, huv1, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie]
      rfl
    · push Not at hdt
      obtain ⟨o, ho, hdo⟩ := hdt
      rw [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hsum ho
          (by simp [hct o ho, hdo]) huv,
        tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hd ho hdo hv, lie_zero]
  · push Not at hct
    obtain ⟨o, ho, hco⟩ := hct
    rw [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hc ho hco hu, zero_lie]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    refine tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hsum ho ?_ huv
    have h1 := labelCoeff_nonpos hθ hu hu0 (hc.symm ▸ hm) o
    have h2 := labelCoeff_nonpos hθ hv hv0 (hd.symm ▸ hn) o
    simp only [Pi.add_apply]
    omega

omit he hEF hϑ in
include hB hr₀ in
/-- The values of corresponding combinations on a pair of degree zero agree. -/
theorem labelSum_eq_of_pair {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0)
    {h h' : H} (hp : cartanOperator B r₀ ((h : g) - h') = -(h' : g)) :
    labelSum b θ c h = labelSum b θ (T.pushCoeff c) h' := by
  obtain ⟨t, ht⟩ := exists_formDual hB hB_inv (labelSum b θ c)
  obtain ⟨t', ht'⟩ := exists_formDual hB hB_inv (labelSum b θ (T.pushCoeff c))
  have h1 := cartanOperator_add_transpose (bijective_restrict_cartan hB hB_inv) hB_symm hr₀
    (sub_mem t.2 t'.2 : (t : g) - t' ∈ H) (sub_mem h.2 h'.2 : (h : g) - h' ∈ H)
  rw [cartanOperator_pair hB hB_symm hB_inv hr₀ hc ht ht', hp] at h1
  simp only [map_neg, map_sub, LinearMap.neg_apply, LinearMap.sub_apply] at h1
  rw [← ht h, ← ht' h']
  linear_combination -h1

include hB hr₀

theorem isTriplePair_zero_lie {n : ℤ} (hn : n ≠ 0) {h h' : H}
    (hp : cartanOperator B r₀ ((h : g) - h') = -(h' : g)) {x y : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) n) (hy : y ∈ heightPart b (extendedPeriod b θ) n)
    (hxy : IsTriplePair T e ϑ r₀ n x y) : IsTriplePair T e ϑ r₀ n ⁅(h : g), x⁆ ⁅(h' : g), y⁆ := by
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun h0 ↦ absurd h0 hn⟩
  · rw [hxy.1 hpos]
    refine heightPart_induction hθ (p := fun z ↦ ⁅(h' : g), tripleStep T e ϑ n z⁆ =
      tripleStep T e ϑ n ⁅(h : g), z⁆) (by simp)
      (fun u v hu hv ↦ by simp only [lie_add, map_add, hu, hv]) (fun c u hc hu ↦ ?_) hx
    rw [lie_eq_labelSum_smul hu, map_smul]
    by_cases hcs : ∀ o ∉ T.source, c o = 0
    · obtain ⟨-, -, hm⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hcs hc hpos hu
      rw [lie_eq_labelSum_smul hm, labelSum_eq_of_pair hθ hB hB_symm hB_inv hr₀ hcs hp]
    · push Not at hcs
      obtain ⟨o, ho, hco⟩ := hcs
      simp [tripleStep_apply_of_ne_zero hθ he hB_inv hc ho hco hu]
  · rw [hxy.2.1 hneg]
    refine heightPart_induction hθ (p := fun z ↦ ⁅(h : g), tripleBackStep T e ϑ n z⁆ =
      tripleBackStep T e ϑ n ⁅(h' : g), z⁆) (by simp)
      (fun u v hu hv ↦ by simp only [lie_add, map_add, hu, hv]) (fun d u hd hu ↦ ?_) hy
    rw [lie_eq_labelSum_smul hu, map_smul]
    by_cases hdt : ∀ o ∉ T.target, d o = 0
    · obtain ⟨-, -, hm⟩ :=
        tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hdt hd hneg hu
      rw [lie_eq_labelSum_smul hm, labelSum_eq_of_pair hθ hB hB_symm hB_inv hr₀
        (fun o ho ↦ T.pullCoeff_of_notMem d ho) hp, T.pushCoeff_pullCoeff hdt]
    · push Not at hdt
      obtain ⟨o, ho, hdo⟩ := hdt
      simp [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hd ho hdo hu]

/-- A positive and a negative degree. -/
theorem isTriplePair_mixed {m n : ℤ} (hm : 0 < m) (hn : n < 0) {x y : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hy : y ∈ heightPart b (extendedPeriod b θ) n) :
    IsTriplePair T e ϑ r₀ (m + n) ⁅x, tripleBackStep T e ϑ n y⁆
      ⁅tripleStep T e ϑ m x, y⁆ := by
  refine heightPart_induction hθ (p := fun z ↦ IsTriplePair T e ϑ r₀ (m + n)
    ⁅z, tripleBackStep T e ϑ n y⁆ ⁅tripleStep T e ϑ m z, y⁆)
    (by simpa using IsTriplePair.zero (m + n))
    (fun u v hu hv ↦ by simpa only [add_lie, map_add] using hu.add hv) (fun c u hc hu ↦ ?_) hx
  refine heightPart_induction hθ (p := fun z ↦ IsTriplePair T e ϑ r₀ (m + n)
    ⁅u, tripleBackStep T e ϑ n z⁆ ⁅tripleStep T e ϑ m u, z⁆)
    (by simpa using IsTriplePair.zero (m + n))
    (fun v w hv hw ↦ by simpa only [lie_add, map_add] using hv.add hw) (fun d v hd hv ↦ ?_) hy
  rcases eq_or_ne u 0 with rfl | hu0
  · simpa using IsTriplePair.zero (m + n)
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using IsTriplePair.zero (m + n)
  by_cases hcs : ∀ o ∉ T.source, c o = 0
  · obtain ⟨huS, hu1, hu2⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hcs hc hm hu
    by_cases hdt : ∀ o ∉ T.target, d o = 0
    · obtain ⟨hvT, hv1, hv2⟩ :=
        tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hdt hd hn hv
      set k := c + T.pullCoeff d with hk
      have hks : ∀ o ∉ T.source, k o = 0 := fun o ho ↦ by
        simp [hk, hcs o ho, T.pullCoeff_of_notMem d ho]
      have hksum : ∑ o, k o = m + n := by
        simp [hk, Finset.sum_add_distrib, hc, T.sum_pullCoeff_eq hdt, hd]
      have hpush : T.pushCoeff k = T.pushCoeff c + d := by
        rw [hk, T.pushCoeff_add, T.pushCoeff_pullCoeff hdt]
      have hv2' : (ϑ.symm ⟨v, hvT⟩ : g) ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source :=
        SetLike.coe_mem _
      have hz := mem_rootSpace_labelSum_add hu hv2
      have hw := mem_rootSpace_labelSum_add hu2 hv
      rw [← hk] at hz
      rw [← hpush] at hw
      have hzS : ⁅u, tripleBackStep T e ϑ n v⁆ ∈
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.source := by
        rw [hv1]; exact LieSubalgebra.lie_mem _ huS hv2'
      have himage : (ϑ ⟨_, hzS⟩ : g) = ⁅tripleStep T e ϑ m u, v⁆ := by
        rw [show (⟨_, hzS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) =
          ⁅(⟨u, huS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source), ϑ.symm ⟨v, hvT⟩⁆ from
            Subtype.ext (by rw [LieSubalgebra.coe_bracket, ← hv1]),
          LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieSubalgebra.coe_bracket, hu1]
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun h0 ↦ ?_⟩
      · obtain ⟨_, h1, -⟩ :=
          tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hks hksum hpos hz
        rw [h1, ← himage]
      · obtain ⟨_, h1, -⟩ := tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv
          (fun o ho ↦ T.pushCoeff_of_notMem k ho) ((T.sum_pushCoeff_eq hks).trans hksum) hneg hw
        rw [h1]
        conv_lhs => rw [show ⁅u, tripleBackStep T e ϑ n v⁆ =
          (ϑ.symm (ϑ ⟨_, hzS⟩) : g) by rw [LieEquiv.symm_apply_apply]]
        congr 2
        exact Subtype.ext himage
      · rcases eq_or_ne ⁅u, tripleBackStep T e ϑ n v⁆ 0 with hz0 | hz0
        · have hw0 : ⁅tripleStep T e ϑ m u, v⁆ = 0 := by
            rw [← himage, show (⟨_, hzS⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0
              from Subtype.ext hz0, map_zero, ZeroMemClass.coe_zero]
          rw [hz0, hw0]
          simp
        have hk0 : k = 0 := labelCoeff_eq_zero_of_sum_eq_zero hθ hz hz0 (hksum.trans h0)
        obtain ⟨β, hβ, huβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_source hcs
          (by omega) hu hu0
        have hneg' : labelSum b θ (T.pullCoeff d) = -(rootSystem H).root β := by
          rw [← hβ, ← labelSum_neg]
          congr 1
          exact eq_neg_of_add_eq_zero_right hk0
        rw [hneg'] at hv2
        obtain ⟨t, t', ht, ht', htS, hϑt⟩ := exists_cartan_pair hθ hEF hϑ hB hB_symm hB_inv hcs
        have hbr : ⁅u, tripleBackStep T e ϑ n v⁆ = B u (tripleBackStep T e ϑ n v) • (t : g) :=
          lie_rootVectors hB hB_symm hB_inv huβ hv2 (by simpa only [← hβ] using ht)
        have hw' : ⁅tripleStep T e ϑ m u, v⁆ = B u (tripleBackStep T e ϑ n v) • (t' : g) := by
          rw [← himage, ← hϑt, ← SetLike.val_smul, ← map_smul]
          congr 2
          exact Subtype.ext hbr
        rw [hbr, hw', ← smul_sub, map_smul,
          cartanOperator_pair hB hB_symm hB_inv hr₀ hcs ht ht', smul_neg]
    · push Not at hdt
      obtain ⟨o, ho, hdo⟩ := hdt
      rw [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hd ho hdo hv, lie_zero]
      rcases eq_or_ne ⁅tripleStep T e ϑ m u, v⁆ 0 with hw0 | hw0
      · rw [hw0]; exact IsTriplePair.zero _
      have hw := mem_rootSpace_labelSum_add hu2 hv
      have hwsum : ∑ p, (T.pushCoeff c + d) p = m + n := by
        simp [Finset.sum_add_distrib, T.sum_pushCoeff_eq hcs, hc, hd]
      have hwo : (T.pushCoeff c + d) o = d o := by simp [T.pushCoeff_of_notMem c ho]
      have hdneg : d o < 0 :=
        lt_of_le_of_ne (labelCoeff_nonpos hθ hv hv0 (hd.symm ▸ hn) o) hdo
      have hle : m + n < 0 := by
        rcases labelCoeff_sign hθ hw hw0 with h | h
        · have := h o; omega
        · rw [← hwsum]
          exact Finset.sum_neg' (fun p _ ↦ h p) ⟨o, Finset.mem_univ o, by rw [hwo]; exact hdneg⟩
      refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_, fun h ↦ absurd h (by omega)⟩
      exact (tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hwsum ho
        (by rw [hwo]; exact hdo) hw).symm
  · push Not at hcs
    obtain ⟨o, ho, hco⟩ := hcs
    rw [tripleStep_apply_of_ne_zero hθ he hB_inv hc ho hco hu, zero_lie]
    by_cases hdt : ∀ p ∉ T.target, d p = 0
    swap
    · push Not at hdt
      obtain ⟨p, hp, hdp⟩ := hdt
      rw [tripleBackStep_apply_of_ne_zero hθ he hEF hϑ hB_inv hd hp hdp hv, lie_zero]
      exact IsTriplePair.zero _
    obtain ⟨-, -, hv2⟩ := tripleBackStep_apply_targeted hθ he hEF hϑ hB hB_symm hB_inv hdt hd hn hv
    rcases eq_or_ne ⁅u, tripleBackStep T e ϑ n v⁆ 0 with hz0 | hz0
    · rw [hz0]; exact IsTriplePair.zero _
    have hz := mem_rootSpace_labelSum_add hu hv2
    have hzsum : ∑ p, (c + T.pullCoeff d) p = m + n := by
      simp [Finset.sum_add_distrib, T.sum_pullCoeff_eq hdt, hc, hd]
    have hzo : (c + T.pullCoeff d) o = c o := by simp [T.pullCoeff_of_notMem d ho]
    have hcpos : 0 < c o :=
      lt_of_le_of_ne (labelCoeff_nonneg hθ hu hu0 (hc.symm ▸ hm) o) (Ne.symm hco)
    have hlt : 0 < m + n := by
      rcases labelCoeff_sign hθ hz hz0 with h | h
      · rw [← hzsum]
        exact Finset.sum_pos' (fun p _ ↦ h p) ⟨o, Finset.mem_univ o, by rw [hzo]; exact hcpos⟩
      · have := h o; omega
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
    exact (tripleStep_apply_of_ne_zero hθ he hB_inv hzsum ho (by rw [hzo]; exact hco) hz).symm

/-- The pairs are closed under the bracket. -/
theorem IsTriplePair.lie {m n : ℤ} {x x' y y' : g}
    (hx : x ∈ heightPart b (extendedPeriod b θ) m) (hx' : x' ∈ heightPart b (extendedPeriod b θ) m)
    (hy : y ∈ heightPart b (extendedPeriod b θ) n) (hy' : y' ∈ heightPart b (extendedPeriod b θ) n)
    (h : IsTriplePair T e ϑ r₀ m x x') (h' : IsTriplePair T e ϑ r₀ n y y') :
    IsTriplePair T e ϑ r₀ (m + n) ⁅x, y⁆ ⁅x', y'⁆ := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_add]
    rw [heightPart_zero hθ, LieSubalgebra.mem_toSubmodule] at hx hx'
    rcases eq_or_ne n 0 with rfl | hn
    · rw [heightPart_zero hθ, LieSubalgebra.mem_toSubmodule] at hy hy'
      have hab : ∀ u v : H, ⁅(u : g), (v : g)⁆ = 0 := fun u v ↦ by
        rw [← LieSubalgebra.coe_bracket, trivial_lie_zero, ZeroMemClass.coe_zero]
      rw [show ⁅x, y⁆ = 0 from hab ⟨x, hx⟩ ⟨y, hy⟩, show ⁅x', y'⁆ = 0 from hab ⟨x', hx'⟩ ⟨y', hy'⟩]
      exact IsTriplePair.zero _
    · exact isTriplePair_zero_lie hθ he hEF hϑ hB hB_symm hB_inv hr₀ hn (h := ⟨x, hx⟩)
        (h' := ⟨x', hx'⟩) (h.2.2 rfl) hy hy' h'
  rcases eq_or_ne n 0 with rfl | hn
  · rw [add_zero, ← lie_skew x y, ← lie_skew x' y']
    rw [heightPart_zero hθ, LieSubalgebra.mem_toSubmodule] at hy hy'
    exact (isTriplePair_zero_lie hθ he hEF hϑ hB hB_symm hB_inv hr₀ hm (h := ⟨y, hy⟩)
      (h' := ⟨y', hy'⟩) (h'.2.2 rfl) hx hx' h).neg
  rcases lt_or_gt_of_ne hm with hm | hm <;> rcases lt_or_gt_of_ne hn with hn | hn
  · refine ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
    rw [tripleBackStep_lie hθ he hEF hϑ hB hB_symm hB_inv hm hn hx' hy', ← h.2.1 hm, ← h'.2.1 hn]
  · rw [h.2.1 hm, h'.1 hn, ← lie_skew (tripleBackStep T e ϑ m x') y,
      ← lie_skew x' (tripleStep T e ϑ n y), add_comm]
    exact (isTriplePair_mixed hθ he hEF hϑ hB hB_symm hB_inv hr₀ hn hm hy hx').neg
  · rw [h.1 hm, h'.2.1 hn]
    exact isTriplePair_mixed hθ he hEF hϑ hB hB_symm hB_inv hr₀ hm hn hx hy'
  · refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega), fun h0 ↦ absurd h0 (by omega)⟩
    rw [tripleStep_lie hθ he hEF hϑ hB_symm hB_inv hm hn hx hy, ← h.1 hm, ← h'.1 hn]

omit hr₀ in
/-- The value of the operator on the difference of a pair. -/
theorem IsTriplePair.operator_sub {n : ℤ} {x y : g} (h : IsTriplePair T e ϑ r₀ n x y) :
    tripleOperator T e ϑ r₀ n (x - y) = x := by
  have hN := tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv n
  have hM := tripleBackStep_pow_finrank hθ he hEF hϑ hB hB_symm hB_inv n
  unfold tripleOperator
  split_ifs with h1 h2
  · rw [h.1 h1, show x - tripleStep T e ϑ n x = (1 - tripleStep T e ϑ n) x from rfl,
      ← Module.End.mul_apply, geom_sum_mul_neg, pow_succ, hN, zero_mul, sub_zero,
      Module.End.one_apply]
  · rw [h.2.1 h2, show tripleBackStep T e ϑ n y - y = -((1 - tripleBackStep T e ϑ n) y) by
      simp, LinearMap.neg_apply, map_neg, neg_neg, ← Module.End.mul_apply]
    rw [show ∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ n ^ (k + 1) =
      tripleBackStep T e ϑ n * ∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ n ^ k by
        simp [Finset.mul_sum, pow_succ'], mul_assoc, geom_sum_mul_neg, hM, sub_zero, mul_one]
  · rw [LinearMap.sub_apply, Module.End.one_apply,
      show B.tensorOperator _ (x - y) = cartanOperator B r₀ (x - y) from rfl,
      h.2.2 (by omega)]
    abel

omit hr₀ in
/-- The values of the operator form a pair. -/
theorem isTriplePair_operator (n : ℤ) (x : g) :
    IsTriplePair T e ϑ r₀ n (tripleOperator T e ϑ r₀ n x) (tripleOperator T e ϑ r₀ n x - x) := by
  have hN := tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv n
  have hM := tripleBackStep_pow_finrank hθ he hEF hϑ hB hB_symm hB_inv n
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [tripleOperator, if_pos h1]
    refine sub_eq_iff_eq_add.mpr ?_
    rw [← Module.End.mul_apply, ← sub_eq_iff_eq_add', ← LinearMap.sub_apply, ← one_sub_mul,
      mul_neg_geom_sum, pow_succ, hN, zero_mul, sub_zero, Module.End.one_apply]
  · rw [tripleOperator, if_neg (by omega), if_pos h2, LinearMap.neg_apply]
    rw [show ∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ n ^ (k + 1) =
      tripleBackStep T e ϑ n * ∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ n ^ k by
        simp [Finset.mul_sum, pow_succ'], Module.End.mul_apply, ← neg_add', map_neg, neg_inj]
    refine congrArg _ ?_
    rw [← Module.End.mul_apply]
    have hgs := mul_neg_geom_sum (tripleBackStep T e ϑ n) (finrank ℂ g)
    rw [hM, sub_zero, sub_mul, one_mul, sub_eq_iff_eq_add'] at hgs
    conv_lhs => rw [hgs]
    rw [LinearMap.add_apply, Module.End.one_apply]
  · rw [tripleOperator, if_neg (by omega), if_neg (by omega), LinearMap.sub_apply,
      Module.End.one_apply, sub_sub_cancel]
    change cartanOperator B r₀ x = -(x - cartanOperator B r₀ x - x)
    abel

/-- The operators of a triple satisfy the equations. -/
theorem isLoopCayley_tripleOperator :
    IsLoopCayley B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
      (tripleOperator T e ϑ r₀) := by
  have hgr := isPeriodicGrading_heightPart hθ hB_inv (b := b) (B := B)
  have hback : ∀ (n : ℤ) (x : g),
      tripleBackStep T e ϑ n x ∈ heightPart b (extendedPeriod b θ) n := by
    intro n x
    rw [tripleBackStep, LinearMap.coe_sum, Finset.sum_apply]
    refine sum_mem fun β hβ ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨c, -, -, hsum, hls, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
    refine rootSpace_labelSum_le_heightPart hθ (c := -c) (by simp [hsum]) ?_
    rw [labelSum_neg, hls]
    exact mem_rootSpace_neg_normalised he β
  have hmem : ∀ {n : ℤ} {x : g}, x ∈ heightPart b (extendedPeriod b θ) n →
      tripleOperator T e ϑ r₀ n x ∈ heightPart b (extendedPeriod b θ) n := by
    intro n x hx
    unfold tripleOperator
    split_ifs with h1 h2
    · rw [LinearMap.sum_apply]
      refine sum_mem fun k _ ↦ ?_
      cases k with
      | zero => simpa using hx
      | succ k =>
        rw [pow_succ', Module.End.mul_apply]
        exact tripleStep_mem_heightPart hθ he hEF hϑ n _
    · rw [LinearMap.neg_apply, LinearMap.sum_apply]
      refine neg_mem (sum_mem fun k _ ↦ ?_)
      rw [pow_succ', Module.End.mul_apply]
      exact hback n _
    · obtain rfl : n = 0 := by omega
      rw [heightPart_zero hθ, LieSubalgebra.mem_toSubmodule] at hx ⊢
      exact sub_mem hx (cartanOperator_mem r₀ x)
  refine ⟨hgr, hmem, fun {m n x y} hx hy ↦ ?_, fun {n x y} hx hy ↦ ?_, ?_⟩
  · have h := ((isTriplePair_operator hθ he hEF hϑ hB hB_symm hB_inv m x).lie hθ he hEF hϑ hB
      hB_symm hB_inv hr₀ (hmem hx) (sub_mem (hmem hx) hx) (hmem hy) (sub_mem (hmem hy) hy)
      (isTriplePair_operator hθ he hEF hϑ hB hB_symm hB_inv n y)).operator_sub hθ he hEF hϑ hB
      hB_symm hB_inv
    conv_lhs => rw [← h]
    congr 1
    simp only [sub_lie, lie_sub]
    abel
  · have key : ∀ (n : ℤ) (x y : g), 0 < n →
        B (tripleOperator T e ϑ r₀ n x) y + B x (tripleOperator T e ϑ r₀ (-n) y) = B x y := by
      intro n x y hn
      simp only [tripleOperator, if_pos hn, if_neg (show ¬ 0 < -n by omega),
        if_pos (show -n < 0 by omega), LinearMap.neg_apply, LinearMap.sum_apply, map_sum, map_neg,
        form_tripleStep_pow T e ϑ hB_symm]
      rw [Finset.sum_range_succ', pow_zero, Module.End.one_apply]
      ring
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have h := key (-n) y x (by omega)
      rw [neg_neg] at h
      rw [hB_symm.eq (tripleOperator T e ϑ r₀ n x), hB_symm.eq x, hB_symm.eq x, add_comm]
      exact h
    · rw [neg_zero] at hy ⊢
      rw [heightPart_zero hθ, LieSubalgebra.mem_toSubmodule] at hx hy
      have h := cartanOperator_add_transpose (bijective_restrict_cartan hB hB_inv) hB_symm hr₀ hx hy
      simp only [tripleOperator, lt_irrefl, if_false, LinearMap.sub_apply, Module.End.one_apply,
        map_sub, LinearMap.sub_apply]
      simp only [cartanOperator] at h
      linear_combination -h
    · exact key n x y hn
  · refine ⟨extendedPeriod b θ, fun n x _ ↦ ?_⟩
    have hempty : ∀ k : ℤ, (extendedPeriod b θ : ℤ) < k → sourceRootsOfDegree T k = ∅ :=
      fun k hk ↦ Finset.eq_empty_of_forall_notMem fun β hβ ↦ by
        obtain ⟨-, -, -, -, -, -, hlt⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
        omega
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · rw [tripleOperator, if_pos (by omega), tripleStep_eq_zero hθ (hempty n hn),
        Finset.sum_range_succ',
        pow_zero]
      simp
    · rw [tripleOperator, if_neg (by omega), if_pos (by omega)]
      have hzero : tripleBackStep T e ϑ n = 0 := by
        rw [tripleBackStep, hempty (-n) (by omega), Finset.sum_empty]
      simp [hzero]

end LieAlgebra.BelavinDrinfeld

end

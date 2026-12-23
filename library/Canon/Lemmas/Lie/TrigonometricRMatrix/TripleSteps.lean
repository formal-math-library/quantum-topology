import Canon.Lemmas.Lie.TrigonometricRMatrix.HeightGrading
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCoefficients
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The steps of a triple on weight spaces

On the weight space of coefficients of positive sum that are supported on the first set of labels
the step is the isomorphism, and it kills the other weight spaces of its degree. The back step is
its transpose and is the inverse isomorphism on the weight spaces of the second set. Long iterates
vanish.

## Main results

* `LieAlgebra.BelavinDrinfeld.form_tripleStep`: the transpose.
* `LieAlgebra.BelavinDrinfeld.tripleStep_apply_sourced`, `tripleStep_apply_of_ne_zero`: the step.
* `LieAlgebra.BelavinDrinfeld.tripleStep_pow_apply`, `tripleStep_pow_apply_eq_zero`: the iterates.
* `LieAlgebra.BelavinDrinfeld.tripleBackStep_apply_targeted`: the back step.
* `LieAlgebra.BelavinDrinfeld.tripleStep_pow_finrank`: the bound on the iterates.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

theorem labelSum_pushCoeff (c : Option b.support → ℤ) :
    labelSum b θ (T.pushCoeff c) =
      ∑ γ : T.source, c γ • extendedSimpleRoot b θ hθ (T.map γ) :=
  T.sum_pushCoeff c _

/-- The step moves a form to its transpose. -/
theorem form_tripleStep (hB_symm : B.IsSymm) (n : ℤ) (x y : g) :
    B (tripleStep T e ϑ n x) y = B x (tripleBackStep T e ϑ (-n) y) := by
  simp only [tripleStep, tripleBackStep, neg_neg, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_smulRight, map_sum, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [smul_eq_mul, hB_symm.eq x (e (-(rootSystem H).root β))]
  ring

theorem form_tripleStep_pow (hB_symm : B.IsSymm) (n : ℤ) (k : ℕ) (x y : g) :
    B ((tripleStep T e ϑ n ^ k) x) y = B x ((tripleBackStep T e ϑ (-n) ^ k) y) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      form_tripleStep T e ϑ hB_symm, ih]

variable {T e ϑ} {E F : Option b.support → g}
  (hθ)
include hθ

/-- Coefficients of positive sum on one of the sets of labels give a root. -/
theorem exists_root_of_labelSum {s : Finset (Option b.support)} (hs : ∃ o, o ∉ s)
    {c : Option b.support → ℤ} (hc : ∀ o ∉ s, c o = 0) (hn : ∑ o, c o ≠ 0) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) :
    ∃ β : H.root, labelSum b θ c = (rootSystem H).root β ∧ x ∈ rootSpace H β.1 := by
  have h0 : labelSum b θ c ≠ 0 := by
    intro h
    obtain ⟨a, ha, -, hca⟩ := exists_eq_mul_of_labelSum_eq_zero hθ h
    obtain ⟨o, ho⟩ := hs
    have hz : c none = 0 :=
      (mul_eq_zero.mp ((hca o).symm.trans (hc o ho))).resolve_right (by have := ha o; omega)
    exact hn (Finset.sum_eq_zero fun o _ ↦ by rw [hca o, hz, zero_mul])
  let χ : Weight ℂ H g := ⟨_, fun hb ↦ hx0 (by rwa [rootSpace, hb, LieSubmodule.mem_bot] at hx)⟩
  have hχ : χ.IsNonZero := fun e ↦ h0 (DFunLike.coe_injective e)
  exact ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, DFunLike.coe_injective rfl, hx⟩

/-- The degree of a root of a proper set of labels is below the period. -/
theorem sum_lt_period {s : Finset (Option b.support)} (hs : ∃ o, o ∉ s)
    {c : Option b.support → ℤ} (hc : ∀ o ∉ s, c o = 0) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) :
    ∑ o, c o < extendedPeriod b θ := by
  have ha0 : labelSum b θ (fun o ↦ o.elim 1 (rootCoef b θ)) = 0 := by
    rw [labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
    simp
  obtain ⟨a, ha, hsum, hca⟩ := exists_eq_mul_of_labelSum_eq_zero hθ ha0
  set c₀ : Option b.support → ℤ := fun o ↦ o.elim 1 (rootCoef b θ) with hc₀
  have hc₀' : ∀ o, c₀ o = a o := fun o ↦ by simpa using hca o
  have hsum₀ : ∑ o, c₀ o = extendedPeriod b θ := by
    rw [extendedPeriod_cast hθ, ← hsum]
    exact Finset.sum_congr rfl fun o _ ↦ hc₀' o
  have hd : x ∈ rootSpace H (labelSum b θ (c + -c₀) : H → ℂ) := by
    rwa [labelSum_add, labelSum_neg, ha0, neg_zero, add_zero]
  obtain ⟨o, ho⟩ := hs
  have hneg : (c + -c₀) o < 0 := by
    simp only [Pi.add_apply, Pi.neg_apply, hc o ho, hc₀']
    have := ha o
    omega
  rcases labelCoeff_sign hθ hd hx0 with h | h
  · exact absurd (h o) (not_le.mpr hneg)
  have hlt : ∑ p, (c + -c₀) p < 0 :=
    Finset.sum_neg' (fun p _ ↦ h p) ⟨o, Finset.mem_univ o, hneg⟩
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    hsum₀] at hlt
  omega

/-- The coefficients of the roots of `Δ₁` of a degree. -/
theorem exists_coeff_of_mem_sourceRootsOfDegree {n : ℤ} {β : H.root}
    (hβ : β ∈ sourceRootsOfDegree T n) :
    ∃ c : Option b.support → ℤ, (∀ o, 0 ≤ c o) ∧ (∀ o ∉ T.source, c o = 0) ∧ ∑ o, c o = n ∧
      labelSum b θ c = (rootSystem H).root β ∧ 0 < n ∧ n < extendedPeriod b θ := by
  classical
  obtain ⟨-, c, hc, hn⟩ := Finset.mem_filter.mp hβ
  obtain ⟨c', hc'⟩ : ∃ c' : Option b.support → ℤ, c' = fun o ↦
      if h : o ∈ T.source then (c ⟨o, h⟩ : ℤ) else 0 := ⟨_, rfl⟩
  have h1 : ∀ o, 0 ≤ c' o := fun o ↦ by rw [hc']; dsimp only; split <;> simp
  have h2 : ∀ o ∉ T.source, c' o = 0 := fun o ho ↦ by rw [hc']; exact dif_neg ho
  have h3 : ∀ γ : T.source, c' γ = c γ := fun γ ↦ by simp [hc']
  have hsum : ∑ o, c' o = n := by
    rw [hn]
    simpa [h3] using T.sum_source h2 fun _ ↦ (1 : ℤ)
  have hls : labelSum b θ c' = (rootSystem H).root β := by
    rw [hc, labelSum_def (hθ := hθ), T.sum_source h2]
    simp [h3]
  obtain ⟨z, hz, hz0⟩ := β.1.exists_ne_zero
  have hzc : z ∈ rootSpace H (labelSum b θ c' : H → ℂ) := by rw [hls]; exact hz
  refine ⟨c', h1, h2, hsum, hls, ?_,
    hsum ▸ sum_lt_period hθ T.exists_notMem_source h2 hzc hz0⟩
  rw [← hsum]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun o _ ↦ h1 o) fun h0 ↦ (rootSystem H).ne_zero β ?_
  rw [← hls, labelSum_def (hθ := hθ)]
  exact Finset.sum_eq_zero fun o _ ↦ by
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun o _ ↦ h1 o).mp h0.symm o (Finset.mem_univ o),
      zero_smul]

variable (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
  (hB_inv : B.lieInvariant g)

omit hθ in
include he in
theorem mem_rootSpace_neg_normalised (β : H.root) :
    e (-(rootSystem H).root β) ∈ rootSpace H (-(β.1 : H → ℂ)) := by
  have h := (he ((rootSystem H).reflectionPerm β β)).1
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self] at h
  exact h

include hEF hϑ in
/-- On coefficients supported on the first set the isomorphism moves the weight spaces. -/
theorem map_mem_of_sourced {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0)
    (hn : 0 < ∑ o, c o) {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    ∃ h : x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
      (ϑ ⟨x, h⟩ : g) ∈ rootSpace H (labelSum b θ (T.pushCoeff c) : H → ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨zero_mem _, ?_⟩
    rw [show (⟨0, zero_mem _⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0 from rfl,
      map_zero]
    exact zero_mem _
  obtain ⟨β, hβ, hxβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_source hc hn.ne' hx hx0
  have hnn : ∀ γ : T.source, ((c γ).toNat : ℤ) = c γ := fun γ ↦
    Int.toNat_of_nonneg (labelCoeff_nonneg hθ hx hx0 hn γ)
  obtain ⟨h, hmap⟩ := IsTripleIsomorphism.map_rootSpace hEF hϑ β (fun γ ↦ (c γ).toNat) (by
    rw [← hβ, labelSum_def (hθ := hθ), T.sum_source hc]
    simp [← natCast_zsmul, hnn]) hxβ
  refine ⟨h, ?_⟩
  rw [labelSum_pushCoeff]
  simpa [← natCast_zsmul, hnn] using hmap

include he hEF hϑ hB_symm hB_inv in
/-- The step on coefficients of positive sum on the first set is the isomorphism. -/
theorem tripleStep_apply_sourced {c : Option b.support → ℤ} {n : ℤ}
    (hc : ∀ o ∉ T.source, c o = 0) (hsum : ∑ o, c o = n) (hn : 0 < n) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    ∃ h : x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source,
      tripleStep T e ϑ n x = (ϑ ⟨x, h⟩ : g) ∧
      tripleStep T e ϑ n x ∈ rootSpace H (labelSum b θ (T.pushCoeff c) : H → ℂ) := by
  classical
  subst hsum
  obtain ⟨h, hmap⟩ := map_mem_of_sourced hθ hEF hϑ hc hn hx
  suffices tripleStep T e ϑ (∑ o, c o) x = (ϑ ⟨x, h⟩ : g) from ⟨h, this, this ▸ hmap⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero, show (⟨0, h⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0 from rfl,
      map_zero, ZeroMemClass.coe_zero]
  obtain ⟨β, hβ, hxβ⟩ := exists_root_of_labelSum hθ T.exists_notMem_source hc hn.ne' hx hx0
  have hβmem : β ∈ sourceRootsOfDegree T (∑ o, c o) := by
    have hnn : ∀ γ : T.source, ((c γ).toNat : ℤ) = c γ := fun γ ↦
      Int.toNat_of_nonneg (labelCoeff_nonneg hθ hx hx0 hn γ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun γ ↦ (c γ).toNat, ?_, ?_⟩
    · rw [← hβ, labelSum_def (hθ := hθ), T.sum_source hc]
      simp [← natCast_zsmul, hnn]
    · simpa [hnn] using T.sum_source hc fun _ ↦ (1 : ℤ)
  obtain ⟨he1, he2⟩ := he β
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) he1
    (fun h0 ↦ by rw [h0, map_zero, LinearMap.zero_apply] at he2; exact zero_ne_one he2) hxβ
  have ha : a ≠ 0 := fun h0 ↦ hx0 (by rw [h0, zero_smul])
  have heS : e ((rootSystem H).root β) ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source := by
    simpa [smul_smul, inv_mul_cancel₀ ha] using
      (rootSubalgebra (extendedSimpleRoot b θ hθ) T.source).smul_mem a⁻¹ h
  rw [tripleStep, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_eq_single β]
  · rw [LinearMap.smulRight_apply, map_smul, hB_symm.eq, he2, smul_eq_mul, mul_one,
      show iterateOn ϑ 1 (e ((rootSystem H).root β)) = (ϑ ⟨_, heS⟩ : g) from dif_pos heS,
      show (⟨a • e ((rootSystem H).root β), h⟩ :
        rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = a • ⟨_, heS⟩ from rfl, map_smul,
      SetLike.val_smul]
  · intro β' _ hne
    rw [LinearMap.smulRight_apply, map_smul, form_eq_zero_of_add_ne_zero hB_inv
      (mem_rootSpace_neg_normalised he β') he1 fun h0 ↦ hne ?_, smul_zero, zero_smul]
    refine (rootSystem H).root.injective (DFunLike.coe_injective ?_)
    funext t
    have ht := congrFun h0 t
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_eq_sub, sub_eq_zero] at ht
    exact ht.symm
  · exact fun h' ↦ absurd hβmem h'

include he hB_inv in
/-- The step kills weight spaces of its degree with a coefficient outside the first set. -/
theorem tripleStep_apply_of_ne_zero {c : Option b.support → ℤ} {n : ℤ} (hsum : ∑ o, c o = n)
    {o : Option b.support} (ho : o ∉ T.source) (hco : c o ≠ 0) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) : tripleStep T e ϑ n x = 0 := by
  rw [tripleStep, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun β hβ ↦ ?_
  obtain ⟨c', -, hc', hsum', hls, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  rw [LinearMap.smulRight_apply, form_eq_zero_of_add_ne_zero hB_inv
    (mem_rootSpace_neg_normalised he β) hx fun h0 ↦ hco ?_, zero_smul]
  rw [show c = c' from labelCoeff_unique hθ (hls ▸ DFunLike.coe_injective (funext fun t ↦ by
    have ht := congrFun h0 t
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, neg_add_eq_sub, sub_eq_zero] at ht
    exact ht)) (hsum.trans hsum'.symm)]
  exact hc' o ho

include he hEF hϑ hB_symm hB_inv in
/-- The iterates along coefficients that stay on the first set. -/
theorem tripleStep_pow_apply {k : ℕ} {c : Option b.support → ℤ} {n : ℤ}
    (hc : ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) (hsum : ∑ o, c o = n) (hn : 0 < n)
    {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    (tripleStep T e ϑ n ^ k) x = iterateOn ϑ k x ∧
      (tripleStep T e ϑ n ^ k) x ∈ rootSpace H (labelSum b θ (T.pushCoeff^[k] c) : H → ℂ) := by
  induction k generalizing c x with
  | zero => exact ⟨rfl, hx⟩
  | succ k ih =>
    have hc0 : ∀ o ∉ T.source, c o = 0 := hc 0 (Nat.succ_pos k)
    obtain ⟨h, hstep, hmem⟩ :=
      tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hc0 hsum hn hx
    obtain ⟨h1, h2⟩ := ih (c := T.pushCoeff c) (x := tripleStep T e ϑ n x)
      (fun i hi ↦ hc (i + 1) (by omega)) ((T.sum_pushCoeff_eq hc0).trans hsum) hmem
    rw [pow_succ, Module.End.mul_apply, Function.iterate_succ_apply]
    refine ⟨h1.trans ?_, h2⟩
    rw [hstep]
    simp only [iterateOn, Function.iterate_succ_apply, dif_pos h]

include he hEF hϑ hB_symm hB_inv in
/-- The iterates vanish once the coefficients leave the first set. -/
theorem tripleStep_pow_apply_eq_zero {k : ℕ} {c : Option b.support → ℤ} {n : ℤ}
    (hc : ¬ ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) (hsum : ∑ o, c o = n)
    (hn : 0 < n) {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    (tripleStep T e ϑ n ^ k) x = 0 := by
  induction k generalizing c x with
  | zero => exact absurd (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) hc
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    by_cases hc0 : ∀ o ∉ T.source, c o = 0
    · obtain ⟨-, -, hmem⟩ := tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hc0 hsum hn hx
      refine ih (fun h ↦ hc ?_) ((T.sum_pushCoeff_eq hc0).trans hsum) hmem
      rintro (_ | i) hi
      · exact hc0
      · exact h i (by omega)
    · push Not at hc0
      obtain ⟨o, ho, hco⟩ := hc0
      rw [tripleStep_apply_of_ne_zero hθ he hB_inv hsum ho hco hx, map_zero]

include he hEF hϑ in
theorem tripleStep_mem_heightPart (n : ℤ) (x : g) :
    tripleStep T e ϑ n x ∈ heightPart b (extendedPeriod b θ) n := by
  rw [tripleStep, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun β hβ ↦ Submodule.smul_mem _ _ ?_
  obtain ⟨c, -, hc, hsum, hls, hn, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  obtain ⟨h, hm⟩ := map_mem_of_sourced hθ hEF hϑ hc (hsum ▸ hn)
    (x := e ((rootSystem H).root β)) (by rw [hls]; exact (he β).1)
  rw [show iterateOn ϑ 1 (e ((rootSystem H).root β)) = (ϑ ⟨_, h⟩ : g) from dif_pos h]
  exact rootSpace_labelSum_le_heightPart hθ ((T.sum_pushCoeff_eq hc).trans hsum) hm

theorem tripleStep_eq_zero {n : ℤ} (h : sourceRootsOfDegree T n = ∅) :
    tripleStep T e ϑ n = 0 := by
  rw [tripleStep, h, Finset.sum_empty]

include he hEF hϑ hB_symm hB_inv in
/-- The step is nilpotent. -/
theorem isNilpotent_tripleStep (n : ℤ) : _root_.IsNilpotent (tripleStep T e ϑ n) := by
  by_cases hn : 0 < n
  swap
  · refine ⟨1, ?_⟩
    rw [pow_one]
    refine tripleStep_eq_zero hθ (Finset.eq_empty_of_forall_notMem fun β hβ ↦ hn ?_)
    obtain ⟨-, -, -, -, -, h, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
    exact h
  obtain ⟨M, hM⟩ := T.exists_push_bound
  refine ⟨M + 1, LinearMap.ext fun x ↦ ?_⟩
  rw [pow_succ, Module.End.mul_apply, LinearMap.zero_apply]
  refine heightPart_induction hθ (p := fun z ↦ (tripleStep T e ϑ n ^ M) z = 0) (map_zero _)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun c z hsum hz ↦ ?_)
    (tripleStep_mem_heightPart hθ he hEF hϑ n x)
  by_cases hall : ∀ i < M, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0
  · by_contra hne
    have hsum' : ∀ i ≤ M, ∑ o, (T.pushCoeff^[i] c) o = n := by
      intro i
      induction i with
      | zero => exact fun _ ↦ hsum
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', T.sum_pushCoeff_eq (hall i hi), ih (by omega)]
    have h0 := hsum' M le_rfl
    rw [hM c hall] at h0
    simp only [Pi.zero_apply, Finset.sum_const_zero] at h0
    omega
  · exact tripleStep_pow_apply_eq_zero hθ he hEF hϑ hB_symm hB_inv hall hsum hn hz

include he hEF hϑ hB_symm hB_inv in
theorem tripleStep_pow_finrank (n : ℤ) : tripleStep T e ϑ n ^ finrank ℂ g = 0 := by
  obtain ⟨k, hk⟩ := isNilpotent_tripleStep hθ he hEF hϑ hB_symm hB_inv n
  exact LinearMap.ext fun x ↦ LinearMap.mem_ker.mp
    (Module.End.ker_pow_le_ker_pow_finrank _ k (by rw [hk, LinearMap.ker_zero]; trivial))

include he hEF hϑ hB hB_symm hB_inv in
theorem tripleBackStep_pow_finrank (n : ℤ) : tripleBackStep T e ϑ n ^ finrank ℂ g = 0 := by
  refine LinearMap.ext fun y ↦ hB.2 _ fun x ↦ ?_
  rw [show n = - -n by rw [neg_neg], ← form_tripleStep_pow T e ϑ hB_symm,
    tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

end LieAlgebra.BelavinDrinfeld

end

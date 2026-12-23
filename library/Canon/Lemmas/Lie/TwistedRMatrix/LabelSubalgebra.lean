import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalCoefficients

/-!
# The subalgebras of proper sets of labels

Let `S` be a proper subset of the weights of degree one of a principal grading. The subalgebra that
their weight spaces generate is orthogonal to the torus, and it contains a vector of a weight in a
positive degree below the period exactly when the coefficients of the weight vanish outside `S`.

## Main results

* `LieAlgebra.IsPrincipalGrading.killingForm_labelSpan`: the subalgebra is orthogonal to the torus.
* `LieAlgebra.IsPrincipalGrading.mem_labelSpan_iff`: its weight vectors.
* `LieAlgebra.IsPrincipalGrading.coeff_pos_of_le`: the coefficients in degrees above the period.
-/

noncomputable section

open Module

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {s t f x y z : L} {k m n : ℤ} {γ : ι → L} {S : Set ι} {l : ι}

namespace IsPrincipalGrading

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]
  (hV : IsPrincipalGrading N V h) (hγ : IsPrincipalLabelling V h γ)
include hV hγ

/-- Weight vectors of degree minus one commute with the subalgebra of the other labels. -/
theorem lie_eq_zero_of_mem_labelSpan (hl : l ∉ S) (hf : f ∈ loopWeight V h (-γ l) (-1))
    (hz : z ∈ labelSpan V h γ S) : ⁅f, z⁆ = 0 := by
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem e he =>
    obtain ⟨i, hi, he⟩ := he
    exact hV.lie_eq_zero_of_ne (hγ.isLoopWeight l).1 (hγ.isLoopWeight i).1
      (fun e ↦ hl (hγ.injective e ▸ hi)) hf he
  | zero => simp
  | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
  | smul c u _ hu => rw [lie_smul, hu, smul_zero]
  | lie u v _ _ hu hv => rw [leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero]

/-- Weight vectors of degree minus one are orthogonal to the subalgebra of the other labels. -/
theorem killingForm_eq_zero_of_notMem (hl : l ∉ S) (hf : f ∈ loopWeight V h (-γ l) (-1))
    (hz : z ∈ labelSpan V h γ S) : killingForm K L f z = 0 := by
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem e he =>
    obtain ⟨i, hi, he⟩ := he
    refine hV.killingForm_eq_zero_of_add_ne_zero (neg_mem (hγ.isLoopWeight l).1)
      (hγ.isLoopWeight i).1 hf he fun h0 ↦ hl ?_
    rwa [hγ.injective (neg_add_eq_zero.1 h0)]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | smul c u _ hu => rw [map_smul, hu, smul_zero]
  | lie u v hu _ _ _ =>
    rw [← LieModule.traceForm_apply_lie_apply, hV.lie_eq_zero_of_mem_labelSpan hγ hl hf hu,
      map_zero, LinearMap.zero_apply]

/-- The subalgebra of some labels has no vectors of the weights of the others in degree one. -/
theorem eq_zero_of_mem_labelSpan (hl : l ∉ S) (hx : x ∈ labelSpan V h γ S)
    (hxl : x ∈ loopWeight V h (γ l) 1) : x = 0 := by
  by_contra hx0
  have hγl := hγ.isLoopWeight l
  obtain ⟨f, hf, hsl⟩ := hV.exists_isSl2Triple hγl (hV.ne_zero_of_isLoopWeight_one hγl) hxl hx0
  refine hsl.h_ne_zero ?_
  rw [← hsl.lie_e_f, ← lie_skew, hV.lie_eq_zero_of_mem_labelSpan hγ hl hf hx, neg_zero]

variable [Fintype ι]

omit [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K] hγ in
/-- The subalgebra of some labels is the sum of its weight vectors whose coefficients vanish
outside. -/
theorem labelSpan_le_iSup : (labelSpan V h γ S).toSubmodule ≤
    ⨆ c : {c : ι → ℕ // c ≠ 0 ∧ ∀ i ∉ S, c i = 0}, loopWeight V h (∑ i, c.1 i • γ i)
      ((∑ i, c.1 i : ℕ) : ℤ) ⊓ (labelSpan V h γ S).toSubmodule := by
  classical
  intro z hz
  induction hz using LieSubalgebra.lieSpan_induction with
  | mem e he =>
    obtain ⟨i, hi, he⟩ := he
    refine Submodule.mem_iSup_of_mem ⟨Pi.single i 1, by simp, fun j hj ↦ Pi.single_eq_of_ne
      (by rintro rfl; exact hj hi) _⟩ ⟨?_, mem_labelSpan hi he⟩
    simpa [sum_single_smul] using he
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul c u _ hu => exact Submodule.smul_mem _ c hu
  | lie u v hu' hv' hu hv =>
    clear hu' hv'
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact add_mem ha hb
    | mem c u hu =>
      induction hv using Submodule.iSup_induction' with
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
      | mem d v hv =>
        refine Submodule.mem_iSup_of_mem ⟨c.1 + d.1, fun e ↦ c.2.1 (funext fun i ↦ ?_),
          fun i hi ↦ ?_⟩ ⟨?_, LieSubalgebra.lie_mem _ hu.2 hv.2⟩
        · have := congrFun e i
          simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
          omega
        · rw [Pi.add_apply, c.2.2 i hi, d.2.2 i hi]
        · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Nat.cast_add]
          exact hV.lie_mem_loopWeight hu.1 hv.1

/-- A combination with a vanishing coefficient is not zero. -/
theorem sum_smul_ne_zero {c : ι → ℕ} (hc : c ≠ 0) (hl : c l = 0) : ∑ i, c i • γ i ≠ 0 := fun h0 ↦ by
  have hrel : ∑ i, ((c i : ℚ) : K) • γ i = 0 := by
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Rat.cast_natCast, Nat.cast_smul_eq_nsmul]
  rcases (hV.isObtuseFamily hγ).forall_pos_of_nonneg (fun i ↦ Nat.cast_nonneg _) hrel with h1 | h1
  · exact absurd (h1 l) (by rw [hl]; simp)
  · exact hc (funext fun i ↦ by exact_mod_cast h1 i)

/-- The subalgebra of a proper set of labels is orthogonal to the torus. -/
theorem killingForm_labelSpan (hl : l ∉ S) (hx : x ∈ labelSpan V h γ S) (hy : y ∈ h) :
    killingForm K L x y = 0 := by
  have hx' := hV.labelSpan_le_iSup hx
  clear hx
  induction hx' using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
  | mem c u hu =>
    refine hV.killingForm_eq_zero_of_add_ne_zero
      (sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _) (zero_mem h) hu.1
      (hV.mem_loopWeight_zero.2 hy) ?_
    rw [add_zero]
    exact hV.sum_smul_ne_zero hγ c.2.1 (c.2.2 l hl)

/-- The subalgebra of a proper set of labels is isotropic. -/
theorem killingForm_labelSpan_labelSpan (hl : l ∉ S) (hx : x ∈ labelSpan V h γ S)
    (hy : y ∈ labelSpan V h γ S) : killingForm K L x y = 0 := by
  have hch : ∀ c : ι → ℕ, ∑ i, c i • γ i ∈ h := fun c ↦
    sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _
  have hy' := hV.labelSpan_le_iSup hy
  clear hy
  induction hy' using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
  | mem d v hv =>
    by_contra hne
    obtain ⟨c, hc, -⟩ := hV.exists_mem_of_killingForm_ne_zero
      (n := -((∑ i, d.1 i : ℕ) : ℤ)) (fun c : {c : ι → ℕ // c ≠ 0 ∧ ∀ i ∉ S, c i = 0} ↦ hch c.1)
      (fun _ ↦ inf_le_left) (hV.labelSpan_le_iSup hx) (neg_mem (hch d.1)) (by simpa using hv.1) hne
    refine hV.sum_smul_ne_zero hγ (c := c.1 + d.1) (l := l)
      (fun e ↦ c.2.1 (funext fun i ↦ ?_)) ?_ ?_
    · have := congrFun e i
      simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      omega
    · rw [Pi.add_apply, c.2.2 l hl, d.2.2 l hl]
    · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hc, neg_add_cancel]

/-- The subalgebra of a proper set of labels has no vector of weight zero. -/
theorem ne_zero_of_mem_labelSpan (hl : l ∉ S) (hx : x ∈ labelSpan V h γ S) (ht : t ∈ h)
    (hxt : x ∈ loopWeight V h t k) (hx0 : x ≠ 0) : t ≠ 0 := by
  obtain ⟨w, hw, hxw⟩ := hV.exists_killingForm_ne_zero ht hxt hx0
  obtain ⟨c, hc, -⟩ := hV.exists_mem_of_killingForm_ne_zero
    (fun c : {c : ι → ℕ // c ≠ 0 ∧ ∀ i ∉ S, c i = 0} ↦
      sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _) (fun _ ↦ inf_le_left)
    (hV.labelSpan_le_iSup hx) ht hw hxw
  rw [← hc]
  exact hV.sum_smul_ne_zero hγ c.2.1 (c.2.2 l hl)

/-- A weight space that meets the subalgebra of a proper set of labels lies in it. -/
theorem loopWeight_le_labelSpan (hl : l ∉ S) (hx : x ∈ labelSpan V h γ S) (ht : t ∈ h)
    (hxt : x ∈ loopWeight V h t k) (hx0 : x ≠ 0) :
    loopWeight V h t k ≤ (labelSpan V h γ S).toSubmodule := fun y hy ↦ by
  obtain ⟨c, rfl⟩ :=
    hV.exists_eq_smul ht (hV.ne_zero_of_mem_labelSpan hγ hl hx ht hxt hx0) hxt hx0 hy
  exact LieSubalgebra.smul_mem _ c hx

/-- From the period on all coefficients of a weight are positive. -/
theorem coeff_pos_of_le {c : ι → ℕ} (hz : z ∈ loopWeight V h (∑ i, c i • γ i) ((∑ i, c i : ℕ) : ℤ))
    (hz0 : z ≠ 0) (hN : N ≤ ∑ i, c i) (i : ι) : 0 < c i := by
  have hch : ∑ i, c i • γ i ∈ h := sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _
  have hz' : z ∈ loopWeight V h (∑ i, c i • γ i) ((∑ i, c i : ℕ) - N : ℤ) := by
    rwa [hV.loopWeight_eq_of_dvd (n := ((∑ i, c i : ℕ) : ℤ)) (by simp)]
  rcases hN.eq_or_lt with heq | hlt
  · rw [← heq, sub_self] at hz'
    have h0 := hV.eq_of_mem_loopWeight hch (zero_mem h) hz'
      (hV.mem_loopWeight_zero.2 (hV.mem_of_zero z hz'.1)) hz0
    have hN0 := hV.grading.ne_zero
    simpa using hV.lt_of_sum_lt hγ (c := c) (c' := 0) (by simpa using h0) (by simp; omega) i
  · obtain ⟨d, hd, hdt, -⟩ := hV.exists_coeff hγ hch hz' hz0 (by omega)
    exact (Nat.zero_le _).trans_lt (hV.lt_of_sum_lt hγ hdt.symm (by
      have := hV.grading.ne_zero
      omega) i)

/-- The weight vectors of positive degree below the period in the subalgebra of a proper set of
labels are those whose coefficients vanish outside the set. -/
theorem mem_labelSpan_iff {c : ι → ℕ} (hl : l ∉ S)
    (hz : z ∈ loopWeight V h (∑ i, c i • γ i) ((∑ i, c i : ℕ) : ℤ)) (hz0 : z ≠ 0) (hc : c ≠ 0)
    (hN : ∑ i, c i < N) : z ∈ labelSpan V h γ S ↔ ∀ i ∉ S, c i = 0 := by
  have hch : ∀ c : ι → ℕ, ∑ i, c i • γ i ∈ h := fun c ↦
    sum_mem fun i _ ↦ nsmul_mem (hγ.isLoopWeight i).1 _
  have hpos : ∀ {c : ι → ℕ}, c ≠ 0 → 0 < ∑ i, c i := fun {c} hc ↦ by
    rw [Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
    exact fun h0 ↦ hc (funext fun i ↦ h0 i (Finset.mem_univ i))
  constructor
  · intro hzS
    obtain ⟨w, hw, hzw⟩ := hV.exists_killingForm_ne_zero (hch c) hz hz0
    obtain ⟨⟨d, hd0, hdS⟩, hsum, hd, u, hu, huw⟩ := hV.exists_mem_of_killingForm_ne_zero
      (fun d : {c : ι → ℕ // c ≠ 0 ∧ ∀ i ∉ S, c i = 0} ↦ hch d.1) (fun _ ↦ inf_le_left)
      (hV.labelSpan_le_iSup hzS) (hch c) hw hzw
    simp only at hsum hd hu
    have hdN : ∑ i, d i < N := by
      by_contra! hle
      exact (hV.coeff_pos_of_le hγ hu.1 (fun e ↦ huw (by simp [e])) hle l).ne' (hdS l hl)
    have hdeg : ∑ i, d i = ∑ i, c i := by
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
      omega
    rw [← hV.coeff_unique hγ hsum hdeg]
    exact hdS
  · intro hcS
    obtain ⟨d, hd, hdt, hzd⟩ := hV.exists_coeff hγ (hch c) hz hz0 (by exact_mod_cast hpos hc)
    rw [hV.coeff_unique hγ hdt (by exact_mod_cast hd)] at hzd
    exact labelSpan_mono (fun i (hi : c i ≠ 0) ↦ by_contra fun hiS ↦ hi (hcS i hiS)) hzd

/-- The factors of a nonzero bracket of degree below the period lie in the subalgebra of a proper
set of labels when the bracket does. -/
theorem mem_labelSpan_of_lie (hl : l ∉ S) (hs : s ∈ h) (ht : t ∈ h) (hx : x ∈ loopWeight V h s m)
    (hy : y ∈ loopWeight V h t n) (hm : 0 < m) (hn : 0 < n) (hmn : m + n < N) (h0 : ⁅x, y⁆ ≠ 0)
    (hxy : ⁅x, y⁆ ∈ labelSpan V h γ S) : x ∈ labelSpan V h γ S ∧ y ∈ labelSpan V h γ S := by
  obtain ⟨c, rfl, rfl, hxc⟩ := hV.exists_coeff hγ hs hx (by rintro rfl; simp at h0) hm
  obtain ⟨d, rfl, rfl, hyd⟩ := hV.exists_coeff hγ ht hy (by rintro rfl; simp at h0) hn
  have hcd := (hV.mem_labelSpan_iff hγ (c := c + d) hl (by
    simpa [add_smul, Finset.sum_add_distrib] using hV.lie_mem_loopWeight hx hy) h0 (fun e ↦ by
      have h1 : c = 0 := funext fun i ↦ by
        have := congrFun e i
        simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
        omega
      simp [h1] at hm) (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega)).1 hxy
  exact ⟨labelSpan_mono (fun i (hi : c i ≠ 0) ↦ by_contra fun hiS ↦ hi (by
      have := hcd i hiS
      simp only [Pi.add_apply] at this
      omega)) hxc,
    labelSpan_mono (fun i (hi : d i ≠ 0) ↦ by_contra fun hiS ↦ hi (by
      have := hcd i hiS
      simp only [Pi.add_apply] at this
      omega)) hyd⟩

/-- A weight vector of degree below the period lies in the subalgebra of a proper set of labels when
a nonzero bracket with a vector of degree minus one of one of the labels does. -/
theorem mem_labelSpan_of_lie_neg {j : ι} (hl : l ∉ S) (hj : j ∈ S)
    (hf : f ∈ loopWeight V h (-γ j) (-1)) (ht : t ∈ h) (hz : z ∈ loopWeight V h t n) (hn : 1 < n)
    (hnN : n < N) (h0 : ⁅f, z⁆ ≠ 0) (hfz : ⁅f, z⁆ ∈ labelSpan V h γ S) : z ∈ labelSpan V h γ S := by
  classical
  have hz0 : z ≠ 0 := by rintro rfl; simp at h0
  have hm := hV.lie_mem_loopWeight hf hz
  obtain ⟨c, hc, hct, -⟩ := hV.exists_coeff hγ (add_mem (neg_mem (hγ.isLoopWeight j).1) ht) hm h0
    (by omega)
  have hcS := (hV.mem_labelSpan_iff hγ (c := c) hl (by rwa [hc, hct]) h0
    (by rintro rfl; simp at hc; omega) (by omega)).1 hfz
  refine (hV.mem_labelSpan_iff hγ (c := c + Pi.single j 1) hl ?_ hz0
    (fun e ↦ ?_) ?_).2 fun i hi ↦ ?_
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_single_smul, hct,
      Finset.sum_pi_single', Finset.mem_univ, if_true, Nat.cast_add, hc]
    simpa using hz
  · simpa using congrFun e j
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    omega
  · rw [Pi.add_apply, hcS i hi, Pi.single_eq_of_ne (by rintro rfl; exact hi hj), add_zero]

/-- Brackets in the subalgebra of a proper set of labels vanish from the degree of the period on. -/
theorem lie_eq_zero_of_le (hl : l ∉ S) (hs : s ∈ h) (ht : t ∈ h) (hx : x ∈ loopWeight V h s m)
    (hy : y ∈ loopWeight V h t n) (hm : 0 < m) (hn : 0 < n) (hmN : m < N) (hnN : n < N)
    (hmn : N ≤ m + n) (hxS : x ∈ labelSpan V h γ S) (hyS : y ∈ labelSpan V h γ S) : ⁅x, y⁆ = 0 := by
  by_contra h0
  obtain ⟨c, rfl, rfl, -⟩ := hV.exists_coeff hγ hs hx (by rintro rfl; simp at h0) hm
  obtain ⟨d, rfl, rfl, -⟩ := hV.exists_coeff hγ ht hy (by rintro rfl; simp at h0) hn
  have h1 := hV.coeff_pos_of_le hγ (c := c + d) (z := ⁅x, y⁆) (by
    simpa [add_smul, Finset.sum_add_distrib] using hV.lie_mem_loopWeight hx hy) h0
    (by simp only [Pi.add_apply, Finset.sum_add_distrib]; omega) l
  have hc := (hV.mem_labelSpan_iff hγ hl hx (by rintro rfl; simp at h0) (by rintro rfl; simp at hm)
    (by omega)).1 hxS l hl
  have hd := (hV.mem_labelSpan_iff hγ hl hy (by rintro rfl; simp at h0) (by rintro rfl; simp at hn)
    (by omega)).1 hyS l hl
  simp [hc, hd] at h1

end IsPrincipalGrading

end LieAlgebra

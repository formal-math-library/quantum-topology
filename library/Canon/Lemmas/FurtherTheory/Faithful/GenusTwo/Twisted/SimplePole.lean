/-
Spinors with one simple pole on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.Zeros

/-!
# Spinors with one simple pole

The meromorphic spinors of a flat unitary bundle of rank two on a surface of genus two with at most
one simple pole, at a point in general position, form a space of dimension at most two.

## Main results

* `FurtherTheory.Faithful.IsTwistedForm.exists_eq_const_smul_of_pole`: parallel spinors.
* `FurtherTheory.Faithful.IsTwistedForm.exists_sum_eq_zero`: three spinors are dependent.
-/

open Complex Set Filter Topology Module Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {s t : ℂ → Fin 2 → ℂ} {p z : ℂ}

/-- The only possible pole of `s` is a simple one at the translates of `p`. -/
def IsSimpleAt (ι : Γ →* SL(2, ℝ)) (p : ℂ) (s : ℂ → Fin 2 → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlaneSet, ((-orbitDivisor ι p z : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt s z

section Sum

variable {κ : Type*} [Fintype κ] {s : κ → ℂ → Fin 2 → ℂ}

/-- The order of a linear combination. -/
theorem le_meromorphicOrderAt_sum (hs : ∀ i, MeromorphicAt (s i) z) {n : ℤ}
    (hn : ∀ i, (n : WithTop ℤ) ≤ meromorphicOrderAt (s i) z) (a : κ → ℂ) :
    (n : WithTop ℤ) ≤ meromorphicOrderAt (fun w => ∑ i, a i • s i w) z := by
  choose g hg hsg using fun i => exists_analyticAt_of_le_order (hs i) (hn i)
  refine (le_order_of_analyticAt (g := fun w => ∑ i, a i • g i w)
    (Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.fun_smul (hg i)) ?_).2
  filter_upwards [eventually_all.2 hsg] with w hw
  simp only [hw, Finset.smul_sum, smul_comm (a _)]

/-- A linear combination of functions with a simple pole. -/
theorem IsSimpleAt.sum (hm : ∀ i, MeromorphicOn (s i) upperHalfPlaneSet)
    (hs : ∀ i, IsSimpleAt ι p (s i)) (a : κ → ℂ) : IsSimpleAt ι p fun w => ∑ i, a i • s i w :=
  fun z hz => le_meromorphicOrderAt_sum (fun i => hm i z hz) (fun i => hs i z hz) a

/-- A linear combination of meromorphic spinors. -/
theorem IsTwistedForm.sum (hs : ∀ i, IsTwistedForm ι ρ (s i)) (a : κ → ℂ) :
    IsTwistedForm ι ρ fun w => ∑ i, a i • s i w where
  meromorphicOn := fun z hz => MeromorphicAt.fun_sum fun i _ =>
    ((hs i).meromorphicOn z hz).fun_const_smul (a i)
  equivariant γ z hz := by
    filter_upwards [eventually_all.2 fun i => (hs i).equivariant γ z hz] with w hw
    simp only [hw, mulVec_sum, mulVec_smul, Finset.smul_sum, smul_comm (a _)]

end Sum

namespace IsTwistedForm

/-- A spinor whose only pole could be at `p` and has none there has no poles. -/
theorem order_nonneg (hs : IsTwistedForm ι ρ s) (hp : p ∈ upperHalfPlaneSet)
    (hsp : IsSimpleAt ι p s) (h0 : 0 ≤ meromorphicOrderAt s p) (hz : z ∈ upperHalfPlaneSet) :
    0 ≤ meromorphicOrderAt s z := by
  by_cases hn : ∃ γ, moebius (ι γ) p = z
  · obtain ⟨γ, rfl⟩ := hn
    rwa [hs.order_moebius γ hp]
  · have h1 := hsp z hz
    rwa [orbitDivisor_of_notMem hn, neg_zero] at h1

/-- Parallel spinors, one of which has a simple pole. -/
theorem exists_eq_const_smul_of_order (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t)
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) {ω : differentials ι}
    (hω : VanishesAtZeros ι ρ ω.1) (hp : p ∈ upperHalfPlaneSet) (hωp : ω.1 p ≠ 0)
    (hsp : IsSimpleAt ι p s) (htp : IsSimpleAt ι p t)
    (hord : meromorphicOrderAt s p = (-1 : ℤ))
    (hw : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0) :
    ∃ c : ℂ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, t w = c • s w := by
  have htop : meromorphicOrderAt s p ≠ ⊤ := by
    rw [hord]
    exact WithTop.coe_ne_top
  obtain ⟨m, hm, hmi, hts⟩ := hs.exists_eq_smul ht hp htop hw
  have hmp : 0 ≤ meromorphicOrderAt m p := by
    have h3 := htp p hp
    rw [meromorphicOrderAt_congr (f₂ := m • s) (hts p hp), meromorphicOrderAt_smul (hm p hp)
      (hs.meromorphicOn p hp), hord, orbitDivisor_self hp] at h3
    cases h4 : meromorphicOrderAt m p with
    | top => exact le_top
    | coe n =>
      rw [h4] at h3
      norm_cast at h3 ⊢
      omega
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hm p hp) hmp
  have hmc : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (fun w => m w - c) z := fun z hz =>
    (hm z hz).sub (MeromorphicAt.const c z)
  set u : ℂ → Fin 2 → ℂ := (1 : ℂ) • t + (-c) • s with hu
  have hus : IsTwistedForm ι ρ u := ht.smul_add_smul hs 1 (-c)
  have hua : ∀ w, u w = t w - c • s w := fun w => by
    change (1 : ℂ) • t w + (-c) • s w = _
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have huo : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt u z =
      meromorphicOrderAt (fun w => m w - c) z + meromorphicOrderAt s z := fun z hz => by
    have h3 : u =ᶠ[𝓝[≠] z] (fun w => m w - c) • s := by
      filter_upwards [hts z hz] with w h3
      rw [hua, h3, Pi.smul_apply', sub_smul]
    rw [meromorphicOrderAt_congr h3, meromorphicOrderAt_smul (hmc z hz) (hs.meromorphicOn z hz)]
  refine ⟨c, ?_⟩
  by_cases hut : meromorphicOrderAt u p = ⊤
  · intro z hz
    have h3 : meromorphicOrderAt u z = ⊤ := by
      by_contra h4
      exact hus.order_ne_top hz h4 hp hut
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h3] with w h4
    exact sub_eq_zero.1 ((hua w).symm.trans h4)
  exfalso
  have hup : 0 ≤ meromorphicOrderAt u p := by
    have h3 := one_le_meromorphicOrderAt_sub_const (hm p hp) hc
    rw [huo p hp, hord]
    calc (0 : WithTop ℤ) = 1 + ((-1 : ℤ) : WithTop ℤ) := by norm_cast
      _ ≤ _ := add_le_add h3 le_rfl
  have hu0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt u z := fun z hz =>
    hus.order_nonneg hp (fun z hz => le_trans (le_min (le_order_const_smul (ht.meromorphicOn z hz)
      (htp z hz) 1) (le_order_const_smul (hs.meromorphicOn z hz) (hsp z hz) (-c)))
        (meromorphicOrderAt_add ((ht.meromorphicOn z hz).const_smul 1)
          ((hs.meromorphicOn z hz).const_smul (-c)))) hup hz
  -- the zeros of the difference
  have hz1 : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt u z ≤ meromorphicOrderAt ω.1 z := by
    intro z hz
    by_cases h3 : 1 ≤ meromorphicOrderAt u z
    · have h4 := hus.order_ne_top hp hut hz
      rw [hus.order_eq_orbitDivisor h hfree h2 hu0 hz h3 h4 hz, orbitDivisor_self hz]
      exact one_le_meromorphicOrderAt_differentials hz (hω u hus hu0 z hz h3 h4)
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hus.order_ne_top hp hut hz)
      refine le_trans ?_ (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
      rw [← hk] at h3 ⊢
      norm_cast at h3 ⊢
      omega
  have hωo : meromorphicOrderAt ω.1 p = 0 := by
    rw [(analyticAt_differentials ω hp).meromorphicOrderAt_eq,
      (analyticAt_differentials ω hp).analyticOrderAt_eq_zero.2 hωp]
    rfl
  have hord' : ∀ z ∈ upperHalfPlaneSet, ∃ k n : ℤ, meromorphicOrderAt u z = k ∧
      meromorphicOrderAt s z = n ∧ meromorphicOrderAt (fun w => (m w - c)⁻¹) z = (n - k : ℤ) :=
    fun z hz => by
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hus.order_ne_top hp hut hz)
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hs.order_ne_top hp htop hz)
      have h3 := huo z hz
      rw [← hk, ← hn] at h3
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (j : WithTop ℤ) = meromorphicOrderAt (fun w => m w - c) z :=
        WithTop.ne_top_iff_exists.1 fun h5 => by
          rw [h5, top_add] at h3
          exact WithTop.coe_ne_top h3
      refine ⟨k, n, hk.symm, hn.symm, ?_⟩
      rw [fun_meromorphicOrderAt_inv, ← hj]
      rw [← hj] at h3
      norm_cast at h3 ⊢
      omega
  refine meromorphicOrderAt_mul_differentials_ne h (f := fun w => (m w - c)⁻¹)
    (fun z hz => (hmc z hz).inv) (fun γ z hz => ?_) ω hp (hfree · p hp) (fun z hz hzp => ?_) ?_
  · filter_upwards [hmi γ z hz] with w h3
    rw [h3]
  · obtain ⟨k, n, hk, hn, hkn⟩ := hord' z hz
    have h3 := hz1 z hz
    have h4 := hsp z hz
    rw [orbitDivisor_of_notMem hzp, hn] at h4
    rw [hkn]
    rw [hk] at h3
    norm_cast at h4
    calc (0 : WithTop ℤ) ≤ ((n - k : ℤ) : WithTop ℤ) + (k : ℤ) := by
          norm_cast
          omega
      _ ≤ _ := add_le_add le_rfl h3
  · obtain ⟨k, n, hk, hn, hkn⟩ := hord' p hp
    have h3 := hz1 p hp
    rw [hωo, hk] at h3
    rw [hk] at hup
    rw [hord] at hn
    obtain rfl : n = -1 := (WithTop.coe_injective hn).symm
    obtain rfl : k = 0 := le_antisymm (by exact_mod_cast h3) (by exact_mod_cast hup)
    rw [hkn, hωo]
    rfl

/-- **Parallel spinors with at most one simple pole** at a point in general position are
proportional. -/
theorem exists_eq_const_smul_of_pole (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t)
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2) {ω : differentials ι}
    (hω : VanishesAtZeros ι ρ ω.1) (hp : p ∈ upperHalfPlaneSet) (hωp : ω.1 p ≠ 0)
    (hsp : IsSimpleAt ι p s) (htp : IsSimpleAt ι p t) (htop : meromorphicOrderAt s p ≠ ⊤)
    (hw : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0) :
    ∃ c : ℂ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, t w = c • s w := by
  have key : ∀ {s : ℂ → Fin 2 → ℂ}, IsSimpleAt ι p s → ¬0 ≤ meromorphicOrderAt s p →
      meromorphicOrderAt s p = (-1 : ℤ) := fun {s} hsp h0 => by
    have h3 := hsp p hp
    rw [orbitDivisor_self hp] at h3
    cases h4 : meromorphicOrderAt s p with
    | top => exact (h0 (by rw [h4]; exact le_top)).elim
    | coe n =>
      rw [h4] at h0 h3
      norm_cast at h0 h3 ⊢
      omega
  by_cases hs0 : 0 ≤ meromorphicOrderAt s p
  · by_cases ht0 : 0 ≤ meromorphicOrderAt t p
    · exact hs.exists_eq_const_smul ht h hfree h2 (fun z => hs.order_nonneg hp hsp hs0)
        (fun z => ht.order_nonneg hp htp ht0) hp htop hw
    obtain ⟨c, hc⟩ := ht.exists_eq_const_smul_of_order hs h hfree h2 hω hp hωp htp hsp (key htp ht0)
      fun z hz => (hw z hz).mono fun w hw => by rw [wedge_comm, hw, neg_zero]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact htop (meromorphicOrderAt_eq_top_iff.2 ((hc p hp).mono fun w hw => by
        rw [hw, zero_smul]))
    exact ⟨c⁻¹, fun z hz => (hc z hz).mono fun w hw => by
      rw [hw, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  · exact hs.exists_eq_const_smul_of_order ht h hfree h2 hω hp hωp hsp htp (key hsp hs0) hw

end IsTwistedForm

/-! ### Three spinors -/

/-- Two linear maps from a space of dimension three to one of dimension two, such that the values of
one on the kernel of the other are parallel to all values of the other, have a common zero. -/
theorem exists_ne_zero_of_wedge {r e : (Fin 3 → ℂ) →ₗ[ℂ] Fin 2 → ℂ}
    (h : ∀ a b, r a = 0 → wedge (e a) (r b) = 0) : ∃ a ≠ 0, r a = 0 ∧ e a = 0 := by
  by_contra! hn
  obtain ⟨k, hk, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r) (by simp))
  have hek := hn k hk0 hk
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hek
  have key : ∀ v : Fin 2 → ℂ, wedge (e k) v = 0 → v i = 0 → v = 0 := fun v hv hvi => by
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_wedge hek hv
    rw [(mul_eq_zero.1 hvi).resolve_right hi, zero_smul]
  by_cases hr : r = 0
  · obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := e) (by simp))
    exact hn a ha0 (by rw [hr, LinearMap.zero_apply]) ha
  obtain ⟨b, hb⟩ : ∃ b, r b ≠ 0 := by
    by_contra! hb
    exact hr (LinearMap.ext hb)
  obtain ⟨d, hd⟩ := exists_eq_smul_of_wedge hek (h k b hk)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb (by rw [hd, zero_smul])
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := ((LinearMap.proj i).comp r).prod ((LinearMap.proj i).comp e)) (by simp))
  obtain ⟨h1, h2⟩ : r a i = 0 ∧ e a i = 0 := Prod.mk.inj ha
  have hra := key _ (h k a hk) h1
  refine hn a ha0 hra (key _ ?_ h2)
  have h3 := h a b hra
  rw [hd, ← one_smul ℂ (e a), wedge_smul_smul, one_mul, mul_eq_zero, or_iff_right hd0] at h3
  rw [wedge_comm, h3, neg_zero]

/-- A function with a simple pole and residue zero. -/
theorem eventually_eq_dslope {f g : ℂ → Fin 2 → ℂ} (h0 : g p = 0)
    (hfg : ∀ᶠ w in 𝓝[≠] p, f w = (w - p) ^ (-1 : ℤ) • g w) :
    ∀ᶠ w in 𝓝[≠] p, f w = dslope g p w := by
  filter_upwards [hfg, self_mem_nhdsWithin] with w hw hne
  rw [hw, dslope_of_ne _ hne, slope_def_module, h0, sub_zero, _root_.zpow_neg_one]

/-- The residue of the determinant of two spinors, one of which has no pole, is zero. -/
theorem IsTwistedForm.wedge_eq_zero (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t)
    (h : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) p = p → γ = 1)
    (hsp : IsSimpleAt ι p s) (htp : IsSimpleAt ι p t) {k l : ℂ → Fin 2 → ℂ} (hk : AnalyticAt ℂ k p)
    (hl : AnalyticAt ℂ l p) (hsk : ∀ᶠ w in 𝓝[≠] p, s w = k w)
    (htl : ∀ᶠ w in 𝓝[≠] p, t w = (w - p) ^ (-1 : ℤ) • l w) : wedge (k p) (l p) = 0 := by
  by_contra hne
  have hp1 : ∀ {s : ℂ → Fin 2 → ℂ}, IsSimpleAt ι p s → ∀ z ∈ upperHalfPlaneSet,
      (¬∃ γ, moebius (ι γ) p = z) → ((0 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt s z :=
    fun hsp z hz hn => (hsp z hz).trans' (by rw [orbitDivisor_of_notMem hn, neg_zero])
  refine meromorphicOrderAt_ne_neg_one h (q := fun w => wedge (s w) (t w))
    (fun z hz => meromorphicAt_wedge (hs.meromorphicOn z hz) (ht.meromorphicOn z hz))
    (fun γ z hz => hs.wedge_moebius ht γ hz) hp hfree
    (fun z hz hn => le_meromorphicOrderAt_wedge (hs.meromorphicOn z hz) (ht.meromorphicOn z hz)
      (hp1 hsp z hz hn) (hp1 htp z hz hn)) ?_
  refine (meromorphicOrderAt_eq_int_iff (n := -1) (meromorphicAt_wedge (hs.meromorphicOn p hp)
    (ht.meromorphicOn p hp))).2 ⟨fun w => wedge (k w) (l w),
      analyticAt_wedge (analyticAt_pi_iff.1 hk) (analyticAt_pi_iff.1 hl), hne, ?_⟩
  filter_upwards [hsk, htl] with w h1 h2
  rw [h1, h2, ← one_smul ℂ (k w), wedge_smul_smul, one_mul, one_smul, smul_eq_mul]

/-- **Three spinors with at most one simple pole** at a point in general position are linearly
dependent. -/
theorem IsTwistedForm.exists_sum_eq_zero (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {ω : ℂ → ℂ}
    (hω : VanishesAtZeros ι ρ ω) (hp : p ∈ upperHalfPlaneSet) (hωp : ω p ≠ 0)
    {s : Fin 3 → ℂ → Fin 2 → ℂ} (hs : ∀ i, IsTwistedForm ι ρ (s i))
    (hsp : ∀ i, IsSimpleAt ι p (s i)) :
    ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, ∑ i, a i • s i w = 0 := by
  have hs' : ∀ a : Fin 3 → ℂ, IsTwistedForm ι ρ fun w => ∑ i, a i • s i w := IsTwistedForm.sum hs
  have hsp' : ∀ a : Fin 3 → ℂ, IsSimpleAt ι p fun w => ∑ i, a i • s i w :=
    IsSimpleAt.sum (fun i => (hs i).meromorphicOn) hsp
  choose g hg hsg using fun i => exists_analyticAt_of_le_order ((hs i).meromorphicOn p hp) (n := -1)
    ((hsp i p hp).trans_eq' (by rw [orbitDivisor_self hp]))
  set G : (Fin 3 → ℂ) → ℂ → Fin 2 → ℂ := fun a w => ∑ i, a i • g i w with hG
  have hGa : ∀ a, AnalyticAt ℂ (G a) p := fun a =>
    Finset.univ.analyticAt_fun_sum fun i _ => analyticAt_const.fun_smul (hg i)
  have hsG : ∀ a : Fin 3 → ℂ, ∀ᶠ w in 𝓝[≠] p, ∑ i, a i • s i w = (w - p) ^ (-1 : ℤ) • G a w :=
    fun a => by
      filter_upwards [eventually_all.2 hsg] with w hw
      simp only [hG, hw, Finset.smul_sum, smul_comm (a _)]
  have hda : ∀ a, AnalyticAt ℂ (dslope (G a) p) p := fun a => by
    obtain ⟨P, hP⟩ := hGa a
    exact ⟨_, hP.has_fpower_series_dslope_fslope⟩
  have hdp : ∀ a, dslope (G a) p p = ∑ i, a i • deriv (g i) p := fun a => by
    rw [dslope_same]
    exact (HasDerivAt.fun_sum fun i _ =>
      (hg i).differentiableAt.hasDerivAt.const_smul (a i)).deriv
  obtain ⟨a, ha, hra, hea⟩ := exists_ne_zero_of_wedge
    (r := Fintype.linearCombination ℂ fun i => g i p)
    (e := Fintype.linearCombination ℂ fun i => deriv (g i) p) fun a b hra => by
      rw [Fintype.linearCombination_apply] at hra ⊢
      rw [Fintype.linearCombination_apply, ← hdp]
      exact (hs' a).wedge_eq_zero (hs' b) h hp (hfree · p hp) (hsp' a) (hsp' b) (hda a) (hGa b)
        (eventually_eq_dslope hra (hsG a)) (hsG b)
  rw [Fintype.linearCombination_apply] at hra hea
  refine ⟨a, ha, fun z hz => meromorphicOrderAt_eq_top_iff.1 ?_⟩
  have h1 : 1 ≤ meromorphicOrderAt (fun w => ∑ i, a i • s i w) p := by
    rw [meromorphicOrderAt_congr (eventually_eq_dslope hra (hsG a))]
    exact one_le_meromorphicOrderAt (hda a) ((hdp a).trans hea)
  by_contra htop
  exact hωp (hω _ (hs' a) (fun z hz => (hs' a).order_nonneg hp (hsp' a) (zero_le_one.trans h1) hz)
    p hp h1 ((hs' a).order_ne_top hz htop hp))

end FurtherTheory.Faithful

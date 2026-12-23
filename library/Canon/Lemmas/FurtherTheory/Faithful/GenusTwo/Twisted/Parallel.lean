/-
Parallel meromorphic spinors on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Ratio
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.Spinor

/-!
# Parallel spinors

The determinant of two meromorphic spinors is a meromorphic one-form.  If it is zero, one of them is
the product of the other one with a meromorphic function, and on a surface of genus two that
function is constant when the spinors have no poles.

## Main results

* `FurtherTheory.Faithful.IsTwistedForm.exists_eq_smul`: parallel spinors.
* `FurtherTheory.Faithful.IsTwistedForm.exists_eq_const_smul`: parallel spinors without poles.
-/

open Complex Set Filter Topology Module Matrix
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {s t : ℂ → Fin 2 → ℂ} {z : ℂ}

/-- The order of the determinant of two functions. -/
theorem le_meromorphicOrderAt_wedge (hs : MeromorphicAt s z) (ht : MeromorphicAt t z) {m n : ℤ}
    (hm : (m : WithTop ℤ) ≤ meromorphicOrderAt s z)
    (hn : (n : WithTop ℤ) ≤ meromorphicOrderAt t z) :
    ((m + n : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (fun w => wedge (s w) (t w)) z := by
  obtain ⟨g, hg, hsg⟩ := exists_analyticAt_of_le_order hs hm
  obtain ⟨k, hk, htk⟩ := exists_analyticAt_of_le_order ht hn
  refine (le_order_of_analyticAt (g := fun w => wedge (g w) (k w))
    (analyticAt_wedge (analyticAt_pi_iff.1 hg) (analyticAt_pi_iff.1 hk)) ?_).2
  filter_upwards [hsg, htk, self_mem_nhdsWithin] with w h1 h2 hne
  rw [h1, h2, wedge_smul_smul, zpow_add₀ (sub_ne_zero.2 hne), smul_eq_mul]

/-- A multiple has at least the same order. -/
theorem le_order_const_smul (hs : MeromorphicAt s z) {n : WithTop ℤ}
    (hn : n ≤ meromorphicOrderAt s z) (c : ℂ) : n ≤ meromorphicOrderAt (c • s) z :=
  hn.trans (meromorphicOrderAt_le_clm (c • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) hs).2

namespace IsTwistedForm

/-- The determinant of two meromorphic spinors is an invariant one-form. -/
theorem wedge_moebius (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t) (γ : Γ)
    (hz : z ∈ upperHalfPlaneSet) : ∀ᶠ w in 𝓝[≠] z,
      wedge (s (moebius (ι γ) w)) (t (moebius (ι γ) w)) * deriv (moebius (ι γ)) w =
        wedge (s w) (t w) := by
  filter_upwards [hs.equivariant γ z hz, ht.equivariant γ z hz,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w h1 h2 hw
  exact wedge_mul_deriv hw h1 h2

/-- A meromorphic spinor that is not zero at one point has a finite order everywhere. -/
theorem order_ne_top (hs : IsTwistedForm ι ρ s) {a : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (h : meromorphicOrderAt s a ≠ ⊤) (hz : z ∈ upperHalfPlaneSet) : meromorphicOrderAt s z ≠ ⊤ :=
  hs.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    (convex_halfSpace_im_gt 0).isPreconnected ha hz h

/-- **Parallel spinors** differ by an invariant meromorphic function. -/
theorem exists_eq_smul (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t) {a : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (h0 : meromorphicOrderAt s a ≠ ⊤)
    (hw : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0) :
    ∃ m : ℂ → ℂ, MeromorphicOn m upperHalfPlaneSet ∧
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, m (moebius (ι γ) w) = m w) ∧
      ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, t w = m w • s w := by
  obtain ⟨i, hi⟩ : ∃ i, meromorphicOrderAt (fun w => s w i) a ≠ ⊤ := by
    by_contra! hn
    refine h0 (meromorphicOrderAt_eq_top_iff.2 ?_)
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 (hn 0), meromorphicOrderAt_eq_top_iff.1 (hn 1)]
      with w h1 h2
    ext i
    fin_cases i
    exacts [h1, h2]
  have hne : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, s w i ≠ 0 := fun z hz =>
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphicAt_apply (hs.meromorphicOn z hz)
      i)).1 (MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (fun z hz =>
        meromorphicAt_apply (hs.meromorphicOn z hz) i) (convex_halfSpace_im_gt 0).isPreconnected ha
          hz hi)
  have hts : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, t w = (t w i / s w i) • s w := fun z hz => by
    filter_upwards [hne z hz, hw z hz] with w h1 h2
    ext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h1]
    rw [wedge] at h2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linear_combination h2
    · linear_combination -h2
  refine ⟨fun w => t w i / s w i, fun z hz => (meromorphicAt_apply (ht.meromorphicOn z hz) i).div
    (meromorphicAt_apply (hs.meromorphicOn z hz) i), fun γ z hz => ?_, hts⟩
  filter_upwards [hts z hz, (tendsto_moebius_nhdsNE (ι γ) hz).eventually (hne _ (moebius_mem _ hz)),
    hs.equivariant γ z hz, ht.equivariant γ z hz] with w h1 h2 h3 h4
  have e : t (moebius (ι γ) w) = (t w i / s w i) • s (moebius (ι γ) w) := by
    rw [h4, h3, smul_comm (t w i / s w i)]
    exact congrArg _ ((congrArg _ h1).trans (mulVec_smul _ _ _))
  rw [div_eq_iff h2]
  exact congrFun e i

/-- A meromorphic function that is not zero has no zeros and no poles near a point. -/
theorem _root_.FurtherTheory.Faithful.eventually_meromorphicOrderAt_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} (hf : MeromorphicAt f z)
    (h0 : meromorphicOrderAt f z ≠ ⊤) : ∀ᶠ w in 𝓝[≠] z, meromorphicOrderAt f w = 0 := by
  filter_upwards [hf.eventually_analyticAt,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf).1 h0] with w h1 h2
  rw [h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.2 h2]
  rfl

/-- The order of a spinor without poles that vanishes at a point, on a surface of genus two. -/
theorem order_eq_orbitDivisor (hs : IsTwistedForm ι ρ s) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2)
    (hs0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z) {a : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hsa : 1 ≤ meromorphicOrderAt s a)
    (htop : meromorphicOrderAt s a ≠ ⊤) (hz : z ∈ upperHalfPlaneSet) :
    meromorphicOrderAt s z = orbitDivisor ι a z := by
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (hs.order_ne_top ha htop hz)
  have h1 : ∀ w ∈ upperHalfPlaneSet, (orbitDivisor ι a w : WithTop ℤ) ≤ meromorphicOrderAt s w :=
    fun w hw => by
      by_cases hwa : ∃ γ, moebius (ι γ) a = w
      · rw [orbitDivisor_of_mem hwa]
        obtain ⟨γ, rfl⟩ := hwa
        rwa [hs.order_moebius γ ha]
      · rw [orbitDivisor_of_notMem hwa]
        exact hs0 w hw
  refine le_antisymm ?_ (h1 z hz)
  by_contra hlt
  rw [not_le] at hlt
  refine htop (hs.eq_top_of_le h hfree h2 ha hz (fun w hw => ?_) ha)
  by_cases hwz : ∃ γ, moebius (ι γ) z = w
  · obtain ⟨γ, rfl⟩ := hwz
    rw [orbitDivisor_of_mem ⟨γ, rfl⟩, hs.order_moebius γ hz]
    have h3 : orbitDivisor ι a (moebius (ι γ) z) = orbitDivisor ι a z := by
      by_cases hza : ∃ δ, moebius (ι δ) a = z
      · rw [orbitDivisor_of_mem hza, orbitDivisor_of_mem (exists_moebius_trans ha hza ⟨γ, rfl⟩)]
      · rw [orbitDivisor_of_notMem hza, orbitDivisor_of_notMem fun hza' =>
          hza (exists_moebius_trans ha hza' (exists_moebius_symm hz ⟨γ, rfl⟩))]
    rw [h3]
    rw [← hn, WithTop.coe_lt_coe] at hlt
    rw [← hn, WithTop.coe_le_coe]
    omega
  · rw [orbitDivisor_of_notMem hwz, add_zero]
    exact h1 w hw

/-- **Parallel spinors without poles** are proportional on a surface of genus two. -/
theorem exists_eq_const_smul (hs : IsTwistedForm ι ρ s) (ht : IsTwistedForm ι ρ t)
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h2 : finrank ℂ (differentials ι) = 2)
    (hs0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt s z)
    (ht0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt t z) {a : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (htop : meromorphicOrderAt s a ≠ ⊤)
    (hw : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, wedge (s w) (t w) = 0) :
    ∃ c : ℂ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, t w = c • s w := by
  have := nontrivial_of_finrank_pos (by omega : 0 < finrank ℂ (differentials ι))
  obtain ⟨m, hm, hmi, hts⟩ := hs.exists_eq_smul ht ha htop hw
  obtain ⟨x, hsx, hx⟩ := ((eventually_meromorphicOrderAt_eq_zero (hs.meromorphicOn a ha) htop).and
    (nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds ha))).exists
  have hx : x ∈ upperHalfPlaneSet := hx
  have hmx : 0 ≤ meromorphicOrderAt m x := by
    have h3 := ht0 x hx
    rwa [meromorphicOrderAt_congr (f₂ := m • s) (hts x hx), meromorphicOrderAt_smul (hm x hx)
      (hs.meromorphicOn x hx), hsx, add_zero] at h3
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hm x hx) hmx
  have hmc : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (fun w => m w - c) z := fun z hz =>
    (hm z hz).sub (MeromorphicAt.const c z)
  set u : ℂ → Fin 2 → ℂ := (1 : ℂ) • t + (-c) • s with hu
  have hus : IsTwistedForm ι ρ u := ht.smul_add_smul hs 1 (-c)
  have hua : ∀ w, u w = t w - c • s w := fun w => by
    change (1 : ℂ) • t w + (-c) • s w = _
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have hum : ∀ z ∈ upperHalfPlaneSet, u =ᶠ[𝓝[≠] z] (fun w => m w - c) • s := fun z hz => by
    filter_upwards [hts z hz] with w h3
    rw [hua, h3, Pi.smul_apply', sub_smul]
  have huo : ∀ z ∈ upperHalfPlaneSet, meromorphicOrderAt u z =
      meromorphicOrderAt (fun w => m w - c) z + meromorphicOrderAt s z := fun z hz => by
    rw [meromorphicOrderAt_congr (hum z hz), meromorphicOrderAt_smul (hmc z hz)
      (hs.meromorphicOn z hz)]
  refine ⟨c, ?_⟩
  by_cases hut : meromorphicOrderAt u x = ⊤
  · intro z hz
    have h3 : meromorphicOrderAt u z = ⊤ := by
      by_contra h4
      exact hus.order_ne_top hz h4 hx hut
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 h3] with w h4
    exact sub_eq_zero.1 ((hua w).symm.trans h4)
  exfalso
  have hu0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ meromorphicOrderAt u z := fun z hz =>
    le_trans (le_min (le_order_const_smul (ht.meromorphicOn z hz) (ht0 z hz) 1)
      (le_order_const_smul (hs.meromorphicOn z hz) (hs0 z hz) (-c))) (meromorphicOrderAt_add
        ((ht.meromorphicOn z hz).const_smul 1) ((hs.meromorphicOn z hz).const_smul (-c)))
  have hux : 1 ≤ meromorphicOrderAt u x := by
    rw [huo x hx, hsx, add_zero]
    exact one_le_meromorphicOrderAt_sub_const (hm x hx) hc
  have hord := fun z (hz : z ∈ upperHalfPlaneSet) =>
    hus.order_eq_orbitDivisor h hfree h2 hu0 hx hux hut hz
  obtain ⟨ω, hω⟩ := exists_differentials_apply_ne_zero h hx (hfree · x hx)
  refine meromorphicOrderAt_mul_differentials_ne h (f := fun w => (m w - c)⁻¹)
    (fun z hz => (hmc z hz).inv) (fun γ z hz => ?_) ω hx (hfree · x hx) (fun z hz hzx => ?_) ?_
  · filter_upwards [hmi γ z hz] with w h3
    rw [h3]
  · have h3 := hord z hz
    have h4 := hs0 z hz
    rw [orbitDivisor_of_notMem hzx, huo z hz] at h3
    refine add_nonneg ?_ (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
    rw [fun_meromorphicOrderAt_inv]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (hs.order_ne_top ha htop hz)
    rw [← hk] at h3 h4
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : WithTop ℤ) = meromorphicOrderAt (fun w => m w - c) z :=
      WithTop.ne_top_iff_exists.1 fun h5 => by
        rw [h5, top_add] at h3
        exact WithTop.top_ne_coe h3
    rw [← hn] at h3 ⊢
    norm_cast at h3 h4 ⊢
    omega
  · have h3 := hord x hx
    rw [orbitDivisor_self hx, huo x hx, hsx, add_zero] at h3
    rw [fun_meromorphicOrderAt_inv, h3, (analyticAt_differentials ω hx).meromorphicOrderAt_eq,
      (analyticAt_differentials ω hx).analyticOrderAt_eq_zero.2 hω]
    rfl

end IsTwistedForm

end FurtherTheory.Faithful

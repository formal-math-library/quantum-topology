/-
Invariant coefficients with the same pairings on every component give close classes.
-/
import Canon.Lemmas.Kleinian.Schwarzian.Dual
import Canon.Lemmas.Kleinian.Teichmueller.Parameter
import Canon.Lemmas.Kleinian.Teichmueller.Quasidisc

/-!
# Classes of coefficients with the same pairings

Let the deformed domain of `x`, the finite points off the image of the invariant set, be a
disjoint union of quasidiscs.  The section of Ahlfors and Weill taken in a chart of each of them
replaces a small invariant coefficient by another of the same class; as it is natural in the
chart, the new coefficient is again invariant.  If two coefficients have the same pairings on
every quasidisc, the new ones differ by `O(s²)`, so their classes are at distance `O(s²)`.

## Main definitions

* `Kleinian.Teichmueller.Deformation.domain x`: the deformed domain in the plane.

## Main results

* `Kleinian.Teichmueller.exists_representative`: the new coefficient.
* `Kleinian.Teichmueller.exists_dist_param_le_sq`: the bound on the distance.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open StableMappingClass.Moduli MeasurableRiemann TopologicalRecursion
open Kleinian.Deformation Kleinian.Schwarzian
open scoped ComplexConjugate MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Teichmueller

variable {A : Frame} {x : Deformation A}

/-- `artanh d ≤ d + 2 d²` for small `d ≥ 0`. -/
theorem artanh_le_add_sq {d : ℝ} (h₀ : 0 ≤ d) (h : d ≤ 1 / 2) :
    Real.artanh d ≤ d + 2 * d ^ 2 := by
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have hpos : 0 < (1 + d) / (1 - d) := div_pos (by linarith) (by linarith)
  have := Real.log_le_sub_one_of_pos hpos
  have e : (1 + d) / (1 - d) - 1 ≤ 2 * d + 4 * d ^ 2 := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg d)]
  linarith

namespace Deformation

/-- The finite points off the image of the invariant set. -/
def domain (x : Deformation A) : Set ℂ := {z | (z : OnePoint ℂ) ∉ x.map.onePointCongr '' A.boundary}

/-- The deformed domain misses `0`. -/
theorem zero_notMem_domain (x : Deformation A) : (0 : ℂ) ∉ x.domain :=
  fun h => h ⟨_, A.zero_mem, by rw [onePointCongr_coe, x.map_zero]⟩

/-- The deformed domain misses `1`. -/
theorem one_notMem_domain (x : Deformation A) : (1 : ℂ) ∉ x.domain :=
  fun h => h ⟨_, A.one_mem, by rw [onePointCongr_coe, x.map_one]⟩

/-- The invariant set is null if it is so before deforming. -/
theorem ae_mem_domain (x : Deformation A)
    (h : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0) : ∀ᵐ z, z ∈ x.domain := by
  obtain ⟨d, hd, hx⟩ := x.exists_bound
  have h0 : ∀ᵐ z : ℂ, z ∉ ((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary :=
    measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [(hx.quasiMeasurePreserving_symm (tanh_nonneg hd) (Real.tanh_lt_one d)).ae h0]
    with z hz
  rintro ⟨u, hu, he⟩
  induction u using OnePoint.rec with
  | infty => exact OnePoint.infty_ne_coe z he
  | coe w =>
    rw [onePointCongr_coe, OnePoint.coe_eq_coe] at he
    exact hz (show ((x.map.symm z : ℂ) : OnePoint ℂ) ∈ A.boundary by
      rwa [← he, x.map.symm_apply_apply])

/-- The deformed group acts on the deformed domain. -/
theorem moebiusMap_mem_domain {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ A.group)
    {g : SL(2, ℂ)} (hg : Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
    {z : ℂ} (hz : z ∈ x.domain) :
    g 1 0 * z + g 1 1 ≠ 0 ∧ moebiusMap g z ∈ x.domain := by
  have key : moebiusAtInfinity g (z : OnePoint ℂ) ∉ x.map.onePointCongr '' A.boundary := by
    rintro ⟨u, hu, he⟩
    refine hz ⟨_, A.mapsTo _ (inv_mem ha) u hu, (sphereMoebius
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)).injective ?_⟩
    rw [← hg, map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply, sphereMoebius_mk]
    exact he
  have hden : g 1 0 * z + g 1 1 ≠ 0 :=
    denom_ne_zero_of_ne_infty fun e => key (e.symm ▸ ⟨∞, A.infty_mem, rfl⟩)
  exact ⟨hden, by rwa [moebiusAtInfinity_coe_of_ne hden] at key⟩

/-- An element of the deformed group carries a quasidisc of the deformed domain onto one. -/
theorem exists_image_quasidisc {ι : Type*} {U : ι → Set ℂ} (c : ∀ i, QuasidiscChart (U i))
    (hd : Pairwise (Function.onFun Disjoint U)) (hU : ⋃ i, U i = x.domain)
    {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ A.group) {g : SL(2, ℂ)}
    (hg : Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (i : ι) :
    ∃ j, (∀ w ∈ U i, g 1 0 * w + g 1 1 ≠ 0 ∧ moebiusMap g w ∈ U j) ∧
      ∀ w ∈ U j, g⁻¹ 1 0 * w + g⁻¹ 1 1 ≠ 0 ∧ moebiusMap g⁻¹ w ∈ U i := by
  have hg' : Conjugates x.map a⁻¹ ((g⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun u => by
    rw [QuotientGroup.mk_inv, map_inv, map_inv, Equiv.Perm.eq_inv_iff_eq, ← hg,
      Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  have one : ∀ {a} {g : SL(2, ℂ)}, a ∈ A.group →
      Conjugates x.map a (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) →
      ∀ i, ∃ j, ∀ w ∈ U i, g 1 0 * w + g 1 1 ≠ 0 ∧ moebiusMap g w ∈ U j := by
    intro a g ha hg i
    have hmem : ∀ w ∈ U i, g 1 0 * w + g 1 1 ≠ 0 ∧ moebiusMap g w ∈ x.domain := fun w hw =>
      moebiusMap_mem_domain ha hg (hU.subset (mem_iUnion_of_mem i hw))
    obtain ⟨w₀, hw₀⟩ : (U i).Nonempty := ⟨_, (c i).mapsTo (show 0 < I.im by simp)⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.symm.subset (hmem w₀ hw₀).2)
    refine ⟨j, fun w hw => ⟨(hmem w hw).1, ?_⟩⟩
    refine IsPreconnected.subset_left_of_subset_union (c j).isOpen
      (isOpen_biUnion fun k (_ : k ≠ j) => (c k).isOpen) (Set.disjoint_iUnion₂_right.2
        fun k hk => hd (Ne.symm hk)) ?_ ⟨_, mem_image_of_mem _ hw₀, hj⟩
      ((c i).isPreconnected.image _ fun u hu =>
        (differentiableAt_moebiusMap (hmem u hu).1).continuousAt.continuousWithinAt)
      (mem_image_of_mem _ hw)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hU.symm.subset (hmem u hu).2)
    rcases eq_or_ne k j with rfl | hkj
    · exact Or.inl hk
    · exact Or.inr (mem_biUnion hkj hk)
  obtain ⟨j, hj⟩ := one ha hg i
  obtain ⟨k, hk⟩ := one (inv_mem ha) hg' j
  obtain ⟨w₀, hw₀⟩ : (U i).Nonempty := ⟨_, (c i).mapsTo (show 0 < I.im by simp)⟩
  have : k = i := by
    by_contra hne
    have h1 := (hk _ (hj _ hw₀).2).2
    rw [(moebiusMap_inv_apply (hj _ hw₀).1).2] at h1
    exact Set.disjoint_left.1 (hd hne) h1 hw₀
  exact ⟨j, hj, this ▸ hk⟩

end Deformation

/-- The pullback by the inverse of a chart undoes that by the chart. -/
theorem QuasidiscChart.pull_pullbackCoefficient_invFun {U : Set ℂ} (c : QuasidiscChart U)
    {α a : ℂ → ℂ} (hα : ∀ z : ℂ, z.im ≤ 0 → α z = 0)
    (ha : ∀ w ∈ U, a w = pullbackCoefficient c.invFun α w) : c.pull a = α := by
  funext z
  have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  by_cases hz : z ∈ {z : ℂ | 0 < z.im}
  · have e : pullbackCoefficient c.toFun a z =
        pullbackCoefficient c.toFun (pullbackCoefficient c.invFun α) z := by
      simp only [pullbackCoefficient, ha _ (c.mapsTo hz)]
    rw [QuasidiscChart.pull, indicator_of_mem hz, e, ← pullbackCoefficient_comp
      (c.differentiableOn_invFun.differentiableAt (c.isOpen.mem_nhds (c.mapsTo hz)))
      (c.differentiableOn_toFun.differentiableAt (hH.mem_nhds hz)),
      pullbackCoefficient_congr (f := c.invFun ∘ c.toFun) (g := id)
        ((hH.eventually_mem hz).mono fun u hu => c.leftInvOn hu)]
    simp [pullbackCoefficient]
  · rw [c.pull_eq_zero (not_lt.1 hz), hα z (not_lt.1 hz)]

/-- **The new coefficient.**  It is small, invariant, the section in each chart, and its class is
that of the given one. -/
theorem exists_representative {ι : Type*} [Countable ι] {U : ι → Set ℂ}
    (c : ∀ i, QuasidiscChart (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hU : ⋃ i, U i = x.domain) (hnull : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} (v : coefficientSpace x), 0 < s → s < 1 / 2 → C * s < 1 → ‖v‖ ≤ s →
      ∃ a : ℂ → ℂ, AEStronglyMeasurable a volume ∧ (∀ z, ‖a z‖ ≤ C * s) ∧ IsInvariant x a ∧
        (∀ z ∉ x.domain, a z = 0) ∧
        (∀ (i : ι) (f : ℂ ≃ₜ ℂ) (r : ℂ → ℂ), f 0 = 0 → f 1 = 1 →
          HasWeakWirtinger f r
            (fun z => (c i).pull (fun w => (v : Lp ℂ ⊤ (volume : Measure ℂ)) w) z * r z) →
          ∀ w ∈ U i, a w =
            pullbackCoefficient (c i).invFun (halfCoefficient (schwarzianOf (deriv f))) w) ∧
        ∀ (y : Deformation A) (p : ℂ → ℂ),
          HasWeakWirtinger (x.map.symm.trans y.map) p (fun z => a z * p z) →
          param x v = Space.mk y := by
  obtain ⟨C, hC, hsec⟩ := exists_section
  refine ⟨C, hC, ?_⟩
  intro s v hs hs2 hCs hv
  classical
  set μ : ℂ → ℂ := fun w => (v : Lp ℂ ⊤ (volume : Measure ℂ)) w
  have hμm : AEStronglyMeasurable μ volume := Lp.aestronglyMeasurable _
  have hμb : ∀ᵐ z, ‖μ z‖ ≤ s := (ae_norm_coeFn_le _).mono fun z hz => hz.trans hv
  have hs1 : s < 1 := by linarith
  have hpm := fun i => (c i).aestronglyMeasurable_pull hμm
  have hpb := fun i => (c i).ae_norm_pull_le hs.le hμb
  choose f r hf0 hf1 hfw using fun i => exists_solution hs.le hs1 (hpm i) (hpb i)
  have hbelow : ∀ i, ∀ᵐ z : ℂ, z.im ≤ 0 → (c i).pull μ z = 0 :=
    fun i => ae_of_all _ fun z hz => (c i).pull_eq_zero hz
  have hf := fun i => hsec hs hs2 hCs (hpm i) (hpb i) (hbelow i) (hf0 i) (hf1 i) (hfw i)
  set α := fun i => halfCoefficient (schwarzianOf (deriv (f i))) with hαdef
  have hα0 : ∀ i, ∀ z : ℂ, z.im ≤ 0 → α i z = 0 := fun i z hz => by
    simp [hαdef, halfCoefficient, hz.not_gt]
  set a : ℂ → ℂ := fun w =>
    if h : ∃ i, w ∈ U i then pullbackCoefficient (c h.choose).invFun (α h.choose) w else 0
    with hadef
  have haU : ∀ i, ∀ w ∈ U i, a w = pullbackCoefficient (c i).invFun (α i) w := fun i w hw => by
    have h : ∃ i, w ∈ U i := ⟨i, hw⟩
    have e : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) h.choose_spec hw
    simp only [hadef, dif_pos h]
    rw [e]
  have haz : ∀ z ∉ x.domain, a z = 0 := fun z hz =>
    dif_neg fun ⟨i, hi⟩ => hz (hU.subset (mem_iUnion_of_mem i hi))
  have hab : ∀ z, ‖a z‖ ≤ C * s := fun z => by
    by_cases hz : z ∈ x.domain
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm.subset hz)
      rw [haU i z hi]
      exact (norm_pullbackCoefficient_le _ _ _).trans ((hf i).2.1 _)
    · rw [haz z hz, norm_zero]; positivity
  have haeU : ∀ᵐ z, z ∈ ⋃ i, U i := hU ▸ x.ae_mem_domain hnull
  have ham : AEStronglyMeasurable a volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem haeU]
    refine AEStronglyMeasurable.iUnion fun i => ?_
    refine AEStronglyMeasurable.congr ?_
      ((ae_restrict_mem (c i).isOpen.measurableSet).mono fun w hw => (haU i w hw).symm)
    refine ContinuousOn.aestronglyMeasurable ?_ (c i).isOpen.measurableSet
    have hder := ((c i).differentiableOn_invFun.deriv (c i).isOpen).continuousOn
    have hne : ∀ w ∈ U i, deriv (c i).invFun w ≠ 0 := fun w hw =>
      deriv_ne_zero_of_injOn (c i).isOpen (c i).differentiableOn_invFun (c i).rightInvOn.injOn hw
    have hαc : ContinuousOn (α i) {z | 0 < z.im} := by
      have hq := (differentiableOn_schwarzianOf (hf i).1).continuousOn
      refine ((by fun_prop : Continuous fun z : ℂ => -2 * (z.im : ℂ) ^ 2).continuousOn.mul
        (hq.comp continuous_conj.continuousOn fun z hz => by simpa using hz)).congr fun z hz => ?_
      simp [hαdef, halfCoefficient, show 0 < z.im from hz]
    exact (hαc.comp (c i).differentiableOn_invFun.continuousOn (c i).mapsTo_invFun).mul
      ((continuous_conj.comp_continuousOn hder).div hder hne)
  have hinv : IsInvariant x a := fun b hb g hg => by
    filter_upwards [haeU] with w hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    obtain ⟨j, hij, hji⟩ := Deformation.exists_image_quasidisc c hd hU hb hg i
    obtain ⟨h, hreal, hh⟩ := (c i).exists_transition (c j) hij hji
    have hH : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
    -- the pulled-back coefficient is carried to that of the image by `h`
    have hpull : (c i).pull μ =ᵐ[volume] beltramiPullback h ((c j).pull μ) := by
      filter_upwards [(c i).ae_comp_toFun (v.2 b hb g hg), ae_denom_ne_zero h] with z hz hden
      have him : (moebiusMap h z).im = z.im / normSq (h 1 0 * z + h 1 1) := by
        have hr : ∀ k l, (h k l).im = 0 := fun k l => conj_eq_iff_im.1 (hreal k l)
        have hd' := congrArg Complex.re (det_entries h)
        simp only [sub_re, mul_re, one_re, hr, mul_zero, sub_zero] at hd'
        rw [moebiusMap, div_im, ← sub_div]
        congr 1
        simp [hr]
        linear_combination z.im * hd'
      by_cases hz0 : 0 < z.im
      · obtain ⟨-, hpos, he⟩ := hh z hz0
        have hev : moebiusMap g ∘ (c i).toFun =ᶠ[𝓝 z] (c j).toFun ∘ moebiusMap h :=
          (hH.eventually_mem hz0).mono fun u hu => (hh u hu).2.2.symm
        have hdg := differentiableAt_moebiusMap (hij _ ((c i).mapsTo hz0)).1
        have hdi := (c i).differentiableOn_toFun.differentiableAt (hH.mem_nhds hz0)
        rw [beltramiPullback_eq_pullbackCoefficient hden, QuasidiscChart.pull,
          indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from hz0)]
        have e : pullbackCoefficient (c i).toFun μ z =
            pullbackCoefficient (c i).toFun (pullbackCoefficient (moebiusMap g) μ) z := by
          simp only [pullbackCoefficient, μ]
          rw [hz, beltramiPullback_eq_pullbackCoefficient (hij _ ((c i).mapsTo hz0)).1]
          rfl
        rw [e, ← pullbackCoefficient_comp hdg hdi, pullbackCoefficient_congr hev,
          pullbackCoefficient_comp ((c j).differentiableOn_toFun.differentiableAt
            (hH.mem_nhds hpos)) (differentiableAt_moebiusMap hden)]
        simp only [pullbackCoefficient, QuasidiscChart.pull]
        rw [indicator_of_mem (show moebiusMap h z ∈ {z : ℂ | 0 < z.im} from hpos)]
        rfl
      · rw [(c i).pull_eq_zero (not_lt.1 hz0), beltramiPullback, (c j).pull_eq_zero, zero_mul]
        rw [him]
        exact div_nonpos_of_nonpos_of_nonneg (not_lt.1 hz0) (normSq_nonneg _)
    obtain ⟨M, hM⟩ := exists_moebius_of_weakSolutions hs.le hs1 (hpm j) (hpb j) h hpull (hpm i)
      (hf0 j) (hf1 j) (hfw j) (ae_of_all _ fun _ => rfl) (hf0 i) (hf1 i) (hfw i)
      (ae_of_all _ fun _ => rfl)
    have hnat : ∀ z : ℂ, h 1 0 * z + h 1 1 ≠ 0 → beltramiPullback h (α j) z = α i z := fun z hz =>
      beltramiPullback_halfCoefficient_schwarzianOf (hf j).1 (hf i).1 hreal (M := M⁻¹)
        (fun u => by rw [hM u, moebiusAtInfinity_inv_apply]) hz
    -- so in the charts the two values correspond
    set u := (c i).invFun w
    have hu : 0 < u.im := (c i).mapsTo_invFun hi
    obtain ⟨hden, hpos, he⟩ := hh u hu
    obtain ⟨hgd, hgj⟩ := hij w hi
    have hev : (c j).invFun ∘ moebiusMap g =ᶠ[𝓝 w] moebiusMap h ∘ (c i).invFun := by
      filter_upwards [(c i).isOpen.mem_nhds hi] with q hq
      obtain ⟨-, hq1, hq2⟩ := hh _ ((c i).mapsTo_invFun hq)
      rw [(c i).rightInvOn hq] at hq2
      simp only [comp_apply, ← hq2, (c j).leftInvOn hq1]
    rw [beltramiPullback_eq_pullbackCoefficient hgd, haU i w hi]
    have e : pullbackCoefficient (moebiusMap g) a w =
        pullbackCoefficient (moebiusMap g) (pullbackCoefficient (c j).invFun (α j)) w := by
      simp only [pullbackCoefficient, haU j _ hgj]
    rw [e, ← pullbackCoefficient_comp ((c j).differentiableOn_invFun.differentiableAt
        ((c j).isOpen.mem_nhds hgj)) (differentiableAt_moebiusMap hgd),
      pullbackCoefficient_congr hev,
      pullbackCoefficient_comp (g := (c i).invFun) (z := w) (differentiableAt_moebiusMap hden)
        ((c i).differentiableOn_invFun.differentiableAt ((c i).isOpen.mem_nhds hi))]
    simp only [pullbackCoefficient]
    rw [← hnat u hden, beltramiPullback, (hasDerivAt_moebiusMap hden).deriv]
  refine ⟨a, ham, hab, hinv, haz, fun i F q F0 F1 hF w hw => ?_, fun y p hy => ?_⟩
  · rw [haU i w hw, eq_of_coefficient hs.le hs1 (hpm i) (hpb i) F0 F1 hF (ae_of_all _ fun _ => rfl)
      (hf0 i) (hf1 i) (hfw i) (ae_of_all _ fun _ => rfl)]
  -- the class
  have hvlt : ‖v‖ < 1 := hv.trans_lt hs1
  obtain ⟨y', hy', p', hp'⟩ := exists_param_eq_mk v hvlt
  rw [hy', Space.mk_eq_mk]
  set K := max s (C * s)
  have hK1 : K < 1 := max_lt hs1 hCs
  have hK0 : 0 ≤ K := hs.le.trans (le_max_left _ _)
  have hx0 := x.map.symm_apply_eq.2 x.map_zero.symm
  have hx1 := x.map.symm_apply_eq.2 x.map_one.symm
  have hone : ∀ i, ∀ (P P' : ℂ ≃ₜ ℂ) (q q' : ℂ → ℂ), P 0 = 0 → P 1 = 1 →
      HasWeakWirtinger P q (fun z => (U i).indicator μ z * q z) → P' 0 = 0 → P' 1 = 1 →
      HasWeakWirtinger P' q' (fun z => (U i).indicator a z * q' z) → EqOn P P' (U i)ᶜ := by
    intro i P P' q q' P0 P1 hP P0' P1' hP'
    have hpa := (c i).pull_pullbackCoefficient_invFun (hα0 i) (haU i)
    obtain ⟨G, b, G0, G1, hG⟩ := exists_solution (k := C * s) (by positivity) hCs
      ((c i).aestronglyMeasurable_pull ham)
      ((c i).ae_norm_pull_le (by positivity) (ae_of_all _ hab))
    refine (c i).eqOn_compl (fun h => x.zero_notMem_domain (hU.subset (mem_iUnion_of_mem i h)))
      (fun h => x.one_notMem_domain (hU.subset (mem_iUnion_of_mem i h))) hK0 hK1 hμm
      (hμb.mono fun z hz => hz.trans (le_max_left _ _)) ham
      (ae_of_all _ fun z => (hab z).trans (le_max_right _ _)) (hf0 i) (hf1 i) (hfw i) G0 G1 hG ?_
      P0 P1 hP P0' P1' hP'
    rw [hpa] at hG
    exact (hf i).2.2 G b G0 G1 hG
  have key : EqOn (x.map.symm.trans y'.map) (x.map.symm.trans y.map) (⋃ i, U i)ᶜ :=
    eqOn_compl_iUnion hK0 hK1 (fun i => (c i).isOpen) hd hμm
      (hμb.mono fun z hz => hz.trans (le_max_left _ _)) ham
      (ae_of_all _ fun z => (hab z).trans (le_max_right _ _))
      (haeU.mono fun z hz hz' => absurd hz hz') hone
      (by simp [hx0, y'.map_zero]) (by simp [hx1, y'.map_one]) hp'
      (by simp [hx0, y.map_zero]) (by simp [hx1, y.map_one]) hy
  intro u hu
  induction u using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [onePointCongr_coe, onePointCongr_coe, OnePoint.coe_eq_coe]
    have hz : x.map z ∉ ⋃ i, U i := fun h => hU.subset h ⟨_, hu, onePointCongr_coe _ _⟩
    simpa using key hz

/-- **Equal pairings give classes at second-order distance.** -/
theorem exists_dist_param_le_sq {ι : Type*} [Countable ι] {U : ι → Set ℂ}
    (c : ∀ i, QuasidiscChart (U i)) (hd : Pairwise (Function.onFun Disjoint U))
    (hU : ⋃ i, U i = x.domain) (hnull : volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' A.boundary) = 0) :
    ∃ C, 0 ≤ C ∧ ∀ {s : ℝ} (v w : coefficientSpace x), 0 < s → s < 1 / 2 → C * s < 1 / 2 →
      ‖v‖ ≤ s → ‖w‖ ≤ s →
      (∀ i, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (U i) → IntegrableOn g (U i) →
        ∫ z in U i, (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * g z =
          ∫ z in U i, (w : Lp ℂ ⊤ (volume : Measure ℂ)) z * g z) →
      dist (param x v) (param x w) ≤ C * s ^ 2 := by
  obtain ⟨C₁, hC₁, hrep⟩ := exists_representative c hd hU hnull
  obtain ⟨C₂, hC₂, hsub⟩ := exists_section_sub_le_of_pairing
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  intro s v w hs hs2 hCs hv hw hpair
  have hC₁s : C₁ * s < 1 / 2 := lt_of_le_of_lt (by gcongr; linarith) hCs
  obtain ⟨a, ham, hab, hai, haz, haU, hav⟩ := hrep v hs hs2 (by linarith) hv
  obtain ⟨b, hbm, hbb, hbi, hbz, hbU, hbw⟩ := hrep w hs hs2 (by linarith) hw
  have hk0 : 0 ≤ C₁ * s := by positivity
  obtain ⟨y, p, hp⟩ := exists_comp_solution x hk0 (by linarith) ham (ae_of_all _ hab) hai
  obtain ⟨z, q, hq⟩ := exists_comp_solution x hk0 (by linarith) hbm (ae_of_all _ hbb) hbi
  rw [hav y p hp, hbw z q hq]
  set d := 2 * C₂ * s ^ 2 with hd'
  have hd0 : 0 ≤ d := by positivity
  have hd2 : d < 1 / 2 := by
    calc d ≤ (C₁ + 4 * C₂) * s * s := by
          rw [hd']
          nlinarith [mul_nonneg hC₁ (sq_nonneg s), mul_nonneg hC₂ (sq_nonneg s)]
      _ ≤ 1 / 2 * s := by gcongr
      _ < 1 / 2 := by linarith
  have hdiff : ∀ u, ‖b u - a u‖ ≤ C₂ * s ^ 2 := fun u => by
    by_cases hu : u ∈ x.domain
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU.symm.subset hu)
      have hvb : ∀ᵐ z, ‖(v : Lp ℂ ⊤ (volume : Measure ℂ)) z‖ ≤ s :=
        (ae_norm_coeFn_le _).mono fun z hz => hz.trans hv
      have hwb : ∀ᵐ z, ‖(w : Lp ℂ ⊤ (volume : Measure ℂ)) z‖ ≤ s :=
        (ae_norm_coeFn_le _).mono fun z hz => hz.trans hw
      have hvm := (c i).aestronglyMeasurable_pull
        (Lp.aestronglyMeasurable (v : Lp ℂ ⊤ (volume : Measure ℂ)))
      have hwm := (c i).aestronglyMeasurable_pull
        (Lp.aestronglyMeasurable (w : Lp ℂ ⊤ (volume : Measure ℂ)))
      have hs1 : s < 1 := by linarith
      obtain ⟨f, r, f0, f1, hf⟩ := exists_solution hs.le hs1 hvm ((c i).ae_norm_pull_le hs.le hvb)
      obtain ⟨g, r', g0, g1, hg⟩ := exists_solution hs.le hs1 hwm ((c i).ae_norm_pull_le hs.le hwb)
      rw [haU i f r f0 f1 hf u hi, hbU i g r' g0 g1 hg u hi, pullbackCoefficient,
        pullbackCoefficient, ← sub_mul, norm_mul, norm_div, norm_conj]
      refine (mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans ?_
      rw [norm_sub_rev]
      exact hsub hs hs2 hvm ((c i).ae_norm_pull_le hs.le hvb)
        (ae_of_all _ fun z hz => (c i).pull_eq_zero hz) hwm ((c i).ae_norm_pull_le hs.le hwb)
        (ae_of_all _ fun z hz => (c i).pull_eq_zero hz)
        (fun φ hφ hi' => (c i).setIntegral_pull_eq (hpair i) hφ hi') f0 f1 hf g0 g1 hg _
    · rw [haz u hu, hbz u hu, sub_self, norm_zero]; positivity
  have hx0 := x.map.symm_apply_eq.2 x.map_zero.symm
  have hx1 := x.map.symm_apply_eq.2 x.map_one.symm
  have hqc : IsNormalisedQC d ((x.map.symm.trans y.map).symm.trans (x.map.symm.trans z.map)) := by
    refine isNormalisedQC_symm_trans hk0 (by linarith) hd0 (by linarith) ham (ae_of_all _ hab) hbm
      (ae_of_all _ hbb) (ae_of_all _ fun u => (hdiff u).trans ?_) (by simp [hx0, y.map_zero])
      (by simp [hx1, y.map_one]) hp (by simp [hx0, z.map_zero]) (by simp [hx1, z.map_one]) hq
    have h1 := norm_sub_norm_le (1 : ℂ) (conj (a u) * b u)
    rw [norm_one, norm_mul, norm_conj] at h1
    have h2 : 1 / 2 ≤ ‖1 - conj (a u) * b u‖ := by
      nlinarith [mul_le_mul ((hab u).trans hC₁s.le) ((hbb u).trans hC₁s.le) (norm_nonneg (b u))
        (by norm_num)]
    calc C₂ * s ^ 2 = d * (1 / 2) := by rw [hd']; ring
      _ ≤ _ := by gcongr
  have hmem : d ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine (Space.dist_mk_le (Real.artanh_nonneg hd0) ?_).trans ?_
  · rw [Real.tanh_artanh hmem]
    convert hqc using 1
    ext u
    simp
  · refine (artanh_le_add_sq hd0 hd2.le).trans ?_
    have : d + 2 * d ^ 2 ≤ 2 * d := by nlinarith
    refine this.trans ?_
    rw [hd']
    nlinarith [mul_nonneg hC₁ (sq_nonneg s)]

end Kleinian.Teichmueller

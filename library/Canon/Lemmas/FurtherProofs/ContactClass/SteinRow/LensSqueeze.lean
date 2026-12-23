/-
A band about a circle is squeezed to a neighbourhood of the lenses with a wave.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Squeezing a band to its lenses

The core of a band and the graph of `sin / 4` bound two lenses.  A change of coordinates over the
angle that fixes both curves squeezes the band into any neighbourhood of what lies between them.
So bands with disjoint lenses can be made disjoint.

## Main definitions

* `FurtherProofs.ContactClass.lensHull`: the points between the axis and the wave.
* `FurtherProofs.ContactClass.softStep x`: the increasing function `x / √(1 + x ^ 2)`.
* `FurtherProofs.ContactClass.lensSqueeze ε`: the change of coordinates.

## Main results

* `FurtherProofs.ContactClass.exists_squeezed`: the squeezed band.
* `FurtherProofs.ContactClass.exists_isBandFamily_of_lenses`: disjoint bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.ContactClass

/-- The points of the plane between the axis and the wave. -/
def lensHull : Set (ℝ × ℝ) :=
  {p | |p.2 - lensHeight p.1 / 2| ≤ |lensHeight p.1 / 2|}

/-- The height of the wave is smooth. -/
theorem contDiff_lensHeight : ContDiff ℝ ∞ lensHeight :=
  Real.contDiff_sin.div_const 4

/-- Half the height of the wave depends continuously on the point. -/
theorem continuous_half_lensHeight : Continuous fun p : ℝ × ℝ => lensHeight p.1 / 2 :=
  (contDiff_lensHeight.continuous.comp continuous_fst).div_const 2

/-- The points between the curves have height at most a quarter. -/
theorem abs_le_of_mem_lensHull {p : ℝ × ℝ} (hp : p ∈ lensHull) : |p.2| ≤ 1 / 4 := by
  have h8 : |lensHeight p.1 / 2| ≤ 1 / 8 := by
    rw [lensHeight, div_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 * 2)]
    linarith [Real.abs_sin_le_one p.1]
  have h := abs_sub_abs_le_abs_sub p.2 (lensHeight p.1 / 2)
  have hp' : |p.2 - lensHeight p.1 / 2| ≤ |lensHeight p.1 / 2| := hp
  linarith

/-- Over one period the points between the curves form a compact set. -/
theorem isCompact_lensHull_inter : IsCompact (lensHull ∩ Icc 0 (2 * π) ×ˢ Icc (-1) 1) :=
  (isCompact_Icc.prod isCompact_Icc).inter_left
    (isClosed_le (continuous_snd.sub continuous_half_lensHeight).abs
      continuous_half_lensHeight.abs)

/-- A turn carries an angle to one in the first period. -/
theorem exists_turn_mem (x : ℝ) : ∃ m : ℤ, x + m * (2 * π) ∈ Ico 0 (2 * π) :=
  ⟨-toIcoDiv Real.two_pi_pos 0 x, by
    simpa [zsmul_eq_mul, sub_eq_add_neg] using sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 x⟩

/-- Turns keep the points between the curves. -/
theorem turn_mem_lensHull {p : ℝ × ℝ} (hp : p ∈ lensHull) (m : ℤ) :
    (p.1 + m * (2 * π), p.2) ∈ lensHull := by
  have h : lensHeight (p.1 + m * (2 * π)) = lensHeight p.1 := by
    rw [lensHeight, Real.sin_add_int_mul_two_pi, lensHeight]
  simpa only [lensHull, mem_ofPred_eq, h] using hp

/-- The function `x / √(1 + x ^ 2)`, increasing from `-1` to `1`. -/
def softStep (x : ℝ) : ℝ :=
  x / √(1 + x ^ 2)

/-- The function has a positive derivative. -/
theorem exists_hasDerivAt_softStep (x : ℝ) : ∃ r : ℝ, 0 < r ∧ HasDerivAt softStep r x := by
  have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 h0
  have h := (hasDerivAt_id x).div
    (((hasDerivAt_id x).pow 2).const_add 1 |>.sqrt h0.ne') h1.ne'
  refine ⟨_, ?_, h⟩
  simp only [id_eq]
  refine div_pos ?_ (by positivity)
  rw [sub_pos, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have := Real.mul_self_sqrt h0.le
  norm_num
  nlinarith

/-- The function is smooth. -/
theorem contDiff_softStep : ContDiff ℝ ∞ softStep :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity)
    fun x => (Real.sqrt_pos.2 (by positivity)).ne'

/-- The values are less than one. -/
theorem abs_softStep_lt (x : ℝ) : |softStep x| < 1 := by
  have h0 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [softStep, abs_div, abs_of_pos (Real.sqrt_pos.2 h0), div_lt_one (Real.sqrt_pos.2 h0)]
  exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)

/-- The function is strictly increasing. -/
theorem strictMono_softStep : StrictMono softStep :=
  strictMono_of_hasDerivAt_pos (f' := fun x => (exists_hasDerivAt_softStep x).choose)
    (fun x => (exists_hasDerivAt_softStep x).choose_spec.2)
    fun x => (exists_hasDerivAt_softStep x).choose_spec.1

/-- The change of band coordinates over the angle. -/
def lensSqueeze (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, lensHeight p.1 / 2 + ε * √(1 + (lensHeight p.1 / 2 / ε) ^ 2) *
    softStep ((p.2 - lensHeight p.1 / 2) / ε))

section Squeeze

variable {ε : ℝ} (hε : 0 < ε)

/-- The change of coordinates is smooth. -/
theorem contDiff_lensSqueeze (ε : ℝ) : ContDiff ℝ ∞ (lensSqueeze ε) := by
  have hk : ContDiff ℝ ∞ fun p : ℝ × ℝ => lensHeight p.1 / 2 :=
    (contDiff_lensHeight.comp contDiff_fst).div_const 2
  refine contDiff_fst.prodMk (hk.add (((contDiff_const (c := ε)).mul ((contDiff_const.add
    ((hk.div_const ε).pow 2)).sqrt fun x => by positivity)).mul
      (contDiff_softStep.comp ((contDiff_snd.sub hk).div_const ε))))

include hε

/-- The change of coordinates fixes the core and the wave. -/
theorem lensSqueeze_fixed (s : ℝ) :
    lensSqueeze ε (s, 0) = (s, 0) ∧ lensSqueeze ε (s, lensHeight s) = (s, lensHeight s) := by
  have key : ∀ x : ℝ, √(1 + x ^ 2) * (x / √(1 + x ^ 2)) = x := fun x =>
    mul_div_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne'
  have h := key (lensHeight s / 2 / ε)
  constructor
  · refine Prod.ext rfl ?_
    simp only [lensSqueeze, softStep]
    rw [zero_sub, neg_div, neg_sq, neg_div, mul_neg, mul_assoc, h]
    field_simp
    ring
  · refine Prod.ext rfl ?_
    simp only [lensSqueeze, softStep]
    rw [sub_half, mul_assoc, h]
    field_simp
    ring

/-- The new height is near the heights between the core and the wave. -/
theorem exists_abs_lensSqueeze_sub_lt (p : ℝ × ℝ) :
    ∃ t, (p.1, t) ∈ lensHull ∧ |(lensSqueeze ε p).2 - t| < ε := by
  set k := lensHeight p.1 / 2
  set v := ε * √(1 + (k / ε) ^ 2) * softStep ((p.2 - k) / ε) with hv
  have hv' : (lensSqueeze ε p).2 = k + v := rfl
  have h1 : ε * √(1 + (k / ε) ^ 2) ≤ ε + |k| := by
    have : √(1 + (k / ε) ^ 2) ≤ 1 + |k / ε| :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg (k / ε), sq_abs (k / ε)]⟩
    calc ε * √(1 + (k / ε) ^ 2) ≤ ε * (1 + |k / ε|) := by gcongr
      _ = ε + |k| := by rw [abs_div, abs_of_pos hε]; field_simp
  have h2 : |v| < ε + |k| := by
    have h0 : 0 < ε * √(1 + (k / ε) ^ 2) := mul_pos hε (Real.sqrt_pos.2 (by positivity))
    rw [hv, abs_mul, abs_of_pos h0]
    exact (mul_lt_of_lt_one_right h0 (abs_softStep_lt _)).trans_le h1
  have hpos : 0 < ε + |k| := by positivity
  refine ⟨k + v * (|k| / (ε + |k|)), ?_, ?_⟩
  · show |k + v * (|k| / (ε + |k|)) - k| ≤ |k|
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |k| / (ε + |k|)),
      mul_div_assoc', div_le_iff₀ hpos, mul_comm]
    gcongr
  · rw [hv', show k + v - (k + v * (|k| / (ε + |k|))) = v * (ε / (ε + |k|)) by field_simp; ring,
      abs_mul, abs_of_pos (by positivity : 0 < ε / (ε + |k|)), mul_div_assoc', div_lt_iff₀ hpos,
      mul_comm]
    gcongr

/-- The change of coordinates is injective. -/
theorem lensSqueeze_injective : Injective (lensSqueeze ε) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : s = s' := h1
  refine Prod.ext rfl ?_
  have h3 := strictMono_softStep.injective
    (mul_left_cancel₀ (mul_pos hε (Real.sqrt_pos.2 (by positivity))).ne' (add_left_cancel h2))
  simpa [div_left_inj' hε.ne'] using h3

/-- Its derivative is bijective. -/
theorem bijective_fderiv_lensSqueeze (p : ℝ × ℝ) : Bijective (fderiv ℝ (lensSqueeze ε) p) := by
  have hd := ((contDiff_lensSqueeze ε).differentiable (by simp) p).hasFDerivAt
  have h1 : ∀ v, (fderiv ℝ (lensSqueeze ε) p v).1 = v.1 := fun v =>
    DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
  set k := lensHeight p.1 / 2
  obtain ⟨r, hr, hσ⟩ := exists_hasDerivAt_softStep ((p.2 - k) / ε)
  have hin : HasDerivAt (fun t : ℝ => (t - k) / ε) (1 / ε) p.2 :=
    ((hasDerivAt_id' p.2).sub_const k).div_const ε
  have hso : HasDerivAt (fun t : ℝ => softStep ((t - k) / ε)) (r * (1 / ε)) p.2 :=
    (hσ.comp p.2 hin :)
  have hA : HasDerivAt (fun t => (lensSqueeze ε (p.1, t)).2)
      (fderiv ℝ (lensSqueeze ε) p (0, 1)).2 p.2 :=
    (hd.snd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)) :)
  have h2 := hA.unique ((hso.const_mul (ε * √(1 + (k / ε) ^ 2))).const_add k)
  have h3 : 0 < (fderiv ℝ (lensSqueeze ε) p (0, 1)).2 := by
    rw [h2]
    positivity
  have hinj : Injective (fderiv ℝ (lensSqueeze ε) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv1 : v.1 = 0 := by rw [← h1 v, hv]; rfl
    have hv2 : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [hv1]) (by simp)
    rw [hv2, map_smul] at hv
    have := congrArg Prod.snd hv
    rw [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, mul_eq_zero] at this
    rw [hv2, this.resolve_right h3.ne', zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (lensSqueeze ε) p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hinj⟩

end Squeeze

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {G : ℝ × ℝ → S}

/-- **A band can be squeezed to its lenses**: into every open set that holds the core, the wave and
what lies between them, with the same core and wave. -/
theorem exists_squeezed (hG : IsBand G) {U : Set S} (hU : IsOpen U)
    (hGU : ∀ p ∈ lensHull, G p ∈ U) :
    ∃ H : ℝ × ℝ → S, IsBand H ∧ (∀ s, H (s, 0) = G (s, 0)) ∧
      (∀ s, H (s, lensHeight s) = G (s, lensHeight s)) ∧ (∀ p, H p ∈ U) ∧
      ∀ p, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ H p = G q := by
  obtain ⟨ε, hε, hεU⟩ := isCompact_lensHull_inter.exists_thickening_subset_open
    (hU.preimage hG.contMDiff.continuous) fun p hp => hGU p hp.1
  have hεε : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
  have hb : ∀ p, |(lensSqueeze (min ε (1 / 4)) p).2| < 1 := fun p => by
    obtain ⟨t, ht', ht⟩ := exists_abs_lensSqueeze_sub_lt hεε p
    have := abs_sub_abs_le_abs_sub (lensSqueeze (min ε (1 / 4)) p).2 t
    linarith [min_le_right ε (1 / 4), abs_le_of_mem_lensHull ht']
  have hband : IsBand (G ∘ lensSqueeze (min ε (1 / 4))) :=
    hG.comp (contDiff_lensSqueeze _) hb
      (fun u y => by simp [lensSqueeze, lensHeight, Real.sin_add_two_pi])
      (lensSqueeze_injective hεε) (bijective_fderiv_lensSqueeze hεε)
  refine ⟨_, hband, fun s => congrArg G (lensSqueeze_fixed hεε s).1,
    fun s => congrArg G (lensSqueeze_fixed hεε s).2, fun p => ?_, fun p => ⟨_, hb p, rfl⟩⟩
  obtain ⟨m, hm⟩ := exists_turn_mem p.1
  rw [show p = (p.1, p.2) from rfl, ← hband.periodic_int m]
  obtain ⟨t, ht, ht'⟩ := exists_abs_lensSqueeze_sub_lt hεε (p.1 + m * (2 * π), p.2)
  refine hεU (Metric.mem_thickening_iff.2 ⟨(p.1 + m * (2 * π), t), ⟨ht, Ico_subset_Icc_self hm,
    abs_le.1 ((abs_le_of_mem_lensHull ht).trans (by norm_num))⟩, ?_⟩)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by simpa [lensSqueeze] using hε, ht'.trans_le (min_le_left _ _)⟩

omit [RiemannSurface S] in
/-- The points of a band between its core and the wave form a compact set. -/
theorem isCompact_image_lensHull (hG : IsBand G) : IsCompact (G '' lensHull) := by
  suffices e : G '' lensHull = G '' (lensHull ∩ Icc 0 (2 * π) ×ˢ Icc (-1) 1) from
    e ▸ isCompact_lensHull_inter.image hG.contMDiff.continuous
  refine Subset.antisymm ?_ (image_mono inter_subset_left)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨m, hm⟩ := exists_turn_mem p.1
  exact ⟨_, ⟨turn_mem_lensHull hp m, Ico_subset_Icc_self hm,
    abs_le.1 ((abs_le_of_mem_lensHull hp).trans (by norm_num))⟩, hG.periodic_int m _ _⟩

/-- **Bands with disjoint curves can be made disjoint.**  Let in each band a set `A` be the core and
a set `B` the wave, and let the bands avoid the cores and waves of the others.  Then there are
disjoint bands with these cores and waves. -/
theorem exists_isBandFamily_of_lenses {ι : Type*} [Finite ι] {A B K : Set S}
    {G : ι → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hA : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ A ↔ p.2 = 0))
    (hB : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ B ↔ p.2 = lensHeight p.1))
    (hcore : ∀ i j, i ≠ j → ∀ (s : ℝ) (q : ℝ × ℝ), |q.2| < 1 → G j q ≠ G i (s, 0))
    (hwave : ∀ i j, i ≠ j → ∀ (s : ℝ) (q : ℝ × ℝ), |q.2| < 1 → G j q ≠ G i (s, lensHeight s))
    (hK : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) :
    ∃ H : ι → ℝ × ℝ → S, IsBandFamily K H ∧ (∀ i s, H i (s, 0) = G i (s, 0)) ∧
      ∀ i s, H i (s, lensHeight s) = G i (s, lensHeight s) := by
  have hP : ∀ i, IsCompact (G i '' lensHull) := fun i => isCompact_image_lensHull (hG i)
  have h1 : ∀ {p : ℝ × ℝ}, p ∈ lensHull → |p.2| < 1 := fun hp =>
    (abs_le_of_mem_lensHull hp).trans_lt (by norm_num)
  -- the open part between the curves
  set O : Set (ℝ × ℝ) := {p | |p.2 - lensHeight p.1 / 2| < |lensHeight p.1 / 2|}
  have hO : IsOpen O := isOpen_lt (continuous_snd.sub continuous_half_lensHeight).abs
    continuous_half_lensHeight.abs
  have hOsub : O ⊆ lensHull := fun p hp => (show _ < |lensHeight p.1 / 2| from hp).le
  have hcases : ∀ {p : ℝ × ℝ}, p ∈ lensHull → p ∈ O ∨ p.2 = 0 ∨ p.2 = lensHeight p.1 :=
    fun {p} hp => by
      rcases lt_or_eq_of_le (show |p.2 - lensHeight p.1 / 2| ≤ |lensHeight p.1 / 2| from hp)
        with h | h
      · exact Or.inl h
      · rcases abs_eq_abs.1 h with h | h
        exacts [Or.inr (Or.inr (by linarith)), Or.inr (Or.inl (by linarith))]
  have hdis : ∀ i j, i ≠ j → Disjoint (G i '' lensHull) (G j '' lensHull) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨s, y⟩, hp, rfl⟩ ⟨q, hq, he⟩
    have hy0 : y ≠ 0 := fun h => hcore i j hij s q (h1 hq) (he.trans (by rw [h]))
    have hyw : y ≠ lensHeight s := fun h => hwave i j hij s q (h1 hq) (he.trans (by rw [h]))
    have hneg : y * (y - lensHeight s) < 0 := by
      refine lt_of_le_of_ne ?_ (mul_ne_zero hy0 (sub_ne_zero.2 hyw))
      have h := sq_le_sq.2 (show |y - lensHeight s / 2| ≤ |lensHeight s / 2| from hp)
      nlinarith
    -- the fibre to the core stays between the curves of the other band
    set C : Set S := (fun τ : ℝ => G i (s, τ * y)) '' Ioc 0 1
    have hf : Continuous fun τ : ℝ => G i (s, τ * y) :=
      (hG i).contMDiff.continuous.comp (by fun_prop)
    have hCoff : ∀ x ∈ C, x ∉ A ∧ x ∉ B := by
      rintro _ ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
      have hτ : |τ * y| < 1 := by
        rw [abs_mul, abs_of_pos hτ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hτ1).trans_lt (h1 hp)
      refine ⟨fun h => mul_ne_zero hτ0.ne' hy0 ((hA i (s, τ * y) hτ).1 h), fun h => ?_⟩
      have h' : τ * y = lensHeight s := (hB i (s, τ * y) hτ).1 h
      rw [← h'] at hneg
      linarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 hτ1),
        show y ^ 2 * (1 - τ) = y * (y - τ * y) by ring]
    have hx : G i (s, y) ∈ C := ⟨1, ⟨one_pos, le_rfl⟩, by simp⟩
    have hCO : C ⊆ G j '' O := by
      refine (isPreconnected_Ioc.image _ hf.continuousOn).subset_left_of_subset_union
        ((hG j).isOpen_image hO fun p hp => h1 (hOsub hp)) (hP j).isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono hOsub)) (fun x hxC => ?_)
        ⟨_, hx, ?_⟩
      · by_cases hm : x ∈ G j '' lensHull
        · obtain ⟨r, hr, rfl⟩ := hm
          rcases hcases hr with h | h | h
          exacts [Or.inl (mem_image_of_mem _ h), absurd ((hA j r (h1 hr)).2 h) (hCoff _ hxC).1,
            absurd ((hB j r (h1 hr)).2 h) (hCoff _ hxC).2]
        · exact Or.inr hm
      · rcases hcases hq with h | h | h
        exacts [he ▸ mem_image_of_mem _ h, absurd (he ▸ (hA j q (h1 hq)).2 h) (hCoff _ hx).1,
          absurd (he ▸ (hB j q (h1 hq)).2 h) (hCoff _ hx).2]
    obtain ⟨r, hr, hre⟩ : G i (s, 0) ∈ G j '' lensHull := by
      have h := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [zero_mul] at h
      refine (hP j).isClosed.mem_of_tendsto h ?_
      filter_upwards [Ioc_mem_nhdsGT one_pos] with τ hτ
      exact image_mono hOsub (hCO (mem_image_of_mem _ hτ))
    exact hcore i j hij s r (h1 hr) hre
  choose U V hU hV hPU hPV hUV using fun i j (hij : i ≠ j) =>
    SeparatedNhds.of_isCompact_isCompact (hP i) (hP j) (hdis i j hij)
  classical
  choose H hH h0 hw hHU hHG using fun i => exists_squeezed (hG i)
    (U := ⋂ j, if hij : i ≠ j then U i j hij ∩ V j i hij.symm else univ)
    (isOpen_iInter_of_finite fun j => by
      split_ifs with hij
      exacts [(hU i j hij).inter (hV j i hij.symm), isOpen_univ])
    fun p hp => mem_iInter.2 fun j => by
      split_ifs with hij
      exacts [⟨hPU i j hij (mem_image_of_mem _ hp), hPV j i hij.symm (mem_image_of_mem _ hp)⟩,
        trivial]
  refine ⟨H, ⟨hH, fun i j p q _ _ he => ?_, fun i p _ => ?_⟩, h0, hw⟩
  · by_contra hij
    have h₁ := mem_iInter.1 (hHU i p) j
    have h₂ := mem_iInter.1 (hHU j q) i
    rw [dif_pos hij] at h₁
    rw [dif_pos (Ne.symm hij), ← he] at h₂
    exact disjoint_left.1 (hUV i j hij) h₁.1 h₂.2
  · obtain ⟨q, hq, e⟩ := hHG i p
    rw [e]
    exact hK i q hq

end FurtherProofs.ContactClass

end

/-
Limits of discs whose end at infinity stays at a bounded distance.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Concentration
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LocalLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeveralPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Turn

/-!
# Limits of discs turned about

Möbius transformations that do not carry bounded points to infinity are nearly affine.  If those
that move discs nearly to a disc `w` are not, then a subsequence of the discs converges, in affine
coordinates, to `w` turned about.  It does so up to the real line, but for finitely many points.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.halfAction_nonneg`: half circles around positive ends.
* `KnotContact.Compactness.IsSetting.exists_subseq_sdiff`: limits of discs up to the real line.
* `KnotContact.Compactness.IsSetting.tendsto_halfAction_sdiff`: the actions of half circles.
* `KnotContact.Compactness.exists_affine_of_eventually_lt`: nearly affine transformations.
* `KnotContact.Compactness.exists_tendsto_turned`: the limits in affine coordinates.
* `KnotContact.Compactness.HasCylinderEnds.exists_turned`: a disc turned about, near the origin.
-/

open Set Filter Topology MeasureTheory Metric Bornology UpperHalfPlane
open scoped ContDiff ENNReal MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {w : ℂ → Phase}
  {c : ι}

section

variable {T : Target} {Z : Finset ℝ} {e : ℝ → ι}

/-- The action of a half circle of a disc is nonnegative if those of the punctures inside are. -/
theorem HasCylinderEnds.halfAction_nonneg (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) {x r : ℝ} (hr : 0 < r)
    (hpos : ∀ a ∈ Z, |a - x| < r → 0 ≤ V.action (e a)) (hZ : ∀ a ∈ Z, |a - x| ≠ r) :
    0 ≤ T.halfAction w x r := by
  set I := Z.filter fun a => |a - x| < r with hI
  have hI' : ∀ a ∈ I, a ∈ Z ∧ |a - x| < r := fun a ha => Finset.mem_filter.1 ha
  have h1 : Tendsto (fun s => ∑ a : I, T.halfAction w a s) (𝓝[>] 0) (𝓝 (∑ a : I, V.action (e a))) :=
    tendsto_finsetSum _ fun a _ => hw.ends_action a (hI' a a.2).1
  refine (Finset.sum_nonneg fun (a : I) _ => hpos a (hI' a a.2).1 (hI' a a.2).2).trans
    (le_of_tendsto h1 ?_)
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a ∈ I, |a - x| + s < r := (eventually_all_finset I).2 fun a ha =>
    nhdsWithin_le_nhds ((gt_mem_nhds (sub_pos.2 (hI' a ha).2)).mono fun s hs => by linarith)
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a ∈ I, ∀ b ∈ I, a ≠ b → s + s < |a - b| :=
    (eventually_all_finset I).2 fun a _ => (eventually_all_finset I).2 fun b _ =>
      eventually_imp_distrib_left.2 fun hab => nhdsWithin_le_nhds
        ((gt_mem_nhds (half_pos (abs_pos.2 (sub_ne_zero.2 hab)))).mono fun s hs => by linarith)
  filter_upwards [h2, h3, self_mem_nhdsWithin] with s h2 h3 hs
  refine (h.isFamily.energy_eq h.isLagrangianCone hT hw.toIsCurve (p := fun a : I => a)
    (s := fun _ => s) hr (fun _ => hs) (fun a => h2 a a.2)
    (fun a b hab => h3 a a.2 b b.2 fun h => hab (Subtype.ext h)) ?_).1
  rintro z ⟨⟨hz, hz'⟩, -⟩ a ha rfl
  have h4 : |a - x| ≤ r := by
    rwa [mem_closedBall_iff_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
  exact hz' (mem_iUnion.2 ⟨⟨a, Finset.mem_filter.2 ⟨ha, h4.lt_of_ne (hZ a ha)⟩⟩, mem_ball_self hs⟩)

/-- The energy of a disc and the absolute values of the actions at its punctures, as a measure. -/
def discMass (V : Cylinders ι) (T : Target) (Z : Finset ℝ) (e : ℝ → ι) (w : ℂ → Phase) :
    Measure ℂ :=
  T.energyMeasure upperHalf w + ∑ a ∈ Z, ENNReal.ofReal |V.action (e a)| • Measure.dirac (a : ℂ)

theorem HasCylinderEnds.discMass_univ (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) : discMass V T Z e w univ =
      ENNReal.ofReal (V.action c - ∑ a ∈ Z, V.action (e a) + ∑ a ∈ Z, |V.action (e a)|) := by
  obtain ⟨h1, h2⟩ := hw.isEndDisc.energyMeasure_univ h hT
  rw [sum_orderEmbOfFin Z e V.action] at h1 h2
  rw [discMass, Measure.add_apply, h2, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _,
    ← ENNReal.ofReal_add (sub_nonneg.2 h1) (Finset.sum_nonneg fun a _ => abs_nonneg _)]

/-- Small circles avoid finitely many points. -/
theorem eventually_forall_norm_ne {F : Set ℂ} (hF : F.Finite) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ F, ‖z‖ ≠ r := by
  refine (eventually_all_finite hF).2 fun z _ => ?_
  rcases eq_or_ne ‖z‖ 0 with hz | hz
  · exact hz ▸ eventually_mem_nhdsWithin.mono fun r hr => ne_of_lt hr
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz.symm)] with r hr using hr.symm

/-- **A disc turned about** is a curve near the origin, and its half circles about the origin have
negative actions if its end at infinity is positive. -/
theorem HasCylinderEnds.exists_turned (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) (hc : 0 < V.action c) (ξ : ℝ) :
    ∃ D : Set ℂ, Dᶜ.Finite ∧ IsCurve T.acs L upperHalf D (fun z => w (ξ - z⁻¹)) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, T.halfAction (fun z => w (ξ - z⁻¹)) 0 r < 0 := by
  have him : ∀ z : ℂ, (ξ - z⁻¹).im = z.im / Complex.normSq z := fun z => by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, neg_div]
    ring
  set D : Set ℂ := {z | z ≠ 0 ∧ ∀ a ∈ Z, ξ - z⁻¹ ≠ (a : ℂ)} with hD
  have hDfin : Dᶜ.Finite := by
    refine ((Z.finite_toSet.image fun a : ℝ => ((ξ - a : ℂ))⁻¹).insert 0).subset fun z hz => ?_
    by_contra hz'
    rw [mem_insert_iff, not_or] at hz'
    refine hz ⟨hz'.1, fun a ha haz => hz'.2 ⟨a, ha, ?_⟩⟩
    simp only [← haz, sub_sub_cancel, inv_inv]
  have hDo : IsOpen D := isClosed_compl_iff.1 hDfin.isClosed
  have hφD : DifferentiableOn ℂ (fun z : ℂ => ξ - z⁻¹) D := fun z hz =>
    ((differentiableAt_inv hz.1).const_sub _).differentiableWithinAt
  have hm : MapsTo (fun z : ℂ => ξ - z⁻¹) (D ∩ upperHalf)
      ({z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf) := fun z hz =>
    ⟨hz.1.2, (div_nonneg hz.2 (Complex.normSq_nonneg z)).trans_eq (him z).symm⟩
  refine ⟨D, hDfin, hw.toIsCurve.comp (h.isFamily.apply_apply _ hT)
    (fun z hz => uniqueDiffWithinAt_upper hz) hDo hφD hm fun z hz => ⟨hz.1.2, ?_⟩, ?_⟩
  · rw [frontier_upperHalf] at hz ⊢
    exact (him z).trans (by rw [hz.2, zero_div])
  · have h3 := ((hw.tendsto_halfAction h hT ξ).comp tendsto_inv_nhdsGT_zero).neg
    filter_upwards [h3.eventually_lt_const (neg_neg_of_pos hc), eventually_forall_norm_ne hDfin,
      self_mem_nhdsWithin] with r h3 h1 hr
    exact (halfAction_turn_zero hw.toIsCurve (h.isFamily.contDiffOn_weight _ hT).continuousOn hDo
      hφD hm hr fun z hz => not_not.1 fun hzD => h1 z hzD hz).trans_lt h3

end

/-! ### Limits up to the real line -/

section

variable {T : ℕ → Target} {T' : Target} {Z : ℕ → Finset ℝ} {e : ℕ → ℝ → ι} {u : ℕ → ℂ → Phase}
  {D : Set ℂ}

/-- **Limits up to the real line.**  Discs of bounded energy and actions that converge, in the open
half plane, to a curve have a subsequence that converges to it up to the real line, without
punctures, but for finitely many points. -/
theorem IsSetting.exists_subseq_sdiff (h : IsSetting 𝒯 L R V) (hT : ∀ n, T n ∈ 𝒯)
    (hu : ∀ n, HasCylinderEnds (T n) L R V (Z n) c (e n) (u n)) {M : ℝ}
    (hM : ∀ n, V.action c - ∑ a ∈ Z n, V.action (e n a) + ∑ a ∈ Z n, |V.action (e n a)| ≤ M)
    (hw : IsCurve T'.acs L upperHalf D w)
    (hconv : ∀ z : ℂ, 0 < z.im → Tendsto (fun n => u n z) atTop (𝓝 (w z))) :
    ∃ (φ : ℕ → ℕ) (S : Finset ℂ), StrictMono φ ∧
      (∀ z ∉ S, ∃ r > 0, ∀ᶠ n in atTop, ∀ a ∈ Z (φ n), (a : ℂ) ∉ ball z r) ∧
        TendstoSmoothlyOn upperHalf (D \ S) (fun n => u (φ n)) w := by
  obtain ⟨ℓ, hℓ, hℓ'⟩ := h.exists_lt_abs_action
  obtain ⟨φ, S, hφ, -, hS⟩ := exists_subseq_measure_ball_lt ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 hℓ).ne' fun n =>
      ((hu n).discMass_univ h (hT n)).trans_le (ENNReal.ofReal_le_ofReal (hM n))
  have hgood : ∀ z ∉ S, ∃ r > 0, ∀ᶠ n in atTop, (∀ a ∈ Z (φ n), (a : ℂ) ∉ ball z r) ∧
      (T (φ n)).energy upperHalf (ball z r) (u (φ n)) ≤ ENNReal.ofReal ℓ := fun z hz => by
    obtain ⟨r, hr, h1⟩ := hS z hz
    refine ⟨r, hr, h1.mono fun n hn => ⟨fun a ha haz => hn.not_ge ?_, ?_⟩⟩
    · rw [discMass, Measure.add_apply, Measure.finsetSum_apply]
      refine (ENNReal.ofReal_le_ofReal (hℓ' (e (φ n) a)).le).trans (le_add_left (le_trans ?_
        (Finset.single_le_sum (fun _ _ => zero_le) ha)))
      simp [haz]
    · rw [← Target.energyMeasure_apply _ _ isOpen_ball.measurableSet]
      exact (Measure.le_add_right le_rfl _).trans hn.le
  have hsub : D \ S ∩ upperHalf ⊆ D ∩ upperHalf := inter_subset_inter_left _ sdiff_subset
  refine ⟨φ, S, hφ, fun z hz => (hgood z hz).imp fun r hr => ⟨hr.1, hr.2.mono fun n => And.left⟩,
    h.tendstoSmoothlyOn (E := ℓ) hℓ' (hw.isOpen.sdiff S.finite_toSet.isClosed) (fun n => hT (φ n))
      (fun z hz => ?_) (hw.contDiffOn.continuousOn.mono hsub) (hw.mapsTo.mono_left hsub)
        fun z _ hz => (hconv z hz).comp hφ.tendsto_atTop⟩
  obtain ⟨r, hr, h1⟩ := hgood z hz.1.2
  refine ⟨r, hr, h1.mono fun n hn => (hu _).toIsBoundedCurve.mono isOpen_ball ?_,
    Or.inl (h1.mono fun n hn => hn.2)⟩
  rintro _ hy a ha rfl
  exact hn.1 a ha hy

/-- The actions of half circles that avoid the exceptional points converge. -/
theorem IsSetting.tendsto_halfAction_sdiff (h : IsSetting 𝒯 L R V) (hT : ∀ n, T n ∈ 𝒯)
    (hT' : T' ∈ 𝒯) (hTT' : TendstoTarget T T')
    (hu : ∀ n, HasCylinderEnds (T n) L R V (Z n) c (e n) (u n))
    (hw : IsCurve T'.acs L upperHalf D w) {S : Finset ℂ}
    (hS : ∀ z ∉ S, ∃ r > 0, ∀ᶠ n in atTop, ∀ a ∈ Z n, (a : ℂ) ∉ ball z r)
    (hlim : TendstoSmoothlyOn upperHalf (D \ S) u w) {x r : ℝ} (hr : 0 < r)
    (hcirc : ∀ z : ℂ, ‖z - x‖ = r → z ∈ D \ S) :
    (∀ᶠ n in atTop, ∀ a ∈ Z n, |a - x| ≠ r) ∧
      Tendsto (fun n => (T n).halfAction (u n) x r) atTop (𝓝 (T'.halfAction w x r)) := by
  have hsub : D \ S ∩ upperHalf ⊆ D ∩ upperHalf := inter_subset_inter_left _ sdiff_subset
  obtain ⟨r₁, hr₁, h1⟩ := hS ((x + r : ℝ) : ℂ) (hcirc _ (by simp [abs_of_pos hr])).2
  obtain ⟨r₂, hr₂, h2⟩ := hS ((x - r : ℝ) : ℂ) (hcirc _ (by simp [abs_of_pos hr])).2
  set O := {z : ℂ | 0 < z.im} ∪ (ball ((x + r : ℝ) : ℂ) r₁ ∪ ball ((x - r : ℝ) : ℂ) r₂) with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_ball.union isOpen_ball)
  have hcirc' : ∀ z ∈ upperHalf, ‖z - x‖ = r → z ∈ D \ S ∩ O := fun z hz hzr => by
    refine ⟨hcirc z hzr, ?_⟩
    rcases (show 0 ≤ z.im from hz).eq_or_lt with h0 | h0
    · obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : ℂ) = z := ⟨z.re, Complex.ext rfl h0⟩
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzr
      rcases eq_or_eq_neg_of_abs_eq hzr with ha | ha
      · obtain rfl : a = x + r := by linarith
        exact Or.inr (Or.inl (mem_ball_self hr₁))
      · obtain rfl : a = x - r := by linarith
        exact Or.inr (Or.inr (mem_ball_self hr₂))
    · exact Or.inl h0
  have hoff : ∀ᶠ n in atTop, ∀ a ∈ Z n, (a : ℂ) ∉ O := by
    filter_upwards [h1, h2] with n h1 h2 a ha haO
    rcases haO with h0 | h0 | h0
    · exact lt_irrefl _ (h0.out.trans_eq (Complex.ofReal_im a))
    · exact h1 a ha h0
    · exact h2 a ha h0
  refine ⟨hoff.mono fun n hn a ha har => hn a ha (hcirc' a (by simp [upperHalf]) ?_).2, ?_⟩
  · rwa [← Complex.ofReal_sub, Complex.norm_real]
  · refine TendstoSmoothlyOn.tendsto_halfAction (D := D \ S ∩ O)
      (fun k => (hlim k).mono (inter_subset_inter_left _ inter_subset_left))
      (hw.contDiffOn.mono ((inter_subset_inter_left _ inter_subset_left).trans hsub))
      (hw.mapsTo.mono_left ((inter_subset_inter_left _ inter_subset_left).trans hsub))
      (hoff.mono fun n hn => ?_) ((hw.isOpen.sdiff S.finite_toSet.isClosed).inter hOo) hTT'
      (h.isFamily.contDiffOn_weight _ hT') (fun n => h.isFamily.contDiffOn_weight _ (hT n))
      tendsto_const_nhds tendsto_const_nhds hr hcirc'
    have hsub' : D \ S ∩ O ∩ upperHalf ⊆ {z | ∀ a ∈ Z n, z ≠ (a : ℂ)} ∩ upperHalf := by
      refine inter_subset_inter_left _ ?_
      rintro _ hz a ha rfl
      exact hn a ha hz.2
    exact ⟨(hu _).contDiffOn.mono hsub', (hu _).mapsTo.mono_left hsub'⟩

end

/-! ### Möbius transformations -/

/-- A Möbius transformation that carries a bounded point to infinity, in affine coordinates. -/
theorem coe_smul_sub_inv (g : SL(2, ℝ)) (hg : g 1 0 ≠ 0) {y : ℍ} {z : ℂ} (hz : z ≠ 0)
    (hy : (y : ℂ) = (-(g 1 1 / g 1 0) : ℝ) - z⁻¹) :
    ((g • y : ℍ) : ℂ) = (g 0 0 / g 1 0 : ℝ) + ((g 1 0 ^ 2)⁻¹ : ℝ) * z := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two, g.det_coe]
  have hdet' : (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) = 1 := by exact_mod_cast hdet
  have hg' : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
  have h1 : (g 1 0 : ℂ) * y + g 1 1 = -(g 1 0 / z) := by
    rw [hy]
    push_cast
    field_simp
    ring
  have h2 : ((g • y : ℍ) : ℂ) = (g 0 0 * y + g 0 1) / (g 1 0 * y + g 1 1) := by
    rw [coe_specialLinearGroup_apply]
    simp
  rw [h2, h1, hy]
  push_cast
  field_simp
  linear_combination z * hdet'

/-- **Limits in affine coordinates.**  If Möbius transformations that move the maps `u n` nearly to
`w` carry bounded points to infinity, a subsequence of the maps, in affine coordinates, converges to
`w` turned about. -/
theorem exists_tendsto_turned {u : ℕ → ℂ → Phase} {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {W : HalfMap} (hW : ∀ z : ℍ, W z = w z) {g : ℕ → SL(2, ℝ)}
    {s : ℕ → ℝ} (hconv : Tendsto (fun n => (U n).move (g n) (s n)) atTop (𝓝 W)) {M : ℝ}
    (hM : ∃ᶠ n in atTop, ¬M * |g n 1 0| < |g n 1 1|) :
    ∃ (φ : ℕ → ℕ) (ξ : ℝ) (p t : ℕ → ℝ), StrictMono φ ∧ (∀ n, 0 < t n) ∧
      ∀ z : ℂ, 0 < z.im → Tendsto (fun n => scaleFibre (s (φ n)) (u (φ n) (p n + t n * z))) atTop
        (𝓝 (w (ξ - z⁻¹))) := by
  obtain ⟨φ, hφ, h0⟩ := extraction_of_frequently_atTop hM
  have hg : ∀ n, g (φ n) 1 0 ≠ 0 := fun n hn => h0 n <| by
    have h1 := (g (φ n)).det_coe
    rw [Matrix.det_fin_two, hn, mul_zero, sub_zero] at h1
    rw [hn, abs_zero, mul_zero, abs_pos]
    exact right_ne_zero_of_mul_eq_one h1
  have hmem : ∀ n, -(g (φ n) 1 1 / g (φ n) 1 0) ∈ Icc (-M) M := fun n => by
    rw [mem_Icc, ← abs_le, abs_neg, abs_div, div_le_iff₀ (abs_pos.2 (hg n))]
    exact not_lt.1 (h0 n)
  obtain ⟨ξ, -, ψ, hψ, hξ⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨φ ∘ ψ, ξ, fun n => g (φ (ψ n)) 0 0 / g (φ (ψ n)) 1 0, fun n => (g (φ (ψ n)) 1 0 ^ 2)⁻¹,
    hφ.comp hψ, fun n => by have := hg (ψ n); positivity, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hz.ne' (h ▸ Complex.zero_im)
  have him : ∀ x : ℝ, 0 < (x - z⁻¹ : ℂ).im := fun x => by
    have := div_pos hz (Complex.normSq_pos.2 hz0)
    rwa [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, neg_div, zero_sub, neg_neg]
  have hy : Tendsto (fun n => (⟨_, him (-(g (φ (ψ n)) 1 1 / g (φ (ψ n)) 1 0))⟩ : ℍ)) atTop
      (𝓝 ⟨_, him ξ⟩) := isEmbedding_coe.tendsto_nhds_iff.2
    (((Complex.continuous_ofReal.tendsto ξ).comp hξ).sub_const z⁻¹)
  have h5 := (hconv.comp (hφ.comp hψ).tendsto_atTop).eval hy
  rw [hW] at h5
  refine h5.congr fun n => ?_
  rw [← coe_smul_sub_inv (y := ⟨_, him _⟩) _ (hg _) hz0 rfl, ← hU]
  rfl

/-- A lower triangular matrix. -/
def shear (t : ℝ) : SL(2, ℝ) :=
  ⟨!![1, 0; t, 1], by simp⟩

theorem tendsto_shear : Tendsto shear (𝓝 0) (𝓝 1) := by
  have h1 : Continuous shear := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h2 : shear 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  exact h2 ▸ h1.tendsto 0

/-- Möbius transformations that do not carry bounded points to infinity are nearly affine. -/
theorem exists_affine_of_eventually_lt {g : ℕ → SL(2, ℝ)}
    (h : ∀ M : ℝ, ∀ᶠ n in atTop, M * |g n 1 0| < |g n 1 1|) :
    ∃ k : ℕ → SL(2, ℝ), (∀ n, (k n) 1 0 = 0) ∧ Tendsto (fun n => (g n)⁻¹ * k n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => -(g n 1 0 / g n 1 1)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (h ε⁻¹).mono fun n hn => ?_
    have hd : 0 < |g n 1 1| := (mul_nonneg (inv_nonneg.2 hε.le) (abs_nonneg _)).trans_lt hn
    rw [Real.dist_eq, sub_zero, abs_neg, abs_div, div_lt_iff₀ hd]
    rwa [inv_mul_lt_iff₀ hε] at hn
  refine ⟨fun n => if g n 1 1 = 0 then 1 else g n * shear (-(g n 1 0 / g n 1 1)), fun n => ?_, ?_⟩
  · beta_reduce
    split_ifs with h0
    · simp
    · rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      simp [shear]
      field_simp
      ring
  · refine (tendsto_shear.comp h1).congr' ((h 0).mono fun n hn => ?_)
    rw [zero_mul, abs_pos] at hn
    beta_reduce
    rw [if_neg hn, inv_mul_cancel_left]
    rfl

end KnotContact.Compactness

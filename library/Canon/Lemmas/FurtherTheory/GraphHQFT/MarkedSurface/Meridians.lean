/-
Loops around the marked points of a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Planar
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Tracks

/-!
# Loops around marked points

A path that arrives in a marked point has exactly one element `μ_γ`, and homotopic paths have the
same one.

## Main definitions

* `MarkedSurface.spin`: the loop once around a marked point, from a point close to it.
* `MarkedSurface.Track.meridian`: the element `μ_γ` of a track.

## Main results

* `MarkedSurface.Arrival.existsUnique_isMeridian`: existence and uniqueness of `μ_γ`.
* `MarkedSurface.Arrival.IsMeridian.of_homotopic`: homotopic paths have the same `μ_γ`.
* `MarkedSurface.Arrival.IsMeridian.comp`: the loops `μ` of `β γ` and `γ` are conjugate by `β`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

section Rotation

theorem rot_of_cos_eq_one {θ : ℝ} (hc : Real.cos θ = 1) (w : EuclideanSpace ℝ (Fin 2)) :
    rot θ w = w := by
  have hs : Real.sin θ = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl hc)
  ext i
  fin_cases i <;> simp [rot, hc, hs]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

theorem turn_eq (a m : M) (θ : ℝ) : turn a m θ = (extChartAt (𝓡 2) a).symm
    (extChartAt (𝓡 2) a a + rot θ (extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a)) :=
  rfl

theorem turn_of_cos_eq_one {a m : M} (hm : m ∈ (extChartAt (𝓡 2) a).source) {θ : ℝ}
    (hθ : Real.cos θ = 1) : turn a m θ = m := by
  rw [turn_eq, rot_of_cos_eq_one hθ, add_sub_cancel, (extChartAt (𝓡 2) a).left_inv hm]

end Rotation

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks} {r : ℝ}

/-- The points other than `a` of the disc of radius `r` around the marked point `a` in its chart. -/
def punctured (a : M.marks) (r : ℝ) : Set M.M :=
  {m | m ∈ (extChartAt (𝓡 2) (a : M.M)).source ∧
    ‖extChartAt (𝓡 2) (a : M.M) m - extChartAt (𝓡 2) (a : M.M) a‖ ∈ Ioo 0 r}

theorem sector_subset_punctured {κ : ℝ} : sector (M.direction a) κ r ⊆ punctured a r :=
  fun _ h => ⟨h.1, norm_pos_iff.2 (ne_zero_of_mem_cone h.2), h.2.1⟩

theorem punctured_subset (hr : IsSmall a r) : punctured a r ⊆ M.marksᶜ := by
  rintro m ⟨hm, h₀, hm'⟩ h
  have h' := (hr.2 (extChartAt (𝓡 2) (a : M.M) m) (mem_ball_iff_norm.2 hm')).2
  rw [(extChartAt (𝓡 2) (a : M.M)).left_inv hm] at h'
  rw [h' h, sub_self, norm_zero] at h₀
  exact lt_irrefl _ h₀

/-- A point of the punctured disc, given by its place in the chart. -/
theorem symm_mem_punctured (hr : IsSmall a r) {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ∈ Ioo 0 r) :
    (extChartAt (𝓡 2) (a : M.M)).symm (extChartAt (𝓡 2) (a : M.M) a + w) ∈ punctured a r := by
  have ht := (hr.2 (extChartAt (𝓡 2) (a : M.M) a + w)
    (by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hw.2)).1
  refine ⟨(extChartAt (𝓡 2) (a : M.M)).map_target ht, ?_⟩
  rwa [(extChartAt (𝓡 2) (a : M.M)).right_inv ht, add_sub_cancel_left]

theorem turn_mem (hr : IsSmall a r) {m : M.M} (hm : m ∈ punctured a r) (θ : ℝ) :
    turn (a : M.M) m θ ∈ punctured a r :=
  symm_mem_punctured hr (w := rot θ _) ((norm_rot θ _).symm ▸ hm.2)

theorem continuousOn_turn (hr : IsSmall a r) :
    ContinuousOn (fun z : M.M × ℝ => turn (a : M.M) z.1 z.2) (punctured a r ×ˢ univ) := by
  let c := extChartAt (𝓡 2) (a : M.M)
  have h₁ : ContinuousOn (fun z : M.M × ℝ => (z.2, c z.1 - c a)) (punctured a r ×ˢ univ) :=
    continuousOn_snd.prodMk (((continuousOn_extChartAt (a : M.M)).comp continuousOn_fst
      fun z hz => hz.1.1).sub continuousOn_const)
  have h₂ := continuous_rot.comp_continuousOn h₁
  refine (continuousOn_extChartAt_symm (a : M.M)).comp (continuousOn_const.add h₂)
    fun z hz => (hr.2 _ ?_).1
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  exact (norm_rot _ _).trans_lt hz.1.2.2

/-- The direction in which `μ_γ` turns in the chart: `1` for counterclockwise, `-1` for
clockwise. -/
def spinSign (a : M.marks) : ℝ :=
  (if M.sign a then -1 else 1) * ((M.orientation.sign a : ℤ) : ℝ)

theorem cos_spinSign_mul (a : M.marks) (θ : ℝ) : Real.cos (spinSign a * θ) = Real.cos θ := by
  rcases Int.units_eq_one_or (M.orientation.sign a) with h | h <;>
    by_cases h' : M.sign a <;> simp [spinSign, h, h']

/-- The loop once around a marked point from a point `b` close to it. -/
def spin (hr : IsSmall a r) {b : ↥M.marksᶜ} (hb : (b : M.M) ∈ punctured a r) : Path b b where
  toFun s := ⟨turn (a : M.M) b (spinSign a * (2 * Real.pi * s)),
    punctured_subset hr (turn_mem hr hb _)⟩
  continuous_toFun := ((continuousOn_turn hr).comp_continuous (f := fun s : unitInterval =>
    ((b : M.M), spinSign a * (2 * Real.pi * s))) (by fun_prop) fun s => ⟨hb, trivial⟩).subtype_mk _
  source' := Subtype.ext (turn_of_cos_eq_one hb.1 (by simp))
  target' := Subtype.ext (turn_of_cos_eq_one hb.1 (by rw [cos_spinSign_mul]; simp))

/-- The loops around a marked point from two points close to it differ by a path between them. -/
theorem spin_homotopic (hr : IsSmall a r) {b b' : ↥M.marksᶜ} (hb : (b : M.M) ∈ punctured a r)
    (hb' : (b' : M.M) ∈ punctured a r) (ρ : Path b b') (hρ : ∀ s, (ρ s : M.M) ∈ punctured a r) :
    ((ρ.trans (spin hr hb')).trans ρ.symm).Homotopic (spin hr hb) := by
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let f : ℝ × ℝ → M.M := fun z =>
    turn (a : M.M) (ρ (projIcc 0 1 zero_le_one z.1)) (spinSign a * (2 * Real.pi * z.2))
  have hf : Continuous f := (continuousOn_turn hr).comp_continuous (f := fun z : ℝ × ℝ =>
    ((ρ (projIcc 0 1 zero_le_one z.1) : M.M), spinSign a * (2 * Real.pi * z.2))) (by fun_prop)
    fun z => ⟨hρ _, trivial⟩
  have hs : ∀ s t s' t' q, seg s t s' t' q ∈ K := fun s t s' t' q =>
    ⟨Subtype.prop (mix s s' q), Subtype.prop (mix t t' q)⟩
  have hfe : ∀ s t : unitInterval, f (s, t) = turn (a : M.M) (ρ s) (spinSign a *
    (2 * Real.pi * t)) := fun s t => by simp [f]
  refine homotopic_of_convex (convex_Icc 0 1 |>.prod (convex_Icc 0 1)) hf.continuousOn
    (S := M.marksᶜ) (fun z _ => punctured_subset hr (turn_mem hr (hρ _) _))
    (((seg 0 0 1 0).trans (seg 1 0 1 1)).trans (seg 1 1 0 1)).continuous (seg 0 0 0 1).continuous
    (trans_mem (trans_mem (hs _ _ _ _) (hs _ _ _ _)) (hs _ _ _ _)) (hs _ _ _ _) (by simp)
    (by simp) (trans_eq (trans_eq (fun q => ?_) fun q => ?_) fun q => ?_) fun q => ?_
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, mix_zero, one_mul, turn_of_cos_eq_one (hρ _).1 (by simp)]
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, mix_zero, one_mul, ρ.target]
    rfl
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, turn_of_cos_eq_one (hρ _).1 (by rw [cos_spinSign_mul]; simp)]
    refine congrArg (fun s => (ρ s : M.M)) (Subtype.ext ?_)
    simp [mix]
  · refine Eq.trans ?_ (hfe _ _).symm
    rw [mix_self, mix_zero, one_mul, ρ.source]
    rfl

namespace Arrival

/-- From the time `t` on the path is in the punctured disc. -/
def IsLate (γ : M.Arrival p a) (r : ℝ) (t : unitInterval) : Prop :=
  t < 1 ∧ ∀ s ≥ t, s < 1 → γ.1 s ∈ punctured a r

theorem eventually_isLate (hr : IsSmall a r) (γ : M.Arrival p a) :
    ∀ᶠ t in 𝓝[<] (1 : unitInterval), γ.IsLate r t := by
  have h := γ.2.2 (hasBasis_approach.mem_of_mem (i := (1 / 2, r))
    ⟨⟨by norm_num, by norm_num⟩, hr.1⟩)
  obtain ⟨u, hu, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := unitInterval))).1 h
  filter_upwards [Ioo_mem_nhdsLT (mem_Iio.1 hu)] with t ht
  exact ⟨ht.2, fun s hs hs' => sector_subset_punctured (h ⟨ht.1.trans_le hs, hs'⟩)⟩

/-- The class of the loop that leaves `γ` at the time `t` to go once around the marked point. -/
def around (hr : IsSmall a r) (γ : M.Arrival p a) {t : unitInterval} (ht : γ.IsLate r t) :
    M.Loop p :=
  .mk (((γ.cut t ht.1).trans (spin hr (ht.2 t le_rfl ht.1))).trans (γ.cut t ht.1).symm)

/-- This class does not depend on the time and on the choice of the path in its homotopy class. -/
theorem Homotopic.around_eq (hr : IsSmall a r) {γ γ' : M.Arrival p a} (hγ : γ.Homotopic γ')
    {t t' : unitInterval} (ht : γ.IsLate r t) (ht' : γ'.IsLate r t') :
    γ.around hr ht = γ'.around hr ht' := by
  have hU : punctured a r ∈ approach (a : M.M) (M.direction a) :=
    mem_of_superset (hasBasis_approach.mem_of_mem (i := (1 / 2, r))
      ⟨⟨by norm_num, by norm_num⟩, hr.1⟩) sector_subset_punctured
  obtain ⟨ρ, hρ, h⟩ := hγ.exists_bridge hU ht.1 ht'.1 ht.2 ht'.2
  have h₁ := Path.Homotopic.Quotient.eq.2
    (spin_homotopic hr (ht.2 t le_rfl ht.1) (ht'.2 t' le_rfl ht'.1) ρ hρ)
  have h₂ := Path.Homotopic.Quotient.eq.2 h
  have h₃ := Path.Homotopic.Quotient.eq.2 h.symm₂
  rw [Path.trans_symm] at h₃
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂ h₃
  simp only [around, Path.Homotopic.Quotient.mk_trans, ← h₁, ← h₂, ← h₃,
    Path.Homotopic.Quotient.trans_assoc]

theorem isMeridian_around (hr : IsSmall a r) (γ : M.Arrival p a) {t : unitInterval}
    (ht : γ.IsLate r t) : γ.IsMeridian (γ.around hr ht) := by
  filter_upwards [γ.eventually_isLate hr] with u hu
  exact ⟨_, γ.cut u hu.1, spin hr (hu.2 u le_rfl hu.1), fun _ => rfl, fun _ => rfl,
    (Homotopic.refl γ).around_eq hr hu ht⟩

theorem IsMeridian.eq_around (hr : IsSmall a r) {γ : M.Arrival p a} {μ : M.Loop p}
    (h : γ.IsMeridian μ) {t : unitInterval} (ht : γ.IsLate r t) : μ = γ.around hr ht := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨u, ⟨q, δ, c, hδ, hc, rfl⟩, hu⟩ := (h.and (γ.eventually_isLate hr)).exists
  refine Eq.trans ?_ ((Homotopic.refl γ).around_eq hr hu ht)
  obtain rfl : q = ⟨γ.1 u, γ.2.1 u hu.1⟩ := Subtype.ext (by simpa using hδ 1)
  obtain rfl : δ = γ.cut u hu.1 := Path.ext (funext fun s => Subtype.ext (hδ s))
  obtain rfl : c = spin hr (hu.2 u le_rfl hu.1) := Path.ext (funext fun s => Subtype.ext (hc s))
  rfl

/-- A path that arrives in a marked point has exactly one element `μ_γ`. -/
theorem existsUnique_isMeridian (γ : M.Arrival p a) : ∃! μ, γ.IsMeridian μ := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨t, ht⟩ := (γ.eventually_isLate hr).exists
  exact ⟨_, γ.isMeridian_around hr ht, fun μ h => h.eq_around hr ht⟩

/-- Homotopic paths have the same element `μ_γ`. -/
theorem IsMeridian.of_homotopic {γ γ' : M.Arrival p a} {μ : M.Loop p} (h : γ.IsMeridian μ)
    (hγ : γ.Homotopic γ') : γ'.IsMeridian μ := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨t, ht⟩ := (γ.eventually_isLate hr).exists
  obtain ⟨t', ht'⟩ := (γ'.eventually_isLate hr).exists
  rw [h.eq_around hr ht, hγ.around_eq hr ht ht']
  exact γ'.isMeridian_around hr ht'

/-- The element `μ` of the path `β γ` is conjugate to that of `γ` by `β`. -/
theorem IsMeridian.comp {γ : M.Arrival p a} {μ : M.Loop p} (h : γ.IsMeridian μ)
    (β : Path p.1 p.1) : (γ.comp β).IsMeridian (((Path.Homotopic.Quotient.mk β).trans μ).trans
      (Path.Homotopic.Quotient.mk β).symm) := by
  obtain ⟨r, hr⟩ := exists_isSmall a
  filter_upwards [tendsto_secondHalf (γ.eventually_isLate hr), Ioo_mem_nhdsLT
    (show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) < 1 from
      Subtype.mk_lt_mk.2 (by norm_num))] with t ht ht'
  have h₀ : (1 / 2 : ℝ) < t := ht'.1
  have hs : (secondHalf t : ℝ) = 2 * t - 1 := max_eq_right (by linarith)
  have e : (γ.comp β).1 t = γ.1 (secondHalf t) := by
    refine (Path.trans_apply _ _ _).trans ((dif_neg (not_le.2 h₀)).trans ?_)
    exact congrArg γ.1 (Subtype.ext hs.symm)
  let b : ↥M.marksᶜ := ⟨γ.1 (secondHalf t), γ.2.1 _ ht.1⟩
  let δ : Path p.1 b := ((γ.comp β).cut t ht'.2).cast rfl (Subtype.ext e.symm)
  refine ⟨b, δ, spin hr (ht.2 _ le_rfl ht.1), fun _ => rfl, fun s => ?_, ?_⟩
  · rw [e]
    rfl
  have hδ : δ.Homotopic (β.trans (γ.cut _ ht.1)) := by
    let u : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let f : ℝ × ℝ → M.M := fun z => (γ.comp β).1 (projIcc 0 1 zero_le_one z.2)
    have hu : u < 1 := Subtype.mk_lt_mk.2 (by norm_num)
    have hK : ∀ {v w : unitInterval}, v < 1 → w < 1 → ∀ q, seg 0 v 0 w q ∈
        (univ ×ˢ Ico 0 1 : Set (ℝ × ℝ)) := fun hv hw q =>
      ⟨trivial, unitInterval.nonneg (mix _ _ q), mix_lt hv hw⟩
    have hfe : ∀ (w : ℝ) (v : unitInterval), f (w, v) = (γ.comp β).1 v := fun w v => by simp [f]
    refine homotopic_of_convex (f := f) (convex_univ.prod (convex_Ico 0 1))
      (Continuous.continuousOn (by fun_prop)) (S := M.marksᶜ) (fun z hz => ?_)
      (seg 0 0 0 t).continuous ((seg 0 0 0 u).trans (seg 0 u 0 t)).continuous
      (hK zero_lt_one ht'.2) (trans_mem (hK zero_lt_one hu) (hK hu ht'.2)) (by simp) (by simp)
      (fun s => ?_) (trans_eq (fun s => ?_) fun s => ?_)
    · refine (γ.comp β).2.1 _ (Subtype.coe_lt_coe.1 ?_)
      rw [projIcc_of_mem _ ⟨hz.2.1, hz.2.2.le⟩]
      exact hz.2.2
    · refine Eq.trans ?_ (hfe _ _).symm
      rw [mix_zero]
      rfl
    · refine Eq.trans ?_ (hfe _ _).symm
      have h₁ : ((mix 0 u s : unitInterval) : ℝ) = s / 2 := by
        rw [mix_zero]
        exact one_div_mul_eq_div _ _
      refine Eq.trans ?_ ((Path.trans_apply _ _ _).trans (dif_pos (h₁.trans_le
        (by linarith [s.2.2])))).symm
      refine congrArg (fun s => (β s : M.M)) (Subtype.ext ?_)
      change (s : ℝ) = 2 * (mix 0 u s : unitInterval)
      rw [h₁]
      ring
    · refine Eq.trans ?_ (hfe _ _).symm
      have h₁ : ((mix u t s : unitInterval) : ℝ) = 1 / 2 + s * (t - 1 / 2) := by
        change (1 - (s : ℝ)) * (1 / 2) + s * t = _
        ring
      rcases s.2.1.eq_or_lt with h₂ | h₂
      · obtain rfl : s = 0 := Subtype.ext h₂.symm
        refine Eq.trans ?_ ((Path.trans_apply _ _ _).trans (dif_pos (h₁.le.trans (by simp)))).symm
        refine (congrArg Subtype.val (γ.cut _ ht.1).source).trans (congrArg Subtype.val
          (β.target.symm.trans (congrArg β (Subtype.ext ?_))))
        change (1 : ℝ) = 2 * (mix u t 0 : unitInterval)
        rw [h₁]
        norm_num
      · have h₃ : ¬ ((mix u t s : unitInterval) : ℝ) ≤ 1 / 2 := by
          rw [h₁, not_le]
          nlinarith
        refine Eq.trans ?_ ((Path.trans_apply _ _ _).trans (dif_neg h₃)).symm
        refine congrArg γ.1 (Subtype.ext ?_)
        change (secondHalf t : ℝ) * s = 2 * (mix u t s : unitInterval) - 1
        rw [h₁, hs]
        ring
  rw [h.eq_around hr ht]
  have h₁ := Path.Homotopic.Quotient.eq.2 hδ
  have h₂ := Path.Homotopic.Quotient.eq.2 hδ.symm₂
  rw [Path.trans_symm] at h₂
  simp only [Path.Homotopic.Quotient.mk_trans] at h₁ h₂
  simp only [around, Path.Homotopic.Quotient.mk_trans, h₁, h₂, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.mk_symm]

end Arrival

namespace Track

/-- The element `μ_γ` of a track. -/
def meridian (γ : M.Track p a) : M.Loop p :=
  Quot.lift (fun γ => (Arrival.existsUnique_isMeridian γ).choose) (fun γ γ' h =>
    (Arrival.existsUnique_isMeridian γ').unique
      ((Arrival.existsUnique_isMeridian γ).choose_spec.1.of_homotopic h)
      (Arrival.existsUnique_isMeridian γ').choose_spec.1) γ

theorem isMeridian_iff {γ : M.Arrival p a} {μ : M.Loop p} :
    γ.IsMeridian μ ↔ γ.track.meridian = μ :=
  ⟨fun h => γ.existsUnique_isMeridian.unique γ.existsUnique_isMeridian.choose_spec.1 h,
    fun h => h ▸ γ.existsUnique_isMeridian.choose_spec.1⟩

theorem meridian_comp (β : M.Loop p) (γ : M.Track p a) :
    (γ.comp β).meridian = (β.trans γ.meridian).trans β.symm := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction γ using Quot.ind with | mk γ =>
  exact isMeridian_iff.1 ((isMeridian_iff (γ := γ).2 rfl).comp β)

end Track

end MarkedSurface

end FurtherTheory.GraphHQFT

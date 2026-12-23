/-
Sectors at the marked points of a surface.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Reparam
import Mathlib.Analysis.Convex.Contractible

/-!
# Sectors at marked points

A path arrives in a marked point from its tangent direction if it is finally in every sector around
this direction.  A sector is convex in the chart, so that paths in it are homotopic if they have the
same ends.

## Main results

* `FurtherTheory.GraphHQFT.hasBasis_approach`: the sectors describe the approach from a direction.
* `MarkedSurface.Arrival.homotopic_of_mem_sector`: paths that differ in a sector are homotopic.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The vectors shorter than `r` whose angle with the unit vector `u` has a cosine above `κ`. -/
def cone (u : EuclideanSpace ℝ (Fin 2)) (κ r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ‖y‖ < r ∧ κ * ‖y‖ < inner ℝ u y}

variable {u : EuclideanSpace ℝ (Fin 2)} {κ r : ℝ}

theorem convex_cone (hκ : 0 ≤ κ) : Convex ℝ (cone u κ r) := by
  rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
  have hn := norm_add_le (a • y) (b • z)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hn
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using ⟨hz, hz'⟩
  refine ⟨hn.trans_lt ?_, ?_⟩
  · have h₁ := mul_lt_mul_of_pos_left hy ha
    have h₂ := mul_le_mul_of_nonneg_left hz.le hb
    have h₃ : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [inner_add_right, inner_smul_right, inner_smul_right]
    have := mul_lt_mul_of_pos_left hy' ha
    have := mul_le_mul_of_nonneg_left hz'.le hb
    nlinarith

theorem ne_zero_of_mem_cone {y : EuclideanSpace ℝ (Fin 2)} (h : y ∈ cone u κ r) : y ≠ 0 := by
  rintro rfl
  simpa using h.2

theorem smul_mem_cone (hu : ‖u‖ = 1) (hκ : κ < 1) {s : ℝ} (hs : s ∈ Ioo 0 r) :
    s • u ∈ cone u κ r := by
  have h : ‖s • u‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs.1.le]
  refine ⟨h.trans_lt hs.2, ?_⟩
  rw [h, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  nlinarith [hs.1]

/-- The direction of a vector in a narrow cone is close to the axis. -/
theorem dist_normalize_lt {ε : ℝ} (hε : 0 < ε) (hu : ‖u‖ = 1) (hκ : 1 - ε ^ 2 / 2 ≤ κ)
    {y : EuclideanSpace ℝ (Fin 2)} (h : y ∈ cone u κ r) :
    dist (NormedSpace.normalize y) u < ε := by
  have hy := norm_pos_iff.2 (ne_zero_of_mem_cone h)
  have h₁ : ‖NormedSpace.normalize y‖ = 1 := NormedSpace.norm_normalize (ne_zero_of_mem_cone h)
  have h₂ : κ < inner ℝ u (NormedSpace.normalize y) := by
    have := mul_lt_mul_of_pos_left h.2 (inv_pos.2 hy)
    rw [mul_left_comm, inv_mul_cancel₀ hy.ne', mul_one] at this
    exact this.trans_eq (inner_smul_right u y ‖y‖⁻¹).symm
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [norm_sub_sq_real, h₁, hu, real_inner_comm]
  linarith

/-- A vector whose direction is close to `u` is in the cone. -/
theorem mem_cone {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < r) (hκ : 0 < κ)
    (h : κ < inner ℝ u (NormedSpace.normalize y)) : y ∈ cone u κ r := by
  have hy₀ : y ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  refine ⟨hy, ?_⟩
  have hy := norm_pos_iff.2 hy₀
  have h' : inner ℝ u (NormedSpace.normalize y) = ‖y‖⁻¹ * inner ℝ u y := inner_smul_right u y ‖y‖⁻¹
  rw [h'] at h
  have := mul_lt_mul_of_pos_left h hy
  rwa [mul_inv_cancel_left₀ hy.ne', mul_comm] at this

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {a : M} {v : Module.Ray ℝ (TangentSpace (𝓡 2) a)}

/-- The unit vector in the chart at `a` in the direction `v`. -/
def axis (v : Module.Ray ℝ (TangentSpace (𝓡 2) a)) : EuclideanSpace ℝ (Fin 2) :=
  NormedSpace.normalize (show EuclideanSpace ℝ (Fin 2) from v.someVector)

theorem norm_axis : ‖axis v‖ = 1 :=
  NormedSpace.norm_normalize v.someVector_ne_zero

variable (v) in
/-- The points close to `a` that lie almost in the direction `v` from it. -/
def sector (κ r : ℝ) : Set M :=
  {m | m ∈ (extChartAt (𝓡 2) a).source ∧
    extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a ∈ cone (axis v) κ r}

theorem hasBasis_approach : (approach a v).HasBasis
    (fun p : ℝ × ℝ => (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2) fun p => sector v p.1 p.2 := by
  have hu : ‖axis v‖ = 1 := norm_axis
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨V, hV, W, ⟨B, hB, hBW⟩, rfl⟩ := hs
    obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨r, hr, hrV⟩ : ∃ r > 0, ∀ m ∈ (extChartAt (𝓡 2) a).source,
        ‖extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a‖ < r → m ∈ V := by
      have h := (extChartAt_preimage_mem_nhds (I := 𝓡 2) hV)
      obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 h
      refine ⟨r, hr, fun m hm hmr => ?_⟩
      have := h (show extChartAt (𝓡 2) a m ∈ Metric.ball _ r by rwa [mem_ball_iff_norm])
      rwa [mem_preimage, (extChartAt (𝓡 2) a).left_inv hm] at this
    refine ⟨(max (1 / 2) (1 - ε ^ 2 / 2), r), ⟨⟨by positivity, max_lt (by norm_num) ?_⟩, hr⟩, ?_⟩
    · have := pow_pos hε 2
      linarith
    · rintro m ⟨hm, hm'⟩
      exact ⟨hrV m hm hm'.1, hBW (hεB (dist_normalize_lt hε hu (le_max_right _ _) hm'))⟩
  · rintro ⟨⟨κ, r⟩, ⟨⟨hκ, hκ'⟩, hr⟩, hs⟩
    refine mem_of_superset (inter_mem_inf (inter_mem (extChartAt_source_mem_nhds (I := 𝓡 2) a)
      ((continuousAt_extChartAt (I := 𝓡 2) a).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)))
      (preimage_mem_comap (t := {y | κ < inner ℝ (axis v) y}) ?_)) ?_
    · refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
      change κ < inner ℝ (axis v) (axis v)
      rw [real_inner_self_eq_norm_sq, hu]
      linarith
    · rintro m ⟨⟨hm, hm'⟩, h⟩
      exact hs ⟨hm, mem_cone (by rwa [mem_preimage, mem_ball_iff_norm] at hm') hκ h⟩

end

/-- Two paths with the same ends that are images of paths in a convex set are homotopic. -/
theorem homotopic_of_convex {Y V : Type*} [TopologicalSpace Y] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {S : Set Y} {K : Set V}
    (hK : Convex ℝ K) {f : V → Y} (hf : ContinuousOn f K) (hS : MapsTo f K S) {b b' : S}
    {δ δ' : Path b b'} {e e' : unitInterval → V} (hc : Continuous e) (hc' : Continuous e')
    (he : ∀ s, e s ∈ K) (he' : ∀ s, e' s ∈ K) (h₀ : e 0 = e' 0) (h₁ : e 1 = e' 1)
    (hδ : ∀ s, (δ s : Y) = f (e s)) (hδ' : ∀ s, (δ' s : Y) = f (e' s)) : δ.Homotopic δ' := by
  let y : unitInterval × unitInterval → V := fun z =>
    (1 - (z.1 : ℝ)) • e z.2 + (z.1 : ℝ) • e' z.2
  have hy : ∀ z, y z ∈ K := fun z =>
    hK (he _) (he' _) (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)
  refine ⟨⟨⟨⟨fun z => ⟨f (y z), hS (hy z)⟩,
    (hf.comp_continuous (by fun_prop) hy).subtype_mk _⟩, fun t => ?_, fun t => ?_⟩,
    fun s t ht => ?_⟩⟩
  · exact Subtype.ext ((congrArg f (by simp [y])).trans (hδ t).symm)
  · exact Subtype.ext ((congrArg f (by simp [y])).trans (hδ' t).symm)
  · refine Subtype.ext ((congrArg f ?_).trans (hδ t).symm)
    have h : e t = e' t := by
      rcases ht with rfl | rfl
      exacts [h₀, h₁]
    simp only [y, ← h]
    rw [← add_smul, sub_add_cancel, one_smul]

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks}

/-- The disc of radius `r` around the marked point `a` is in the chart at `a` and contains no other
marked point. -/
def IsSmall (a : M.marks) (r : ℝ) : Prop :=
  0 < r ∧ ∀ y ∈ Metric.ball (extChartAt (𝓡 2) (a : M.M) a) r,
    y ∈ (extChartAt (𝓡 2) (a : M.M)).target ∧
    ((extChartAt (𝓡 2) (a : M.M)).symm y ∈ M.marks → (extChartAt (𝓡 2) (a : M.M)).symm y = a)

theorem exists_isSmall (a : M.marks) : ∃ r, IsSmall a r := by
  have h₁ : (M.marks \ {(a : M.M)})ᶜ ∈ 𝓝 (a : M.M) :=
    (M.finite_marks.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have h₂ := inter_mem (extChartAt_target_mem_nhds (I := 𝓡 2) (a : M.M))
    (extChartAt_preimage_mem_nhds (I := 𝓡 2) h₁)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 h₂
  exact ⟨r, hr, fun y hy => ⟨(h hy).1, fun hm => by_contra fun hn => (h hy).2 ⟨hm, hn⟩⟩⟩

variable {κ r : ℝ}

theorem sector_subset (hr : IsSmall a r) : sector (M.direction a) κ r ⊆ M.marksᶜ := by
  rintro m ⟨hm, hm'⟩ h
  have h' := (hr.2 (extChartAt (𝓡 2) (a : M.M) m) (mem_ball_iff_norm.2 hm'.1)).2
  rw [(extChartAt (𝓡 2) (a : M.M)).left_inv hm] at h'
  refine ne_zero_of_mem_cone hm' ?_
  rw [h' h, sub_self]

/-- Paths in a sector with the same ends are homotopic. -/
theorem homotopic_of_mem_sector (hr : IsSmall a r) (hκ : 0 ≤ κ) {b b' : ↥M.marksᶜ}
    {δ δ' : Path b b'} (h : ∀ s, (δ s : M.M) ∈ sector (M.direction a) κ r)
    (h' : ∀ s, (δ' s : M.M) ∈ sector (M.direction a) κ r) : δ.Homotopic δ' := by
  let c := extChartAt (𝓡 2) (a : M.M)
  have ht : ∀ y, y - c a ∈ cone (axis (M.direction a)) κ r → y ∈ c.target := fun y hy =>
    (hr.2 y (mem_ball_iff_norm.2 hy.1)).1
  have hc : ∀ δ : Path b b', (∀ s, (δ s : M.M) ∈ sector (M.direction a) κ r) →
      Continuous fun s => c (δ s) := fun δ h =>
    (continuousOn_extChartAt (a : M.M)).comp_continuous
      (continuous_subtype_val.comp δ.continuous) fun s => (h s).1
  refine homotopic_of_convex (K := {y | y - c a ∈ cone (axis (M.direction a)) κ r}) ?_
    ((continuousOn_extChartAt_symm (a : M.M)).mono ht) (fun y hy => ?_) (hc δ h) (hc δ' h')
    (fun s => (h s).2) (fun s => (h' s).2) (by simp) (by simp)
    (fun s => (c.left_inv (h s).1).symm) fun s => (c.left_inv (h' s).1).symm
  · rintro y hy z hz s t hs ht hst
    refine (congrArg (· ∈ cone (axis (M.direction a)) κ r) ?_).mp (convex_cone hκ hy hz hs ht hst)
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
  · exact sector_subset (κ := κ) hr ⟨c.map_target (ht y hy),
      (congrArg (· - c a ∈ cone _ κ r) (c.right_inv (ht y hy))).mpr hy⟩

/-- A path that arrives in a marked point stays one if it is run through differently. -/
def Arrival.reparam (γ : M.Arrival p a) (θ : C(unitInterval, unitInterval)) (h₀ : θ 0 = 0)
    (h₁ : ∀ t, θ t = 1 ↔ t = 1) : M.Arrival p a :=
  ⟨{ toFun := fun t => γ.1 (θ t)
     source' := by rw [h₀, γ.1.source]
     target' := by rw [(h₁ 1).2 rfl, γ.1.target] },
    fun t ht => γ.2.1 _ (lt_of_le_of_ne le_top ((h₁ t).not.2 ht.ne)),
    γ.2.2.comp (tendsto_nhdsWithin_iff.2
      ⟨(θ.continuous.tendsto' 1 1 ((h₁ 1).2 rfl)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact lt_of_le_of_ne le_top ((h₁ t).not.2 (ne_of_lt ht))⟩)⟩

theorem Arrival.homotopic_reparam (γ : M.Arrival p a) (θ : C(unitInterval, unitInterval))
    (h₀ : θ 0 = 0) (h₁ : ∀ t, θ t = 1 ↔ t = 1) : γ.Homotopic (γ.reparam θ h₀ h₁) := by
  obtain ⟨H, h, h'⟩ := exists_homotopy_reparam γ.1 (γ.reparam θ h₀ h₁).1 θ h₀ h₁ fun _ => rfl
  refine ⟨H, fun s t ht => ?_, fun s => (h' s).mono_right γ.2.2⟩
  obtain ⟨u, hu, e⟩ := h s t ht
  exact e ▸ γ.2.1 u hu

/-- Two paths that arrive in a marked point and differ only in a sector are homotopic. -/
theorem Arrival.homotopic_of_mem_sector (hr : IsSmall a r) (hκ : 0 ≤ κ) {γ γ' : M.Arrival p a}
    {u : unitInterval} (h : ∀ t ≤ u, γ.1 t = γ'.1 t)
    (hγ : ∀ t ≥ u, t < 1 → γ.1 t ∈ sector (M.direction a) κ r)
    (hγ' : ∀ t ≥ u, t < 1 → γ'.1 t ∈ sector (M.direction a) κ r) : γ.Homotopic γ' := by
  let c := extChartAt (𝓡 2) (a : M.M)
  have ha : (a : M.M) ∈ c.source := mem_extChartAt_source _
  have hs : ∀ (γ : M.Arrival p a), (∀ t ≥ u, t < 1 → γ.1 t ∈ sector (M.direction a) κ r) →
      ∀ t ≥ u, γ.1 t ∈ c.source := fun γ hγ t ht => by
    rcases eq_or_lt_of_le (show t ≤ 1 from le_top) with rfl | h
    · rwa [γ.1.target]
    · exact (hγ t ht h).1
  -- the point in the chart
  let y : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun z =>
    (1 - (z.1 : ℝ)) • c (γ.1 z.2) + (z.1 : ℝ) • c (γ'.1 z.2)
  have hyo : ∀ z, y z - c a = (1 - (z.1 : ℝ)) • (c (γ.1 z.2) - c a) +
      (z.1 : ℝ) • (c (γ'.1 z.2) - c a) := fun z => by
    simp only [y, smul_sub]
    rw [sub_add_sub_comm, ← add_smul, sub_add_cancel, one_smul]
  have hys : ∀ {κ' r' : ℝ}, 0 ≤ κ' → ∀ z, γ.1 z.2 ∈ sector (M.direction a) κ' r' →
      γ'.1 z.2 ∈ sector (M.direction a) κ' r' →
        y z - c a ∈ cone (axis (M.direction a)) κ' r' := fun hκ' z h h' =>
    hyo z ▸ convex_cone hκ' h.2 h'.2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)
  have hyt : ∀ z, u ≤ z.2 → y z ∈ c.target := fun z hz => by
    rcases eq_or_lt_of_le (show z.2 ≤ 1 from le_top) with h₁ | h₁
    · have : y z = c a := by
        simp only [y, h₁, γ.1.target, γ'.1.target]
        rw [← add_smul, sub_add_cancel, one_smul]
      rw [this]
      exact c.map_source ha
    · exact (hr.2 _ (mem_ball_iff_norm.2 (hys hκ z (hγ _ hz h₁) (hγ' _ hz h₁)).1)).1
  have hyc : ContinuousOn y {z | u ≤ z.2} := by
    have h : ∀ (γ : M.Arrival p a), (∀ t ≥ u, t < 1 → γ.1 t ∈ sector (M.direction a) κ r) →
        ContinuousOn (fun z : unitInterval × unitInterval => c (γ.1 z.2)) {z | u ≤ z.2} :=
      fun γ hγ => (continuousOn_extChartAt (a : M.M)).comp
        (γ.1.continuous.comp continuous_snd).continuousOn fun z hz => hs γ hγ _ hz
    have h₁ : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) := by fun_prop
    exact ((continuous_const.sub h₁).continuousOn.smul (h γ hγ)).add
      (h₁.continuousOn.smul (h γ' hγ'))
  let H : unitInterval × unitInterval → M.M := fun z =>
    if z.2 ≤ u then γ.1 z.2 else c.symm (y z)
  have hye : ∀ z, c (γ.1 z.2) = c (γ'.1 z.2) → y z = c (γ.1 z.2) := fun z h => by
    simp only [y, ← h]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hH : ∀ z, u ≤ z.2 → H z = c.symm (y z) := fun z hz => by
    rcases hz.eq_or_lt with h₁ | h₁
    · have h₂ := hye z (congrArg c (h _ h₁.ge))
      simp only [H, if_pos h₁.ge]
      rw [h₂, c.left_inv (hs γ hγ _ hz)]
    · exact if_neg (not_le.2 h₁)
  have hHc : Continuous H := by
    refine continuous_if_le continuous_snd continuous_const
      (γ.1.continuous.comp continuous_snd).continuousOn ?_ fun z hz => ?_
    · exact (continuousOn_extChartAt_symm (a : M.M)).comp hyc fun z hz => hyt z hz
    · have h₂ := hH z hz.ge
      simp only [H, if_pos hz.le] at h₂
      exact h₂
  have hHs : ∀ {κ' r' : ℝ}, 0 ≤ κ' → ∀ z, u ≤ z.2 → γ.1 z.2 ∈ sector (M.direction a) κ' r' →
      γ'.1 z.2 ∈ sector (M.direction a) κ' r' → H z ∈ sector (M.direction a) κ' r' :=
    fun hκ' z hz h h' => by
      rw [hH z hz]
      exact ⟨c.map_target (hyt z hz), by
        rw [c.right_inv (hyt z hz)]
        exact hys hκ' z h h'⟩
  refine ⟨⟨⟨⟨H, hHc⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩, fun s t ht => ?_, fun s => ?_⟩
  · rcases le_total t u with ht | ht
    · exact if_pos ht
    · refine (hH (0, t) ht).trans ?_
      have h₁ : y (0, t) = c (γ.1 t) := by simp [y]
      rw [h₁]
      exact c.left_inv (hs γ hγ t ht)
  · rcases le_total t u with ht | ht
    · exact (if_pos ht).trans (h t ht)
    · refine (hH (1, t) ht).trans ?_
      have h₁ : y (1, t) = c (γ'.1 t) := by simp [y]
      rw [h₁]
      exact c.left_inv (hs γ' hγ' t ht)
  · rcases le_total t u with ht' | ht'
    · exact if_pos ht'
    · refine (hH (s, t) ht').trans ?_
      have h₁ : γ.1 t = γ'.1 t := by
        rcases ht with rfl | rfl
        exacts [γ.1.source.trans γ'.1.source.symm,
          γ.1.target.trans γ'.1.target.symm]
      rw [hye (s, t) (congrArg c h₁)]
      exact c.left_inv (hs γ hγ t ht')
  · rcases le_total t u with ht' | ht'
    · exact (congrArg (· ∉ M.marks) (if_pos ht' : H (s, t) = _)).mpr (γ.2.1 t ht)
    · exact sector_subset hr (hHs hκ (s, t) ht' (hγ t ht' ht) (hγ' t ht' ht))
  · refine hasBasis_approach.tendsto_right_iff.2 fun κ' hκ' => ?_
    have h₁ := γ.2.2 (hasBasis_approach.mem_of_mem hκ')
    have h₂ := γ'.2.2 (hasBasis_approach.mem_of_mem hκ')
    filter_upwards [prod_mem_prod univ_mem (inter_mem h₁ h₂)] with z hz
    rcases le_total z.2 u with ht' | ht'
    · exact (congrArg (· ∈ sector _ _ _) (if_pos ht' : H z = _)).mpr hz.2.1
    · exact hHs hκ'.1.1.le z ht' hz.2.1 hz.2.2

end MarkedSurface

end FurtherTheory.GraphHQFT

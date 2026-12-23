/-
Lemmas only: circles are wound off a closed set and the longitude of a frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.WindingPosition
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.ThirdFamily
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Whisker
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily

/-!
# Winding level circles

Circles on the surface of a frame that miss the longitude, but for a graph over the meridian, are
wound by an isotopy that fixes the longitude, a closed set and an arc between them.  They become a
third family beside the lower circles and the cores, with tips at the basepoint on the longitude,
and stay level.

## Main definitions

* `FurtherProofs.ContactClass.IsPlainFamily F t s₁ Z k V`: the circles before the isotopy.

## Main results

* `FurtherProofs.ContactClass.IsPlainFamily.exists_isotopy`: the isotopy.
-/

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Degrees along a deformation.**  When a closed curve is deformed to another one, a map to the
circle has the same degree along both. -/
theorem add_two_pi_of_deformation {S : Type*} [TopologicalSpace S] {f : C(S, Circle)}
    {G : ℝ × ℝ → S} (hG : Continuous G) (hper : ∀ s t, G (s + 2 * π, t) = G (s, t))
    {c c' : Circle → S} (hc : Continuous c) (h0 : ∀ s, c (Circle.exp s) = G (s, 0))
    (h1 : ∀ s, c' (Circle.exp s) = G (s, 1))
    (hn : ∀ H, IsCircleLift f c H → ∀ s, H (s + 2 * π) = H s + 2 * π) {H : ℝ → ℝ}
    (hH : IsCircleLift f c' H) (s : ℝ) : H (s + 2 * π) = H s + 2 * π := by
  obtain ⟨L, hL⟩ := exists_isCircleLift f hc
  obtain ⟨M, hM, hMG, -, hM2⟩ := exists_bandLift f hG hper hL.1 (fun s => by rw [hL.2, h0]) (n := 1)
    fun s => by rw [hn L hL, Int.cast_one, one_mul]
  have := hH.sub_eq_sub (H' := fun s => M (s, 1)) ⟨hM.comp (by fun_prop), fun s => by
    rw [hMG, h1]⟩ s (s + 2 * π)
  rw [hM2, Int.cast_one, one_mul] at this
  linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The arc in the band of the meridian at the height `t` from the longitude to the angle `s`. -/
def heightArc (F : WindingFrame S d) (t s : ℝ) : Set S :=
  (fun r => F.band F.μ (r, t)) '' Icc (F.s₀ - 2 * π) s

/-- The arc is compact. -/
theorem isCompact_heightArc (F : WindingFrame S d) (t s : ℝ) : IsCompact (heightArc F t s) :=
  isCompact_Icc.image ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop))

/-- The arc starts on the longitude. -/
theorem band_sub_two_pi (F : WindingFrame S d) (t : ℝ) :
    F.band F.μ (F.s₀ - 2 * π, t) = F.band F.μ (F.s₀, t) := by
  rw [← (F.isBand F.μ).periodic (F.s₀ - 2 * π), sub_add_cancel]

/-- The circles `V` on the surface of the frame `F` are *plain* beside the closed set `Z`: those
other than that of the meridian miss the longitude, that one is the graph of `k` in the band and
misses `Z`, and near `Z` the circles are in general position with the lower circles and the cores.
At the height `t` an arc off the circles leads from the longitude to the point of `Z` at the angle
`s₁`. -/
structure IsPlainFamily (F : WindingFrame S d) (t s₁ : ℝ) (Z : Set S) (k : ℝ → ℝ)
    (V : Fin d → Circle → S) : Prop where
  /-- The circles are smoothly embedded. -/
  isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i)
  /-- They are disjoint. -/
  disjoint : Pairwise (Disjoint on (range ∘ V))
  /-- They do not disconnect the surface. -/
  isPreconnected : IsPreconnected (circleSet V)ᶜ
  /-- Nor do they with the closed set. -/
  isPreconnected_union : IsPreconnected (Z ∪ circleSet V)ᶜ
  /-- They leave the closed set. -/
  not_subset : ∀ j, j ≠ F.μ → ¬range (V j) ⊆ Z
  /-- The longitude misses the other circles. -/
  notMem_long : ∀ j, j ≠ F.μ → ∀ u, V j u ∉ range F.long
  /-- The circle of the meridian. -/
  self_eq : V F.μ = graphCircle (F.band F.μ) k
  /-- The height is smooth. -/
  contDiff : ContDiff ℝ ∞ k
  /-- The height is periodic. -/
  periodic : Periodic k (2 * π)
  /-- The height is small. -/
  height_lt : ∀ s, |k s| < 1 / 2
  /-- On the longitude the circle is off the meridian. -/
  height_ne : k F.s₀ ≠ 0
  /-- The closed set. -/
  isClosed : IsClosed Z
  /-- The longitude misses it. -/
  disjoint_long : Disjoint (range F.long) Z
  /-- The circle of the meridian misses it. -/
  disjoint_self : Disjoint (range (V F.μ)) Z
  /-- Near it the circles are in general position. -/
  exists_isOpen : ∃ O, IsOpen O ∧ Z ⊆ O ∧ ∀ j u, V j u ∈ O →
    (∀ i v, V j u = F.lower i v → (conj (velocity (V j) u) * velocity (F.lower i) v).im ≠ 0) ∧
    (∀ i v, V j u = F.core i v → (conj (velocity (V j) u) * velocity (F.core i) v).im ≠ 0) ∧
    V j u ∉ circleSet F.lower ∩ circleSet F.core
  /-- The height of the arc. -/
  height_mem : t ∈ Ico (1 / 2) 1
  /-- The angle at its end. -/
  angle_mem : s₁ ∈ Ioo (F.s₀ - 2 * π) 0
  /-- It ends on the closed set. -/
  end_mem : F.band F.μ (s₁, t) ∈ Z
  /-- The other circles miss it. -/
  notMem_arc : ∀ j, j ≠ F.μ → Disjoint (range (V j)) (heightArc F t s₁)

variable {F : WindingFrame S d} {i₀ : Fin d} {A : C(S, Circle)} {k : ℝ → ℝ} {t s₁ : ℝ} {Z : Set S}
  {V : Fin d → Circle → S}

/-- A graph about the meridian meets the longitude once. -/
theorem eq_of_long_eq_graphCircle (hk : Periodic k (2 * π)) (hk1 : ∀ s, |k s| < 1) {u v : Circle}
    (he : F.long v = graphCircle (F.band F.μ) k u) :
    u = Circle.exp F.s₀ ∧ v = Circle.exp (k F.s₀) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [show graphCircle (F.band F.μ) k (Circle.exp s) = F.band F.μ (s, k s) from
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hk) s] at he
  obtain ⟨h1, m, hm⟩ := F.eq_of_long_eq (p := (s, k s)) (hk1 s) he
  have h2 : s = F.s₀ + m * (2 * π) := by linarith
  refine ⟨Circle.exp_eq_exp.2 ⟨m, h2⟩, ?_⟩
  rw [h1, h2, hk.int_mul m]

namespace IsPlainFamily

/-- The circle of the meridian at an angle. -/
theorem self_exp (h : IsPlainFamily F t s₁ Z k V) (s : ℝ) :
    V F.μ (Circle.exp s) = F.band F.μ (s, k s) := by
  rw [h.self_eq]
  exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph h.periodic) s

/-- It meets the longitude once. -/
theorem eq_of_long_eq (h : IsPlainFamily F t s₁ Z k V) {u v : Circle} (he : F.long v = V F.μ u) :
    u = Circle.exp F.s₀ ∧ v = Circle.exp (k F.s₀) :=
  eq_of_long_eq_graphCircle h.periodic (fun s => (h.height_lt s).trans (by norm_num))
    (he.trans (congrFun h.self_eq u))

/-- The height of the arc is in the band. -/
theorem abs_height_lt (h : IsPlainFamily F t s₁ Z k V) : |t| < 1 := by
  rw [abs_of_nonneg (by linarith [h.height_mem.1])]
  exact h.height_mem.2

/-- The circles miss the arc. -/
theorem disjoint_arc (h : IsPlainFamily F t s₁ Z k V) :
    Disjoint (circleSet V) (heightArc F t s₁) := by
  refine disjoint_iUnion_left.2 fun j => ?_
  rcases eq_or_ne j F.μ with rfl | hj
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨r, -, hr⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [h.self_exp] at hr
    have h1 := ((F.isBand F.μ).injective (r, t) (s, k s) h.abs_height_lt
      ((h.height_lt s).trans (by norm_num)) hr).1
    linarith [(abs_lt.1 (h.height_lt s)).2, h.height_mem.1, show t = k s from h1]
  · exact h.notMem_arc j hj

/-- The arc may end where it first comes to the closed set. -/
theorem exists_first (h : IsPlainFamily F t s₁ Z k V) : ∃ s₂ ≤ s₁, IsPlainFamily F t s₂ Z k V ∧
    ∀ s ∈ Ico (F.s₀ - 2 * π) s₂, F.band F.μ (s, t) ∉ Z := by
  have hc : Continuous fun r : ℝ => F.band F.μ (r, t) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  obtain ⟨s₂, hs₂, hmin⟩ := (isCompact_Icc.inter_right (h.isClosed.preimage hc)).exists_isLeast
    (s := Icc (F.s₀ - 2 * π) s₁ ∩ (fun r : ℝ => F.band F.μ (r, t)) ⁻¹' Z)
    ⟨s₁, ⟨h.angle_mem.1.le, le_rfl⟩, h.end_mem⟩
  have hlow : F.s₀ - 2 * π ≠ s₂ := fun he => disjoint_left.1 h.disjoint_long
    ⟨Circle.exp t, F.isRadius.apply_exp t h.abs_height_lt⟩ (by
      have := hs₂.2
      rwa [mem_preimage, ← he, band_sub_two_pi] at this)
  exact ⟨s₂, hs₂.1.2, { h with
    angle_mem := ⟨hs₂.1.1.lt_of_ne hlow, hs₂.1.2.trans_lt h.angle_mem.2⟩
    end_mem := hs₂.2
    notMem_arc := fun j hj => (h.notMem_arc j hj).mono_right
      (image_mono (Icc_subset_Icc_right hs₂.1.2)) },
    fun s hs hZ => hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans hs₂.1.2⟩, hZ⟩)⟩

section Longitude

variable [RiemannSurface S] [CompactSpace S]

/-- The circles, the closed set, the arc and the longitude do not disconnect the surface. -/
theorem isPreconnected_long (h : IsPlainFamily F t s₁ Z k V) (h0 : 0 < F.s₀)
    (hs : ∀ s ∈ Ico (F.s₀ - 2 * π) s₁, F.band F.μ (s, t) ∉ Z) :
    IsPreconnected (Z ∪ heightArc F t s₁ ∪ range F.long ∪ circleSet V)ᶜ := by
  have hπ := Real.pi_pos
  have hk1 : ∀ s, |k s| < 1 := fun s => (h.height_lt s).trans (by norm_num)
  have ht1 := h.abs_height_lt
  have hself : V F.μ (Circle.exp F.s₀) = F.long (Circle.exp (k F.s₀)) := by
    rw [h.self_exp, F.isRadius.apply_exp _ (hk1 _)]
  have hset : circleSet V = (⋃ j ∈ {j | j ≠ F.μ}, range (V j)) ∪ range (V F.μ) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset (iUnion₂_subset fun j _ =>
      subset_iUnion (fun j => range (V j)) j) (subset_iUnion (fun j => range (V j)) F.μ))
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    rcases eq_or_ne j F.μ with rfl | hne
    exacts [Or.inr hj, Or.inl (mem_iUnion₂.2 ⟨j, hne, hj⟩)]
  have hcl : ∀ j, IsClosed (range (V j)) := fun j =>
    (isCompact_range (h.isSmoothEmbedding j).isEmbedding.continuous).isClosed
  have hPc := (isCompact_heightArc F t s₁).isClosed
  -- the arc
  have hγ := (F.isBand F.μ).isSmoothEmbedding_graph (h := fun _ => t) contDiff_const (fun _ => rfl)
    fun _ => ht1
  obtain ⟨G, hG, hG0⟩ := DualCore.exists_isBand_core (b := ⟨_, hγ.contMDiff.continuous⟩) hγ
  have hG0' : ∀ s, G (s, 0) = F.band F.μ (s, t) := fun s =>
    (hG0 s).trans (Manifold.circleDescent_exp
      ((F.isBand F.μ).periodic_graph (h := fun _ => t) fun _ => rfl) s)
  have h1 : IsPreconnected (Z ∪ circleSet V ∪ heightArc F t s₁)ᶜ := by
    have := isPreconnected_compl_union_whisker hG (h.isClosed.union (isClosed_iUnion_of_finite hcl))
      h.isPreconnected_union h.angle_mem.1 (by linarith [h.angle_mem.2]) (fun s hs' hm => ?_)
      (Or.inl (by rw [hG0']; exact h.end_mem))
    · rwa [show (fun s => G (s, 0)) = fun s => F.band F.μ (s, t) from funext hG0'] at this
    · rw [hG0'] at hm
      exact hm.elim (hs s hs') fun hm => disjoint_left.1 h.disjoint_arc hm
        ⟨s, Ico_subset_Icc_self hs', rfl⟩
  -- the longitude
  have hlong : ∀ v, F.long v ∈ heightArc F t s₁ ↔ v = Circle.exp t := fun v => by
    refine ⟨fun ⟨r, _, hr⟩ => (F.eq_of_long_eq (p := (r, t)) ht1 hr.symm).1, ?_⟩
    rintro rfl
    exact ⟨F.s₀ - 2 * π, ⟨le_rfl, h.angle_mem.1.le⟩, by
      rw [F.isRadius.apply_exp t ht1, ← band_sub_two_pi]⟩
  have key := isPreconnected_compl_union_touching (b := V F.μ) (c := F.long)
    (A := Z ∪ heightArc F t s₁ ∪ ⋃ j ∈ {j | j ≠ F.μ}, range (V j)) (u₀ := Circle.exp (k F.s₀))
    (u₁ := Circle.exp t) (h.isSmoothEmbedding F.μ) F.isRadius.isSmoothEmbedding ?_
    (fun u v he => ?_) ((h.isClosed.union hPc).union
      ((toFinite _).isClosed_biUnion fun j _ => hcl j)) ?_ ?_ ?_
  · convert key using 2
    rw [hset]
    ext x
    simp only [mem_union]
    tauto
  · refine fun v => ⟨fun ⟨u, hu⟩ => (h.eq_of_long_eq hu.symm).2, ?_⟩
    rintro rfl
    exact ⟨_, hself⟩
  · obtain ⟨rfl, rfl⟩ := h.eq_of_long_eq he.symm
    rw [h.self_eq, F.velocity_graph F.μ h.contDiff h.periodic hk1,
      (F.isBand F.μ).velocity_eq (((F.isRadius.isSmoothEmbedding.contMDiff).comp
        contMDiff_circleExp).of_le (by simp)) (q := fun t => (F.s₀, t))
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _)) ?_]
    · exact (F.isBand F.μ).im_conj_mul_ne_zero (hk1 _) (by simp)
    · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (hk1 F.s₀)] with t ht
      exact F.isRadius.apply_exp t ht
  · exact disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨h.disjoint_self,
      h.disjoint_arc.mono_left (subset_iUnion (fun j => range (V j)) F.μ)⟩,
      disjoint_iUnion₂_right.2 fun j hj => h.disjoint (Ne.symm hj)⟩
  · refine fun v => ⟨fun hv => ?_, fun hv => Or.inl (Or.inr ((hlong v).2 hv))⟩
    rcases hv with (hv | hv) | hv
    · exact absurd hv (disjoint_left.1 h.disjoint_long ⟨v, rfl⟩)
    · exact (hlong v).1 hv
    · obtain ⟨j, hj, u, hu⟩ := mem_iUnion₂.1 hv
      exact absurd ⟨v, hu.symm⟩ (h.notMem_long j hj u)
  · convert h1 using 2
    rw [hset]
    ext x
    simp only [mem_union]
    tauto

end Longitude

end IsPlainFamily

/-- The arc misses the lower circles before the angle `0`. -/
theorem IsFrameAngle.disjoint_heightArc (hA : IsFrameAngle F i₀ A) (ht : |t| < 1) (hs : s₁ < 0) :
    Disjoint (heightArc F t s₁) (circleSet F.lower) := disjoint_left.2 <| by
  rintro _ ⟨r, hr, rfl⟩ hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  have hi := ((F.isRadial F.μ).mem_iff i (r, t) ht).1 hi
  rcases hr.1.eq_or_lt with he | hlt
  · refine F.level_ne i hi (-2) ?_
    push_cast
    linarith [he]
  · exact hA.notMem_level i r ⟨hlt, hr.2.trans_lt hs⟩ hi

section Isotopy

variable [RiemannSurface S]

/-- Disjoint circles, one a graph about the meridian and the others off the longitude, are level. -/
theorem IsFrameAngle.isLevelFamily_of_graph (hA : IsFrameAngle F i₀ A)
    (hV : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i))
    (hdis : Pairwise (Disjoint on (range ∘ V))) (hlong : ∀ j, j ≠ F.μ → ∀ u, V j u ∉ range F.long)
    (hself : V F.μ = graphCircle (F.band F.μ) k) (hk : ContDiff ℝ ∞ k) (hper : Periodic k (2 * π))
    (hk1 : ∀ s, |k s| < 1) : IsLevelFamily F A k V :=
  have hexp : ∀ s, V F.μ (Circle.exp s) = F.band F.μ (s, k s) := fun s => hself ▸
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper) s
  { isCurveFamily := Diag.isCurveFamily_of_isSmoothEmbedding hV hdis
    notMem_long := hlong
    eq_of_mem_long := fun u ⟨_, hv⟩ =>
      (eq_of_long_eq_graphCircle hper hk1 (hv.trans (congrFun hself u))).1
    eventually_eq := Eventually.of_forall hexp
    differentiableAt := (hk.differentiable (by simp)) _
    height_lt := hk1 _
    degree := fun _ hH s => add_two_pi_of_deformation (G := fun p => F.band F.μ (p.1, p.2 * k p.1))
      (c := F.core F.μ) ((F.isBand F.μ).contMDiff.continuous.comp
        (continuous_fst.prodMk (continuous_snd.mul (hk.continuous.comp continuous_fst))))
      (fun s t => by rw [hper, (F.isBand F.μ).periodic])
      (F.isSmoothEmbedding_core F.μ).contMDiff.continuous (fun s => by rw [F.core_exp, zero_mul])
      (fun s => by rw [hexp, one_mul]) hA.isLevelFamily_core.degree hH s }

/-- The circles are level. -/
theorem IsPlainFamily.isLevelFamily (h : IsPlainFamily F t s₁ Z k V) (hA : IsFrameAngle F i₀ A) :
    IsLevelFamily F A k V :=
  hA.isLevelFamily_of_graph h.isSmoothEmbedding h.disjoint h.notMem_long h.self_eq h.contDiff
    h.periodic fun s => (h.height_lt s).trans (by norm_num)

/-- **Level circles stay level** under an isotopy that fixes the longitude and a short arc of the
circle of the meridian. -/
theorem IsLevelFamily.moved (h : IsLevelFamily F A k V)
    (hV : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V i)) {K : Set S}
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K) (hlong : range F.long ⊆ K)
    (harc : ∀ᶠ s in 𝓝 F.s₀, V F.μ (Circle.exp s) ∈ K) :
    IsLevelFamily F A k fun i => D.map 1 ∘ V i where
  isCurveFamily := Diag.isCurveFamily_of_isSmoothEmbedding
    (fun i => (hV i).diffeomorph_comp (D.map 1)) fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective (D.map 1).injective (h.isCurveFamily.disjoint hij)
  notMem_long j hj u hu := h.notMem_long j hj u
    ((D.map 1).injective (D.map_eq_self 1 _ (hlong hu)) ▸ hu)
  eq_of_mem_long u hu := h.eq_of_mem_long u
    ((D.map 1).injective (D.map_eq_self 1 _ (hlong hu)) ▸ hu)
  eventually_eq := by
    filter_upwards [h.eventually_eq, harc] with s hs hK
    exact (D.map_eq_self 1 _ hK).trans hs
  differentiableAt := h.differentiableAt
  height_lt := h.height_lt
  degree _ hH s := add_two_pi_of_deformation
    (G := fun p => D.map p.2 (V F.μ (Circle.exp p.1))) (c := V F.μ)
    (D.contMDiff_map.continuous.comp (continuous_snd.prodMk
      ((h.isCurveFamily.continuous F.μ).comp (Circle.exp.continuous.comp continuous_fst))))
    (fun s t => by rw [Circle.exp_add_two_pi]) (h.isCurveFamily.continuous F.μ)
    (fun s => (D.map_zero _).symm) (fun s => rfl) h.degree hH s

/-- **Winding plain circles.**  An isotopy that fixes the closed set and the longitude makes plain
circles a third family of the frame with tips at the basepoint, and they stay level.  The arc still
leads from the basepoint to the closed set off the circles. -/
theorem IsPlainFamily.exists_isotopy [CompactSpace S] {n : ℕ} (hn : 2 ≤ n)
    (h : IsPlainFamily F (returnHeight n (1 + 1 / 2)) s₁ Z k V) (hA : IsFrameAngle F i₀ A) :
    ∃ D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ range F.long),
      IsThirdFamily F n (fun i => D.map 1 ∘ V i) ∧
      HasTips {F.bumpPoint n 1} (circleSet F.lower ∪ circleSet F.core)
        (fun i => D.map 1 ∘ V i) ∧
      IsLevelFamily F A k (fun i => D.map 1 ∘ V i) ∧
      ∃ s ∈ Ioc (F.s₀ - 2 * π) s₁, F.band F.μ (s, returnHeight n (1 + 1 / 2)) ∈ Z ∩
        connectedComponentIn (circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i)ᶜ
          (F.bumpPoint n 1) := by
  have hπ := Real.pi_pos
  obtain ⟨s₂, hs₂, h, hfirst⟩ := h.exists_first
  obtain ⟨t, ht⟩ : ∃ t, t = returnHeight n (1 + 1 / 2) := ⟨_, rfl⟩
  rw [← ht] at h hfirst ⊢
  have ht1 := h.abs_height_lt
  have hw : F.bumpPoint n 1 = F.band F.μ (F.s₀, t) := by
    rw [WindingFrame.bumpPoint, ht, Nat.cast_one]
  have hlev := h.isLevelFamily hA
  have hfam := hlev.isCurveFamily
  have hcl : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsClosed (circleSet c) := fun hc =>
    isClosed_iUnion_of_finite hc.isClosed_range
  set L := circleSet F.lower ∪ circleSet F.core with hL
  have hLc : IsClosed L := (hcl F.isCurveFamily_lower).union (hcl F.isCurveFamily_core)
  have hVμ : Continuous fun s : ℝ => V F.μ (Circle.exp s) :=
    (hfam.continuous F.μ).comp Circle.exp.continuous
  have hp₀ : V F.μ (Circle.exp F.s₀) ∉ L := by
    rw [h.self_exp]
    exact fun h' => h'.elim (F.notMem_lower hlev.height_lt)
      (F.notMem_core hlev.height_lt h.height_ne)
  -- a short arc of the circle of the meridian
  obtain ⟨η, hη0, hηπ, hη⟩ : ∃ η > 0, η < π ∧ ∀ s ∈ Metric.closedBall F.s₀ η,
      V F.μ (Circle.exp s) ∉ L := by
    obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hLc.isOpen_compl.preimage hVμ).mem_nhds hp₀)
    exact ⟨min ε 1, lt_min hε one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]),
      fun s hs => hε' (Metric.closedBall_subset_closedBall (min_le_left _ _) hs)⟩
  set a := (fun s : ℝ => V F.μ (Circle.exp s)) '' Metric.closedBall F.s₀ η with ha
  have haV : a ⊆ range (V F.μ) := by
    rintro _ ⟨s, -, rfl⟩
    exact mem_range_self _
  have haL : ∀ x ∈ a, x ∉ L := by
    rintro _ ⟨s, hs, rfl⟩
    exact hη s hs
  -- the arc at the height of the basepoint
  set P := heightArc F t s₂ with hP
  have hPw : F.bumpPoint n 1 ∈ P :=
    ⟨F.s₀ - 2 * π, ⟨le_rfl, h.angle_mem.1.le⟩, by rw [hw, ← band_sub_two_pi]⟩
  have hPl : Disjoint P (circleSet F.lower) := hA.disjoint_heightArc ht1 h.angle_mem.2
  have hPc := (isCompact_heightArc F t s₂).isClosed
  set K := Z ∪ P ∪ range F.long ∪ a with hK
  have hKc : IsClosed K := ((h.isClosed.union hPc).union (isCompact_range
    F.isRadius.isSmoothEmbedding.isEmbedding.continuous).isClosed).union
      ((isCompact_closedBall _ _).image hVμ).isClosed
  have hKV : K ∪ circleSet V = Z ∪ P ∪ range F.long ∪ circleSet V := by
    rw [hK, union_assoc, union_eq_self_of_subset_left (s := a) (t := circleSet V)
      (haV.trans (subset_iUnion (fun i => range (V i)) F.μ))]
  -- the curves to cross
  let b : (Fin d ⊕ Fin d) ⊕ ↥(circleSet F.lower ∩ circleSet F.core) → Circle → S :=
    Sum.elim (Sum.elim F.lower F.core) fun p _ => p
  have : Finite ↥(circleSet F.lower ∩ circleSet F.core) :=
    (finite_curves_inter F.isCurveFamily_lower F.isCurveFamily_core F.crosses_lower_core).to_subtype
  have hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j) := by
    rintro ((j | j) | p)
    exacts [(F.lower_isSmoothEmbedding j).contMDiff, (F.isSmoothEmbedding_core j).contMDiff,
      contMDiff_const]
  have hbL : ∀ j t, b j t ∈ L := by
    rintro ((j | j) | p) t
    exacts [Or.inl (mem_iUnion.2 ⟨j, mem_range_self t⟩),
      Or.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩), Or.inl p.2.1]
  obtain ⟨O, hO, hZO, hgp⟩ := h.exists_isOpen
  have hK₀ : IsClosed (circleSet V ∩ L) := (hcl hfam).inter hLc
  have hKO : K ⊆ O ∪ (circleSet V ∩ L)ᶜ := by
    rintro x (((hx | hx) | ⟨u, rfl⟩) | hx)
    · exact Or.inl (hZO hx)
    · exact Or.inr fun ⟨hV', _⟩ => disjoint_left.1 h.disjoint_arc hV' hx
    · refine Or.inr fun ⟨hV', hL'⟩ => ?_
      obtain ⟨j, v, hv⟩ := mem_iUnion.1 hV'
      obtain rfl : j = F.μ := by_contra fun hj => h.notMem_long j hj v ⟨u, hv.symm⟩
      rw [← hv, (h.eq_of_long_eq hv.symm).1] at hL'
      exact hp₀ hL'
    · exact Or.inr fun h' => haL x hx h'.2
  obtain ⟨A₁, hA₁⟩ := exists_transverse_fixing (b := b) h.isSmoothEmbedding h.disjoint hb hKc
    (hO.union hK₀.isOpen_compl) hKO fun j l s t hst hs => by
      have hsO : V j s ∈ O := hs.resolve_right fun h' =>
        h' ⟨mem_iUnion.2 ⟨j, mem_range_self s⟩, hst ▸ hbL l t⟩
      obtain ⟨h1, h2, h3⟩ := hgp j s hsO
      rcases l with (l | l) | p
      exacts [h1 l t hst, h2 l t hst, absurd (hst ▸ p.2) h3]
  -- the circles after the first isotopy
  let V₁ : Fin d → Circle → S := fun i => A₁.map 1 ∘ V i
  have hV₁ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (V₁ i) := fun i =>
    (h.isSmoothEmbedding i).diffeomorph_comp (A₁.map 1)
  have hd₁ : Pairwise fun i j => Disjoint (range (V₁ i)) (range (V₁ j)) := fun i j hij => by
    simp only [V₁, range_comp]
    exact disjoint_image_of_injective (A₁.map 1).injective (h.disjoint hij)
  obtain ⟨C, hC⟩ := Isotopy.exists_cutFamily_of_circles hV₁ hd₁
  have hCu : C.union = circleSet V₁ := iUnion_congr hC
  have hfix : ∀ {x}, A₁.map 1 x ∈ K → x ∈ K := fun {x} hx =>
    (A₁.map 1).injective (A₁.map_eq_self 1 _ hx) ▸ hx
  have hconn : IsPreconnected (K ∪ C.union)ᶜ := by
    have hKK : A₁.map 1 '' K = K :=
      (show EqOn (A₁.map 1) id K from fun x hx => A₁.map_eq_self 1 x hx).image_eq.trans (image_id K)
    have e : K ∪ circleSet V₁ = A₁.map 1 '' (K ∪ circleSet V) := by
      rw [image_union, hKK, HS.circleSet_diffeomorph_comp]
    rw [hCu, e, hKV, ← image_compl_eq (f := ⇑(A₁.map 1)) (A₁.map 1).bijective]
    exact (h.isPreconnected_long hA.s₀_mem.1 hfirst).image _ (A₁.map 1).continuous.continuousOn
  have hcut : ∀ i, ¬C.curve i ⊆ K := fun i hi => by
    rw [hC] at hi
    have hi' : range (V i) ⊆ K := by
      rintro _ ⟨u, rfl⟩
      exact hfix (hi ⟨u, rfl⟩)
    have hPi : ∀ u, V i u ∉ P := fun u => disjoint_left.1 h.disjoint_arc (mem_iUnion.2 ⟨i, u, rfl⟩)
    rcases eq_or_ne i F.μ with rfl | hne
    · rcases hi' ⟨Circle.exp (F.s₀ + π), rfl⟩ with ((h' | h') | ⟨v, hv⟩) | ⟨s, hs, he⟩
      · exact disjoint_left.1 h.disjoint_self ⟨_, rfl⟩ h'
      · exact hPi _ h'
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.eq_of_long_eq hv).1
        have h1 : (1 : ℝ) = ((2 * m : ℤ) : ℝ) := by
          push_cast
          nlinarith
        have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
        omega
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective F.μ he)
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
        have h1 : (-1 : ℝ) < m := by nlinarith [hs.1, hs.2]
        have h2 : (m : ℝ) < 0 := by nlinarith [hs.1, hs.2]
        have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
        have h2' : m < 0 := by exact_mod_cast h2
        omega
    · refine h.not_subset i hne fun x hx => ?_
      obtain ⟨u, rfl⟩ := hx
      rcases hi' ⟨u, rfl⟩ with ((h' | h') | h') | h'
      exacts [h', absurd h' (hPi u), absurd h' (h.notMem_long i hne u),
        absurd (haV h') (disjoint_left.1 (h.disjoint hne) ⟨u, rfl⟩)]
  -- the basepoint
  have hpt : ∀ j < 2, F.bumpPoint n j ∈ range F.long ∧ F.bumpPoint n j ∉ circleSet V ∧
      F.bumpPoint n j ∉ L := fun j hj => by
    obtain ⟨⟨h1, h2⟩, -⟩ := WindingFrame.bumpPoint_height (n := n) (j := j) (hj.trans_le hn)
    have h3 : |returnHeight n (j + 1 / 2)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨⟨_, F.isRadius.apply_exp _ h3⟩, fun h' => ?_, fun h' => h'.elim (F.notMem_lower h3)
      (F.notMem_core h3 (by linarith))⟩
    have h4 := hlev.eq_of_band_mem h3 h'
    linarith [(abs_lt.1 (h.height_lt F.s₀)).2]
  obtain ⟨hwl, hwV, hwL⟩ := hpt 1 one_lt_two
  have hwK : F.bumpPoint n 1 ∈ K := Or.inl (Or.inr hwl)
  have hwcl : F.bumpPoint n 1 ∈ closure Kᶜ := by
    have hG : Continuous fun s : ℝ => F.band F.μ (s, t) :=
      (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
    have hmem : F.band F.μ (F.s₀, t) ∈ (Z ∪ a)ᶜ := hw ▸ fun h' => h'.elim
      (disjoint_left.1 h.disjoint_long hwl) fun h' =>
        hwV (subset_iUnion (fun i => range (V i)) F.μ (haV h'))
    rw [hw]
    refine mem_closure_of_tendsto (b := 𝓝[<] F.s₀) (hG.tendsto F.s₀ |>.mono_left
      nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds ((((h.isClosed.union ((isCompact_closedBall _ _).image
      hVμ).isClosed).isOpen_compl.preimage hG).mem_nhds hmem)), Ioo_mem_nhdsLT
        (show s₂ < F.s₀ by linarith [h.angle_mem.2, hA.s₀_mem.1])] with s hs hs'
    have hsl := h.angle_mem.1
    rintro (((h' | ⟨r, hr, he⟩) | ⟨v, hv⟩) | h')
    · exact hs (Or.inl h')
    · obtain rfl : r = s := congrArg Prod.fst ((F.isBand F.μ).eq_of_abs_lt (p := (r, t))
        (q := (s, t)) ht1 ht1 he (abs_lt.2 ⟨by simp only; linarith [hr.1, hs'.2], by
          simp only; linarith [hr.2, hs'.1]⟩))
      exact hs'.1.not_ge hr.2
    · obtain ⟨-, m, hm⟩ := F.eq_of_long_eq (p := (s, t)) ht1 hv
      dsimp only at hm
      have h1 : (-1 : ℝ) < m := by nlinarith [hs'.1]
      have h2 : (m : ℝ) < 0 := by nlinarith [hs'.2]
      have h1' : -1 < m := by exact_mod_cast h1
      have h2' : m < 0 := by exact_mod_cast h2
      omega
    · exact hs (Or.inr h')
  have hV₁K : ∀ x ∈ K, x ∈ circleSet V₁ → x ∈ circleSet V := fun x hx hx' => by
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨i, u, (A₁.map_eq_self 1 _ (hfix hx)).symm⟩
  obtain ⟨D₁, Q, htr, hQ, htips⟩ := exists_windingTips_fixing (m := id) hV₁ hd₁ hb hA₁ hKc hC
    (fun i hi => absurd (mem_range_self i) hi) hconn hcut hLc.isOpen_compl
    ⟨_, hwcl, JoinedIn.refl ⟨hwL, hwK, fun h' => hwV (hV₁K _ hwK (hCu ▸ h'))⟩⟩ 1
  obtain ⟨B, hB⟩ := A₁.exists_trans subset_rfl D₁
  have hBV : ∀ i, B.map 1 ∘ V i = D₁.map 1 ∘ V₁ i := fun i => funext fun u => (hB _).1
  have hset : circleSet (fun i => B.map 1 ∘ V i) = B.map 1 '' circleSet V :=
    HS.circleSet_diffeomorph_comp _ _
  have hBK : ∀ x ∈ K, x ∈ (circleSet fun i => B.map 1 ∘ V i) → x ∈ circleSet V := fun x hx hm => by
    rw [hset] at hm
    obtain ⟨y, hy, he⟩ := hm
    rwa [(B.map 1).injective (he.trans (B.map_eq_self 1 _ hx).symm)] at hy
  refine ⟨B.restrict (union_subset_union_left _ subset_union_left |>.trans subset_union_left),
    ⟨fun i => (h.isSmoothEmbedding i).diffeomorph_comp (B.map 1),
    fun i j hij => ?_, ?_, fun j hj hm => ?_, MOV.crosses_symm fun i j s t hst => ?_,
    fun i j s t hst => ?_, eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h3⟩ => ?_⟩,
    ⟨C.comap (D₁.back 1), ?_, fun i e he => ?_⟩,
    hlev.moved h.isSmoothEmbedding B (subset_union_right.trans subset_union_left) ?_, s₂,
    ⟨h.angle_mem.1, hs₂⟩, h.end_mem, ?_⟩
  · simp only [onFun, comp_apply, range_comp]
    exact disjoint_image_of_injective (B.map 1).injective (h.disjoint hij)
  · change IsPreconnected (circleSet fun i => B.map 1 ∘ V i)ᶜ
    rw [hset, ← image_compl_eq (f := ⇑(B.map 1)) (B.map 1).bijective]
    exact h.isPreconnected.image _ (B.map 1).continuous.continuousOn
  · obtain ⟨h1, h2, -⟩ := hpt j hj
    exact h2 (hBK _ (Or.inl (Or.inr h1)) hm)
  · change (conj (velocity (B.map 1 ∘ V i) s) * _).im ≠ 0
    rw [hBV]
    exact htr i (Sum.inl (Sum.inl j)) s t ((hB _).1.symm.trans hst)
  · change (conj (velocity (B.map 1 ∘ V i) s) * _).im ≠ 0
    rw [hBV]
    exact htr i (Sum.inl (Sum.inr j)) s t ((hB _).1.symm.trans hst)
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h2
    exact htr i (Sum.inr ⟨x, h1, h3⟩) u 1 ((hB _).1.symm.trans hu) (by simp [b, velocity])
  · rw [Isotopy.CutFamily.union_comap, hCu]
    change _ = circleSet fun i => B.map 1 ∘ V i
    rw [show (fun i => B.map 1 ∘ V i) = fun i => D₁.map 1 ∘ V₁ i from funext hBV]
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 hx
    · exact mem_iUnion.2 ⟨i, u, (congrArg (D₁.map 1) hu).trans (D₁.map_back_one x)⟩
    · exact mem_iUnion.2 ⟨i, u, hu ▸ (D₁.back_one_map _).symm⟩
  · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := htips i e he
    exact ⟨_, rfl, y, (hQ hy).2, γ, hγ, by rw [h1, Nat.cast_one, mul_one], h2⟩
  · filter_upwards [Metric.closedBall_mem_nhds F.s₀ hη0] with s hs
    exact Or.inr ⟨s, hs, rfl⟩
  · have hPp : IsPreconnected P := isPreconnected_Icc.image _
      ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    have hPs : P ⊆ (circleSet F.lower ∪ circleSet fun i => B.map 1 ∘ V i)ᶜ := fun x hx h' =>
      h'.elim (disjoint_left.1 hPl hx) fun h' =>
        disjoint_left.1 h.disjoint_arc (hBK x (Or.inl (Or.inl (Or.inr hx))) h') hx
    exact hPp.subset_connectedComponentIn hPw hPs ⟨s₂, ⟨h.angle_mem.1.le, le_rfl⟩, rfl⟩

end Isotopy

end FurtherProofs.ContactClass

end

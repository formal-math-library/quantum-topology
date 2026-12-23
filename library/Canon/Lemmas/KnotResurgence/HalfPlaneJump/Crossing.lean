import Canon.Lemmas.KnotResurgence.HalfPlaneJump.Directions

/-!
# Crossing the rays of the singular points

The sums of a family in two directions are connected by the sum over the paths of singular points
between these directions.  This holds on either side of the imaginary axis, and up to the axis, at
which the rays accumulate.

## Main results

* `Resurgence.ExponentialFamily.IsDirectionSums.eq_pathSum`: the sums on one side of the axis.
* `Resurgence.ExponentialFamily.IsDirectionSums.eq_of_lateralLimit`: the limit from below.
* `Resurgence.ExponentialFamily.IsDirectionSums.eq_pathSum_of_lateralLimit`: the limit from above.
-/

open Complex Filter Set
open scoped Real Topology

noncomputable section

namespace Resurgence.ExponentialFamily

open PowerSeries

variable {J : Type*} {F : ExponentialFamily J}

/-! ### Sums over the paths in a set of directions -/

/-- The rays of two sets of directions. -/
theorem rays_union (s s' : Set ℝ) : rays (s ∪ s') = rays s ∪ rays s' := by
  ext z
  simp only [rays, mem_ofPred_eq, mem_union]
  grind

/-- A point on the rays of a set lies on the ray of one of its directions. -/
theorem mem_rays_iff {s : Set ℝ} {z : ℂ} : z ∈ rays s ↔ ∃ x ∈ s, z ∈ rays {x} := by
  simp [rays]

/-- In a half turn a point has only one direction. -/
theorem mem_rays_iff_mem {α y : ℝ} {s : Set ℝ} (hs : s ⊆ Ico α (α + π)) (hy : y ∈ Ico α (α + π))
    {z : ℂ} (hz : z ∈ rays {y}) : z ∈ rays s ↔ y ∈ s := by
  refine ⟨fun h => ?_, fun h => mem_rays_iff.2 ⟨y, h, hz⟩⟩
  obtain ⟨x, hx, t, ht, h1⟩ := h
  obtain ⟨y', hy', u, hu, h2⟩ := hz
  rw [mem_singleton_iff.1 hy'] at h2
  have h3 := im_mul_conj_pos_iff hy (hs hx) hu ht
  have h4 := im_mul_conj_pos_iff (hs hx) hy ht hu
  rw [← h1, ← h2] at h3 h4
  have h5 : y = x := le_antisymm (not_lt.1 fun h => not_im_mul_conj_self_pos z (h3.2 h))
    (not_lt.1 fun h => not_im_mul_conj_self_pos z (h4.2 h))
  rwa [h5]

/-- If the sets of directions converge in a half turn, so do the sets of points on their rays. -/
theorem eventually_mem_rays_iff {α : ℝ} {ι : Type*} {l : Filter ι} {s' : ι → Set ℝ} {s : Set ℝ}
    (hs' : ∀ᶠ i in l, s' i ⊆ Ico α (α + π)) (hs : s ⊆ Ico α (α + π))
    (h : ∀ y, ∀ᶠ i in l, (y ∈ s' i ↔ y ∈ s)) (z : ℂ) :
    ∀ᶠ i in l, (z ∈ rays (s' i) ↔ z ∈ rays s) := by
  by_cases hz : ∃ y ∈ Ico α (α + π), z ∈ rays {y}
  · obtain ⟨y, hy, hz⟩ := hz
    filter_upwards [hs', h y] with i h1 h2
    rw [mem_rays_iff_mem h1 hy hz, mem_rays_iff_mem hs hy hz, h2]
  · filter_upwards [hs'] with i h1
    rw [mem_rays_iff, mem_rays_iff]
    exact iff_of_false (fun ⟨y, hy, h⟩ => hz ⟨y, h1 hy, h⟩) fun ⟨y, hy, h⟩ => hz ⟨y, hs hy, h⟩

section Rays

variable {w m : J → J → ℤ → ℂ} {v : J → ℂ} {s s' : Set ℝ}

/-- Directions without singular points do not count. -/
theorem pathSum_rays_congr (hs : s ⊆ s')
    (h : ∀ x ∈ s', x ∉ s → ∀ a b k, F.singularPoint a b k ∉ rays {x}) :
    F.pathSum w (rays s) v = F.pathSum w (rays s') v := by
  refine pathSum_congr fun a b k => ⟨fun hq => rays_mono hs hq, fun hq => ?_⟩
  obtain ⟨x, hx, hq⟩ := mem_rays_iff.1 hq
  exact mem_rays_iff.2 ⟨x, by_contra fun h' => h x hx h' a b k hq, hq⟩

/-- Without directions only the empty path counts. -/
theorem pathSum_rays_empty (w : J → J → ℤ → ℂ) (v : J → ℂ) : F.pathSum w (rays ∅) v = v := by
  funext σ
  have h : rays ∅ = (∅ : Set ℂ) := by simp [rays]
  rw [h, pathSum_of_hasSum (R := ∅) (s := 0) (by simp) (by simp) hasSum_empty, add_zero]

/-- The composition over two sets of directions. -/
theorem pathSum_rays_union [Finite J] {α : ℝ} (hα : s ∪ s' ⊆ Ico α (α + π))
    (h : ∀ x ∈ s', ∀ y ∈ s, y < x) (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ rays (s ∪ s') → ‖w a b k‖ ≤ ‖m a b k‖) (v : J → ℂ) :
    F.pathSum w (rays (s ∪ s')) v = F.pathSum w (rays s') (F.pathSum w (rays s) v) := by
  rw [rays_union] at hw ⊢
  refine pathSum_union ?_ hm hw v
  rintro _ ⟨x, hx, t, ht, rfl⟩ _ ⟨y, hy, u, hu, rfl⟩
  exact (im_mul_conj_pos_iff (hα (.inr hx)) (hα (.inl hy)) ht hu).2 (h x hx y hy)

end Rays

/-! ### Crossing finitely many rays -/

variable {A : ℝ} {D : Set ℝ} {w : ℂ → J → J → ℤ → ℂ} {L : ℝ → J → ℂ → ℂ}

/-- **Crossing the rays of a sector** composes their jumps. -/
theorem IsDirectionSums.eq_pathSum [Finite J] (hL : F.IsDirectionSums A D w L) {φ φ' : ℝ}
    (hle : φ ≤ φ') (hπ : φ' < φ + π) (hD : Icc φ φ' ⊆ D) {z : ℂ}
    (hz : ∀ x ∈ Icc φ φ', A < (Circle.exp x * z).re) {m : J → J → ℤ → ℂ}
    (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)
    (hw : ∀ a b k, F.singularPoint a b k ∈ rays (Ico φ φ') → ‖w z a b k‖ ≤ ‖m a b k‖) :
    (fun σ => L φ' σ z) = F.pathSum (w z) (rays (Ico φ φ')) fun σ => L φ σ z := by
  let P (x : ℝ) : Prop :=
    (fun σ => L x σ z) = F.pathSum (w z) (rays (Ico φ x)) fun σ => L φ σ z
  have h0 : P φ := by
    simp only [P]
    rw [Ico_self, pathSum_rays_empty]
  -- the jumps up to a direction are those before it
  have hleft (x : ℝ) (hx : x ∈ Ioc φ φ') (h : ∀ y ∈ Ico φ x, P y) : P x := by
    obtain ⟨δ, hδ, h1, h2, -⟩ := hL x (hD ⟨hx.1.le, hx.2⟩)
    obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hx.1 (sub_lt_self x hδ))
    have hy1 : y ∈ Ico φ x := ⟨(le_max_left _ _).trans hy.le, hy'⟩
    have hy2 : y ∈ Ioo (x - δ) x := ⟨(le_max_right _ _).trans_lt hy, hy'⟩
    have hy3 : y ∈ Icc φ φ' := ⟨hy1.1, hy'.le.trans hx.2⟩
    obtain ⟨d, hd, -, h3, -⟩ := hL y (hD hy3)
    have h4 : (fun σ => L x σ z) = fun σ => L y σ z := funext fun σ =>
      ((h2 σ).eq_of_mem hy2 hd (h3 σ) (hz y hy3)).symm
    have h5 : F.pathSum (w z) (rays (Ico φ y)) (fun σ => L φ σ z) =
        F.pathSum (w z) (rays (Ico φ x)) fun σ => L φ σ z :=
      pathSum_rays_congr (Ico_subset_Ico_right hy'.le) fun u hu hu' => by
        have hu1 : y ≤ u := le_of_not_gt fun h => hu' ⟨hu.1, h⟩
        exact (h1 u ⟨hy2.1.trans_le hu1, hu.2.trans (lt_add_of_pos_right x hδ)⟩).2 hu.2.ne
    exact h4.trans ((h y hy1).trans h5)
  have hright (x : ℝ) (hx : x ∈ Ico φ φ') (h : P x) : ∃ y ∈ Ioc x φ', ∀ u ∈ Ioc x y, P u := by
    obtain ⟨δ, hδ, h1, -, h2⟩ := hL x (hD ⟨hx.1, hx.2.le⟩)
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min (lt_add_of_pos_right x hδ) hx.2)
    refine ⟨y, ⟨hy, (hy'.trans_le (min_le_right _ _)).le⟩, fun u hu => ?_⟩
    have hu1 : u < x + δ := hu.2.trans_lt (hy'.trans_le (min_le_left _ _))
    have hu2 : u < φ' := hu.2.trans_lt (hy'.trans_le (min_le_right _ _))
    have h3 : Ico φ x ∪ {x} ⊆ Ico φ u := by
      rintro v (hv | rfl)
      · exact ⟨hv.1, hv.2.trans hu.1⟩
      · exact ⟨hx.1, hu.1⟩
    simp only [P]
    rw [h2 u ⟨hu.1, hu1⟩ z (hz u ⟨hx.1.trans hu.1.le, hu2.le⟩) (hz x ⟨hx.1, hx.2.le⟩), h,
      ← pathSum_rays_congr h3, pathSum_rays_union (α := φ) (m := m) _ _ hm]
    · exact fun a b k hq => hw a b k (rays_mono (h3.trans (Ico_subset_Ico_right hu2.le)) hq)
    · exact h3.trans (Ico_subset_Ico_right (hu2.le.trans hπ.le))
    · rintro _ rfl y hy
      exact hy.2
    · refine fun v hv hv' => (h1 v ⟨?_, hv.2.trans hu1⟩).2 ?_
      · have : x ≤ v := le_of_not_gt fun h => hv' (.inl ⟨hv.1, h⟩)
        linarith
      · rintro rfl
        exact hv' (.inr rfl)
  -- continuous induction
  set B : Set ℝ := {x | x ∈ Icc φ φ' ∧ ∀ y ∈ Icc φ x, P y} with hBdef
  have hB : φ ∈ B := ⟨⟨le_rfl, hle⟩, fun y hy => le_antisymm hy.1 hy.2 ▸ h0⟩
  have hbdd : BddAbove B := ⟨φ', fun x hx => hx.1.2⟩
  have hc1 : φ ≤ sSup B := le_csSup hbdd hB
  have hc2 : sSup B ≤ φ' := csSup_le ⟨φ, hB⟩ fun x hx => hx.1.2
  have hlt : ∀ y ∈ Ico φ (sSup B), P y := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup ⟨φ, hB⟩ hy.2
    exact hx.2 y ⟨hy.1, hyx.le⟩
  have hPc : P (sSup B) := by
    rcases hc1.eq_or_lt with h | h
    · exact h ▸ h0
    · exact hleft _ ⟨h, hc2⟩ hlt
  rcases hc2.eq_or_lt with h | h
  · rw [h] at hPc
    exact hPc
  · obtain ⟨y, hy, hy'⟩ := hright _ ⟨hc1, h⟩ hPc
    refine absurd (le_csSup hbdd ⟨⟨hc1.trans hy.1.le, hy.2⟩, fun u hu => ?_⟩) hy.1.not_ge
    rcases lt_trichotomy u (sSup B) with h' | rfl | h'
    · exact hlt u ⟨hu.1, h'⟩
    · exact hPc
    · exact hy' u ⟨h', hu.2⟩

/-! ### Limits -/

/-- A lateral limit is the limit of the sums in the directions just below those beside it. -/
theorem IsDirectionSums.tendsto (hL : F.IsDirectionSums A D w L) {β u : ℝ} (hu : 0 < u)
    (hA : A < u) {l l' : Filter ℝ} (hl' : l' ≤ 𝓝 β) (hD : ∀ᶠ x in l', x ∈ D)
    (hl : ∀ P : ℝ → Prop, (∀ᶠ y in l, P y) → ∀ᶠ x in l', ∀ᶠ y in 𝓝[<] x, P (y - β)) {σ : J} {s : ℂ}
    (h : (F.series σ).HasLateralLimit (u * Circle.exp (-β))⁻¹ l s) :
    Tendsto (fun x => L x σ (u * Circle.exp (-β))) l' (𝓝 s) := by
  have h0 : A < (Circle.exp β * (u * Circle.exp (-β)) : ℂ).re := by
    rwa [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, mul_one, ofReal_re]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hD, hl _ (h.2 ε hε), hl' (eventually_mem_halfPlane h0)] with x h1 h2 h3
  obtain ⟨δ, hδ, -, h4, -⟩ := hL x h1
  have e : ∀ᶠ y in 𝓝[<] x, ‖L x σ (u * Circle.exp (-β)) - s‖ < ε := by
    filter_upwards [h2, Ioo_mem_nhdsLT (sub_lt_self x hδ),
      nhdsWithin_le_nhds (eventually_mem_halfPlane h3)] with y h5 h6 h7
    exact h5 _ ((hasBorelSumAlong_ray_iff hu).1 (h4 σ y h6 _ h7).2)
  rw [dist_eq_norm]
  exact e.exists.choose_spec

variable {β u : ℝ} (hu : 0 < u) (hA : A < u) {m : J → J → ℤ → ℂ}
  (hm : Summable fun q : J × J × ℤ => m q.1 q.2.1 q.2.2)

include hu hA hm in
/-- **The limit from below**: what the sums in directions below `β` continue to is their lateral
limit. -/
theorem IsDirectionSums.eq_of_lateralLimit [Finite J] (hL : F.IsDirectionSums A D w L) {α : ℝ}
    (hα : α ∈ Ico (β - π) β) (hD : Ioo α β ⊆ D)
    (hw : ∀ a b k, F.singularPoint a b k ∈ rays (Ico α β) →
      ‖w (u * Circle.exp (-β)) a b k‖ ≤ ‖m a b k‖) {lower v : J → ℂ}
    (h : ∀ a, (F.series a).HasLateralLimit (u * Circle.exp (-β))⁻¹ (𝓝[<] 0) (lower a))
    (hv : ∀ᶠ y in 𝓝[<] β, v = F.pathSum (w (u * Circle.exp (-β))) (rays (Ico y β))
      fun a => L y a (u * Circle.exp (-β))) : v = lower := by
  have h3 (a : J) := hL.tendsto hu hA (l := 𝓝[<] 0) (l' := 𝓝[<] β) nhdsWithin_le_nhds
    (by filter_upwards [Ioo_mem_nhdsLT hα.2] with y hy using hD hy)
    (fun P hP => by
      obtain ⟨r, hr, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hP
      filter_upwards [Ioo_mem_nhdsLT (add_lt_of_neg_right β hr)] with v hv
      filter_upwards [Ioo_mem_nhdsLT hv.1] with y hy
      exact h ⟨by linarith [hy.1], by linarith [hy.2, hv.2]⟩) (h a)
  refine funext fun a => ?_
  have h4 := tendsto_pathSum (F := F) (l := 𝓝[<] β) (H' := fun y => rays (Ico y β)) (H := rays ∅)
    (w := w (u * Circle.exp (-β))) hm ?_ ?_ h3 a
  · rw [pathSum_rays_empty] at h4
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [hv] with y hy
    exact congrFun hy a
  · filter_upwards [Ioo_mem_nhdsLT hα.2] with y hy a b k hq
    exact hw a b k (rays_mono (Ico_subset_Ico_left hy.1.le) hq)
  · refine fun a b k => eventually_mem_rays_iff (α := α) ?_ (empty_subset _) (fun v => ?_) _
    · filter_upwards [Ioo_mem_nhdsLT hα.2] with y hy
      exact Ico_subset_Ico hy.1.le (by linarith [hα.1])
    · rcases lt_or_ge v β with hv | hv
      · filter_upwards [Ioo_mem_nhdsLT hv] with y hy
        exact iff_of_false (fun h => h.1.not_gt hy.1) (notMem_empty v)
      · exact .of_forall fun y => iff_of_false (fun h => h.2.not_ge hv) (notMem_empty v)

include hu hA hm in
/-- **The limit from above**: the sums in directions above `β` are those over the paths from their
lateral limit. -/
theorem IsDirectionSums.eq_pathSum_of_lateralLimit [Finite J] (hL : F.IsDirectionSums A D w L)
    {φ : ℝ} (hφ : φ ∈ Ioo β (β + π)) (hD : Ioc β φ ⊆ D)
    (hz : ∀ x ∈ Ioc β φ, A < (Circle.exp x * (u * Circle.exp (-β)) : ℂ).re)
    (hw : ∀ a b k, F.singularPoint a b k ∈ rays (Ioo β φ) →
      ‖w (u * Circle.exp (-β)) a b k‖ ≤ ‖m a b k‖) {upper : J → ℂ}
    (h : ∀ a, (F.series a).HasLateralLimit (u * Circle.exp (-β))⁻¹ (𝓝[>] 0) (upper a)) :
    (fun a => L φ a (u * Circle.exp (-β))) =
      F.pathSum (w (u * Circle.exp (-β))) (rays (Ioo β φ)) upper := by
  have h3 (a : J) := hL.tendsto hu hA (l := 𝓝[>] 0) (l' := 𝓝[>] β) nhdsWithin_le_nhds
    (by filter_upwards [Ioo_mem_nhdsGT hφ.1] with y hy using hD ⟨hy.1, hy.2.le⟩)
    (fun P hP => by
      obtain ⟨r, hr, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right β hr)] with v hv
      filter_upwards [Ioo_mem_nhdsLT hv.1] with y hy
      exact h ⟨by linarith [hy.1], by linarith [hy.2, hv.2]⟩) (h a)
  have hsub {y : ℝ} (hy : y ∈ Ioo β φ) : Ico y φ ⊆ Ioo β φ := fun v hv =>
    ⟨hy.1.trans_le hv.1, hv.2⟩
  have hsub' : Ioo β φ ⊆ Ico β (β + π) := fun v hv => ⟨hv.1.le, hv.2.trans hφ.2⟩
  refine funext fun a => ?_
  have h4 := tendsto_pathSum (F := F) (l := 𝓝[>] β) (H' := fun y => rays (Ico y φ))
    (H := rays (Ioo β φ)) (w := w (u * Circle.exp (-β))) hm ?_ ?_ h3 a
  · refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [Ioo_mem_nhdsGT hφ.1] with y hy
    exact congrFun (hL.eq_pathSum hy.2.le (by linarith [hy.1, hφ.2])
      (fun v hv => hD ⟨hy.1.trans_le hv.1, hv.2⟩)
      (fun v hv => hz v ⟨hy.1.trans_le hv.1, hv.2⟩) hm fun a b k hq =>
        hw a b k (rays_mono (hsub hy) hq)) a
  · filter_upwards [Ioo_mem_nhdsGT hφ.1] with y hy a b k hq
    exact hw a b k (rays_mono (hsub hy) hq)
  · refine fun a b k => eventually_mem_rays_iff (α := β) ?_ hsub' (fun v => ?_) _
    · filter_upwards [Ioo_mem_nhdsGT hφ.1] with y hy
      exact (hsub hy).trans hsub'
    · rcases lt_or_ge β v with hv | hv
      · filter_upwards [Ioo_mem_nhdsGT hv] with y hy
        exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨hy.2.le, h.2⟩⟩
      · filter_upwards [Ioo_mem_nhdsGT hφ.1] with y hy
        exact iff_of_false (fun h => (hy.1.trans_le h.1).not_ge hv) fun h => h.1.not_ge hv

end Resurgence.ExponentialFamily

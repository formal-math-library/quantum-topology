/-
Leaves of one flat cover which correspond to crossing leaves of another one.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Approx
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Between

/-!
# Crossing of corresponding leaves

Let sequences of maps compare the two foliations of a flat cover `D` with those of `D'`.  A leaf of
`D` between the images of two close points of a segment of `D'` has the distant points of this
segment on its two sides.  The points far out in the four quadrants of two crossing leaves of `D'`
then lie in the four quadrants of two leaves of `D`, which therefore meet.

* `FurtherTheorems.PseudoAnosov.mem_side_of_line`: the distant points of a segment.
* `FurtherTheorems.PseudoAnosov.inter_nonempty_of_quadrants`: leaves with four quadrants meet.
* `FurtherTheorems.PseudoAnosov.exists_forall_inter_nonempty`: the crossing.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {l m v w : ℝ → X} {U W : Set X} {k ε η : ℝ}

/-- **Distant points of a line.** If a leaf passes between the points `p (-η)` and `p η` of a path
which nearly multiplies distances by `k`, all later points are beyond the leaf. -/
theorem mem_side_of_line [PreconnectedSpace X] (hl : D.IsHSeg l univ)
    (h : IsSidePair (range l) U W) {p : ℝ → X} {S : Set ℝ}
    (hp : ∀ s ∈ S, ∀ t ∈ S, |k * |s - t| - vdist D (p s) (p t)| ≤ ε) (hη : 0 < η) (hηS : η ∈ S)
    (hηS' : -η ∈ S) (hU : p η ∈ U) (hW : p (-η) ∈ W) (hm : 2 * ε < vdist D (l 0) (p η)) {t : ℝ}
    (ht : t ∈ S) (hηt : η ≤ t) : p t ∈ U ∧ k * (t - η) ≤ vdist D (l 0) (p t) := by
  have e1 := abs_le.1 (hp _ hηS _ hηS')
  have e2 := abs_le.1 (hp _ ht _ hηS')
  have e3 := abs_le.1 (hp _ ht _ hηS)
  rw [abs_of_nonneg (by linarith)] at e1
  rw [abs_of_nonneg (by linarith)] at e2
  rw [abs_of_nonneg (by linarith)] at e3
  have e4 := vdist_eq_add hl h hU hW 0
  rw [vdist_comm D (p η) (l 0)] at e4
  have key : p t ∈ U := by
    refine mem_side_of_sub_lt hl h hU (t := 0) (y := p (-η)) ?_
    nlinarith
  refine ⟨key, ?_⟩
  have e5 := vdist_eq_add hl h key hW 0
  rw [vdist_comm D (p t) (l 0)] at e5
  nlinarith

/-- A point whose image is close to the image of a distant point of the line is on the same side as
that point, when the map moves points by at most `K`. -/
theorem mem_side_of_far [PreconnectedSpace X] (hl : D.IsHSeg l univ)
    (h : IsSidePair (range l) U W) {T : X → X} {K : ℝ} (hK : ∀ x, vdist D (T x) x ≤ K) {p : ℝ → X}
    (hp : ∀ s t, |k * |s - t| - vdist D (T (p s)) (T (p t))| ≤ ε) (hη : 0 < η) (hU : T (p η) ∈ U)
    (hW : T (p (-η)) ∈ W) (hm : 2 * ε < vdist D (l 0) (T (p η))) {t : ℝ} (ht : η ≤ t) {y : X}
    (hy : vdist D (T (p t)) (T y) + K < k * (t - η)) : y ∈ U := by
  obtain ⟨h1, h2⟩ := mem_side_of_line hl h (p := fun t => T (p t)) (S := univ)
    (fun s _ t _ => hp s t) hη (mem_univ _) (mem_univ _) hU hW hm (mem_univ t) ht
  rw [vdist_comm] at h2
  have hK0 := (vdist_nonneg D (T y) y).trans (hK y)
  have h3 : T y ∈ U := mem_side_of_vdist_lt hl h h1 (t := 0) (by linarith)
  refine mem_side_of_vdist_lt hl h h3 (t := 0) ((hK y).trans_lt ?_)
  linarith [vdist_triangle D (T (p t)) (T y) (l 0)]

/-- A horizontal and a vertical leaf with a point in each of the four quadrants meet. -/
theorem inter_nonempty_of_quadrants {L L' U W U' W' : Set X} (h : IsSidePair L U W)
    (h' : IsSidePair L' U' W') (h₁ : (U ∩ U').Nonempty) (h₂ : (U ∩ W').Nonempty)
    (h₃ : (W ∩ U').Nonempty) (h₄ : (W ∩ W').Nonempty) : (L ∩ L').Nonempty := by
  by_contra hne
  have hd : Disjoint L L' := disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  have key : ∀ {U W U' W' : Set X}, IsSidePair L U W → IsSidePair L' U' W' → L' ⊆ U → L ⊆ U' →
      (W ∩ W').Nonempty → False := fun {U W U' W'} s s' h1 h2 ⟨x, hx, hx'⟩ =>
    disjoint_left.1 s'.disjoint ((s.subset_of_subset s' h1 h2).1 (Or.inl hx)) hx'
  rcases h.subset_or_subset h'.isPreconnected hd.symm with g | g <;>
    rcases h'.subset_or_subset h.isPreconnected hd with g' | g'
  · exact key h h' g g' h₄
  · exact key h h'.symm g g' h₃
  · exact key h.symm h' g g' h₂
  · exact key h.symm h'.symm g g' h₁

namespace Approximates

variable {T : ℕ → X → X} {s : Set ℝ} {g : ℝ → X}

/-- From some member on, the maps nearly multiply all vertical lengths by `k`. -/
theorem exists_vseg (h : Approximates D D' T k) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ (s : Set ℝ) g,
    s.OrdConnected → D'.IsVSeg g s → ∀ t ∈ s, ∀ u ∈ s,
      |k * |t - u| - vdist D (T n (g t)) (T n (g u))| ≤ ε := by
  obtain ⟨N, hN⟩ := h.vseg ε hε
  refine ⟨N, fun n hn s g hs hg t ht u hu => ?_⟩
  wlog htu : t ≤ u generalizing t u
  · rw [vdist_comm, abs_sub_comm t u]
    exact this u hu t ht (le_of_not_ge htu)
  have := hN n hn (fun x => g (x + t)) (u - t) (sub_nonneg.2 htu)
    (hg.comp_add_const t fun x hx => hs.out ht hu ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [abs_sub_comm, abs_sub_comm t u, abs_of_nonneg (sub_nonneg.2 htu)]
  simpa using this

/-- From some member on, the maps nearly shrink all horizontal segments. -/
theorem exists_hseg (h : Approximates D D' T k) (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ (s : Set ℝ) g,
    s.OrdConnected → D'.IsHSeg g s → ∀ t ∈ s, ∀ u ∈ s, vdist D (T n (g t)) (T n (g u)) ≤ ε := by
  obtain ⟨N, hN⟩ := h.hseg ε hε
  refine ⟨N, fun n hn s g hs hg t ht u hu => ?_⟩
  wlog htu : t ≤ u generalizing t u
  · rw [vdist_comm]
    exact this u hu t ht (le_of_not_ge htu)
  have := hN n hn (fun x => g (x + t)) (u - t) (sub_nonneg.2 htu)
    (hg.comp_add_const t fun x hx => hs.out ht hu ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  simpa using this

/-- For the exchanged foliations the maps nearly shrink all vertical segments. -/
theorem exists_vseg_rotate (h : Approximates D.rotate D'.rotate T k) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (s : Set ℝ) g, s.OrdConnected → D'.IsVSeg g s → ∀ t ∈ s, ∀ u ∈ s,
      vdist D.rotate (T n (g t)) (T n (g u)) ≤ ε := by
  obtain ⟨N, hN⟩ := h.exists_hseg hε
  refine ⟨N, fun n hn s g hs hg t ht u hu => ?_⟩
  have := hN n hn (Neg.neg ⁻¹' s) (fun x => g (-x)) (hs.preimage_anti fun a b => neg_le_neg)
    (isHSeg_rotate.2 (by simpa using hg)) (-t) (by simpa using ht) (-u) (by simpa using hu)
  simpa using this

/-- For the exchanged foliations the maps nearly multiply all horizontal lengths by `k`. -/
theorem exists_hseg_rotate (h : Approximates D.rotate D'.rotate T k) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (s : Set ℝ) g, s.OrdConnected → D'.IsHSeg g s → ∀ t ∈ s, ∀ u ∈ s,
      |k * |t - u| - vdist D.rotate (T n (g t)) (T n (g u))| ≤ ε := by
  obtain ⟨N, hN⟩ := h.exists_vseg hε
  exact ⟨N, fun n hn s g hs hg => hN n hn s g hs (isVSeg_rotate.2 hg)⟩

end Approximates

variable [T2Space X] [SimplyConnectedSpace X]

/-- **Crossing.** Near a crossing of two leaves of `D'`, a vertical and a horizontal leaf of `D`
which pass with a margin between the images of close points of the two leaves meet. -/
theorem exists_forall_inter_nonempty {A B : ℕ → X → X} {k' : ℝ} (hV : Approximates D D' B k)
    (hH : Approximates D.rotate D'.rotate A k') {f : ℂ → X} {N₀ : Set ℂ}
    (hf : IsNatural D'.charts f N₀) {z : ℂ} (hN₀ : N₀ ∈ 𝓝 z) (hm : D'.IsVSeg m univ)
    (hmz : m 0 = f z) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, η ∈ Ioo 0 η₀ → ∀ ρ > 0, ∃ N, ∀ n ≥ N, ∀ v Uv Wv w Uw Ww,
      D.IsVSeg v univ → IsSidePair (range v) Uv Wv →
      A n (f (z + η)) ∈ Uv → A n (f (z - η)) ∈ Wv →
      ρ ≤ vdist D.rotate (v 0) (A n (f (z + η))) → ρ ≤ vdist D.rotate (v 0) (A n (f (z - η))) →
      D.IsHSeg w univ → IsSidePair (range w) Uw Ww →
      B n (f (z + η * I)) ∈ Uw → B n (f (z - η * I)) ∈ Ww →
      ρ ≤ vdist D (w 0) (B n (f (z + η * I))) → ρ ≤ vdist D (w 0) (B n (f (z - η * I))) →
      (range v ∩ range w).Nonempty := by
  obtain ⟨K₁, hK₁⟩ := hV.bounded
  obtain ⟨K₂, hK₂⟩ := hH.bounded
  -- the distance `M` along the leaves at which points are deep in the quadrants
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M : ℝ, 1 < M ∧ K₁ + 1 < k * (M - 1) ∧ K₂ + 1 < k' * (M - 1) := by
    have h : ∀ a : ℝ, 0 < a → ∀ b, ∀ᶠ M : ℝ in atTop, b < a * (M - 1) := fun a ha b =>
      ((tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop ha)
        |>.eventually_gt_atTop b
    exact ((eventually_gt_atTop 1).and ((h k hV.pos _).and (h k' hH.pos _))).exists
  -- the vertical leaf runs upwards in the coordinate
  obtain ⟨m, hm, r, hr, hmf⟩ : ∃ m₁, D'.IsVSeg m₁ univ ∧ ∃ r > 0, ∀ t ∈ Ioo (-r) r,
      m₁ t = f (z + t * I) := by
    have hc : Continuous fun t : ℝ => (t : ℂ) * I + z := by fun_prop
    have h0 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) * I + z ∈ N₀ :=
      (hc.tendsto' 0 z (by simp)).eventually hN₀
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h0
    have hg : D'.IsVSeg (fun t : ℝ => f ((t : ℂ) * I + z)) (Ioo (-r) r) := by
      simpa using isVSeg_comp hf 1 z (s := Ioo (-r) r) fun t ht => by
        simpa using hball (by simpa [abs_lt] using ht)
    obtain ⟨σ, hσ⟩ := hm.exists_reparam hg isPreconnected_Ioo (t₀ := 0) ⟨by linarith, hr⟩
      (u₀ := 0) (by simpa using hmz.symm)
    refine ⟨fun t => m (((σ : ℤ) : ℝ) * t + 0), hm.comp_affine σ 0 (mapsTo_univ _ _), r, hr,
      fun t ht => ?_⟩
    rw [add_comm z]
    simpa using (hσ ht).symm
  -- complete horizontal leaves far above and far below
  obtain ⟨h₁, hh₁, l₁, hl₁, hl₁0⟩ := hm.exists_complete (show M < M + 1 by linarith)
    (subset_univ _)
  obtain ⟨h₂, hh₂, l₂, hl₂, hl₂0⟩ := hm.exists_complete (show -(M + 1) < -M by linarith)
    (subset_univ _)
  -- a thin strip around the vertical leaf
  obtain ⟨δ, hδ, F, hF, hFm⟩ := (hm.mono (subset_univ (Icc (-(M + 1)) (M + 1)))).exists_strip
    (by linarith)
  set S := {w : ℂ | w.im ∈ Ioo (-(M + 1) - δ) (M + 1 + δ) ∧ |w.re| < δ}
  have hFf : ∀ᶠ w in 𝓝 (0 : ℂ), F w = f (w + z) := by
    have h1 : S ∈ 𝓝 (0 : ℂ) := ((isOpen_Ioo.preimage continuous_im).inter
      (isOpen_lt continuous_re.abs continuous_const)).mem_nhds
        ⟨by simp; constructor <;> linarith, by simpa using hδ⟩
    have h2 : (fun w => w + z) ⁻¹' N₀ ∈ 𝓝 (0 : ℂ) :=
      (continuous_add_const z).continuousAt.preimage_mem_nhds (by simpa using hN₀)
    have hU := inter_mem h1 h2
    have h3 : IsNatural D'.charts (fun w => f (w + z)) (S ∩ (fun w => w + z) ⁻¹' N₀) := by
      simpa using hf.comp_affine 1 z fun w hw => by simpa using hw.2
    rw [← nhdsWithin_eq_nhds.2 hU]
    refine D'.eventuallyEq_of_frequently (hF.mono inter_subset_left) h3 (mem_of_mem_nhds hU) ?_
    have h4 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0)
        (𝓝[(S ∩ (fun w => w + z) ⁻¹' N₀) \ {0}] 0) := by
      have h5 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * I).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h5 ?_
      filter_upwards [h5.eventually hU, self_mem_nhdsWithin] with t ht ht0
      exact ⟨ht, by simpa using (show (0 : ℝ) < t from ht0).ne'⟩
    refine h4.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr (by linarith : 0 < M + 1))] with t ht
    rw [hFm t ⟨by linarith [ht.1], (ht.2.trans_le (min_le_right _ _)).le⟩,
      hmf t ⟨by linarith [ht.1], ht.2.trans_le (min_le_left _ _)⟩, add_comm]
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hFf
  -- the horizontal leaves run to the right in the strip
  have hL : ∀ l h, D'.IsHSeg l univ → h ∈ Icc (-(M + 1)) (M + 1) → l 0 = m h →
      ∃ L, D'.IsHSeg L univ ∧ L 0 = m h ∧ ∀ u ∈ Ioo (-δ) δ, L u = F (u + h * I) := by
    intro l h hl hh hl0
    have hg : D'.IsHSeg (fun u : ℝ => F ((u : ℂ) + h * I)) (Ioo (-δ) δ) := by
      simpa using isHSeg_comp hF 1 (h * I) (s := Ioo (-δ) δ) fun u hu =>
        ⟨by simp; constructor <;> linarith [hh.1, hh.2], by simpa [abs_lt] using hu⟩
    obtain ⟨σ, hσ⟩ := hl.exists_reparam hg isPreconnected_Ioo (t₀ := 0) ⟨by linarith, hδ⟩
      (u₀ := 0) (by simpa [hl0] using hFm h hh)
    refine ⟨fun t => l (((σ : ℤ) : ℝ) * t + 0), hl.comp_affine σ 0 (mapsTo_univ _ _), by simp [hl0],
      fun u hu => ?_⟩
    simpa using (hσ hu).symm
  obtain ⟨L₁, hL₁, hL₁0, hL₁F⟩ := hL l₁ h₁ hl₁ ⟨by linarith [hh₁.1], hh₁.2.le⟩ hl₁0
  obtain ⟨L₂, hL₂, hL₂0, hL₂F⟩ := hL l₂ h₂ hl₂ ⟨hh₂.1.le, by linarith [hh₂.2]⟩ hl₂0
  refine ⟨min (min η₀ δ) (min r 1), by positivity, fun η hη ρ hρ => ?_⟩
  have hη1 : η < η₀ := hη.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η < δ := hη.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : η < r := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η < 1 := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set ε := min (ρ / 8) 1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ ρ / 8 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := hV.exists_vseg hε0
  obtain ⟨N₂, hN₂⟩ := hV.exists_hseg hε0
  obtain ⟨N₃, hN₃⟩ := hH.exists_vseg_rotate hε0
  obtain ⟨N₄, hN₄⟩ := hH.exists_hseg_rotate hε0
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn v Uv Wv w Uw Ww hv hvs hvU hvW hvρ hvρ' hw hws hwU
    hwW hwρ hwρ' => ?_⟩
  have hn1 : n ≥ N₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : n ≥ N₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : n ≥ N₃ := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn4 : n ≥ N₄ := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hv' : D.rotate.IsHSeg v univ := isHSeg_rotate_univ.2 hv
  have hM' : M - 1 < M - η := by linarith
  -- the sides of the vertical leaf
  have hright : ∀ L h, D'.IsHSeg L univ → h ∈ Icc (-(M + 1)) (M + 1) →
      (∀ u ∈ Ioo (-δ) δ, L u = F (u + h * I)) → L M ∈ Uv ∧ L (-M) ∈ Wv := by
    intro L h hL hh hLF
    have hstep : ∀ u : ℝ, |u| < η₀ → |u| < δ →
        vdist D.rotate (A n (f (z + u))) (A n (L u)) ≤ ε := fun u hu hu' => by
      have hg : D'.IsVSeg (fun t : ℝ => F ((t : ℂ) * I + u)) (Icc (-(M + 1)) (M + 1)) := by
        simpa using isVSeg_comp hF 1 (u : ℂ) (s := Icc (-(M + 1)) (M + 1)) fun t ht =>
          ⟨by simp; constructor <;> linarith [ht.1, ht.2], by simpa using hu'⟩
      have h1 := hN₃ n hn3 _ _ ordConnected_Icc hg 0 ⟨by linarith, by linarith⟩ h hh
      rw [hLF u (abs_lt.1 hu'), add_comm z, ← hball (by simpa using hu)]
      simpa [add_comm] using h1
    have hp : ∀ s t : ℝ, |k' * |s - t| - vdist D.rotate (A n (L s)) (A n (L t))| ≤ ε := fun s t =>
      hN₄ n hn4 _ _ ordConnected_univ hL s (mem_univ _) t (mem_univ _)
    have h1 := hstep η (by rwa [abs_of_pos hη.1]) (by rwa [abs_of_pos hη.1])
    have h2 := hstep (-η) (by rwa [abs_neg, abs_of_pos hη.1]) (by rwa [abs_neg, abs_of_pos hη.1])
    rw [ofReal_neg, ← sub_eq_add_neg] at h2
    have hU : A n (L η) ∈ Uv := mem_side_of_vdist_lt hv' hvs hvU (t := 0)
      (by rw [vdist_comm D.rotate _ (v 0)]; linarith)
    have hW : A n (L (-η)) ∈ Wv := mem_side_of_vdist_lt hv' hvs.symm hvW (t := 0)
      (by rw [vdist_comm D.rotate _ (v 0)]; linarith)
    have h3 := vdist_triangle D.rotate (v 0) (A n (L η)) (A n (f (z + η)))
    have h4 := vdist_triangle D.rotate (v 0) (A n (L (-η))) (A n (f (z - η)))
    rw [vdist_comm D.rotate (A n (L _))] at h3 h4
    have h5 : K₂ < k' * (M - η) := by nlinarith [hH.pos]
    constructor
    · exact mem_side_of_far hv' hvs (hK₂ n) (p := L) hp hη.1 hU hW (by linarith) (t := M)
        (by linarith) (by rwa [vdist_self, zero_add])
    · refine mem_side_of_far hv' hvs.symm (hK₂ n) (p := fun t => L (-t)) (ε := ε) (fun s t => ?_)
        hη.1 hW (by simpa using hU) (by linarith) (t := M) (by linarith)
        (by rwa [vdist_self, zero_add])
      have := hp (-s) (-t)
      rwa [neg_sub_neg, abs_sub_comm t s] at this
  obtain ⟨hr₁, hl₁'⟩ := hright L₁ h₁ hL₁ ⟨by linarith [hh₁.1], hh₁.2.le⟩ hL₁F
  obtain ⟨hr₂, hl₂'⟩ := hright L₂ h₂ hL₂ ⟨hh₂.1.le, by linarith [hh₂.2]⟩ hL₂F
  -- the sides of the horizontal leaf
  have hp : ∀ s t : ℝ, |k * |s - t| - vdist D (B n (m s)) (B n (m t))| ≤ ε := fun s t =>
    hN₁ n hn1 _ _ ordConnected_univ hm s (mem_univ _) t (mem_univ _)
  have hmη : m η = f (z + η * I) := hmf η ⟨by linarith [hη.1], hη3⟩
  have hmη' : m (-η) = f (z - η * I) := by
    rw [hmf (-η) ⟨by linarith, by linarith [hη.1]⟩]
    simp [sub_eq_add_neg]
  have hh : ∀ h, M < h → K₁ + 1 < k * (h - η) := fun h hh => by nlinarith [hV.pos]
  have hup : ∀ t, L₁ t ∈ Uw := fun t => by
    have h1 := hN₂ n hn2 _ _ ordConnected_univ hL₁ 0 (mem_univ _) t (mem_univ _)
    rw [hL₁0] at h1
    exact mem_side_of_far hw hws (hK₁ n) (p := m) hp hη.1 (hmη ▸ hwU) (hmη' ▸ hwW)
      (by rw [hmη]; linarith) (t := h₁) (by linarith [hh₁.1]) (by linarith [hh h₁ hh₁.1])
  have hdown : ∀ t, L₂ t ∈ Ww := fun t => by
    have h1 := hN₂ n hn2 _ _ ordConnected_univ hL₂ 0 (mem_univ _) t (mem_univ _)
    rw [hL₂0] at h1
    refine mem_side_of_far hw hws.symm (hK₁ n) (p := fun t => m (-t)) (k := k) (ε := ε)
      (fun s t => ?_) hη.1 (by rw [hmη']; exact hwW) (by rw [neg_neg, hmη]; exact hwU)
      (by rw [hmη']; linarith) (t := -h₂) (by linarith [hh₂.2]) ?_
    · have := hp (-s) (-t)
      rwa [neg_sub_neg, abs_sub_comm t s] at this
    · rw [neg_neg]
      linarith [hh (-h₂) (by linarith [hh₂.2])]
  exact inter_nonempty_of_quadrants hvs hws ⟨_, hr₁, hup _⟩ ⟨_, hr₂, hdown _⟩ ⟨_, hl₁', hup _⟩
    ⟨_, hl₂', hdown _⟩

end FurtherTheorems.PseudoAnosov

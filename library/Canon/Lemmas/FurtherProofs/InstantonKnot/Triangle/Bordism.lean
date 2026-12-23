/-
The cobordisms of a triangle of surgeries as parts of the closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Clock
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Neck

/-!
# The cobordisms of a triangle of surgeries

The closed four-manifold of a triangle of surgeries has necks about the times at which its levels
are the manifolds of the triangle.  Its part between two such times is a bordism.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.between`: the parts.
* `FurtherProofs.InstantonKnot.Circuit.IsNeckAt`: necks at a time.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.IsNeckAt.between_cut`: parts which are cut.
* `FurtherProofs.InstantonKnot.Circuit.isFragment_between`: the parts have two ends.
* `FurtherProofs.InstantonKnot.Circuit.exists_isEmbedded_between`: they are bordisms.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

open Join

theorem continuous_clock : Continuous clock := by
  unfold clock
  fun_prop

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- The part of the closed manifold between the times `a` and `b`. -/
def between (a b : ℝ) : Set (Circuit hτ) := height hτ ⁻¹' (clock '' Ioo a b)

/-- The neck `c` consists of the levels from the time `u - 1 / 2` to the time `u + 1 / 2`. -/
structure IsNeckAt {Y' : Type*} [TopologicalSpace Y']
    (c : OpenPartialHomeomorph (ℝ × Y') (Circuit hτ)) (u : ℝ) : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  height_apply (t : ℝ) (y : Y') : t ∈ Ioo (-1) 1 → height hτ (c (t, y)) = clock (u + t / 2)
  exists_eq (x : Circuit hτ) (t : ℝ) : t ∈ Ioo (-1) 1 → height hτ x = clock (u + t / 2) →
    ∃ y, c (t, y) = x

variable {hτ}

/-- The necks over the arcs. -/
theorem isNeckAt_neck {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    {k : Fin 3} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
    (h : IsFilling k τ ψ τ') {u : ℝ} (hu : clock u = clock k) : IsNeckAt hτ (neck hτ h) u := by
  obtain ⟨n, rfl⟩ := clock_eq_clock_iff.1 hu
  have h0 (t : ℝ) : clock (k + n * 3 + t / 2) = clock (k + t / 2) :=
    clock_eq_clock_iff.2 ⟨n, by ring⟩
  have h1 (p : ℝ × Y') (hp : p ∈ (neck hτ h).source) :
      height hτ (neck hτ h p) = clock (k + p.1 / 2) := by
    rw [← levelMap_fst hτ h, levelMap_neck hτ h hp]
  refine ⟨source_neck hτ h, fun t y ht => ?_, fun x t ht hx => ?_⟩
  · rw [h1 _ (by rw [source_neck]; exact ⟨ht, trivial⟩), h0]
  · rw [h0] at hx
    have h2 : x ∈ (neck hτ h).target := by
      rw [target_neck, mem_preimage, hx, ← image_clock]
      exact mem_image_of_mem _ ht
    have h3 := (neck hτ h).map_target h2
    have h4 := h1 _ h3
    rw [(neck hτ h).right_inv h2, hx] at h4
    rw [source_neck] at h3
    refine ⟨((neck hτ h).symm x).2, ?_⟩
    rw [injOn_clock k ht h3.1 h4]
    exact (neck hτ h).right_inv h2

theorem between_mono {a a' b b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    between hτ a b ⊆ between hτ a' b' :=
  preimage_mono (image_mono (Ioo_subset_Ioo ha hb))

/-- **A part which is cut** in the middle of a neck. -/
theorem IsNeckAt.between_cut {Y' : Type*} [TopologicalSpace Y'] {a b u : ℝ}
    {d : OpenPartialHomeomorph (ℝ × Y') (Circuit hτ)} (hd : IsNeckAt hτ d u) (hu : u ∈ Ioo a b)
    (hb : b ≤ a + 3) : Disjoint (between hτ a u) (between hτ u b) ∧
      between hτ a b \ (between hτ a u ∪ between hτ u b) = range fun y => d (0, y) := by
  have h0 {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (h : clock s = clock t) : s = t :=
    eq_of_clock_eq h (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
  have h1 : Ioo a u ⊆ Ioo a b := Ioo_subset_Ioo_right hu.2.le
  have h2 : Ioo u b ⊆ Ioo a b := Ioo_subset_Ioo_left hu.1.le
  have h3 (y : Y') : height hτ (d (0, y)) = clock u := by
    rw [hd.height_apply 0 y (by simp), zero_div, add_zero]
  refine ⟨disjoint_left.2 ?_, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨s, hs, hx⟩ ⟨t, ht, hx'⟩
    exact lt_asymm ht.1 (h0 (h1 hs) (h2 ht) (hx.trans hx'.symm) ▸ hs.2)
  · rintro x ⟨⟨t, ht, hx⟩, h4⟩
    obtain h5 | rfl | h5 := lt_trichotomy t u
    · exact absurd (.inl ⟨t, ⟨ht.1, h5⟩, hx⟩) h4
    · exact hd.exists_eq x 0 (by simp) (by rw [zero_div, add_zero, hx])
    · exact absurd (.inr ⟨t, ⟨h5, ht.2⟩, hx⟩) h4
  · rintro _ ⟨y, rfl⟩
    refine ⟨⟨u, hu, (h3 y).symm⟩, ?_⟩
    rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
    · exact ht.2.ne (h0 (h1 ht) hu (hx.trans (h3 y)))
    · exact ht.1.ne' (h0 (h2 ht) hu (hx.trans (h3 y)))

variable {a b : ℝ} {A B : FloerSlice} {c : OpenPartialHomeomorph (ℝ × A.Space) (Circuit hτ)}
  {d : OpenPartialHomeomorph (ℝ × B.Space) (Circuit hτ)} {T : MetricFrame (𝓡 4) (Circuit hτ) 4}
  {F : QuaternionBundle T}

theorem isOpen_image_clock (a b : ℝ) : IsOpen (clock '' Ioo a b) := by
  have h := (isLocalDiffeomorph_clock one_ne_zero 0).isOpenMap _ (isOpen_Ioo (a := a) (b := b))
  simpa using h

theorem isPreconnected_between [ConnectedSpace Y] (a b : ℝ) : IsPreconnected (between hτ a b) :=
  isPreconnected_preimage_height hτ (isOpen_image_clock a b)
    (isPreconnected_Ioo.image _ continuous_clock.continuousOn)

/-- **The part between two necks.** -/
theorem isFragment_between [CompactSpace Y] [ConnectedSpace Y] (hab : a + 1 ≤ b) (hb : b ≤ a + 3)
    (hc : IsNeckAt hτ c a) (hd : IsNeckAt hτ d b)
    (hA : A.bundle.cylinder.AgreesAlong F.toMetricBundle c)
    (hB : B.bundle.cylinder.AgreesAlong F.toMetricBundle d) :
    IsFragment F (between hτ a b) (N := fun _ : Unit => A) (N' := fun _ : Unit => B)
      (fun _ => earlyEnd c) fun _ => lateEnd d := by
  have hearly {t : ℝ} (y : A.Space) (h0 : 0 < t) (h1 : t < 1) :
      height hτ (c (t, y)) = clock (a + t / 2) := hc.height_apply t y ⟨by linarith, h1⟩
  have hlate {t : ℝ} (y : B.Space) (h0 : -1 < t) (h1 : t < 0) :
      height hτ (d (t, y)) = clock (b + t / 2) := hd.height_apply t y ⟨h0, by linarith⟩
  have h0 (y : A.Space) : c (0, y) ∉ between hτ a b := by
    rintro ⟨u, hu, h⟩
    rw [hc.height_apply 0 y (by simp), zero_div, add_zero] at h
    exact hu.1.ne' (eq_of_clock_eq h (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]))
  have h0' (y : B.Space) : d (0, y) ∉ between hτ a b := by
    rintro ⟨u, hu, h⟩
    rw [hd.height_apply 0 y (by simp), zero_div, add_zero] at h
    exact hu.2.ne (eq_of_clock_eq h (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]))
  refine ⟨(isOpen_image_clock a b).preimage (contMDiff_height hτ).continuous,
    fun _ => source_earlyEnd hc.source_eq, fun _ => source_lateEnd hd.source_eq,
    fun _ => agreesAlong_earlyEnd hA, fun _ => agreesAlong_lateEnd hB, fun _ x hx => ?_,
    fun _ x hx => ?_, fun _ => isClosed_earlyEnd hc.source_eq h0,
    fun _ => isClosed_lateEnd hd.source_eq h0', ?_, fun r hr => ?_, fun x hx => ?_⟩
  · obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_earlyEnd hc.source_eq).1 hx
    exact ⟨_, ⟨by linarith, by linarith⟩, (hearly y h1 h2).symm⟩
  · obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_lateEnd hd.source_eq).1 hx
    exact ⟨_, ⟨by linarith, by linarith⟩, (hlate y h1 h2).symm⟩
  · have h1 : Disjoint (earlyEnd c).target (lateEnd d).target := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨t, y, h1, h2, rfl⟩ := (mem_target_earlyEnd hc.source_eq).1 hx
      obtain ⟨t', y', h1', h2', h⟩ := (mem_target_lateEnd hd.source_eq).1 hx'
      have h3 := congrArg (height hτ) h
      rw [hearly y h1 h2, hlate y' h1' h2'] at h3
      have h4 := eq_of_clock_eq h3 (by rw [abs_lt]; constructor <;> linarith)
      linarith
    rintro (i | i) (j | j) hij
    exacts [absurd rfl hij, h1, h1.symm, absurd rfl hij]
  · have hs : 0 < (1 + r)⁻¹ := by positivity
    have hs' : (1 + r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    convert ((isCompact_Icc (a := a + (1 + r)⁻¹ / 2) (b := b - (1 + r)⁻¹ / 2)).image
      continuous_clock).isClosed.preimage (contMDiff_height hτ).continuous |>.isCompact using 1
    ext x
    simp only [iUnion_const, mem_sdiff, mem_union, mem_image_earlyEnd hr, mem_image_lateEnd hr,
      not_or, not_exists]
    constructor
    · rintro ⟨⟨u, hu, hux⟩, h1, h2⟩
      refine ⟨u, ⟨?_, ?_⟩, hux⟩ <;> by_contra! h3
      · obtain ⟨y, hy⟩ := hc.exists_eq x (2 * (u - a)) ⟨by linarith [hu.1], by linarith⟩ (by
          rw [← hux]
          ring_nf)
        exact h1 _ y ⟨by linarith [hu.1], by linarith, hy⟩
      · obtain ⟨y, hy⟩ := hd.exists_eq x (2 * (u - b)) ⟨by linarith, by linarith [hu.2]⟩ (by
          rw [← hux]
          ring_nf)
        exact h2 _ y ⟨by linarith, by linarith [hu.2], hy⟩
    · rintro ⟨u, hu, hux⟩
      refine ⟨⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hux⟩, ?_, ?_⟩
      · rintro t y ⟨h1, h2, rfl⟩
        rw [hearly y h1 (h2.trans_le hs')] at hux
        have h3 := eq_of_clock_eq hux (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
        linarith [hu.1]
      · rintro t y ⟨h1, h2, rfl⟩
        rw [hlate y (by linarith) h2] at hux
        have h3 := eq_of_clock_eq hux (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
        linarith [hu.2]
  · have y : A.Space := Classical.arbitrary _
    have h1 : c (1 / 2, y) ∈ (earlyEnd c).target :=
      (mem_target_earlyEnd hc.source_eq).2 ⟨_, y, one_half_pos, one_half_lt_one, rfl⟩
    refine ⟨c (1 / 2, y), (isPreconnected_between a b).subset_connectedComponentIn hx
      subset_rfl ?_, .inl ⟨(), h1⟩⟩
    exact ⟨_, ⟨by linarith, by linarith⟩, (hearly y one_half_pos one_half_lt_one).symm⟩

/-- **The part between two necks is a bordism.** -/
theorem exists_isEmbedded_between [CompactSpace Y] [ConnectedSpace Y] (hab : a + 1 ≤ b)
    (hb : b ≤ a + 3) (hc : IsNeckAt hτ c a) (hd : IsNeckAt hτ d b)
    (hA : A.bundle.cylinder.AgreesAlong F.toMetricBundle c)
    (hB : B.bundle.cylinder.AgreesAlong F.toMetricBundle d) :
    ∃ (W : Bordism (fun _ : Unit => A) fun _ : Unit => B)
      (j : OpenPartialHomeomorph W.Space (Circuit hτ)), PreconnectedSpace W.Space ∧
        W.IsEmbedded F (between hτ a b) (fun _ => earlyEnd c) (fun _ => lateEnd d) j := by
  have y : A.Space := Classical.arbitrary _
  obtain ⟨W, j, h⟩ := (isFragment_between hab hb hc hd hA hB).exists_isEmbedded (by simp)
    ⟨c (1 / 2, y), _, ⟨by linarith, by linarith⟩, (hc.height_apply _ y (by norm_num)).symm⟩
  exact ⟨W, j, h.preconnectedSpace (isPreconnected_between a b), h⟩

end FurtherProofs.InstantonKnot.Circuit

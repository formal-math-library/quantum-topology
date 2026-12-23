/-
The sign of a lift around a submanifold of codimension two.
-/
import Mathlib.Analysis.Complex.Convex
import Canon.Lemmas.FurtherTheorems.DottedFoams.SlitCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairFrame
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Monodromy around a submanifold of codimension two

A frame of a lift to `SU(2)` can be carried along a path.  Carried once round a small circle about
a submanifold of codimension two it comes back as it was or with the opposite sign.  It comes back
as it was exactly when the lift extends across the submanifold.

## Main definitions

* `GaugeAnalysis.Marking.IsCarriedFrame`: frames of a lift carried along a path.
* `GaugeAnalysis.Marking.meridian`: the circles about a submanifold of codimension two.
* `GaugeAnalysis.Marking.ExtendsAt`: lifts that extend over a point.
* `GaugeAnalysis.Marking.ChangesSignAt`: lifts whose frames change their sign around a set.

## Main results

* `GaugeAnalysis.Marking.IsCarriedFrame.exists_sign`: two frames carried along a path differ by a sign.
* `GaugeAnalysis.Marking.eventually_isCarriedFrame_meridian`: the signs around the small circles.
* `GaugeAnalysis.Marking.exists_chart_of_hasFlatChartAt`: charts for the circles.
* `GaugeAnalysis.Marking.isMarking_iff_changesSignAt`: markings are the lifts with monodromy `-1`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb FarTopology.Excision.ParallelFrame FurtherTheorems.DottedFoams
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace GaugeAnalysis.Marking

section Cover

variable {M F : Type*} [TopologicalSpace M] [NormedAddCommGroup F]

/-- The ball in `F × ℂ` less a half space of the real hyperplane, on the side `-σ`. -/
def slitDisc (F : Type*) [NormedAddCommGroup F] (r σ : ℝ) : Set (F × ℂ) :=
  {p ∈ Metric.ball 0 r | σ * p.2 ∈ Complex.slitPlane}

/-- It is open. -/
theorem isOpen_slitDisc (r σ : ℝ) : IsOpen (slitDisc F r σ) :=
  Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage
    (f := fun p : F × ℂ => σ * p.2) (by fun_prop))

/-- Its points by coordinates. -/
theorem mem_slitDisc {r σ : ℝ} (hσ : σ ≠ 0) {p : F × ℂ} :
    p ∈ slitDisc F r σ ↔ p ∈ Metric.ball 0 r ∧ (0 < σ * p.2.re ∨ p.2.im ≠ 0) := by
  simp [slitDisc, Complex.mem_slitPlane_iff, hσ]

variable [NormedSpace ℝ F]

/-- It is star-shaped. -/
theorem starConvex_slitDisc {r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) :
    StarConvex ℝ ((0 : F), ((σ * (r / 2) : ℝ) : ℂ)) (slitDisc F r σ) ∧
      ((0 : F), ((σ * (r / 2) : ℝ) : ℂ)) ∈ slitDisc F r σ := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : ((0 : F), ((σ * (r / 2) : ℝ) : ℂ)) ∈ Metric.ball (0 : F × ℂ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (half_pos hr), show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num]
    simp only [one_mul]
    exact max_lt hr (half_lt_self hr)
  have e : (σ : ℂ) * ((σ * (r / 2) : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_assoc, hs, one_mul]
  have hm := Complex.starConvex_ofReal_slitPlane (half_pos hr)
  refine ⟨fun p hp a b ha hb hab => ⟨convex_ball 0 r hc hp.1 ha hb hab, ?_⟩, hc, ?_⟩
  · have k := hm hp.2 ha hb hab
    rw [← e] at k
    convert k using 1
    simp only [Prod.snd_add, Prod.smul_snd, mul_add, Complex.real_smul]
    ring
  · rw [e]
    exact Complex.ofReal_mem_slitPlane.2 (half_pos hr)

/-- **The cover.**  In a chart to `F × ℂ` a ball less the points with the last coordinate zero is
covered by two slit balls. -/
def chartCover (φ : OpenPartialHomeomorph M (F × ℂ)) {r : ℝ} (hr : 0 < r)
    (h : Metric.ball 0 r ⊆ φ.target) :
    SlitCover (φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0}) where
  slit a := φ.symm '' slitDisc F r (cond a 1 (-1))
  part a := φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | 0 < cond a 1 (-1) * p.2.im}
  isOpen_slit a := φ.isOpen_image_symm_of_subset_target (isOpen_slitDisc r _)
    fun _ hp => h hp.1
  simplyConnected_slit a :=
    have k := starConvex_slitDisc (F := F) hr (σ := cond a 1 (-1)) (by cases a <;> simp)
    (simplyConnected_chart_preimage φ k.1 ⟨_, k.2⟩ (isOpen_slitDisc r _) fun _ hp => h hp.1).1
  locallyPathConnected_slit a :=
    have k := starConvex_slitDisc (F := F) hr (σ := cond a 1 (-1)) (by cases a <;> simp)
    (simplyConnected_chart_preimage φ k.1 ⟨_, k.2⟩ (isOpen_slitDisc r _) fun _ hp => h hp.1).2
  union_slit := by
    rw [← image_union]
    congr 1
    ext p
    simp only [cond_true, cond_false, mem_union, mem_slitDisc one_ne_zero,
      mem_slitDisc (neg_ne_zero.2 (one_ne_zero (α := ℝ))), ← and_or_left, mem_ofPred_eq, ne_eq]
    refine and_congr_right fun _ => ?_
    rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, not_and_or]
    grind
  inter_slit := by
    have hi := φ.symm.injOn
    rw [← hi.image_inter (fun _ hp => h hp.1) fun _ hp => h hp.1, ← image_union]
    congr 1
    ext p
    simp only [cond_true, cond_false, mem_inter_iff, mem_union, mem_slitDisc one_ne_zero,
      mem_slitDisc (neg_ne_zero.2 (one_ne_zero (α := ℝ))), mem_ofPred_eq]
    grind
  isPreconnected_part a := by
    refine IsPreconnected.image (Convex.isPreconnected ?_) _
      (φ.continuousOn_symm.mono fun _ hp => h hp.1)
    exact (convex_ball 0 r).inter (convex_halfSpace_gt
      (f := fun p : F × ℂ => cond a 1 (-1) * p.2.im) ⟨by simp [mul_add], by simp; grind⟩ 0)

end Cover

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A} {R : Set M}

/-- The quaternions `u` are a frame of the lift carried along the path `x` in the chart `i` in the
time from `0` to `1`: they turn the frames of the chart into those of the pieces of the lift, and
along each path in a piece they are continuous. -/
structure IsCarriedFrame (L : SpinLift P R) (i : A.Index) (x : ℝ → Coord n)
    (u : ℝ → A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) : Prop where
  /-- They lie over the changes of frames. -/
  liftsRotation : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ L.pieces, ∀ y ∈ p.2,
    A.chart p.1 y = A.chart i (x t) → LiftsRotation (u t p y) (P.transition i p.1 (x t) y)
  /-- From piece to piece they change by the lift. -/
  lift_mul : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ y ∈ p.2, ∀ z ∈ q.2,
    A.chart p.1 y = A.chart i (x t) → A.chart q.1 z = A.chart i (x t) →
      L.lift p q y z * u t p y = u t q z
  /-- They are continuous. -/
  continuousOn : ∀ p ∈ L.pieces, ∀ J ⊆ Icc (0 : ℝ) 1, ∀ y : ℝ → Coord n, ContinuousOn y J →
    (∀ t ∈ J, y t ∈ p.2 ∧ A.chart p.1 (y t) = A.chart i (x t)) →
      ContinuousOn (fun t => u t p (y t)) J

variable {L : SpinLift P R} {i : A.Index} {x : ℝ → Coord n}
  {u u' : ℝ → A.Index × Set (Coord n) → Coord n → ℍ[ℝ]} [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Uniqueness.**  Two frames carried along one path differ by one sign. -/
theorem IsCarriedFrame.exists_sign (h : IsCarriedFrame L i x u) (h' : IsCarriedFrame L i x u')
    (hx : ContinuousOn (fun t => A.chart i (x t)) (Icc 0 1))
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, A.chart i (x t) ∈ R) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ L.pieces, ∀ y ∈ p.2,
      A.chart p.1 y = A.chart i (x t) → u' t p y = s • u t p y := by
  obtain ⟨a⟩ := nonempty_anchor L
  let g : ℝ → ℍ[ℝ] := fun t => star (u t (a.piece (A.chart i (x t))) (a.point (A.chart i (x t)))) *
    u' t (a.piece (A.chart i (x t))) (a.point (A.chart i (x t)))
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.chart p.1 y = A.chart i (x t) →
      star (u t p y) * u' t p y = g t := fun t ht p hp y hy e => by
    have hm := hR t ht
    have e' := a.chart_point _ hm
    have k := (L.liftsRotation _ (a.piece_mem _ hm) p hp _ (a.point_mem _ hm) y hy
      (e'.trans e.symm)).1
    rw [← h.lift_mul t ht _ (a.piece_mem _ hm) p hp _ (a.point_mem _ hm) y hy e' e,
      ← h'.lift_mul t ht _ (a.piece_mem _ hm) p hp _ (a.point_mem _ hm) y hy e' e, star_mul,
      mul_assoc, ← mul_assoc (star (L.lift _ _ _ _)), (unit_mul_star k).2, one_mul]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (g t).re = 1 ∨ (g t).re = -1 := fun t ht => by
    obtain ⟨p, hp, y, hy, e⟩ := L.exists_piece _ (hR t ht)
    have h1 := h.liftsRotation t ht p hp y hy e
    have h2 := (unit_mul_star h1.1).2
    rw [← hg t ht p hp y hy e]
    rcases FarTopology.Excision.CircleModel.eq_or_neg_of_lifts (h'.liftsRotation t ht p hp y hy e)
      h1 with k | k <;> simp [k, h2]
  have hc : ContinuousOn (fun t => (g t).re) (Icc 0 1) := fun t₀ ht₀ => by
    obtain ⟨p, τ, hp⟩ := exists_presents_of_mem L (hR t₀ ht₀)
    have hJ : {t ∈ Icc (0 : ℝ) 1 | Presents L p τ (A.chart i (x t))} ∈ 𝓝[Icc 0 1] t₀ :=
      inter_mem self_mem_nhdsWithin ((hx t₀ ht₀).eventually hp.eventually)
    have hy : ContinuousOn (fun t => τ.toFun (A.chart i (x t)))
        {t ∈ Icc (0 : ℝ) 1 | Presents L p τ (A.chart i (x t))} := fun t ht =>
      ContinuousAt.comp_continuousWithinAt (f := fun t => A.chart i (x t))
        (τ.continuousAt_toFun ht.2.mem_baseSet) ((hx t ht.1).mono fun _ hs => hs.1)
    have hyp : ∀ t ∈ {t ∈ Icc (0 : ℝ) 1 | Presents L p τ (A.chart i (x t))},
        τ.toFun (A.chart i (x t)) ∈ p.2 ∧
          A.chart p.1 (τ.toFun (A.chart i (x t))) = A.chart i (x t) := fun t ht =>
      ⟨ht.2.toFun_mem, ht.2.chart_eq⟩
    have k := Quaternion.continuous_re.comp_continuousOn
      ((h.continuousOn p hp.mem_pieces _ (fun _ hs => hs.1) _ hy hyp).star.mul
        (h'.continuousOn p hp.mem_pieces _ (fun _ hs => hs.1) _ hy hyp))
    refine ((k t₀ ⟨ht₀, hp⟩).congr (fun t ht => ?_) ?_).mono_of_mem_nhdsWithin hJ
    · exact congrArg _ (hg t ht.1 p hp.mem_pieces _ (hyp t ht).1 (hyp t ht).2).symm
    · exact congrArg _ (hg t₀ ht₀ p hp.mem_pieces _ hp.toFun_mem hp.chart_eq).symm
  refine ⟨(g 0).re, hs 0 ⟨le_rfl, zero_le_one⟩, fun t ht p hp y hy e => ?_⟩
  have h1 := h.liftsRotation t ht p hp y hy e
  have h2 := (unit_mul_star h1.1).2
  rw [sign_eq_of_isPreconnected isPreconnected_Icc hc hs ⟨le_rfl, zero_le_one⟩ ht,
    ← hg t ht p hp y hy e]
  rcases FarTopology.Excision.CircleModel.eq_or_neg_of_lifts (h'.liftsRotation t ht p hp y hy e)
    h1 with k | k <;> simp [k, h2]

/-- Quaternions that along a path are locally values of frames of the lift are carried along it. -/
theorem isCarriedFrame_of_local {a : Anchor L} {σ : ChartSection A} {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc 0 1)) (hR : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ R)
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ σ.baseSet) {d : ℝ → ℍ[ℝ]}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ T c, a.IsFrame σ T c ∧
      ∀ᶠ s in 𝓝[Icc 0 1] t, γ s ∈ T ∧ d s = c (γ s)) :
    IsCarriedFrame L σ.index (fun t => σ.toFun (γ t)) fun t p y => a.turn (γ t) p y * d t where
  liftsRotation t ht p hp y hy e := by
    rw [σ.chart_toFun _ (hσ t ht)] at e
    obtain ⟨T, c, hc, hT⟩ := h t ht
    obtain ⟨hT, hd⟩ := hT.self_of_nhdsWithin ht
    have e' := a.chart_point _ (hR t ht)
    have k := lifts_mul (Anchor.liftsRotation_turn (a := a) (hR t ht) hp hy e) (hc.1 _ hT)
    rwa [← hd, P.transition_comp _ _ _ _ _ _ (σ.isRegularPoint (hσ t ht))
      (Anchor.isRegularPoint (hR t ht)) ((L.isOpen_piece p hp).2 y hy).1
      ((σ.chart_toFun _ (hσ t ht)).trans e'.symm) (e'.trans e.symm)] at k
  lift_mul t ht p hp q hq y hy z hz e e' := by
    rw [σ.chart_toFun _ (hσ t ht)] at e e'
    rw [← mul_assoc, Anchor.lift_mul_turn (hR t ht) hp hq hy hz e e']
  continuousOn p hp J hJ y hy hyp t ht := by
    obtain ⟨T, c, hc, hT⟩ := h t (hJ ht)
    have hyγ : ∀ s ∈ J, A.chart p.1 (y s) = γ s := fun s hs =>
      (hyp s hs).2.trans (σ.chart_toFun _ (hσ s (hJ hs)))
    obtain ⟨τ, hτ, hτy, hτn⟩ := exists_presents L hp (hyp t ht).1
    rw [hyγ t ht] at hτ hτy
    obtain ⟨hTt, hdt⟩ := hT.self_of_nhdsWithin (hJ ht)
    have hT' := nhdsWithin_mono t hJ hT
    have k : ContinuousWithinAt (fun s => a.turn (γ s) p (τ.toFun (γ s)) * c (γ s))
        (J ∩ γ ⁻¹' T) t :=
      ContinuousWithinAt.comp (hc.2 _ hTt p τ hτ) ((hγ t (hJ ht)).mono (inter_subset_left.trans hJ))
        fun _ hs => hs.2
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin (k.congr_of_eventuallyEq ?_ ?_)
      (inter_mem self_mem_nhdsWithin (Eventually.mono hT' fun _ hs => hs.1))
    · filter_upwards [nhdsWithin_mono t inter_subset_left hT', self_mem_nhdsWithin,
        nhdsWithin_mono t inter_subset_left ((hy t ht).eventually hτn)] with s hs hsJ hsτ
      rw [hs.2, ← hyγ s hsJ.1, hsτ.2]
    · rw [hdt, hτy]

/-- Over two slits the lift has frames that agree on one part of the intersection and differ by a
sign on the other. -/
theorem exists_slit_frames (a : Anchor L) {σ : ChartSection A} {T : Set M} (K : SlitCover T)
    (hR : T ⊆ R) (hσ : T ⊆ σ.baseSet) : ∃ (c : Bool → M → ℍ[ℝ]) (s : ℝ), (s = 1 ∨ s = -1) ∧
      (∀ b, a.IsFrame σ (K.slit b) (c b)) ∧
        ∀ b, ∀ z ∈ K.part b, c false z = cond b 1 s • c true z := by
  have := K.simplyConnected_slit
  have := K.locallyPathConnected_slit
  choose c hc using fun b => a.exists_isFrame (K.isOpen_slit b) ((K.slit_subset b).trans hR)
    ((K.slit_subset b).trans hσ)
  obtain ⟨ε, hε, hε', h⟩ := ((hc true).mono (inter_subset_left :
    K.slit true ∩ K.slit false ⊆ _)).exists_sign ((hc false).mono inter_subset_right)
      (inter_subset_left.trans ((K.slit_subset _).trans hR))
      (inter_subset_left.trans ((K.slit_subset _).trans hσ))
  have hp : ∀ b, K.part b ⊆ K.slit true ∩ K.slit false := fun b =>
    subset_inter (K.part_subset b true) (K.part_subset b false)
  have hs : ∀ b, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ m ∈ K.part b, ε m = s := fun b => by
    rcases (K.part b).eq_empty_or_nonempty with e | ⟨m, hm⟩
    · exact ⟨1, Or.inl rfl, by simp [e]⟩
    · exact ⟨ε m, hε' m (hp b hm), fun m' hm' => sign_eq_of_isPreconnected
        (K.isPreconnected_part b) (hε.mono (hp b)) (fun x hx => hε' x (hp b hx)) hm' hm⟩
  choose s hs hs' using hs
  refine ⟨fun b => cond b (c true) fun m => s true • c false m, s true * s false, ?_, ?_, ?_⟩
  · rcases hs true with e | e <;> rcases hs false with e' | e' <;> simp [e, e']
  · rintro (_ | _)
    · exact (hc false).smul continuousOn_const fun _ _ => hs true
    · exact hc true
  · intro b z hz
    have h1 : s true * s true = 1 := by rcases hs true with e | e <;> simp [e]
    simp only [cond_true, cond_false]
    rw [h z (hp b hz), hs' b z hz, smul_smul]
    cases b
    · rfl
    · rw [h1, cond_true]

/-- **Frames round a loop.**  A loop runs in the first half of the time through the first part of
the intersection of two slits and in the second half through the second.  A frame carried along it
comes back with the sign by which the frames over the slits differ on the second part. -/
theorem exists_isCarriedFrame_loop {a : Anchor L} {σ : ChartSection A} {T : Set M} (K : SlitCover T)
    (hR : T ⊆ R) (hσ : T ⊆ σ.baseSet) {c : Bool → M → ℍ[ℝ]} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hc : ∀ b, a.IsFrame σ (K.slit b) (c b))
    (hcs : ∀ b, ∀ z ∈ K.part b, c false z = cond b 1 s • c true z) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγT : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T) (h0 : γ 0 ∈ K.slit true)
    (h1 : γ 1 = γ 0) (hm : γ (1 / 2) ∈ K.slit false)
    (h₁ : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), γ t ∈ K.part true)
    (h₂ : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, γ t ∈ K.part false) :
    ∃ u, IsCarriedFrame L σ.index (fun t => σ.toFun (γ t)) u ∧ ∀ p y, u 1 p y = s • u 0 p y := by
  have hf : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ K.slit false := fun t ht => by
    rcases lt_trichotomy t (1 / 2) with h | rfl | h
    · exact K.part_subset _ _ (h₁ t ⟨ht.1, h⟩)
    · exact hm
    · exact K.part_subset _ _ (h₂ t ⟨h, ht.2⟩)
  refine ⟨_, isCarriedFrame_of_local hγ (fun t ht => hR (hγT t ht)) (fun t ht => hσ (hγT t ht))
    (a := a) (d := fun t => if t ≤ 0 then c true (γ t) else if t < 1 then c false (γ t) else
      s • c true (γ t)) fun t ht => ?_, fun p y => ?_⟩
  · rcases ht.1.eq_or_lt with rfl | h
    · refine ⟨_, _, hc true, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos one_pos))] with t ht ht'
      rcases ht.1.eq_or_lt with rfl | h
      · exact ⟨h0, if_pos le_rfl⟩
      · have k := h₁ t ⟨h, ht'⟩
        refine ⟨K.part_subset _ _ k, ?_⟩
        rw [if_neg h.not_ge, if_pos (ht'.trans (by norm_num)), hcs true _ k, cond_true, one_smul]
    rcases ht.2.eq_or_lt with rfl | h'
    · refine ⟨_, _, (hc true).smul (ε := fun _ => s) continuousOn_const fun _ _ => hs, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with t ht ht'
      have h0t : ¬ t ≤ 0 := fun h => by linarith [mem_Ioi.1 ht']
      rcases ht.2.eq_or_lt with rfl | h'
      · exact ⟨h1 ▸ h0, by rw [if_neg h0t, if_neg (lt_irrefl _)]⟩
      · have k := h₂ t ⟨ht', h'⟩
        refine ⟨K.part_subset _ _ k, ?_⟩
        rw [if_neg h0t, if_pos h', hcs false _ k, cond_false]
    · refine ⟨_, _, hc false, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h h')] with t ht
      exact ⟨hf t ht, by rw [if_neg ht.1.not_ge, if_pos ht.2]⟩
  · simp [h1]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : OpenPartialHomeomorph M (F × ℂ)}
  {w : Set M}

/-- The lift extends over `m` across the set `w`, inside the set `V`. -/
def ExtendsAt (L : SpinLift P R) (w V : Set M) (m : M) : Prop :=
  ∃ N ⊆ V, IsOpen N ∧ m ∈ N ∧ ∃ L' : SpinLift P N, L.IsCompatible L' (N \ w) fun _ _ => 1

/-- Frames over two slits that agree on the intersection extend the lift. -/
theorem extendsAt_of_frames {a : Anchor L} {σ : ChartSection A} {T : Set M} (K : SlitCover T)
    (hR : T ⊆ R) {c : Bool → M → ℍ[ℝ]} (hc : ∀ b, a.IsFrame σ (K.slit b) (c b))
    (hcs : ∀ b, ∀ z ∈ K.part b, c false z = c true z) {m : M} (hm : m ∈ σ.baseSet)
    (hT : T ∪ w ∈ 𝓝 m) {V : Set M} (hV : V ∈ 𝓝 m) : ExtendsAt L w V m := by
  classical
  have hf := (hc true).glue (hc false) (K.isOpen_slit _) (K.isOpen_slit _) fun z hz => by
    rw [K.inter_slit] at hz
    exact (hz.elim (hcs true z) (hcs false z)).symm
  rw [K.union_slit] at hf
  have hN : (σ.baseSet ∩ interior (V ∩ (T ∪ w))) \ w ⊆ T := fun z hz =>
    (interior_subset hz.1.2).2.resolve_right hz.2
  refine ⟨(restrictSection σ isOpen_interior).baseSet, fun z hz => (interior_subset hz.2).1,
    (restrictSection σ isOpen_interior).isOpen_baseSet,
    ⟨hm, mem_interior_iff_mem_nhds.2 (inter_mem hV hT)⟩,
    sectionLift P (restrictSection σ isOpen_interior), ?_⟩
  have hf' := hf.mono hN
  exact Anchor.IsFrame.isCompatible (σ := restrictSection σ isOpen_interior) (a := a)
    ⟨hf'.1, hf'.2⟩ (hN.trans hR)

/-- **Lifts that extend** have frames over two slits that agree on the intersection. -/
theorem sign_eq_one_of_extendsAt {a : Anchor L} {σ : ChartSection A} {r : ℝ} (hr : 0 < r)
    (h : Metric.ball 0 r ⊆ φ.target)
    (hR : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0} ⊆ R)
    (hσ : φ.symm '' Metric.ball 0 r ⊆ σ.baseSet)
    (hw : ∀ p ∈ Metric.ball (0 : F × ℂ) r, φ.symm p ∈ w → p.2 = 0) {c : Bool → M → ℍ[ℝ]} {s : ℝ}
    (hc : ∀ b, a.IsFrame σ ((chartCover φ hr h).slit b) (c b))
    (hcs : ∀ b, ∀ z ∈ (chartCover φ hr h).part b, c false z = cond b 1 s • c true z) {V : Set M}
    (hL : ExtendsAt L w V (φ.symm 0)) : s = 1 := by
  obtain ⟨N, -, hN, hmN, L', hL'⟩ := hL
  -- a smaller ball
  obtain ⟨r', hr', hr'N⟩ := Metric.mem_nhds_iff.1 (inter_mem (Metric.ball_mem_nhds _ hr)
    ((φ.symm.continuousAt (h (Metric.mem_ball_self hr))).preimage_mem_nhds (hN.mem_nhds hmN)))
  have h' : Metric.ball 0 r' ⊆ φ.target := fun p hp => h (hr'N hp).1
  have hsub : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r' | p.2 ≠ 0} ⊆ N \ w := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hr'N hp.1).2, fun k => hp.2 (hw p (hr'N hp.1).1 k)⟩
  have hball : ∀ p ∈ Metric.ball (0 : F × ℂ) r', p ∈ Metric.ball (0 : F × ℂ) r := fun p hp =>
    (hr'N hp).1
  -- a frame off the set `w`, from the lift across it
  obtain ⟨e, he⟩ : ∃ e, a.IsFrame σ (φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r' | p.2 ≠ 0}) e := by
    have hsc := simplyConnected_chart_preimage φ
      ((convex_ball (0 : F × ℂ) r').starConvex (Metric.mem_ball_self hr'))
      ⟨0, Metric.mem_ball_self hr'⟩ Metric.isOpen_ball h'
    have := hsc.1
    have := hsc.2
    obtain ⟨v, hv⟩ := exists_isComparison_of_simplyConnected (sectionLift P σ) L'
      (φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball h')
      ((image_mono hball).trans hσ) (image_subset_iff.2 fun p hp => (hr'N hp).2)
    obtain ⟨v', hv'⟩ := isCompatible_one_iff.1 hL'
    obtain ⟨z, hz, -⟩ := (hv.mono (image_mono fun p hp => hp.1)).exists_comp (hv'.symm.mono hsub)
      (hsub.trans sdiff_subset)
    have hT : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r' | p.2 ≠ 0} ⊆
        φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0} :=
      image_mono fun p hp => ⟨hball p hp.1, hp.2⟩
    exact a.exists_isFrame_of_isComparison hz (hT.trans hR)
      ((image_mono fun p hp => hball p hp.1).trans hσ)
  -- its signs against the frames over the slits
  have hb : ∀ b, (chartCover φ hr' h').slit b ⊆ (chartCover φ hr h).slit b := fun b =>
    image_mono fun p hp => ⟨hball p hp.1, hp.2⟩
  have hη : ∀ b, ∃ η : ℝ, η ≠ 0 ∧ ∀ z ∈ (chartCover φ hr' h').slit b, e z = η • c b z := fun b => by
    have := (chartCover φ hr' h').simplyConnected_slit b
    obtain ⟨ε, hε, hε', k⟩ := ((hc b).mono (hb b)).exists_sign
      (he.mono ((chartCover φ hr' h').slit_subset b))
      ((hb b).trans (((chartCover φ hr h).slit_subset b).trans hR))
      ((hb b).trans (((chartCover φ hr h).slit_subset b).trans
        ((image_mono fun p hp => hp.1).trans hσ)))
    have hpc : IsPreconnected ((chartCover φ hr' h').slit b) :=
      isPreconnected_iff_preconnectedSpace.2 inferInstance
    obtain ⟨z₀, hz₀⟩ : ((chartCover φ hr' h').slit b).Nonempty := Set.Nonempty.of_subtype
    refine ⟨ε z₀, fun h0 => ?_, fun z hz => ?_⟩
    · rcases hε' z₀ hz₀ with k | k <;> norm_num [k] at h0
    · rw [k z hz, sign_eq_of_isPreconnected hpc hε hε' hz hz₀]
  choose η hη0 hη using hη
  have key : ∀ b, η true = η false * cond b 1 s := fun b => by
    have hs : cond b 1 (-1) * cond b 1 (-1) = (1 : ℝ) := by cases b <;> norm_num
    have hp : ((0 : F), ((cond b 1 (-1) * (r' / 2) : ℝ) : ℂ) * Complex.I) ∈
        Metric.ball (0 : F × ℂ) r' := by
      rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, norm_mul, Real.norm_of_nonneg (half_pos hr').le,
        show ‖(cond b 1 (-1) : ℝ)‖ = 1 by cases b <;> simp, one_mul]
      exact max_lt hr' (half_lt_self hr')
    have hz : φ.symm ((0 : F), ((cond b 1 (-1) * (r' / 2) : ℝ) : ℂ) * Complex.I) ∈
        (chartCover φ hr' h').part b := by
      refine ⟨_, ⟨hp, ?_⟩, rfl⟩
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, ← mul_assoc, hs, one_mul]
      exact half_pos hr'
    have hz' : φ.symm ((0 : F), ((cond b 1 (-1) * (r' / 2) : ℝ) : ℂ) * Complex.I) ∈
        (chartCover φ hr h).part b := by
      obtain ⟨p, hp, e⟩ := hz
      exact e ▸ ⟨p, ⟨hball p hp.1, hp.2⟩, rfl⟩
    have h1 := hη true _ ((chartCover φ hr' h').part_subset b true hz)
    have h2 := hη false _ ((chartCover φ hr' h').part_subset b false hz)
    rw [h1, hcs b _ hz', smul_smul] at h2
    refine smul_left_injective ℝ (fun h0 => ?_) h2
    have h1 := ((hc true).1 _ ((chartCover φ hr h).part_subset b true hz')).1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have h1 := key true
  have h2 := key false
  rw [cond_true, mul_one] at h1
  rw [cond_false, h1] at h2
  exact (mul_right_eq_self₀.1 h2.symm).resolve_right (hη0 false)

/-- The circle of radius `ρ` about the set on which in the chart `φ` the last coordinate vanishes,
run once in the time from `0` to `1`. -/
def meridian (φ : OpenPartialHomeomorph M (F × ℂ)) (ρ t : ℝ) : M :=
  φ.symm (0, circleMap 0 ρ (2 * Real.pi * t))

omit [ChartedSpace H M] in
/-- The circles run through the parts of the cover. -/
theorem meridian_mem {r : ℝ} (hr : 0 < r) (h : Metric.ball 0 r ⊆ φ.target) {ρ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ < r) : ContinuousOn (meridian φ ρ) (Icc 0 1) ∧
      (∀ t, meridian φ ρ t ∈ φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0}) ∧
      meridian φ ρ 0 ∈ (chartCover φ hr h).slit true ∧ meridian φ ρ 1 = meridian φ ρ 0 ∧
        meridian φ ρ (1 / 2) ∈ (chartCover φ hr h).slit false ∧
          (∀ t ∈ Ioo (0 : ℝ) (1 / 2), meridian φ ρ t ∈ (chartCover φ hr h).part true) ∧
            ∀ t ∈ Ioo (1 / 2 : ℝ) 1, meridian φ ρ t ∈ (chartCover φ hr h).part false := by
  have hp : ∀ θ, ((0 : F), circleMap 0 ρ θ) ∈ Metric.ball (0 : F × ℂ) r := fun θ => by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, norm_circleMap_zero, abs_of_pos hρ]
    exact max_lt hr hρr
  have hre : ∀ θ, (circleMap 0 ρ θ).re = ρ * Real.cos θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ, (circleMap 0 ρ θ).im = ρ * Real.sin θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  refine ⟨φ.continuousOn_symm.comp (by fun_prop) fun t _ => h (hp _), fun t =>
    mem_image_of_mem _ ⟨hp _, circleMap_ne_center hρ.ne'⟩, ?_, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine mem_image_of_mem _ ((mem_slitDisc (by simp)).2 ⟨hp _, Or.inl ?_⟩)
    rw [hre]
    simpa using hρ
  · simp [meridian, circleMap]
  · refine mem_image_of_mem _ ((mem_slitDisc (by simp)).2 ⟨hp _, Or.inl ?_⟩)
    rw [hre, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simpa using hρ
  · refine mem_image_of_mem _ ⟨hp _, ?_⟩
    rw [him, cond_true, one_mul]
    exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, ht.1])
      (by nlinarith [Real.pi_pos, ht.2]))
  · refine mem_image_of_mem _ ⟨hp _, ?_⟩
    rw [him, cond_false, neg_one_mul, ← mul_neg, ← Real.sin_sub_two_pi]
    exact mul_pos hρ (neg_pos.2 (Real.sin_neg_of_neg_of_neg_pi_lt
      (by nlinarith [Real.pi_pos, ht.2]) (by nlinarith [Real.pi_pos, ht.1])))

/-- **Monodromy.**  Let `w` be near `m` a submanifold of codimension two, off which the lift is
defined.  A frame of the lift is carried round each small circle about `w`.  It comes back as it was
exactly if the lift extends over `m`, and with the opposite sign exactly if it does not. -/
theorem eventually_isCarriedFrame_meridian (L : SpinLift P R) {σ : ChartSection A} {m : M}
    (hmσ : m ∈ σ.baseSet) (hm : m ∈ φ.source) (h0 : φ m = 0)
    (hw : ∀ z ∈ φ.source, z ∈ w ↔ (φ z).2 = 0) (hR : R ∪ w ∈ 𝓝 m) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∃ u, IsCarriedFrame L σ.index (fun t => σ.toFun (meridian φ ρ t)) u) ∧
        ∀ u, IsCarriedFrame L σ.index (fun t => σ.toFun (meridian φ ρ t)) u → ∀ V ∈ 𝓝 m,
          (ExtendsAt L w V m ↔ ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.chart p.1 y = meridian φ ρ 0 →
            u 1 p y = u 0 p y) ∧
          (¬ ExtendsAt L w V m ↔ ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.chart p.1 y = meridian φ ρ 0 →
            u 1 p y = -u 0 p y) := by
  have h0' : φ.symm 0 = m := by rw [← h0, φ.left_inv hm]
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (h0 ▸ φ.map_source hm))
    ((φ.symm.continuousAt (h0 ▸ φ.map_source hm)).preimage_mem_nhds
      (h0'.symm ▸ inter_mem (σ.isOpen_baseSet.mem_nhds hmσ) hR)))
  have h : Metric.ball 0 r ⊆ φ.target := fun p hp => (hrt hp).1
  have hσ : φ.symm '' Metric.ball 0 r ⊆ σ.baseSet := image_subset_iff.2 fun p hp => (hrt hp).2.1
  have hw' : ∀ p ∈ Metric.ball (0 : F × ℂ) r, φ.symm p ∈ w ↔ p.2 = 0 := fun p hp => by
    rw [hw _ (φ.map_target (h hp)), φ.right_inv (h hp)]
  have hTR : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0} ⊆ R := image_subset_iff.2
    fun p hp => (hrt hp.1).2.2.resolve_right fun k => hp.2 ((hw' p hp.1).1 k)
  have hTσ : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0} ⊆ σ.baseSet :=
    (image_mono fun p hp => hp.1).trans hσ
  have hTw : φ.symm '' {p ∈ Metric.ball (0 : F × ℂ) r | p.2 ≠ 0} ∪ w ∈ 𝓝 m := by
    refine mem_of_superset ((φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball h).mem_nhds
      ⟨0, Metric.mem_ball_self hr, h0'⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    by_cases hp2 : p.2 = 0
    · exact Or.inr ((hw' p hp).2 hp2)
    · exact Or.inl ⟨p, ⟨hp, hp2⟩, rfl⟩
  obtain ⟨a⟩ := nonempty_anchor L
  obtain ⟨c, s, hs, hc, hcs⟩ := exists_slit_frames a (chartCover φ hr h) hTR hTσ
  filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
  obtain ⟨hγ, hγT, k0, k1, k2, k3, k4⟩ := meridian_mem hr h hρ.1 hρ.2
  obtain ⟨u₀, hu₀, hret⟩ := exists_isCarriedFrame_loop (chartCover φ hr h) hTR hTσ hs hc hcs hγ
    (fun t _ => hγT t) k0 k1 k2 k3 k4
  refine ⟨⟨u₀, hu₀⟩, fun u hu V hV => ?_⟩
  have e : ∀ t, A.chart σ.index (σ.toFun (meridian φ ρ t)) = meridian φ ρ t := fun t =>
    σ.chart_toFun _ (hTσ (hγT t))
  obtain ⟨s', hs', hk⟩ := hu₀.exists_sign hu (by simpa only [e] using hγ) fun t _ =>
    (e t).symm ▸ hTR (hγT t)
  -- the frame comes back with the sign `s`
  have hsu : ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.chart p.1 y = meridian φ ρ 0 →
      u 1 p y = s • u 0 p y ∧ u 0 p y ≠ 0 := fun p hp y hy hpy => by
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hk 1 ⟨zero_le_one, le_rfl⟩ p hp y hy (by rw [e, k1, hpy]),
        hk 0 ⟨le_rfl, zero_le_one⟩ p hp y hy (by rw [e, hpy]), hret, smul_comm]
    · have := (hu.liftsRotation 0 ⟨le_rfl, zero_le_one⟩ p hp y hy (by rw [e, hpy])).1
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  obtain ⟨p₀, hp₀, y₀, hy₀, e₀⟩ := L.exists_piece _ (hTR (hγT 0))
  have hext : ExtendsAt L w V m ↔ s = 1 := by
    refine ⟨fun hL => sign_eq_one_of_extendsAt hr h hTR hσ (fun p hp => (hw' p hp).1) hc hcs
      (h0'.symm ▸ hL), ?_⟩
    rintro rfl
    exact extendsAt_of_frames (chartCover φ hr h) hTR hc (fun b z hz => by
      rw [hcs b z hz]
      cases b <;> simp) hmσ hTw hV
  have h1 := (hsu p₀ hp₀ y₀ hy₀ e₀).1
  have h2 := (hsu p₀ hp₀ y₀ hy₀ e₀).2
  rw [hext]
  refine ⟨⟨?_, fun k => ?_⟩, fun k p hp y hy hpy => ?_, ?_⟩
  · rintro rfl p hp y hy hpy
    rw [(hsu p hp y hy hpy).1, one_smul]
  · exact smul_left_injective ℝ h2 (h1.symm.trans ((k p₀ hp₀ y₀ hy₀ e₀).trans (one_smul ℝ _).symm))
  · rw [(hsu p hp y hy hpy).1, hs.resolve_left k, neg_one_smul]
  · rintro k rfl
    have := smul_left_injective ℝ h2
      (((neg_one_smul ℝ _).trans (k p₀ hp₀ y₀ hy₀ e₀).symm).trans h1)
    norm_num at this

omit [ChartedSpace H M] in
/-- A locally flat set of codimension two has a chart whose last coordinate vanishes on it. -/
theorem exists_chart_of_hasFlatChartAt {k : ℕ} {m : M}
    (h : TopManifold.HasFlatChartAt (k + 2) k w m) (hm : m ∈ w) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × ℂ), m ∈ φ.source ∧ φ m = 0 ∧
      ∀ z ∈ φ.source, z ∈ w ↔ (φ z).2 = 0 := by
  obtain ⟨Φ, hmΦ, hΦ⟩ := h
  let g := (TopManifold.euclideanAppend k 2).symm
  have hg : ∀ y, y ∈ TopManifold.coordPlane (k + 2) k ↔ (g y).2 = 0 := fun y => by
    rw [← TopManifold.euclideanAppend_mem_coordPlane (g y).1]
    simp [g]
  have hw : ∀ z ∈ Φ.source, z ∈ w ↔ (g (Φ z)).2 = 0 := fun z hz => by
    rw [← hg]
    refine ⟨fun hzw => (hΦ.subset (mem_image_of_mem _ ⟨hz, hzw⟩)).2, fun h => ?_⟩
    obtain ⟨z', ⟨hz', hw'⟩, e⟩ := hΦ.superset ⟨Φ.map_source hz, h⟩
    rwa [← Φ.injOn hz' hz e]
  refine ⟨Φ.transHomeomorph (g.trans ((Homeomorph.addRight (-(g (Φ m)).1)).prodCongr
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph)), hmΦ, Prod.ext ?_ ?_, fun z hz =>
      (hw z hz).trans (map_eq_zero_iff _ Complex.orthonormalBasisOneI.repr.symm.injective).symm⟩
  · exact add_neg_cancel _
  · exact (congrArg _ ((hw m hmΦ).1 hm)).trans (map_zero Complex.orthonormalBasisOneI.repr.symm)

/-- Frames of the lift that are carried once round the small circles about the set `w` near `m` come
back with the opposite sign. -/
def ChangesSignAt (L : SpinLift P R) (w : Set M) (m : M) : Prop :=
  ∀ (k : ℕ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin k) × ℂ)) (σ : ChartSection A),
    m ∈ φ.source → φ m = 0 → (∀ z ∈ φ.source, z ∈ w ↔ (φ z).2 = 0) → m ∈ σ.baseSet →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ u, IsCarriedFrame L σ.index (fun t => σ.toFun (meridian φ ρ t)) u →
        ∀ p ∈ L.pieces, ∀ y ∈ p.2, A.chart p.1 y = meridian φ ρ 0 → u 1 p y = -u 0 p y

/-- **Markings by the monodromy.**  A lift off a set of codimension two is a marking exactly if
frames that are carried once round the small circles about the set change their sign. -/
theorem isMarking_iff_changesSignAt (L : SpinLift P R) {U : Set M} :
    L.IsMarking U w ↔ R = U \ w ∧ ∀ m ∈ w ∩ U, IsCodimTwoAt n U w m ∧ ChangesSignAt L w m := by
  have key : R = U \ w → ∀ m ∈ w ∩ U, IsCodimTwoAt n U w m → (ChangesSignAt L w m ↔
      ∀ N : Set M, IsOpen N → m ∈ N → N ⊆ U → ∀ L' : SpinLift P N,
        ¬ L.IsCompatible L' (N \ w) fun _ _ => 1) := fun hR m hm h => by
    have hRw : R ∪ w ∈ 𝓝 m := mem_of_superset h.1 (by
      rw [hR, sdiff_union_self]
      exact subset_union_left)
    have e : (∀ N : Set M, IsOpen N → m ∈ N → N ⊆ U → ∀ L' : SpinLift P N,
        ¬ L.IsCompatible L' (N \ w) fun _ _ => 1) ↔ ¬ ExtendsAt L w U m := by
      simp only [ExtendsAt, not_exists, not_and]
      exact ⟨fun k N h1 h2 h3 => k N h2 h3 h1, fun k N h1 h2 h3 => k N h3 h1 h2⟩
    rw [e]
    constructor
    · intro hL
      obtain ⟨k, rfl, hk⟩ := h.2
      obtain ⟨φ, h1, h2, h3⟩ := exists_chart_of_hasFlatChartAt hk hm.1
      obtain ⟨σ, hσ⟩ := exists_chartSection_mem (A := A) m
      obtain ⟨ρ, ⟨⟨u, hu⟩, h4⟩, h5⟩ := ((eventually_isCarriedFrame_meridian L hσ h1 h2 h3 hRw).and
        (hL k φ σ h1 h2 h3 hσ)).exists
      exact (h4 u hu U h.1).2.2 (h5 u hu)
    · intro hL k φ σ h1 h2 h3 hσ
      filter_upwards [eventually_isCarriedFrame_meridian L hσ h1 h2 h3 hRw] with ρ hρ u hu
      exact (hρ.2 u hu U h.1).2.1 hL
  simp only [SpinLift.IsMarking, empty_union, sdiff_empty]
  exact and_congr_right fun hR => forall₂_congr fun m hm => and_congr_right fun h =>
    (key hR m hm h).symm

end GaugeAnalysis.Marking

end

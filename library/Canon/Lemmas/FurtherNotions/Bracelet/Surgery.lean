/-
Two simple closed curves of the plane that touch at a point, and the two ways to resolve it.
-/
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.WindingParity

/-!
# Touching curves

Two subsets of the plane *touch* at a point if near it they are the two sides
`max (re z) (im z) = 0` and `min (re z) (im z) = 0` of the cross of the coordinate axes.  Let two
Jordan curves `A`, `B` of the plane have only one common point, where they touch.  Their union is a
diagram with one crossing.  Of its two resolutions one is the union of two disjoint Jordan curves
`A'`, `B'`, which differ from `A`, `B` only near the point, and the other one is a single Jordan
curve `D`.

* `FurtherNotions.Bracelet.TouchAt`: two sets touch at a point.
* `FurtherNotions.Bracelet.exists_resolution`: the two resolutions.
-/

open Set Topology Jordan MarkedSurface

namespace FurtherNotions.Bracelet

/-- Near the point `p` the sets `A` and `B` are the two sides of a cross: a chart at `p` carries
`A` to the set where `max (re z) (im z) = 0` and `B` to the set where `min (re z) (im z) = 0`. -/
def TouchAt (A B : Set ℂ) (p : ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
    (∀ z ∈ e.source, (z ∈ A ↔ max (e z).re (e z).im = 0)) ∧
    ∀ z ∈ e.source, (z ∈ B ↔ min (e z).re (e z).im = 0)

variable {A B A' B' N : Set ℂ} {p : ℂ}

/-- The chart at a touching point can be taken in a given neighbourhood of the point, with an
image that contains the square `|re z| + |im z| ≤ 1`. -/
theorem TouchAt.exists_chart (h : TouchAt A B p) (hN : N ∈ 𝓝 p) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧ e.source ⊆ N ∧
      {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target ∧
      (∀ z ∈ e.source, (z ∈ A ↔ max (e z).re (e z).im = 0)) ∧
      ∀ z ∈ e.source, (z ∈ B ↔ min (e z).re (e z).im = 0) := by
  obtain ⟨e, hp, h0, hA, hB⟩ := h
  set f := e.restrOpen (interior N) isOpen_interior with hf
  have hfs : f.source = e.source ∩ interior N := e.restrOpen_source _ _
  have hpf : p ∈ f.source := hfs ▸ ⟨hp, mem_interior_iff_mem_nhds.2 hN⟩
  have h0f : f p = 0 := h0
  have ht : f.target ∈ 𝓝 (0 : ℂ) := f.open_target.mem_nhds (h0f ▸ f.map_source hpf)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hs : (0 : ℝ) < 2 / r := by positivity
  have hs' : ((2 / r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set g := f.transHomeomorph (Homeomorph.mulLeft₀ ((2 / r : ℝ) : ℂ) hs') with hg
  have hgz : ∀ z, g z = ((2 / r : ℝ) : ℂ) * e z := fun z => rfl
  have hgs : g.source = f.source := rfl
  have hmax : ∀ x y : ℝ, max (2 / r * x) (2 / r * y) = 0 ↔ max x y = 0 := fun x y => by
    rw [← mul_max_of_nonneg _ _ hs.le, mul_eq_zero, or_iff_right hs.ne']
  have hmin : ∀ x y : ℝ, min (2 / r * x) (2 / r * y) = 0 ↔ min x y = 0 := fun x y => by
    rw [← mul_min_of_nonneg _ _ hs.le, mul_eq_zero, or_iff_right hs.ne']
  refine ⟨g, hpf, by rw [hgz, h0, mul_zero], ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact (hfs.subset.trans inter_subset_right).trans interior_subset
  · have h1 : (Homeomorph.mulLeft₀ ((2 / r : ℝ) : ℂ) hs').symm z ∈ f.target := by
      refine hball ?_
      have h2 : (Homeomorph.mulLeft₀ ((2 / r : ℝ) : ℂ) hs').symm z = ((2 / r : ℝ) : ℂ)⁻¹ * z := rfl
      rw [h2, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
        inv_div]
      have h3 : ‖z‖ ≤ 1 := (Complex.norm_le_abs_re_add_abs_im z).trans hz
      calc r / 2 * ‖z‖ ≤ r / 2 * 1 := by gcongr
        _ < r := by linarith
    exact h1
  · rw [hgz, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hmax]
    exact hA z (hfs ▸ hz).1
  · rw [hgz, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hmin]
    exact hB z (hfs ▸ hz).1

/-- Touching is a property of the sets near the point. -/
theorem TouchAt.congr (h : TouchAt A B p) (hN : N ∈ 𝓝 p) (hA : ∀ z ∈ N, (z ∈ A' ↔ z ∈ A))
    (hB : ∀ z ∈ N, (z ∈ B' ↔ z ∈ B)) : TouchAt A' B' p := by
  obtain ⟨e, hp, h0, hs, -, h1, h2⟩ := h.exists_chart hN
  exact ⟨e, hp, h0, fun z hz => (hA z (hs hz)).trans (h1 z hz),
    fun z hz => (hB z (hs hz)).trans (h2 z hz)⟩

/-! ### The corner of the square and its sides -/

/-- The corner `max (re z) (im z) = 0`, from `-1` to `-i`. -/
def corner (t : ℝ) : ℂ := ⟨min t 0, min (-t) 0⟩

/-- The corner is a continuous curve. -/
theorem continuous_corner : Continuous corner :=
  Complex.equivRealProdCLM.symm.continuous.comp (f := fun t : ℝ => (min t 0, min (-t) 0))
    (by fun_prop)

/-- The points of the corner. -/
theorem mem_corner (z : ℂ) :
    z ∈ corner '' Icc (-1) 1 ↔ max z.re z.im = 0 ∧ |z.re| + |z.im| ≤ 1 := by
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    simp only [corner]
    grind
  · rintro ⟨h1, h2⟩
    refine ⟨z.re - z.im, ⟨?_, ?_⟩, Complex.ext ?_ ?_⟩ <;> grind [corner]

/-- A side of the square `|re z| + |im z| = 1`, for the signs `a` and `b`. -/
noncomputable def side (a b t : ℝ) : ℂ := ⟨(t + a) / 2, b * (t - a) / 2⟩

/-- The points of a side. -/
theorem mem_side {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (z : ℂ) :
    z ∈ side a b '' Icc (-1) 1 ↔ |z.re| + |z.im| = 1 ∧ 0 ≤ a * z.re ∧ a * b * z.im ≤ 0 := by
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    simp only [side]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind
  · rintro ⟨h1, h2, h3⟩
    refine ⟨z.re + b * z.im, ⟨?_, ?_⟩, Complex.ext ?_ ?_⟩ <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> grind [side]

/-- The two ends of the corner, on the boundary of the square. -/
theorem eq_of_max_eq_zero {z : ℂ} (h : |z.re| + |z.im| = 1) (hz : max z.re z.im = 0) :
    z = ⟨-1, 0⟩ ∨ z = ⟨0, -1⟩ := by
  have h1 : z.re ≤ 0 := hz ▸ le_max_left _ _
  have h2 : z.im ≤ 0 := hz ▸ le_max_right _ _
  rw [abs_of_nonpos h1, abs_of_nonpos h2] at h
  rcases max_choice z.re z.im with h3 | h3 <;> rw [hz] at h3
  · exact Or.inr (Complex.ext h3.symm (by simp only; linarith))
  · exact Or.inl (Complex.ext (by simp only; linarith) h3.symm)

/-- The two ends of the opposite corner, on the boundary of the square. -/
theorem eq_of_min_eq_zero {z : ℂ} (h : |z.re| + |z.im| = 1) (hz : min z.re z.im = 0) :
    z = ⟨0, 1⟩ ∨ z = ⟨1, 0⟩ := by
  have h1 : 0 ≤ z.re := hz ▸ min_le_left _ _
  have h2 : 0 ≤ z.im := hz ▸ min_le_right _ _
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at h
  rcases min_choice z.re z.im with h3 | h3 <;> rw [hz] at h3
  · exact Or.inl (Complex.ext h3.symm (by simp only; linarith))
  · exact Or.inr (Complex.ext (by simp only; linarith) h3.symm)

/-- The cross is the union of the two corners. -/
theorem max_or_min_eq_zero_iff (x y : ℝ) : max x y = 0 ∨ min x y = 0 ↔ x = 0 ∨ y = 0 := by
  grind

/-- The smoothing that cuts the two corners off. -/
theorem mem_smoothing_one_iff (x y : ℝ) :
    ((1 ≤ |x| + |y| ∧ max x y = 0) ∨ |x| + |y| = 1 ∧ x ≤ 0 ∧ y ≤ 0) ∨
      ((1 ≤ |x| + |y| ∧ min x y = 0) ∨ |x| + |y| = 1 ∧ 0 ≤ x ∧ 0 ≤ y) ↔
    (1 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨ |x| + |y| = 1 ∧ 0 ≤ 1 * (x * y) := by
  rw [one_mul, mul_nonneg_iff, ← max_or_min_eq_zero_iff x y]
  tauto

/-- The smoothing that joins the two corners. -/
theorem mem_smoothing_neg_one_iff (x y : ℝ) :
    ((max x y = 0 ∧ 1 ≤ |x| + |y|) ∨ |x| + |y| = 1 ∧ 0 ≤ 1 * x ∧ 1 * 1 * y ≤ 0) ∨
      (|x| + |y| = 1 ∧ 0 ≤ -1 * x ∧ -1 * 1 * y ≤ 0) ∨ min x y = 0 ∧ 1 ≤ |x| + |y| ↔
    (1 ≤ |x| + |y| ∧ (x = 0 ∨ y = 0)) ∨ |x| + |y| = 1 ∧ 0 ≤ -1 * (x * y) := by
  have h1 := max_or_min_eq_zero_iff x y
  have h2 : 0 ≤ -1 * (x * y) ↔ (0 ≤ 1 * x ∧ 1 * 1 * y ≤ 0) ∨ 0 ≤ -1 * x ∧ -1 * 1 * y ≤ 0 := by
    rw [neg_one_mul, neg_nonneg, mul_nonpos_iff]
    refine or_congr (and_congr ?_ ?_) (and_congr ?_ ?_) <;> constructor <;> intro h <;> linarith
  rw [h2, ← h1]
  tauto

/-! ### Points that a small change of a curve does not touch -/

/-- A compact set that does not separate the plane and meets a compact set in a connected set does
not change the outside of that set. -/
theorem mem_outside_union_iff {J T : Set ℂ} (hJ : IsCompact J) (hT : IsCompact T)
    (hTc : IsPreconnected Tᶜ) (hJT : IsPreconnected (J ∩ T)) {x : ℂ} (hx : x ∉ J ∪ T) :
    x ∈ outside (J ∪ T) ↔ x ∈ outside J := by
  have hmono : ∀ y, y ∈ outside (J ∪ T) → y ∈ outside J := fun y hy =>
    ⟨fun h => hy.1 (Or.inl h), fun h => hy.2 (h.subset
      (connectedComponentIn_mono y (compl_subset_compl.2 subset_union_left)))⟩
  refine ⟨hmono x, fun h => ?_⟩
  obtain ⟨b, hb⟩ := outside_nonempty (hJ.union hT)
  have h1 : b ∈ connectedComponentIn Jᶜ x := by
    rw [← outside_eq_connectedComponentIn hJ h]
    exact hmono b hb
  have h2 : b ∈ connectedComponentIn Tᶜ x :=
    hTc.subset_connectedComponentIn (fun h => hx (Or.inr h)) Subset.rfl fun h => hb.1 (Or.inr h)
  have h3 := mem_connectedComponentIn_union hJ hT hJT h1 h2
  exact ⟨hx, by rw [connectedComponentIn_eq h3]; exact hb.2⟩

/-- Two compact sets that differ only in a disc, which both meet in connected sets, have the same
inside off the disc. -/
theorem mem_inside_iff_of_union_eq {J J' T : Set ℂ} (hJ : IsCompact J) (hJ' : IsCompact J')
    (hT : IsCompact T) (hTc : IsPreconnected Tᶜ) (hJT : IsPreconnected (J ∩ T))
    (hJT' : IsPreconnected (J' ∩ T)) (h : J ∪ T = J' ∪ T) {x : ℂ} (hx : x ∉ J ∪ T) :
    x ∈ inside J' ↔ x ∈ inside J := by
  have h1 : ∀ K : Set ℂ, x ∉ K → (x ∈ inside K ↔ x ∉ outside K) := fun K hK =>
    ⟨fun h h' => h'.2 h.2, fun h => (mem_inside_or_mem_outside hK).resolve_right h⟩
  rw [h1 J' fun h' => hx (h ▸ Or.inl h'), h1 J fun h' => hx (Or.inl h'),
    ← mem_outside_union_iff hJ hT hTc hJT hx, h, mem_outside_union_iff hJ' hT hTc hJT' (h ▸ hx)]

/-! ### Arcs in the square -/

/-- The image under a chart of an arc of the square `|re z| + |im z| ≤ 1`, given by a map of the
interval `[-1, 1]` with a continuous inverse `s`. -/
theorem isArc_symm_image {e : OpenPartialHomeomorph ℂ ℂ}
    (hQ : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hγQ : ∀ t ∈ Icc (-1 : ℝ) 1, |(γ t).re| + |(γ t).im| ≤ 1) {s : ℂ → ℝ}
    (hs : ∀ t, s (γ t) = t) :
    IsArc (e.symm '' (γ '' Icc (-1) 1)) (e.symm (γ (-1))) (e.symm (γ 1)) := by
  have h1 : γ '' Icc (-1) 1 ⊆ e.target := by
    rintro _ ⟨t, ht, rfl⟩
    exact hQ (hγQ t ht)
  exact (IsArc.of_Icc (by norm_num) hγ.continuousOn
    fun t _ u _ h => by rw [← hs t, h, hs]).image (e.continuousOn_symm.mono h1)
    (e.symm.injOn.mono h1)

/-- **Opening a Jordan curve.** If near a point a Jordan curve is, in a chart, the corner given by
the map `γ`, then the curve without the open square `|re z| + |im z| < 1` is an arc. -/
theorem exists_outer_arc (hA : IsJordanCurve A) {e : OpenPartialHomeomorph ℂ ℂ}
    (hQ : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target) {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hγn : ∀ t, |(γ t).re| + |(γ t).im| = |t|) {s : ℂ → ℝ} (hs : ∀ t, s (γ t) = t)
    (hγA : ∀ z ∈ e.source, (z ∈ A ↔ γ (s (e z)) = e z)) :
    ∃ a, IsArc a (e.symm (γ (-1))) (e.symm (γ 1)) ∧
      ∀ z, (z ∈ a ↔ z ∈ A ∧ (z ∈ e.source → 1 ≤ |(e z).re| + |(e z).im|)) := by
  have hγQ : ∀ t ∈ Icc (-1 : ℝ) 1, |(γ t).re| + |(γ t).im| ≤ 1 := fun t ht => by
    rw [hγn]
    exact abs_le.2 ht
  have harc := isArc_symm_image hQ hγ hγQ hs
  have hmem : ∀ z, (z ∈ e.symm '' (γ '' Icc (-1) 1) ↔
      z ∈ e.source ∧ z ∈ A ∧ |(e z).re| + |(e z).im| ≤ 1) := fun z => by
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have h1 := hQ (hγQ t ht)
      have h2 := e.map_target h1
      refine ⟨h2, (hγA _ h2).2 ?_, ?_⟩
      · rw [e.right_inv h1, hs]
      · rw [e.right_inv h1]
        exact hγQ t ht
    · rintro ⟨h1, h2, h3⟩
      have h4 := (hγA z h1).1 h2
      refine ⟨e z, ⟨s (e z), abs_le.1 ?_, h4⟩, e.left_inv h1⟩
      rwa [← hγn, h4]
  obtain ⟨a, ha, hun, hint⟩ := hA.exists_arc_compl harc fun z hz => ((hmem z).1 hz).2.1
  refine ⟨a, ha, fun z => ⟨fun hz => ⟨hun ▸ Or.inr hz, fun hzs => ?_⟩, fun ⟨hzA, hz⟩ => ?_⟩⟩
  · by_contra hlt
    have h1 : z ∈ e.symm '' (γ '' Icc (-1) 1) :=
      (hmem z).2 ⟨hzs, hun ▸ Or.inr hz, (not_le.1 hlt).le⟩
    have h2 : z ∈ ({e.symm (γ (-1)), e.symm (γ 1)} : Set ℂ) := hint ▸ ⟨h1, hz⟩
    have h3 : ∀ t, |t| = 1 → z ≠ e.symm (γ t) := fun t ht h => by
      have h4 := hQ (hγQ t (abs_le.1 ht.le))
      rw [h, e.right_inv h4, hγn, ht] at hlt
      exact hlt le_rfl
    rcases h2 with h2 | h2
    · exact h3 (-1) (by norm_num) h2
    · exact h3 1 (by norm_num) h2
  · rw [← hun] at hzA
    rcases hzA with h1 | h1
    · obtain ⟨hzs, -, h3⟩ := (hmem z).1 h1
      obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := h1
      have h4 := hQ (hγQ t ht)
      have h5 := hz hzs
      rw [e.right_inv h4, hγn] at h5 h3
      rcases eq_or_eq_neg_of_abs_eq (le_antisymm h3 h5) with rfl | rfl
      · exact ha.right_mem
      · exact ha.left_mem
    · exact h1

/-- Two arcs with the same end points and no other common point form a Jordan curve. -/
theorem isJordanCurve_union_of_subset {a b : Set ℂ} {x y : ℂ} (ha : IsArc a x y)
    (hb : IsArc b x y) (h : ∀ z ∈ a, z ∈ b → z = x ∨ z = y) : IsJordanCurve (a ∪ b) :=
  ha.isJordanCurve_union hb.symm <| Subset.antisymm (fun z hz => h z hz.1 hz.2) <| by
    rintro z (rfl | rfl)
    · exact ⟨ha.left_mem, hb.left_mem⟩
    · exact ⟨ha.right_mem, hb.right_mem⟩

section Chart

variable {e : OpenPartialHomeomorph ℂ ℂ} (hQ : {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ e.target)

include hQ

/-- The sides of the square, in the plane. -/
theorem exists_side {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∃ s, IsArc s (e.symm (side a b (-1))) (e.symm (side a b 1)) ∧ ∀ z, (z ∈ s ↔ z ∈ e.source ∧
      |(e z).re| + |(e z).im| = 1 ∧ 0 ≤ a * (e z).re ∧ a * b * (e z).im ≤ 0) := by
  refine ⟨_, isArc_symm_image hQ (s := fun z => z.re + b * z.im)
    (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun t : ℝ => ((t + a) / 2, b * (t - a) / 2)) (by fun_prop))
    (fun t ht => ((mem_side ha hb _).1 (mem_image_of_mem _ ht)).1.le)
    fun t => by rcases hb with rfl | rfl <;> simp only [side] <;> ring, fun z => ?_⟩
  rw [← mem_side ha hb]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := hQ ((mem_side ha hb w).1 hw).1.le
    exact ⟨e.map_target h1, by rwa [e.right_inv h1]⟩
  · exact fun ⟨h1, h2⟩ => ⟨e z, h2, e.left_inv h1⟩

/-- A Jordan curve with a corner at a point, opened there. -/
theorem exists_opened_curve (hA : IsJordanCurve A)
    (heA : ∀ z ∈ e.source, (z ∈ A ↔ max (e z).re (e z).im = 0)) :
    ∃ a, IsArc a (e.symm ⟨-1, 0⟩) (e.symm ⟨0, -1⟩) ∧
      ∀ z, (z ∈ a ↔ z ∈ A ∧ (z ∈ e.source → 1 ≤ |(e z).re| + |(e z).im|)) := by
  have h := exists_outer_arc hA hQ (s := fun z => z.re - z.im) continuous_corner
    (fun t => by simp only [corner]; grind) (fun t => by simp only [corner]; grind)
    fun z hz => by
      rw [heA z hz, Complex.ext_iff]
      simp only [corner]
      grind
  rwa [show corner (-1) = ⟨-1, 0⟩ by norm_num [corner],
    show corner 1 = ⟨0, -1⟩ by norm_num [corner]] at h

/-- **Cutting a corner.** A Jordan curve with a corner at a point stays a Jordan curve if the
corner is cut off by a side of the square, and it keeps its inside away from the corner. -/
theorem exists_cut_curve (hA : IsJordanCurve A)
    (heA : ∀ z ∈ e.source, (z ∈ A ↔ max (e z).re (e z).im = 0)) :
    ∃ A', IsJordanCurve A' ∧ (∀ z ∉ e.source, (z ∈ A' ↔ z ∈ A)) ∧
      (∀ z ∉ e.source, z ∉ A → (z ∈ inside A' ↔ z ∈ inside A)) ∧ ∀ z ∈ e.source,
      (z ∈ A' ↔ (1 ≤ |(e z).re| + |(e z).im| ∧ max (e z).re (e z).im = 0) ∨
        |(e z).re| + |(e z).im| = 1 ∧ (e z).re ≤ 0 ∧ (e z).im ≤ 0) := by
  obtain ⟨a, ha, hma⟩ := exists_opened_curve hQ hA heA
  obtain ⟨s, hs, hms⟩ := exists_side hQ (a := -1) (b := -1) (Or.inr rfl) (Or.inr rfl)
  rw [show side (-1) (-1) (-1) = ⟨-1, 0⟩ by norm_num [side],
    show side (-1) (-1) 1 = ⟨0, -1⟩ by norm_num [side]] at hs
  have hJ : IsJordanCurve (a ∪ s) := isJordanCurve_union_of_subset ha hs fun z hza hzs => by
    obtain ⟨hz, h1, -⟩ := (hms z).1 hzs
    exact (eq_of_max_eq_zero h1 ((heA z hz).1 ((hma z).1 hza).1)).imp
      (fun h => by rw [← h, e.left_inv hz]) fun h => by rw [← h, e.left_inv hz]
  have hout : ∀ z ∉ e.source, (z ∈ a ∪ s ↔ z ∈ A) := fun z hz => by
    simp only [mem_union, hma, hms, hz, false_and, or_false, IsEmpty.forall_iff, and_true]
  have hin : ∀ z ∈ e.source, (z ∈ a ∪ s ↔
      (1 ≤ |(e z).re| + |(e z).im| ∧ max (e z).re (e z).im = 0) ∨
        |(e z).re| + |(e z).im| = 1 ∧ (e z).re ≤ 0 ∧ (e z).im ≤ 0) := fun z hz => by
    have h1 : (0 ≤ -1 * (e z).re ∧ -1 * -1 * (e z).im ≤ 0) ↔ (e z).re ≤ 0 ∧ (e z).im ≤ 0 := by
      norm_num
    simp only [mem_union, hma, hms, hz, true_and, true_imp_iff, heA z hz, h1, and_comm]
  refine ⟨a ∪ s, hJ, hout, fun x hx hxA => ?_, hin⟩
  -- the triangle between the corner and the side
  set T₀ : Set ℂ := {z | |z.re| + |z.im| ≤ 1} ∩ {z | z.re ≤ 0 ∧ z.im ≤ 0} with hT₀
  have hT₀t : T₀ ⊆ e.target := inter_subset_left.trans hQ
  have hT₀c : IsCompact T₀ := isCompact_square.inter_right
    ((isClosed_le Complex.continuous_re continuous_const).inter
      (isClosed_le Complex.continuous_im continuous_const))
  have hT₀conv : Convex ℝ T₀ := convex_square.inter
    ((convex_halfSpace_re_le 0).inter (convex_halfSpace_im_le 0))
  have hmT : ∀ z, (z ∈ e.symm '' T₀ ↔ z ∈ e.source ∧ e z ∈ T₀) := fun z => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨e.map_target (hT₀t hw), by rwa [e.right_inv (hT₀t hw)]⟩
    · exact fun ⟨h1, h2⟩ => ⟨e z, h2, e.left_inv h1⟩
  refine mem_inside_iff_of_union_eq hA.isCompact hJ.isCompact
    (hT₀c.image_of_continuousOn (e.continuousOn_symm.mono hT₀t))
    (isPreconnected_compl_symm_image e hT₀c hT₀conv hT₀t) ?_ ?_ ?_ ?_
  · have h1 : A ∩ e.symm '' T₀ = e.symm '' (corner '' Icc (-1) 1) := by
      ext z
      rw [mem_inter_iff, hmT]
      constructor
      · rintro ⟨hzA, hz, hzT⟩
        exact ⟨e z, (mem_corner _).2 ⟨(heA z hz).1 hzA, hzT.1⟩, e.left_inv hz⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨h1, h2⟩ := (mem_corner w).1 hw
        have h3 := e.map_target (hQ h2)
        rw [heA _ h3, e.right_inv (hQ h2)]
        exact ⟨h1, h3, h2, h1 ▸ le_max_left _ _, h1 ▸ le_max_right _ _⟩
    rw [h1]
    exact (isPreconnected_Icc.image _ continuous_corner.continuousOn).image _
      (e.continuousOn_symm.mono fun w hw => hQ ((mem_corner w).1 hw).2)
  · have h1 : (a ∪ s) ∩ e.symm '' T₀ = s := by
      ext z
      rw [mem_inter_iff, hmT]
      constructor
      · rintro ⟨hza, hz, h1, h2, h3⟩
        refine (hms z).2 ⟨hz, ?_⟩
        rcases (hin z hz).1 hza with ⟨h4, -⟩ | ⟨h4, -⟩
        · exact ⟨le_antisymm h1 h4, by linarith, by linarith⟩
        · exact ⟨h4, by linarith, by linarith⟩
      · intro hzs
        obtain ⟨hz, h1, h2, h3⟩ := (hms z).1 hzs
        exact ⟨Or.inr hzs, hz, h1.le, by linarith, by linarith⟩
    rw [h1]
    exact hs.isPreconnected
  · ext z
    rw [mem_union, mem_union _ _ (e.symm '' T₀), hmT]
    by_cases hz : z ∈ e.source
    · rw [heA z hz, hin z hz]
      constructor
      · rintro (h1 | h1)
        · rcases le_total (|(e z).re| + |(e z).im|) 1 with h2 | h2
          · exact Or.inr ⟨hz, h2, h1 ▸ le_max_left _ _, h1 ▸ le_max_right _ _⟩
          · exact Or.inl (Or.inl ⟨h2, h1⟩)
        · exact Or.inr h1
      · rintro ((⟨-, h1⟩ | ⟨h1, h2⟩) | h1)
        · exact Or.inl h1
        · exact Or.inr ⟨hz, h1.le, h2⟩
        · exact Or.inr h1
    · rw [hout z hz]
  · rintro (h | h)
    · exact hxA h
    · exact hx ((hmT x).1 h).1

/-- The chart with the opposite coordinates. -/
theorem square_subset_neg_target :
    {z : ℂ | |z.re| + |z.im| ≤ 1} ⊆ (e.transHomeomorph (Homeomorph.neg ℂ)).target := fun z hz => by
  have h : -z ∈ e.target := hQ (by simpa using hz)
  exact h

/-- **Joining.** Two Jordan curves that meet only in one point, where they touch, are joined to
one Jordan curve by the two other sides of the square. -/
theorem exists_joined_curve (hA : IsJordanCurve A) (hB : IsJordanCurve B)
    (hAB : ∀ z ∈ A, z ∈ B → z ∈ e.source ∧ e z = 0)
    (heA : ∀ z ∈ e.source, (z ∈ A ↔ max (e z).re (e z).im = 0))
    (heB : ∀ z ∈ e.source, (z ∈ B ↔ min (e z).re (e z).im = 0)) :
    ∃ D, IsJordanCurve D ∧ (∀ z ∉ e.source, (z ∈ D ↔ z ∈ A ∨ z ∈ B)) ∧ ∀ z ∈ e.source,
      (z ∈ D ↔ e z ∈ smoothing (-1)) := by
  obtain ⟨a, ha, hma⟩ := exists_opened_curve hQ hA heA
  obtain ⟨b, hb, hmb⟩ := exists_opened_curve (square_subset_neg_target hQ) hB fun z hz => by
    rw [heB z hz]
    change _ ↔ max (-(e z).re) (-(e z).im) = 0
    rw [max_neg_neg, neg_eq_zero]
  replace hmb : ∀ z, (z ∈ b ↔ z ∈ B ∧ (z ∈ e.source → 1 ≤ |(e z).re| + |(e z).im|)) := fun z => by
    rw [hmb, ← abs_neg (e z).re, ← abs_neg (e z).im]
    rfl
  replace hb : IsArc b (e.symm ⟨0, 1⟩) (e.symm ⟨1, 0⟩) := by
    have h1 : ∀ w, (e.transHomeomorph (Homeomorph.neg ℂ)).symm w = e.symm (-w) := fun w => rfl
    rw [h1, h1, show -(⟨-1, 0⟩ : ℂ) = ⟨1, 0⟩ by simp [Complex.ext_iff],
      show -(⟨0, -1⟩ : ℂ) = ⟨0, 1⟩ by simp [Complex.ext_iff]] at hb
    exact hb.symm
  obtain ⟨s, hs, hms⟩ := exists_side hQ (a := 1) (b := 1) (Or.inl rfl) (Or.inl rfl)
  obtain ⟨t, ht, hmt⟩ := exists_side hQ (a := -1) (b := 1) (Or.inr rfl) (Or.inl rfl)
  rw [show side 1 1 (-1) = ⟨0, -1⟩ by norm_num [side],
    show side 1 1 1 = ⟨1, 0⟩ by norm_num [side]] at hs
  rw [show side (-1) 1 (-1) = ⟨-1, 0⟩ by norm_num [side],
    show side (-1) 1 1 = ⟨0, 1⟩ by norm_num [side]] at ht
  have hle : ∀ z ∈ e.source, ∀ w, e z = w → z = e.symm w := fun z hz w h => by
    rw [← h, e.left_inv hz]
  have has : ∀ z ∈ a, z ∈ s → z = e.symm ⟨0, -1⟩ := fun z hza hzs => by
    obtain ⟨hz, h1, h2, -⟩ := (hms z).1 hzs
    refine hle z hz _ ((eq_of_max_eq_zero h1 ((heA z hz).1 ((hma z).1 hza).1)).resolve_left
      fun h => ?_)
    rw [h] at h2
    norm_num at h2
  have hat : ∀ z ∈ a, z ∈ t → z = e.symm ⟨-1, 0⟩ := fun z hza hzt => by
    obtain ⟨hz, h1, -, h2⟩ := (hmt z).1 hzt
    refine hle z hz _ ((eq_of_max_eq_zero h1 ((heA z hz).1 ((hma z).1 hza).1)).resolve_right
      fun h => ?_)
    rw [h] at h2
    norm_num at h2
  have hbs : ∀ z ∈ b, z ∈ s → z = e.symm ⟨1, 0⟩ := fun z hzb hzs => by
    obtain ⟨hz, h1, -, h2⟩ := (hms z).1 hzs
    refine hle z hz _ ((eq_of_min_eq_zero h1 ((heB z hz).1 ((hmb z).1 hzb).1)).resolve_left
      fun h => ?_)
    rw [h] at h2
    norm_num at h2
  have hbt : ∀ z ∈ b, z ∈ t → z = e.symm ⟨0, 1⟩ := fun z hzb hzt => by
    obtain ⟨hz, h1, h2, -⟩ := (hmt z).1 hzt
    refine hle z hz _ ((eq_of_min_eq_zero h1 ((heB z hz).1 ((hmb z).1 hzb).1)).resolve_right
      fun h => ?_)
    rw [h] at h2
    norm_num at h2
  have hX := ha.union hs (Subset.antisymm (fun z hz => has z hz.1 hz.2)
    (singleton_subset_iff.2 ⟨ha.right_mem, hs.left_mem⟩))
  have hY := ht.union hb (Subset.antisymm (fun z hz => hbt z hz.2 hz.1)
    (singleton_subset_iff.2 ⟨ht.right_mem, hb.left_mem⟩))
  refine ⟨(a ∪ s) ∪ (t ∪ b), isJordanCurve_union_of_subset hX hY ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · rintro z (hza | hzs) (hzt | hzb)
    · exact Or.inl (hat z hza hzt)
    · obtain ⟨hz, h0⟩ := hAB z ((hma z).1 hza).1 ((hmb z).1 hzb).1
      have h1 := ((hma z).1 hza).2 hz
      rw [h0] at h1
      norm_num at h1
    · obtain ⟨-, h1, h2, h3⟩ := (hms z).1 hzs
      obtain ⟨-, -, h4, h5⟩ := (hmt z).1 hzt
      rw [show (e z).re = 0 by linarith, show (e z).im = 0 by linarith] at h1
      norm_num at h1
    · exact Or.inr (hbs z hzb hzs)
  · simp only [mem_union, hma, hmb, hms, hmt, hz, false_and, or_false, false_or,
      IsEmpty.forall_iff, and_true]
  · simp only [mem_union, hma, hmb, hms, hmt, hz, true_and, true_imp_iff, heA z hz, heB z hz]
    exact mem_smoothing_neg_one_iff _ _

end Chart

/-- **The resolutions of a touching point.** Let two Jordan curves `A`, `B` have only one common
point `p`, where they touch, and let `N` be a neighbourhood of `p`.  There are two disjoint Jordan
curves `A'`, `B'`, which agree with `A` and `B` off `N` and have the same inside there, and a Jordan
curve `D`, which agrees with the union of `A` and `B` off `N`, such that the union of `A` and `B`,
also together with a set `K` off `N`, has `A' ∪ B'` and `D` as its resolutions at `p`. -/
theorem exists_resolution (hA : IsJordanCurve A) (hB : IsJordanCurve B) (hAB : A ∩ B = {p})
    (h : TouchAt A B p) (hN : N ∈ 𝓝 p) :
    ∃ A' B' D : Set ℂ, IsJordanCurve A' ∧ IsJordanCurve B' ∧ IsJordanCurve D ∧ Disjoint A' B' ∧
      (∀ z ∉ N, (z ∈ A' ↔ z ∈ A) ∧ (z ∈ B' ↔ z ∈ B) ∧ (z ∈ D ↔ z ∈ A ∨ z ∈ B)) ∧
      (∀ z ∉ N, z ∉ A → (z ∈ inside A' ↔ z ∈ inside A)) ∧
      (∀ z ∉ N, z ∉ B → (z ∈ inside B' ↔ z ∈ inside B)) ∧
      ∀ K, Disjoint K N → IsResolution Nᶜ (K ∪ (A ∪ B)) p (K ∪ (A' ∪ B')) (K ∪ D) := by
  obtain ⟨e, hp, h0, hsN, hQ, heA, heB⟩ := h.exists_chart hN
  obtain ⟨A', hA', houtA, hinA, hA'e⟩ := exists_cut_curve hQ hA heA
  obtain ⟨B', hB', houtB, hinB, hB'e⟩ := exists_cut_curve (square_subset_neg_target hQ) hB
    fun z hz => by
      rw [heB z hz]
      change _ ↔ max (-(e z).re) (-(e z).im) = 0
      rw [max_neg_neg, neg_eq_zero]
  replace hB'e : ∀ z ∈ e.source, (z ∈ B' ↔
      (1 ≤ |(e z).re| + |(e z).im| ∧ min (e z).re (e z).im = 0) ∨
        |(e z).re| + |(e z).im| = 1 ∧ 0 ≤ (e z).re ∧ 0 ≤ (e z).im) := fun z hz => by
    rw [hB'e z hz]
    change (1 ≤ |-(e z).re| + |-(e z).im| ∧ max (-(e z).re) (-(e z).im) = 0) ∨
      |-(e z).re| + |-(e z).im| = 1 ∧ -(e z).re ≤ 0 ∧ -(e z).im ≤ 0 ↔ _
    rw [max_neg_neg, neg_eq_zero, abs_neg, abs_neg, neg_nonpos, neg_nonpos]
  obtain ⟨D, hD, houtD, hDe⟩ := exists_joined_curve hQ hA hB (fun z hzA hzB => by
    obtain rfl : z = p := by
      rw [← mem_singleton_iff, ← hAB]
      exact ⟨hzA, hzB⟩
    exact ⟨hp, h0⟩) heA heB
  have hns : ∀ z ∉ N, z ∉ e.source := fun z hz h => hz (hsN h)
  refine ⟨A', B', D, hA', hB', hD, ?_, fun z hz => ⟨houtA z (hns z hz), houtB z (hns z hz),
    houtD z (hns z hz)⟩, fun z hz => hinA z (hns z hz), fun z hz => hinB z (hns z hz),
    fun K hK => ?_⟩
  · rw [disjoint_left]
    intro z hzA hzB
    by_cases hz : z ∈ e.source
    · have h1 : (1 ≤ |(e z).re| + |(e z).im| ∧ (e z).re ≤ 0 ∧ (e z).im ≤ 0) := by
        rcases (hA'e z hz).1 hzA with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2 ▸ le_max_left _ _, h2 ▸ le_max_right _ _⟩
        · exact ⟨h1.ge, h2⟩
      have h2 : 0 ≤ (e z).re ∧ 0 ≤ (e z).im := by
        rcases (hB'e z hz).1 hzB with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact ⟨h2 ▸ min_le_left _ _, h2 ▸ min_le_right _ _⟩
        · exact h2
      rw [le_antisymm h1.2.1 h2.1, le_antisymm h1.2.2 h2.2] at h1
      norm_num at h1
    · have h1 : z ∈ A ∩ B := ⟨(houtA z hz).1 hzA, (houtB z hz).1 hzB⟩
      rw [hAB] at h1
      exact hz (h1 ▸ hp)
  · have hout : ∀ z ∈ e.source, z ∉ K := fun z hz hzK => disjoint_left.1 hK hzK (hsN hz)
    refine ⟨e, hp, h0, hQ, fun x hx => (hx.2 (hsN hx.1)).elim,
      (image_inter_source_eq_iff e).2 fun z hz => ?_,
      (image_inter_source_eq_iff e).2 fun z hz => ?_,
      (image_inter_source_eq_iff e).2 fun z hz => ?_, ?_, ?_⟩
    · rw [mem_union, or_iff_right (hout z hz), mem_union, heA z hz, heB z hz]
      exact max_or_min_eq_zero_iff _ _
    · rw [mem_union, or_iff_right (hout z hz), mem_union, hA'e z hz, hB'e z hz]
      exact mem_smoothing_one_iff _ _
    · rw [mem_union, or_iff_right (hout z hz), hDe z hz]
    · ext z
      refine and_congr_left fun hz => ?_
      rw [mem_union, mem_union, mem_union, mem_union, houtA z hz, houtB z hz]
    · ext z
      refine and_congr_left fun hz => ?_
      rw [mem_union, mem_union, mem_union, houtD z hz]

end FurtherNotions.Bracelet

/-
Classes of flat connections with twisted parallel sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DoubleTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FixedSections

/-!
# Homomorphisms which are fixed by two translations

Let a flat connection have twisted parallel sections along a map `f : X → M`, where `X` is simply
connected.  Then for two flat connections there is one homomorphism of length one along `f` which
the two translations fix, up to the sign.  A third translation keeps it or changes its sign.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFixedAlong`: these homomorphisms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedCover`: the maps along which a connection
  has twisted parallel sections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedCover.exists_isFixedAlong`: existence.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedCover.eq_or_eq_neg`: uniqueness.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_eq_zero_of_isParallelAlong`: parallel
  homomorphisms lead from flat connections to flat connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFixedAlong.isGaugeEquivalent`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedCover.isGaugeEquivalent`: gauge
  equivalences from homomorphisms over the manifold or over two parts of it.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A} {hB : F.IsConnection B}
  {hC : F.IsConnection C} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → M}
  {τ τ' : X → X} {u v : X → ℍ[ℝ]}

variable (hA hB hC) in
/-- The homomorphisms between two connections in a gauge. -/
private theorem form_between (k : T.Index) (i : Fin n) (x : M) (p : ℍ[ℝ]) :
    (F.between hA hB).form k i x p = F.form k i x p +
      F.turn k x (A x i * (F.turn k x).symm p - (F.turn k x).symm p * B x i) := rfl

/-- The composites of homomorphisms are their products. -/
theorem isParallelPairing_comp : IsParallelPairing (F.between hA hB) (F.between hB hC)
    (F.between hA hC) (LinearMap.mul ℝ ℍ[ℝ]) where
  turn _ p q := F.turn_mul _ _ p q
  form _ i p q := by
    simp only [form_between, LinearMap.mul_apply', F.form_mul, map_sub, F.turn_mul,
      LinearIsometryEquiv.apply_symm_apply]
    noncomm_ring

/-- Connections agree where one is a parallel homomorphism between them. -/
theorem eq_of_isParallelAlong (hf : IsOpenMap f) (h : (F.between hA hB).IsParallelAlong f u) {x : X}
    (hx : ∀ᶠ z in 𝓝 x, u z = 1) : B (f x) = A (f x) := by
  obtain ⟨s, hs, hus⟩ := h x
  have h1 : s =ᶠ[𝓝 (f x)] fun _ => 1 := by
    filter_upwards [hf.image_mem_nhds (hx.and hus)]
    rintro _ ⟨z, ⟨h2, h3⟩, rfl⟩
    rw [← h3, h2]
  refine PiLp.ext fun i => ?_
  rw [← (gaugeTransform_eq_iff hA hB (by simp [h1.self_of_nhds])).2 hs.self_of_nhds.2,
    gaugeTransform_apply, h1.self_of_nhds, MetricBundle.deriv_congr_of_eventuallyEq h1, deriv_one]
  simp

/-- Parallel homomorphisms lead from flat connections to flat connections. -/
theorem curvature_eq_zero_of_isParallelAlong [I.Boundaryless]
    (h : (F.between hA hB).IsParallelAlong f u) (hfs : Function.Surjective f) (hu : ∀ x, u x ≠ 0)
    (hA0 : ∀ i j x, F.curvature A i j x = 0) (i j : Fin n) (y : M) : F.curvature B i j y = 0 := by
  obtain ⟨x, rfl⟩ := hfs y
  obtain ⟨s, hs, hus⟩ := h x
  have h0 : s (f x) ≠ 0 := hus.self_of_nhds ▸ hu x
  have h1 : F.gaugeTransform s A =ᶠ[𝓝 (f x)] B := by
    filter_upwards [hs, hs.self_of_nhds.1.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)]
      with y h1 h2 using (gaugeTransform_eq_iff hA hB (norm_ne_zero_iff.1 h2)).2 h1.2
  rw [← curvature_congr h1, curvature_gaugeTransform (hA.1.isDiffAt _) hs.self_of_nhds.1 h0, hA0,
    mul_zero, zero_mul]

variable (hA hB) in
/-- The function `u` along `f` is a parallel homomorphism of length one from `B` to `A`, and the
translations `τ` and `τ'` fix it. -/
structure IsFixedAlong (f : X → M) (τ τ' : X → X) (u : X → ℍ[ℝ]) : Prop where
  isParallelAlong : (F.between hA hB).IsParallelAlong f u
  norm_eq (x : X) : ‖u x‖ = 1
  apply_left (x : X) : u (τ x) = u x
  apply_right (x : X) : u (τ' x) = u x

/-- The composites of fixed homomorphisms. -/
theorem IsFixedAlong.mul (hu : IsFixedAlong hA hB f τ τ' u) (hv : IsFixedAlong hB hC f τ τ' v) :
    IsFixedAlong hA hC f τ τ' fun x => u x * v x where
  isParallelAlong := isParallelPairing_comp.isParallelAlong hu.isParallelAlong hv.isParallelAlong
  norm_eq x := by rw [norm_mul, hu.norm_eq, hv.norm_eq, one_mul]
  apply_left x := by rw [hu.apply_left, hv.apply_left]
  apply_right x := by rw [hu.apply_right, hv.apply_right]

/-- Fixed homomorphisms are carried along maps which commute with the translations. -/
theorem IsFixedAlong.comp (hu : IsFixedAlong hA hB f τ τ' u) {c : Y → X} (hc : Continuous c)
    {g : Y → M} (hg : ∀ y, f (c y) = g y) {ρ ρ' : Y → Y} (hρ : ∀ y, c (ρ y) = τ (c y))
    (hρ' : ∀ y, c (ρ' y) = τ' (c y)) : IsFixedAlong hA hB g ρ ρ' fun y => u (c y) where
  isParallelAlong := by
    have h := hu.isParallelAlong.comp hc
    rwa [show f ∘ c = g from funext hg] at h
  norm_eq y := hu.norm_eq (c y)
  apply_left y := by rw [hρ, hu.apply_left]
  apply_right y := by rw [hρ', hu.apply_right]

omit [FiniteDimensional ℝ E] in
/-- Twisted sections are carried along maps which commute with the translations. -/
theorem IsTwistedAlong.comp {p q : X → ℍ[ℝ]} (h : F.IsTwistedAlong f τ τ' p q) {c : Y → X}
    (hc : Continuous c) {g : Y → M} (hg : ∀ y, f (c y) = g y) {ρ ρ' : Y → Y}
    (hρ : ∀ y, c (ρ y) = τ (c y)) (hρ' : ∀ y, c (ρ' y) = τ' (c y)) :
    F.IsTwistedAlong g ρ ρ' (fun y => p (c y)) fun y => q (c y) := by
  obtain rfl : f ∘ c = g := funext hg
  exact {
    isParallelAlong_left := h.isParallelAlong_left.comp hc
    isParallelAlong_right := h.isParallelAlong_right.comp hc
    left_mul_left y := h.left_mul_left (c y)
    right_mul_right y := h.right_mul_right (c y)
    right_mul_left y := h.right_mul_left (c y)
    left_apply y := by rw [hρ, h.left_apply]
    right_apply y := by rw [hρ, h.right_apply]
    left_apply' y := by rw [hρ', h.left_apply']
    right_apply' y := by rw [hρ', h.right_apply'] }

variable (hB) in
/-- The local homeomorphism `f` has the translations `τ` and `τ'`, and the connection `B` has
twisted parallel sections along it. -/
structure IsTwistedCover (f : X → M) (τ τ' : X → X) : Prop where
  isLocalHomeomorph : IsLocalHomeomorph f
  continuous_left : Continuous τ
  continuous_right : Continuous τ'
  map_left (x : X) : f (τ x) = f x
  map_right (x : X) : f (τ' x) = f x
  comm (x : X) : τ (τ' x) = τ' (τ x)
  exists_isTwistedAlong : ∃ p q, (F.recentre hB.1).IsTwistedAlong f τ τ' p q

variable [I.Boundaryless] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  (h : IsTwistedCover hB f τ τ') (hB0 : ∀ i j x, F.curvature B i j x = 0)

include h hB0

/-- **The homomorphism** which the two translations fix. -/
theorem IsTwistedCover.exists_isFixedAlong (hA0 : ∀ i j x, F.curvature A i j x = 0) :
    ∃ u, IsFixedAlong hA hB f τ τ' u := by
  obtain ⟨p, q, hpq⟩ := h.exists_isTwistedAlong
  obtain ⟨u, hu, hu1, h1⟩ := hpq.exists_fixed (hA := hA) h.isLocalHomeomorph h.continuous_left
    h.continuous_right h.map_left h.map_right h.comm hA0 hB0
  have h2 := (h1 u hu).2 ⟨1, funext fun x => (one_smul ℝ (u x)).symm⟩
  exact ⟨u, hu, hu1, h2.1, h2.2⟩

/-- **Fixed homomorphisms are unique** up to the sign. -/
theorem IsTwistedCover.eq_or_eq_neg (hA0 : ∀ i j x, F.curvature A i j x = 0)
    (hC0 : ∀ i j x, F.curvature C i j x = 0) (hu : IsFixedAlong hA hC f τ τ' u)
    (hv : IsFixedAlong hA hC f τ τ' v) : u = v ∨ u = -v := by
  obtain ⟨w, hw⟩ := h.exists_isFixedAlong (hA := hC) hB0 hC0
  obtain ⟨p, q, hpq⟩ := h.exists_isTwistedAlong
  obtain ⟨a, -, ha1, h1⟩ := hpq.exists_fixed (hA := hA) h.isLocalHomeomorph h.continuous_left
    h.continuous_right h.map_left h.map_right h.comm hA0 hB0
  have key {u : X → ℍ[ℝ]} (hu : IsFixedAlong hA hC f τ τ' u) :
      u * w = a ∨ u * w = -a := by
    have h2 := hu.mul hw
    obtain ⟨r, hr⟩ := (h1 _ h2.isParallelAlong).1 ⟨h2.apply_left, h2.apply_right⟩
    have h3 := h2.norm_eq (Classical.arbitrary X)
    rw [congrFun hr, norm_smul, ha1, mul_one, Real.norm_eq_abs] at h3
    rcases (abs_eq zero_le_one).1 h3 with rfl | rfl
    · exact .inl (hr.trans (funext fun x => one_smul ℝ (a x)))
    · exact .inr (hr.trans (funext fun x => neg_one_smul ℝ (a x)))
  have h0 (x : X) : w x ≠ 0 := norm_ne_zero_iff.1 (by simp [hw.norm_eq])
  have h4 {u v : X → ℍ[ℝ]} (h : u * w = v * w) : u = v :=
    funext fun x => mul_right_cancel₀ (h0 x) (congrFun h x)
  rcases key hu with h2 | h2 <;> rcases key hv with h3 | h3
  · exact .inl (h4 (h2.trans h3.symm))
  · exact .inr (h4 (by rw [neg_mul, h2, h3, neg_neg]))
  · exact .inr (h4 (by rw [neg_mul, h2, h3]))
  · exact .inl (h4 (h2.trans h3.symm))

/-- **A third translation** keeps fixed homomorphisms or changes their sign. -/
theorem IsTwistedCover.apply_eq_or (hA0 : ∀ i j x, F.curvature A i j x = 0)
    (hC0 : ∀ i j x, F.curvature C i j x = 0) {σ : X → X} (hσ : Continuous σ)
    (hfσ : ∀ x, f (σ x) = f x) (hc : ∀ x, σ (τ x) = τ (σ x)) (hc' : ∀ x, σ (τ' x) = τ' (σ x))
    (hu : IsFixedAlong hA hC f τ τ' u) : (∀ x, u (σ x) = u x) ∨ ∀ x, u (σ x) = -u x :=
  (h.eq_or_eq_neg hB0 hA0 hC0 (hu.comp hσ hfσ hc hc') hu).imp congrFun congrFun

omit h hB0 [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [I.Boundaryless] in
/-- Gauge equivalences are parallel homomorphisms. -/
theorem isGaugeEquivalent_iff (hA : F.IsConnection A) (hC : F.IsConnection C) :
    F.IsGaugeEquivalent A C ↔
      ∃ w : M → ℍ[ℝ], ∀ y, (F.between hA hC).IsParallelAt w y ∧ ‖w y‖ = 1 := by
  have h0 {w : M → ℍ[ℝ]} {y : M} (hw : ‖w y‖ = 1) : w y ≠ 0 := norm_ne_zero_iff.1 (by simp [hw])
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, fun y => ⟨⟨hw.1.isSmoothAt y, (gaugeTransform_eq_iff hA hC (h0 (hw.2 y))).1 rfl⟩,
      hw.2 y⟩⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, ⟨MetricBundle.isSmooth_iff.2 fun y => (hw y).1.1, fun y => (hw y).2⟩,
      funext fun y => (gaugeTransform_eq_iff hA hC (h0 (hw y).2)).2 (hw y).1.2⟩

omit h hB0 [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [I.Boundaryless] in
/-- Flat connections are gauge equivalent if a fixed homomorphism comes from the manifold. -/
theorem IsFixedAlong.isGaugeEquivalent (hu : IsFixedAlong hA hC f τ τ' u) (hf : IsOpenMap f)
    (hfs : Function.Surjective f) (h : ∀ x z, f x = f z → u x = u z) :
    F.IsGaugeEquivalent A C := by
  obtain ⟨w, hw, hwu⟩ := hu.isParallelAlong.exists_section hf h
  refine (isGaugeEquivalent_iff hA hC).2 ⟨w, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hfs y
  exact ⟨hw x, by rw [hwu, hu.norm_eq]⟩

omit hB0 [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [I.Boundaryless] in
/-- A homomorphism which comes from an open part of the manifold. -/
private theorem IsTwistedCover.exists_section {g : Y → M} (hg : IsOpenMap g)
    {ρ ρ' : Y → Y} {v : Y → ℍ[ℝ]} (hv : IsFixedAlong hA hC g ρ ρ' v)
    (h' : ∀ x z, g x = g z → v x = v z) (hfg : range f ⊆ range g) :
    ∃ w : M → ℍ[ℝ], (∀ y ∈ range g, (F.between hA hC).IsParallelAt w y ∧ ‖w y‖ = 1) ∧
      IsFixedAlong hA hC f τ τ' fun x => w (f x) := by
  obtain ⟨w, hw, hwv⟩ := hv.isParallelAlong.exists_section hg h'
  have h1 : ∀ y ∈ range g, (F.between hA hC).IsParallelAt w y ∧ ‖w y‖ = 1 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨hw x, by rw [hwv, hv.norm_eq]⟩
  exact ⟨w, h1, fun x => ⟨w, eventually_of_mem (hg.isOpen_range.mem_nhds (hfg ⟨x, rfl⟩))
    fun y hy => (h1 y hy).1, .of_forall fun _ => rfl⟩, fun x => (h1 _ (hfg ⟨x, rfl⟩)).2,
      fun x => by rw [h.map_left], fun x => by rw [h.map_right]⟩

/-- **Two parts**: flat connections are gauge equivalent if on each of two parts of the manifold
there is a fixed homomorphism which comes from the manifold. -/
theorem IsTwistedCover.isGaugeEquivalent {X₀ X₁ : Type*} [TopologicalSpace X₀] [TopologicalSpace X₁]
    {f₀ : X₀ → M} {f₁ : X₁ → M} {τ₀ τ₀' : X₀ → X₀} {τ₁ τ₁' : X₁ → X₁} {u₀ : X₀ → ℍ[ℝ]}
    {u₁ : X₁ → ℍ[ℝ]} (hA0 : ∀ i j x, F.curvature A i j x = 0)
    (hC0 : ∀ i j x, F.curvature C i j x = 0) (hf₀ : IsOpenMap f₀) (hf₁ : IsOpenMap f₁)
    (hu₀ : IsFixedAlong hA hC f₀ τ₀ τ₀' u₀) (hu₁ : IsFixedAlong hA hC f₁ τ₁ τ₁' u₁)
    (h₀ : ∀ x z, f₀ x = f₀ z → u₀ x = u₀ z) (h₁ : ∀ x z, f₁ x = f₁ z → u₁ x = u₁ z)
    (hM : range f₀ ∪ range f₁ = univ) (hf : range f = range f₀ ∩ range f₁) :
    F.IsGaugeEquivalent A C := by
  classical
  obtain ⟨w₀, hw₀, hw₀'⟩ := h.exists_section hf₀ hu₀ h₀ (hf ▸ inter_subset_left)
  obtain ⟨w₁, hw₁, hw₁'⟩ := h.exists_section hf₁ hu₁ h₁ (hf ▸ inter_subset_right)
  obtain ⟨w, hw, hww⟩ : ∃ w : M → ℍ[ℝ], (∀ y ∈ range f₁, (F.between hA hC).IsParallelAt w y ∧
      ‖w y‖ = 1) ∧ ∀ x, w₀ (f x) = w (f x) := by
    rcases h.eq_or_eq_neg hB0 hA0 hC0 hw₀' hw₁' with h1 | h1
    · exact ⟨w₁, hw₁, congrFun h1⟩
    · refine ⟨fun y => (-1 : ℝ) • w₁ y, fun y hy => ⟨(hw₁ y hy).1.const_smul (-1), ?_⟩, fun x => ?_⟩
      · simp [(hw₁ y hy).2]
      · simpa using congrFun h1 x
  have h2 : ∀ y ∈ range f₁, (if y ∈ range f₀ then w₀ y else w y) = w y := fun y hy => by
    split_ifs with hy'
    · obtain ⟨x, rfl⟩ := hf.superset ⟨hy', hy⟩
      exact hww x
    · rfl
  refine (isGaugeEquivalent_iff hA hC).2 ⟨fun y => if y ∈ range f₀ then w₀ y else w y, fun y => ?_⟩
  rcases hM.superset (mem_univ y) with hy | hy
  · exact ⟨(hw₀ y hy).1.congr_of_eventuallyEq (eventually_of_mem (hf₀.isOpen_range.mem_nhds hy)
      fun z hz => if_pos hz), (congrArg norm (if_pos hy)).trans (hw₀ y hy).2⟩
  · exact ⟨(hw y hy).1.congr_of_eventuallyEq (eventually_of_mem (hf₁.isOpen_range.mem_nhds hy) h2),
      (congrArg norm (h2 y hy)).trans (hw y hy).2⟩

end FurtherProofs.InstantonKnot.QuaternionBundle

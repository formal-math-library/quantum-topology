/-
Transforms of connections by sections which are defined up to the sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy

/-!
# Transforms by sections with two values

A section of norm one and its negative transform a connection in the same way.  So a connection can
be transformed by a section along a map `f : X → M` whose values at the points over one point of `M`
agree up to the sign.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.exists_transform`: the transform.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {s t : M → ℍ[ℝ]} {y : M}

/-- Sections which agree up to the sign, agree up to one sign near a point. -/
private theorem eventually_eq_or (hs : F.IsSmoothAt s y) (ht : F.IsSmoothAt t y)
    (ht1 : ∀ᶠ z in 𝓝 y, ‖t z‖ = 1) (h : ∀ᶠ z in 𝓝 y, s z = t z ∨ s z = -t z) :
    s =ᶠ[𝓝 y] t ∨ s =ᶠ[𝓝 y] fun z => -t z := by
  have key {a : ℝ} (ha : |a| = 1) (h0 : s y = a • t y) :
      ∀ᶠ z in 𝓝 y, s z ≠ -(a • t z) := by
    have h1 := (hs.add (ht.smul (φ := fun _ => -a) contMDiffAt_const)).continuousAt_norm
    have h2 : ∀ᶠ z in 𝓝 y, ‖s z + -a • t z‖ < 2 := h1.eventually_lt_const (by simp [h0])
    filter_upwards [h2, ht1] with z h3 h4 h5
    rw [h5, neg_smul, ← neg_add, norm_neg, ← two_smul ℝ, norm_smul, norm_smul, h4, Real.norm_eq_abs,
      Real.norm_eq_abs, ha] at h3
    norm_num at h3
  rcases h.self_of_nhds with h0 | h0
  · left
    filter_upwards [h, key (a := 1) (by simp) (by rw [h0, one_smul])] with z h1 h2
    exact h1.resolve_right fun h3 => h2 (by rw [h3, one_smul])
  · right
    filter_upwards [h, key (a := -1) (by simp) (by rw [h0, neg_one_smul])] with z h1 h2
    exact h1.resolve_left fun h3 => h2 (by rw [h3, neg_one_smul, neg_neg])

/-- Sections which agree up to the sign transform connections in the same way. -/
private theorem gaugeTransform_eq (hs : F.IsSmoothAt s y) (ht : F.IsSmoothAt t y)
    (ht1 : ∀ᶠ z in 𝓝 y, ‖t z‖ = 1) (h : ∀ᶠ z in 𝓝 y, s z = t z ∨ s z = -t z) :
    F.gaugeTransform s A y = F.gaugeTransform t A y := by
  refine PiLp.ext fun i => ?_
  rw [gaugeTransform_apply, gaugeTransform_apply]
  rcases eventually_eq_or hs ht ht1 h with h1 | h1
  · rw [h1.self_of_nhds, MetricBundle.deriv_congr_of_eventuallyEq h1]
  · rw [h1.self_of_nhds, MetricBundle.deriv_congr_of_eventuallyEq h1,
      MetricBundle.deriv_neg ht.isDiffAt]
    simp only [inv_neg, neg_mul, mul_neg, neg_neg]

variable [FiniteDimensional ℝ E]

/-- Gauge transformations between two connections are parallel homomorphisms. -/
theorem gaugeTransform_eq_iff {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (h0 : s y ≠ 0) :
    F.gaugeTransform s A y = B y ↔ (F.between hA hB).gradient s y = 0 := by
  rw [gradient_between, PiLp.ext_iff, PiLp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [← sub_eq_zero, gaugeTransform_sub_apply h0, PiLp.zero_apply, mul_eq_zero,
    or_iff_right (inv_ne_zero h0)]

variable [BoundarylessManifold I M] [T2Space M] {X : Type*} [TopologicalSpace X] {f : X → M}
  {u : X → ℍ[ℝ]}

/-- **The transform by a section with two values.** -/
theorem IsConnection.exists_transform (hA : F.IsConnection A) (hf : IsOpenMap f)
    (hfs : Function.Surjective f)
    (hu : ∀ x, ∃ s : M → ℍ[ℝ], (∀ᶠ y in 𝓝 (f x), F.IsSmoothAt s y ∧ ‖s y‖ = 1) ∧
      ∀ᶠ z in 𝓝 x, u z = s (f z)) (h : ∀ x z, f x = f z → u x = u z ∨ u x = -u z) :
    ∃ (B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hB : F.IsConnection B),
      (F.between hA hB).IsParallelAlong f u := by
  choose s hs hus using hu
  choose p hp using hfs
  let B (y : M) := F.gaugeTransform (s (p y)) A y
  have key (x : X) : B =ᶠ[𝓝 (f x)] F.gaugeTransform (s x) A := by
    filter_upwards [hf.image_mem_nhds (hus x).eventually_nhds, (hs x).eventually_nhds]
    rintro _ ⟨z, hz, rfl⟩ h1
    have h2 := hs (p (f z))
    have h3 := hf.image_mem_nhds (hus (p (f z)))
    rw [hp] at h2 h3
    refine gaugeTransform_eq h2.self_of_nhds.1 h1.self_of_nhds.1 (h1.mono fun _ h => h.2) ?_
    filter_upwards [h3, hf.image_mem_nhds hz]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have h4 := h a b hab.symm
    rwa [ha, hb, hab] at h4
  have hB : F.IsConnection B := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩
    · have h1 := (hA.isSmoothAt_gaugeTransform (hs (p y))).1.congr_of_eventuallyEq (key (p y))
      rwa [hp] at h1
    · have h1 := (hA.isSmoothAt_gaugeTransform (hs (p y))).2 i
      rwa [hp] at h1
  refine ⟨B, hB, fun x => ⟨s x, ?_, hus x⟩⟩
  filter_upwards [hs x, key x] with y h1 h2
  exact ⟨h1.1, (gaugeTransform_eq_iff hA hB (norm_ne_zero_iff.1 (by simp [h1.2]))).1 h2.symm⟩

end FurtherProofs.InstantonKnot.QuaternionBundle

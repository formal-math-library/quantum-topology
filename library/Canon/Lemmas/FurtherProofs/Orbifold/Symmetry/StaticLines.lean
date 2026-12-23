/-
Automorphisms of bundles over orbifolds along the lines of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TemporalGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Slices

/-!
# Automorphisms along the lines of a cylinder

On a cylinder in an orbifold an automorphism of a bundle is a path of automorphisms of the bundle
over the slice.  In the gauge in which the image of the reference connection has no component in the
direction of the time, this path is constant.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.apply_eq_of_gaugeTransform`: this constant path.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_eq_conj_zero`: **automorphisms of bundles over
  cylinders** are static up to a gauge transformation.
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- An automorphism up to a gauge transformation. -/
theorem exists_eq_conj {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) :
    ∃ V ∈ F.automorphisms, ∀ x q, U x q = g x * V x q * (g x)⁻¹ := by
  obtain ⟨K, hK, hKg⟩ := F.exists_mem_innerAutomorphisms hg
  exact ⟨K⁻¹ * U, mul_mem (inv_mem (F.innerAutomorphisms_le hK)) hU, fun x q =>
    ((K x).apply_symm_apply _).symm.trans (hKg x _)⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace J N] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {T' : MetricFrame J N n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {c : OpenPartialHomeomorph (ℝ × N) M} {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} {t : ℝ}

/-- The derivative of an automorphism in the direction of the time, at regular points. -/
private theorem hasDerivAt_apply_map
    (hc : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c)
    (hb : F.IsBundleMap F (.refl M) U⁻¹ (fun _ => 1) b) {y : N} (hp : (t, y) ∈ c.source)
    (hy : lift y ∈ (regular : Set (Cover J N))) (q : ℍ[ℝ]) :
    HasDerivAt (fun s => U (c (s, y)) q) (-⁅b (c (t, y)) 0, U (c (t, y)) q⁆) t := by
  -- a section which does not depend on the time
  obtain ⟨O, hO, hyO, -, hi⟩ := exists_injOn_proj hy
  have : Nonempty (Cover J N) := ⟨lift y⟩
  set k := T'.cover.index (lift y)
  let φ (x : N) : ℍ[ℝ] :=
    (F'.cover.turn k (Function.invFunOn proj O x)).symm (F'.cover.turn k (lift y) q)
  have h1 {w : Cover J N} (hw : w ∈ O) :
      φ (proj w) = (F'.cover.turn k w).symm (F'.cover.turn k (lift y) q) := by
    simp only [φ, hi.leftInvOn_invFunOn hw]
  have h2 : φ y = q := (congrArg φ (proj_lift y).symm).trans
    ((h1 hyO).trans ((F'.cover.turn k _).symm_apply_apply q))
  have hφ : F'.IsSmoothAt φ y := by
    refine (contMDiffAt_const (c := F'.cover.turn k (lift y) q)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hyO] with w hw
    exact ((F'.cover.turn k w).symm_apply_eq.1 (h1 hw).symm).symm
  let f : M → ℍ[ℝ] := fun z => φ (c.symm z).2
  have h3 : f ∘ c =ᶠ[𝓝 (t, y)] fun p => φ p.2 := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact congrArg (fun p => φ p.2) (c.left_inv hq)
  have h4 : F'.toMetricBundle.cylinder.IsSmoothAt (fun p => φ p.2) (t, y) := hφ.comp_snd
  have hf : F.IsSmoothAt f (c (t, y)) :=
    (hc.isSmoothAt_comp_iff hp).1 (h4.congr_of_eventuallyEq h3)
  have hf0 : F.deriv 0 f (c (t, y)) = 0 := by
    rw [← hc.deriv_comp hp hf.isDiffAt, MetricBundle.deriv_congr_of_eventuallyEq h3,
      MetricBundle.cylinder_deriv_zero h4.isDiffAt]
    exact deriv_const t (φ y)
  have h5 : F.IsSmoothAt (fun z => U z (f z)) (c (t, y)) :=
    hb.isSmoothAt_comp (x := c (t, y)) trivial hf
  have h6 : f (c (t, y)) = q := h3.self_of_nhds.trans h2
  have h7 : F.deriv 0 (fun z => U z (f z)) (c (t, y)) = -⁅b (c (t, y)) 0, U (c (t, y)) q⁆ := by
    refine (hb.deriv_comp (x := c (t, y)) 0 trivial hf.isDiffAt).trans ?_
    have h8 : ∑ l, (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 l • F.deriv l f (c (t, y)) = 0 := by
      simp [Matrix.one_apply, hf0]
    refine (congrArg₂ (fun v w => (U⁻¹ (c (t, y))).symm v - ⁅_, (U⁻¹ _).symm w⁆) h8 h6).trans ?_
    rw [map_zero, zero_sub]
    rfl
  rw [← h7, ← hc.deriv_comp hp h5.isDiffAt]
  refine (MetricBundle.hasDerivAt_cylinder (p := (t, y))
    ((hc.isDiffAt_comp_iff hp).2 h5.isDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h3] with s hs
  have h8 : f (c (s, y)) = q := hs.trans h2
  exact congrArg (U _) h8.symm

/-- **Automorphisms are static** along a cylinder in the gauge in which the image of the reference
connection has no component in the direction of the time. -/
theorem apply_eq_of_gaugeTransform
    (hc : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c)
    (hb : F.IsBundleMap F (.refl M) U⁻¹ (fun _ => 1) b) {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (hV : V ∈ F.automorphisms) (hUV : ∀ x q, U x q = g x * V x q * (g x)⁻¹) {A : Set ℝ}
    (hA : IsOpen A) (hA' : A.OrdConnected) (hAc : A ×ˢ univ ⊆ c.source)
    (h0 : ∀ t ∈ A, ∀ y, F.gaugeTransform g b (c (t, y)) 0 = 0) {s : ℝ} (hs : s ∈ A) (ht : t ∈ A)
    (y : N) : V (c (s, y)) = V (c (t, y)) := by
  have hi := hc.isCovered
  obtain ⟨a, ha⟩ := slice_mem_automorphisms hi (t := s) (fun y => hAc ⟨hs, trivial⟩) hV
  obtain ⟨a', ha'⟩ := slice_mem_automorphisms hi (t := t) (fun y => hAc ⟨ht, trivial⟩) hV
  refine congrFun (ha.ext_of_regular ha' fun w hw => LinearIsometryEquiv.ext fun q => ?_) y
  have hg0 := ne_zero_of_mem_gaugeGroup hg
  have hVU (x : M) : V x q = (g x)⁻¹ * U x q * g x := by simp [hUV, mul_assoc, hg0 x]
  have h1 (t : ℝ) (ht : t ∈ A) : HasDerivAt (fun s => V (c (s, proj w)) q) 0 t := by
    have hp : (t, proj w) ∈ c.source := hAc ⟨ht, trivial⟩
    have h3 := hasDerivAt_apply_map hc hb hp (lift_mem_regular_iff.2 hw) q
    have h4 := MetricBundle.hasDerivAt_cylinder (p := (t, proj w))
      ((hc.isDiffAt_comp_iff hp).2 (hg.1.isDiffAt _))
    have h5 := h0 t ht (proj w)
    rw [gaugeTransform_apply, mul_assoc, ← mul_add, mul_eq_zero_iff_left (inv_ne_zero (hg0 _)),
      add_comm, ← hc.deriv_comp hp (hg.1.isDiffAt _)] at h5
    rw [eq_neg_of_add_eq_zero_left h5] at h4
    simp only [hVU]
    refine ((((hasFDerivAt_inv' (𝕜 := ℝ) (hg0 _)).comp_hasDerivAt t h4).mul h3).mul
      h4).congr_deriv ?_
    simp only [Function.comp_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      Ring.lie_def, Pi.mul_apply, mul_neg, neg_mul, neg_neg, mul_assoc, mul_inv_cancel₀ (hg0 _),
      mul_one, sub_mul, mul_sub, add_mul]
    abel
  exact hA.is_const_of_deriv_eq_zero hA'.isPreconnected
    (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h1 t ht).deriv)
    hs ht

/-- **Automorphisms of bundles over cylinders** are static up to a gauge transformation. -/
theorem exists_eq_conj_zero {U : ℝ × N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F'.cylinder.automorphisms) :
    ∃ g ∈ F'.cylinder.gaugeGroup, ∀ t y q,
      U (t, y) q = g (t, y) * U (0, y) q * (g (t, y))⁻¹ := by
  obtain ⟨b, hb⟩ := inv_mem hU
  obtain ⟨g, hg, hg1, hg0⟩ := F'.exists_temporalGauge (A := b)
    ⟨MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift (mem_univ x), hb.re_eq_zero⟩
  obtain ⟨V, hV, hUV⟩ := exists_eq_conj hU hg
  refine ⟨g, hg, fun t y q => ?_⟩
  have h1 := apply_eq_of_gaugeTransform (MetricBundle.isIdentification_refl _) hb hg hV hUV
    isOpen_univ ordConnected_univ (subset_univ _) (fun t _ y => hg0 _) (mem_univ t) (mem_univ 0) y
  rw [hUV, hUV (0, y), hg1]
  simpa using congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => g (t, y) * L q * (g (t, y))⁻¹) h1

end FurtherProofs.Orbifold.QuaternionBundle

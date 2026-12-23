/-
The quaternion framing of the 3-sphere is presented by its Heegaard diagram of genus zero.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.SphereChartCombing
import Canon.Lemmas.Kuperberg.SphereFan

/-!
# The presented framing of the 3-sphere

The 3-sphere of unit quaternions, split into the hemispheres `x₀ ≥ 0` and `x₀ ≤ 0`, has a
Heegaard diagram without circles. The quaternion frame `(p i, p j, p k)` is in the position in
which this diagram presents it: in the chart `Kuperberg.equatorChart` the vector field `p ↦ p i`
is the model field `Kuperberg.IsPresentedFraming.modelCombing` on all of `ℝ³`, and the two
hemispheres are spread out by the fans `Kuperberg.sphereFan 1` and `Kuperberg.sphereFan (-1)`,
which leave the points `i` and `-i` of the equator.

* `Kuperberg.isFan_sphereFan`: the fan of a hemisphere.
* `Kuperberg.isPresentedIn_sphere`, `Kuperberg.isPresented_sphere`: the presentation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace Kuperberg

/-- The velocity of the fan of a hemisphere, seen in `ℝ⁴`, is the vertical derivative of
`Kuperberg.sphereFanMap`. -/
theorem quatMul_fanVelocity_sphereFan {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.quatMul (sphereFanMap s v)
        (IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) v) =
      fderiv ℝ (sphereFanMap s) v (EuclideanSpace.single 2 1) := by
  rw [← coe_sphereFan hs, IsPresentedFraming.fanVelocity, ← Manifold.mvfderiv_coe_quatFrame,
    LinearEquiv.apply_symm_apply]
  exact mvfderiv_coe_mfderiv_sphereFan hs v _

/-- The velocity of the fan of a hemisphere in the quaternion frame is continuous. -/
theorem continuous_fanVelocity_sphereFan {s : ℝ} (hs : s ^ 2 = 1) :
    Continuous (IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s)) := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  change Continuous fun v =>
    (Manifold.quatFrame (sphereFan s v)).symm
      (mfderiv (𝓡 3) (𝓡 3) (sphereFan s) v (EuclideanSpace.single 2 1)) i
  simp only [Manifold.quatFrame_symm_apply, mvfderiv_coe_mfderiv_sphereFan hs, coe_sphereFan hs]
  exact (((contDiff_sphereFanMap hs).continuous_fderiv (by simp)).clm_apply
    continuous_const).inner (Manifold.continuous_quatMul.comp
      ((contDiff_sphereFanMap hs).continuous.prodMk continuous_const))

/-- The first vector of the quaternion frame is nowhere the direction of the velocity of the fan
of a hemisphere, times the sign. -/
theorem fanVelocity_sphereFan_lt {s : ℝ} (hs : s ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    s * IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) v 0 <
      ‖IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) v‖ := by
  obtain ⟨δ, hδ, h⟩ := sphereFan_angle hs v
  have hn : 0 < ‖IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) v‖ := by
    rw [IsPresentedFraming.fanVelocity, norm_quatFrame_symm_mfderiv_sphereFan hs]
    exact div_pos two_pos (sphereFanDen_pos hs v)
  exact h.self_of_nhds.trans_lt (mul_lt_of_lt_one_left hn (by linarith))

/-- The fan `Kuperberg.sphereFan s`, for a sign `s`, is a fan of the hemisphere `s x₀ ≤ 0` of
the 3-sphere for the quaternion frame, with the chart `Kuperberg.equatorChart` around the point
`(0, s, 0, 0)`, which is `equatorChart (0, s / 2, 0)`. -/
theorem isFan_sphereFan {s : ℝ} (hs : s ^ 2 = 1)
    (γ : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsPresentedFraming.IsFan (I := 𝓡 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | s * (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ s * (x : EuclideanSpace ℝ (Fin 4)) 0}
      γ s (fun q => equatorChart (!₂[0, s / 2, 0] + q)) (sphereFan s) := by
  refine ⟨(contMDiff_sphereFan hs).continuous.continuousOn, (contMDiff_sphereFan hs).contMDiffOn,
    (sphereFan_injective hs).injOn, fun v _ => bijective_mfderiv_sphereFan hs v,
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_, ?_⟩, fun v _ hv => ?_,
    fun v _ => fanVelocity_sphereFan_lt hs v, fun x hx _ => ?_, fun j => j.elim0⟩
  · rw [image_sphereFan_halfSpace hs, iUnion_of_empty, sdiff_empty]
    ext x
    constructor
    · intro h
      have h' : s * (x : EuclideanSpace ℝ (Fin 4)) 0 < 0 := h
      exact ⟨le_of_lt h', not_le.2 h'⟩
    · intro h
      have h' : ¬0 ≤ s * (x : EuclideanSpace ℝ (Fin 4)) 0 := h.2
      exact not_le.1 h'
  · rintro x ⟨v, hv, rfl⟩
    have h0 := sphereFan_apply_zero_eq_zero hs (show v 2 = 0 from hv)
    exact Or.inl ⟨by simp [h0], by simp [h0]⟩
  · have hv0 : v ≠ 0 := by
      rintro rfl
      norm_num at hv
    exact (equatorChart_add_inversion hs hv0).symm
  · have hn : ‖IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) x‖ ≠ 0 := by
      rw [IsPresentedFraming.fanVelocity, norm_quatFrame_symm_mfderiv_sphereFan hs]
      exact (div_pos two_pos (sphereFanDen_pos hs x)).ne'
    have h0 := sphereFan_apply_zero_eq_zero hs hx
    refine ⟨‖IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) x‖⁻¹ •
        IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) x,
      ((((continuous_fanVelocity_sphereFan hs).norm.continuousAt.inv₀ hn).smul
      (continuous_fanVelocity_sphereFan hs).continuousAt).tendsto.mono_left nhdsWithin_le_nhds),
      ?_, fun c hc hmem hc0 => ?_, fun hS => absurd (by simp [h0]) hS⟩
    · have := fanVelocity_sphereFan_lt hs x
      rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← div_eq_inv_mul,
        div_lt_one (lt_of_le_of_ne (norm_nonneg _) hn.symm)]
      exact this
    · rw [inner_smul_left]
      refine mul_eq_zero_of_right _ ?_
      have h := Manifold.inner_quatMul_quatMul (sphereFanMap s x)
        (IsPresentedFraming.fanVelocity Manifold.quatFrame (sphereFan s) x)
        ((Manifold.quatFrame (sphereFan s x)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)))
      rw [norm_sphereFanMap hs, one_pow, one_mul] at h
      rw [← h, quatMul_fanVelocity_sphereFan hs, ← coe_sphereFan hs,
        ← Manifold.mvfderiv_coe_quatFrame]
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 := hc.mdifferentiableAt (by simp)
      have e := Manifold.fderiv_coe_sphere_comp_apply 3 hd (1 : ℝ)
      rw [hc0] at e
      refine (congrArg (inner ℝ _) ((congrArg _
        ((Manifold.quatFrame (sphereFan s x)).apply_symm_apply _)).trans e.symm)).trans ?_
      have he : ∀ t, (c t : EuclideanSpace ℝ (Fin 4)) 0 = 0 := fun t => by
        have hs0 : s ≠ 0 := fun h => by simp [h] at hs
        exact (mul_eq_zero.1 (le_antisymm (hmem t).1 (hmem t).2)).resolve_left hs0
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hcd : DifferentiableAt ℝ (fun t => (c t : EuclideanSpace ℝ (Fin 4))) 0 :=
        ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞)).comp
          hc).contDiff.differentiable (by simp) 0
      have hz : fderiv ℝ (fun t => (c t : EuclideanSpace ℝ (Fin 4))) 0 1 0 = 0 := by
        have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp 0 hcd.hasFDerivAt
        have h3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) ∘
            fun t => (c t : EuclideanSpace ℝ (Fin 4))) = fun _ => (0 : ℝ) := funext he
        rw [h3] at h2
        exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h2.unique (hasFDerivAt_const (0 : ℝ) 0))
      rw [fderiv_sphereFanMap_single_two hs, PiLp.inner_apply, Fin.sum_univ_four]
      simp [show x 2 = 0 from hx]
      rw [fderiv_apply_one_eq_deriv] at hz
      exact Or.inl hz

/-- The quaternion frame of the 3-sphere of unit quaternions is presented by the Heegaard
diagram of genus zero on the hemispheres `x₀ ≥ 0` (lower) and `x₀ ≤ 0` (upper), with the chart
`Kuperberg.equatorChart` around the singularity of index `2`. -/
theorem isPresentedIn_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsPresentedFraming.IsPresentedIn (Manifold.sphereOrientation 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β equatorChart := by
  have hlow : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0} := by
    ext x
    simp [EuclideanSpace.inner_single_right]
  have hup : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      inner ℝ (x : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1) ≤ 0} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} := by
    ext x
    simp [EuclideanSpace.inner_single_right]
  refine ⟨contMDiff_equatorChart, equatorChart_injective, equatorChart_preserves,
    fun v => ⟨equatorChart_mem_lower_iff v, equatorChart_mem_upper_iff v⟩,
    fun v _ i => i.elim0,
    fun v _ => ⟨1, one_pos, by rw [one_smul]; exact quatFrame_equatorChart_single_zero v⟩,
    ⟨sphereFan 1, ?_⟩, ⟨sphereFan (-1), ?_⟩⟩
  · have h := isFan_sphereFan (s := 1) (by norm_num) β
    simp only [one_mul] at h
    rw [hlow, hup]
    exact h
  · have h := isFan_sphereFan (s := -1) (by norm_num) α
    have e1 : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        -1 * (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (x : EuclideanSpace ℝ (Fin 4)) 0} := by
      ext x
      simp
    have e2 : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ -1 * (x : EuclideanSpace ℝ (Fin 4)) 0} =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0} := by
      ext x
      simp
    have e3 : (-1 : ℝ) / 2 = -(1 / 2) := by norm_num
    rw [e1, e2, e3] at h
    rw [hlow, hup]
    exact h

/-- The quaternion frame of the 3-sphere of unit quaternions is presented by the Heegaard
diagram of genus zero on the hemispheres `x₀ ≥ 0` (lower) and `x₀ ≤ 0` (upper). -/
theorem isPresented_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Integrals.IsFramedValue.IsPresented (Manifold.sphereOrientation 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β :=
  ⟨equatorChart, isPresentedIn_sphere α β⟩

end Kuperberg

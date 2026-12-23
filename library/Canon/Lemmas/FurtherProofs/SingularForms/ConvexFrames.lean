/-
Smooth frames of a connection over convex open sets.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Frames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BundleIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrame

/-!
# Smooth frames over convex sets

A connection on an open dense part of a convex open set has a frame in which its potential extends
smoothly to the whole set, if it has such frames near each point and these differ by smooth
functions: the bundle given by these functions is trivial.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFrameChange`: the potential in another frame.
* `FurtherProofs.InstantonKnot.exists_contDiffOn_potential`: potentials near each point.
* `FurtherProofs.InstantonKnot.exists_frame_of_convex`: one frame for the whole set.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold InstantonWeb
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The imaginary quaternions of derivations depend linearly on these. -/
private def innerPartLinear : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun L => innerPart L
    map_add' := fun _ _ => Quaternion.ext _ _ (add_zero 0).symm (add_div _ _ _) (add_div _ _ _)
      (add_div _ _ _)
    map_smul' := fun c _ => Quaternion.ext _ _ (mul_zero c).symm (mul_div_assoc _ _ _)
      (mul_div_assoc _ _ _) (mul_div_assoc _ _ _) }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_toClm {φ : E → automorphisms} {z : E}
    (h : ∀ q, ContDiffAt ℝ ∞ (fun w => (φ w).1 q) z) : ContDiffAt ℝ ∞ (fun w => toClm (φ w)) z :=
  (contMDiffAt_toClm fun q => (h q).contMDiffAt).contDiffAt

/-- **The potential in another frame** is smooth. -/
theorem exists_isFrameChange (φ : E → automorphisms) (a : E → E →L[ℝ] ℍ[ℝ]) :
    ∃ β : E → E →L[ℝ] ℍ[ℝ], (∀ z v, (β z v).re = 0) ∧
      ∀ z, ContDiffAt ℝ ∞ a z → (∀ q, ContDiffAt ℝ ∞ (fun w => (φ w).1 q) z) →
        ContDiffAt ℝ ∞ β z ∧ IsFrameChange (I := 𝓘(ℝ, E)) z (β z) (a z) φ := by
  let Φ (z : E) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := toClm (φ z)
  let C := ContinuousLinearMap.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ]
  let K : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  let T (z : E) : E →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    C (toClm (φ z)⁻¹) ∘L (fderiv ℝ Φ z + C.flip (Φ z) ∘L K ∘L a z)
  refine ⟨fun z => innerPartLinear ∘L T z, fun z v => rfl, fun z ha hφ => ⟨?_, ?_⟩⟩
  · have h1 : ContDiffAt ℝ ∞ Φ z := contDiffAt_toClm hφ
    have h2 : ContDiffAt ℝ ∞ (fun w => toClm (φ w)⁻¹) z :=
      contDiffAt_toClm fun q => (contMDiffAt_inv_apply (fun q => (hφ q).contMDiffAt) q).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun w => C (toClm (φ w)⁻¹)) z := contDiffAt_const.clm_apply h2
    have h4 : ContDiffAt ℝ ∞ (fun w => C.flip (Φ w)) z := contDiffAt_const.clm_apply h1
    exact contDiffAt_const.clm_comp (h3.clm_comp ((h1.fderiv_right (by simp)).add
      (h4.clm_comp (contDiffAt_const.clm_comp ha))))
  · have h1 : DifferentiableAt ℝ Φ z := (contDiffAt_toClm hφ).differentiableAt (by simp)
    have h2 (q : ℍ[ℝ]) : HasFDerivAt (fun w => (φ w).1 q) ((fderiv ℝ Φ z).flip q) z :=
      ((ContinuousLinearMap.apply ℝ ℍ[ℝ] q).hasFDerivAt).comp z h1.hasFDerivAt
    refine ⟨fun q => (hφ q).contMDiffAt, fun q X => ?_⟩
    have h3 (p q : ℍ[ℝ]) : fderiv ℝ Φ z X (p * q) =
        fderiv ℝ Φ z X p * (φ z).1 q + (φ z).1 p * fderiv ℝ Φ z X q := by
      have h4 := (h2 (p * q)).unique (((h2 p).mul' (h2 q)).congr_of_eventuallyEq
        (.of_forall fun w => (φ w).2 p q))
      have h5 := congrArg (fun L : E →L[ℝ] ℍ[ℝ] => L X) h4
      refine h5.trans ((add_comm _ _).trans ?_)
      rfl
    have h5 (q : ℍ[ℝ]) : (φ z).1 (T z X q) = fderiv ℝ Φ z X q + ⁅a z X, (φ z).1 q⁆ :=
      (φ z).1.apply_symm_apply _
    have h6 (p q : ℍ[ℝ]) : T z X (p * q) = T z X p * q + p * T z X q := by
      refine (φ z).1.injective ?_
      rw [map_add, (φ z).2, (φ z).2, h5, h5, h5, h3, (φ z).2, Ring.lie_def, Ring.lie_def,
        Ring.lie_def]
      noncomm_ring
    have h7 := h5 q
    rw [show T z X q = ⁅innerPartLinear (T z X), q⁆ from
      eq_lie_innerPart (D := (T z X : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) h6 q] at h7
    refine Eq.trans ?_ (eq_sub_of_add_eq h7.symm)
    rw [mfderiv_eq_fderiv, (h2 q).fderiv]
    rfl

variable {α : E → E →L[ℝ] ℍ[ℝ]} {D U : Set E} {r : E → automorphisms} {x : E}

omit [NormedSpace ℝ E] in
/-- Continuous families of automorphisms agree at a point if they do so at points near to it. -/
private theorem eq_of_frequently {g g' : E → automorphisms}
    (hg : ∀ q, ContinuousAt (fun w => (g w).1 q) x)
    (hg' : ∀ q, ContinuousAt (fun w => (g' w).1 q) x) (h : ∃ᶠ w in 𝓝 x, g w = g' w) : g x = g' x :=
  Subtype.ext (LinearIsometryEquiv.ext fun q => tendsto_nhds_unique_of_frequently_eq (hg q) (hg' q)
    (h.mono fun w hw => by rw [hw]))

/-- The potential in a frame is unique. -/
theorem IsFrameChange.unique {β β' a : E →L[ℝ] ℍ[ℝ]}
    (h : IsFrameChange (I := 𝓘(ℝ, E)) x β a r) (h' : IsFrameChange (I := 𝓘(ℝ, E)) x β' a r)
    (hβ : ∀ v, (β v).re = 0) (hβ' : ∀ v, (β' v).re = 0) : β = β' := by
  refine ContinuousLinearMap.ext fun v => sub_eq_zero.1
    (QuaternionBundle.eq_zero_of_forall_lie (by simp [hβ, hβ']) fun q => ?_)
  have h1 : ⁅β v, q⁆ = ⁅β' v, q⁆ := (r x).1.injective (sub_left_injective
    ((h.mfderiv_apply q v).symm.trans (h'.mfderiv_apply q v)))
  rw [Ring.lie_def, Ring.lie_def] at h1
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h1, sub_self]

/-- **Smooth potentials near each point** are parts of one potential. -/
theorem exists_contDiffOn_potential (hD : Dense D)
    (h : ∀ x ∈ U, ∃ β : E → E →L[ℝ] ℍ[ℝ], ∀ᶠ z in 𝓝 x,
      ContDiffAt ℝ ∞ β z ∧ (∀ v, (β z v).re = 0) ∧
        (z ∈ D → IsFrameChange (I := 𝓘(ℝ, E)) z (β z) (α z) r)) (hU : IsOpen U) :
    ∃ b : E → E →L[ℝ] ℍ[ℝ], ContDiffOn ℝ ∞ b U ∧ (∀ z ∈ U, ∀ v, (b z v).re = 0) ∧
      ∀ z ∈ U ∩ D, IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r := by
  choose! β hβ using h
  refine ⟨fun z => β z z, fun z hz => ContDiffAt.contDiffWithinAt ?_,
    fun z hz => (hβ z hz).self_of_nhds.2.1, fun z hz => (hβ z hz.1).self_of_nhds.2.2 hz.2⟩
  refine (hβ z hz).self_of_nhds.1.congr_of_eventuallyEq ?_
  filter_upwards [(hβ z hz).eventually_nhds, hU.mem_nhds hz] with w hw hwU
  refine tendsto_nhds_unique_of_frequently_eq (hβ w hwU).self_of_nhds.1.continuousAt
    hw.self_of_nhds.1.continuousAt (((mem_closure_iff_frequently.1 (hD w)).and_eventually
      ((hβ w hwU).and hw)).mono ?_)
  rintro y ⟨hy, h1, h2⟩
  exact (h1.2.2 hy).unique (h2.2.2 hy) h1.2.1 h2.2.1

/-- **One frame over a convex set.** -/
theorem exists_frame_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : E → E →L[ℝ] ℍ[ℝ]} {D U : Set E} (hD : IsOpen D) (hD' : Dense D)
    (hU : IsOpen U) (hc : Convex ℝ U)
    (h : ∀ x ∈ U, ∃ r, IsSmoothFrame (I := 𝓘(ℝ, E)) α D r x)
    (h' : ∀ x ∈ U, ∀ r s, IsSmoothFrame (I := 𝓘(ℝ, E)) α D r x →
      IsSmoothFrame (I := 𝓘(ℝ, E)) α D s x → HasSmoothChange 𝓘(ℝ, E) D r s x) :
    ∃ (r : E → automorphisms) (b : E → E →L[ℝ] ℍ[ℝ]), ContDiffOn ℝ ∞ b U ∧
      (∀ z ∈ U, ∀ v, (b z v).re = 0) ∧
        ∀ z ∈ U ∩ D, IsFrameChange (I := 𝓘(ℝ, E)) z (b z) (α z) r := by
  choose! r hr using h
  let O (a : U) : Set E := {z | IsSmoothFrame (I := 𝓘(ℝ, E)) α D (r a) z}
  have hO (a : U) : IsOpen (O a) := isOpen_iff_mem_nhds.2 fun z ⟨e, b, hz⟩ => by
    filter_upwards [hz.eventually_nhds] with w hw using ⟨e, b, hw⟩
  -- the changes of frames
  have hG1 (a b : U) (z : E) (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) :
      ∃ G : E → automorphisms, ∀ᶠ w in 𝓝 z, (∀ q, ContDiffAt ℝ ∞ (fun y => (G y).1 q) w) ∧
        (w ∈ D → r a w = r b w * G w) := by
    obtain ⟨G, hG⟩ := h' z hz _ _ hb ha
    exact ⟨G, hG.mono fun w hw => ⟨fun q => (hw.1 q).contDiffAt, hw.2⟩⟩
  choose! G hG using hG1
  let g (a b : U) (z : E) : automorphisms := G a b z z
  have hgG {a b : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) :
      g a b =ᶠ[𝓝 z] G a b z := by
    filter_upwards [(hG a b z hz ha hb).eventually_nhds, hU.mem_nhds hz, (hO a).mem_nhds ha,
      (hO b).mem_nhds hb] with w hw h1 h2 h3
    have hw' := hG a b w h1 h2 h3
    refine eq_of_frequently (g := G a b w) (fun q => (hw'.self_of_nhds.1 q).continuousAt)
      (fun q => (hw.self_of_nhds.1 q).continuousAt)
      (((mem_closure_iff_frequently.1 (hD' w)).and_eventually (hw'.and hw)).mono ?_)
    rintro y ⟨hy, h4, h5⟩
    exact mul_left_cancel ((h4.2 hy).symm.trans (h5.2 hy))
  have hgs {a b : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) (q : ℍ[ℝ]) :
      ContDiffAt ℝ ∞ (fun y => (g a b y).1 q) z :=
    ((hG a b z hz ha hb).self_of_nhds.1 q).congr_of_eventuallyEq
      ((hgG hz ha hb).mono fun w hw => congrArg (fun k : automorphisms => k.1 q) hw)
  have hgD {a b : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) (hzD : z ∈ D) :
      r a z = r b z * g a b z := (hG a b z hz ha hb).self_of_nhds.2 hzD
  have hgg {a b c : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) (hc : z ∈ O c) :
      g b c z * g a b z = g a c z := by
    have h1 : ∀ᶠ w in 𝓝 z, w ∈ U ∧ w ∈ O a ∧ w ∈ O b ∧ w ∈ O c := by
      filter_upwards [hU.mem_nhds hz, (hO a).mem_nhds ha, (hO b).mem_nhds hb, (hO c).mem_nhds hc]
        with w h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    refine eq_of_frequently (g := fun w => g b c w * g a b w) (fun q => ?_)
      (fun q => (hgs hz ha hc q).continuousAt)
      (((mem_closure_iff_frequently.1 (hD' z)).and_eventually h1).mono ?_)
    · exact (contMDiffAt_apply_apply (fun q => (hgs hz hb hc q).contMDiffAt)
        (hgs hz ha hb q).contMDiffAt).continuousAt
    · rintro w ⟨hw, h1, h2, h3, h4⟩
      refine mul_left_cancel (a := r c w) ?_
      rw [← mul_assoc, ← hgD h1 h3 h4 hw, ← hgD h1 h2 h3 hw, ← hgD h1 h2 h4 hw]
  have hH : IsRotationCocycle U O fun a b z => imTurn (toClm (g a b z)) :=
    { isOpen := hO
      subset_iUnion := fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hr z hz⟩
      isRotation := fun a b z _ _ _ => isRotation_imTurn (g a b z).2
      mul_eq := fun a b c z hz ha hb hc => by
        rw [← hgg hz ha hb hc]
        exact (imTurn_trans (g a b z).2).symm
      contDiffAt := fun a b z hz ha hb =>
        contDiff_imTurn.contDiffAt.comp z (contDiffAt_toClm (hgs hz ha hb)) }
  obtain ⟨f, hf⟩ := hH.exists_frames hU hc
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  let φ (a : U) (z : E) : automorphisms := ⟨quaternionTurn (f a z), quaternionTurn_mul _⟩
  have hφ {a : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (q : ℍ[ℝ]) :
      ContDiffAt ℝ ∞ (fun w => (φ a w).1 q) z := by
    refine ((hΛ.contDiffAt.comp z (hf a z hz ha).1).clm_apply
      (contDiffAt_const (c := q))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz, (hO a).mem_nhds ha] with w h1 h2
    exact (hΛ' _ (hf a w h1 h2).2.1 q).symm
  have hφg {a b : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hb : z ∈ O b) :
      φ b z = g a b z * φ a z := by
    refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
    show quaternionTurn (f b z) q = (g a b z).1 (quaternionTurn (f a z) q)
    rw [(hf a z hz ha).2.2 b hb]
    exact (quaternionTurn_mul_apply (isRotation_imTurn (g a b z).2) (hf a z hz ha).2.1 q).trans
      (quaternionTurn_imTurn (g a b z).2 _)
  classical
  let R (z : E) : automorphisms := if hz : z ∈ U then r z z * φ ⟨z, hz⟩ z else 1
  have hR {a : U} {z : E} (hz : z ∈ U) (ha : z ∈ O a) (hzD : z ∈ D) : R z = r a z * φ a z := by
    have h1 : z ∈ O ⟨z, hz⟩ := hr z hz
    simp only [R, dif_pos hz]
    rw [hφg hz h1 ha, ← mul_assoc, ← hgD hz h1 ha hzD]
  refine ⟨R, exists_contDiffOn_potential hD' (fun x hx => ?_) hU⟩
  obtain ⟨e, b, h1⟩ := hr x hx
  obtain ⟨β, hβ, hβ'⟩ := exists_isFrameChange (φ ⟨x, hx⟩) fun z => b (e z) ∘L fderiv ℝ e z
  refine ⟨β, ?_⟩
  filter_upwards [h1.eventually_nhds, hU.mem_nhds hx, (hO ⟨x, hx⟩).mem_nhds (hr x hx)]
    with z h2 h3 h4
  obtain ⟨h5, h6, h7⟩ := h2.self_of_nhds
  rw [mfderiv_eq_fderiv] at h7
  obtain ⟨h8, h9⟩ := hβ' z ((h6.comp z h5.contDiffAt).clm_comp
    (h5.contDiffAt.fderiv_right (by simp))) (hφ h3 h4)
  refine ⟨h8, hβ z, fun hzD => IsFrameChange.congr ((h7 hzD).mul h9) ?_⟩
  filter_upwards [hU.mem_nhds h3, (hO ⟨x, hx⟩).mem_nhds h4, hD.mem_nhds hzD] with w h10 h11 h12
    using hR h10 h11 h12

end FurtherProofs.InstantonKnot

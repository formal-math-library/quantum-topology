/-
Frames in which a connection extends smoothly are unique up to smooth functions.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.TotalEquation
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrame

/-!
# Changes of smooth frames

Let a connection be given on an open dense part `D` of a manifold.  Two frames in which it extends
smoothly over a point differ by a smooth function: at the points of `D` this is clear, and near a
submanifold of codimension two the change of frames solves a total differential equation.

## Main results

* `FurtherProofs.InstantonKnot.IsSmoothFrame.hasSmoothChange`: smooth changes on `D`.
* `FurtherProofs.InstantonKnot.IsSmoothFrame.hasSmoothChange_of_codimension_two`: smooth changes
  near a submanifold of codimension two.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Equation

open Gauge.RemovableSingularity

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The derivative of a change of frames from the potential `b` to the potential `a`. -/
private def changeDeriv (b a : V →L[ℝ] 𝔸) (T : 𝔸 →L[ℝ] 𝔸) : V →L[ℝ] 𝔸 →L[ℝ] 𝔸 :=
  (ContinuousLinearMap.compL ℝ 𝔸 𝔸 𝔸 T).comp
      ((ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip).comp b) -
    ((ContinuousLinearMap.compL ℝ 𝔸 𝔸 𝔸).flip T).comp
      ((ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip).comp a)

private theorem changeDeriv_apply (b a : V →L[ℝ] 𝔸) (T : 𝔸 →L[ℝ] 𝔸) (v : V) (q : 𝔸) :
    changeDeriv b a T v q = T ⁅b v, q⁆ - ⁅a v, T q⁆ := by
  simp [changeDeriv, Ring.lie_def]

private theorem contDiffOn_changeDeriv {U : Set V} {b a : V → V →L[ℝ] 𝔸}
    (hb : ContDiffOn ℝ ∞ b U) (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (fun p : V × (𝔸 →L[ℝ] 𝔸) => changeDeriv (b p.1) (a p.1) p.2) (U ×ˢ univ) := by
  have h (L : (𝔸 →L[ℝ] 𝔸) →L[ℝ] (𝔸 →L[ℝ] 𝔸) →L[ℝ] 𝔸 →L[ℝ] 𝔸) {c : V → V →L[ℝ] 𝔸}
      (hc : ContDiffOn ℝ ∞ c U) : ContDiffOn ℝ ∞ (fun p : V × (𝔸 →L[ℝ] 𝔸) => (L p.2).comp
        ((ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip).comp (c p.1)))
          (U ×ˢ univ) :=
    (L.contDiff.comp contDiff_snd).contDiffOn.clm_comp
      (contDiffOn_const.clm_comp (hc.comp contDiff_fst.contDiffOn fun p hp => hp.1))
  exact (h _ hb).sub (h _ ha)

private theorem norm_changeDeriv_le {b a : V →L[ℝ] 𝔸} {B A : ℝ} (hb : ‖b‖ ≤ B) (ha : ‖a‖ ≤ A)
    {T : 𝔸 →L[ℝ] 𝔸} (hT : ‖T‖ ≤ 1) : ‖changeDeriv b a T‖ ≤ 2 * B + 2 * A := by
  have h0 := (norm_nonneg b).trans hb
  have h0' := (norm_nonneg a).trans ha
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have h1 (p q : 𝔸) : ‖⁅p, q⁆‖ ≤ 2 * (‖p‖ * ‖q‖) := by
    rw [Ring.lie_def, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _)
      ((norm_mul_le _ _).trans_eq (mul_comm _ _)))
  have h2 (q : 𝔸) : ‖T q‖ ≤ ‖q‖ := (T.le_of_opNorm_le hT q).trans_eq (one_mul _)
  rw [changeDeriv_apply]
  have h3 : ‖T ⁅b v, q⁆‖ ≤ 2 * (B * ‖v‖ * ‖q‖) := (h2 _).trans ((h1 _ _).trans (by
    gcongr
    exact b.le_of_opNorm_le hb v))
  have h4 : ‖⁅a v, T q⁆‖ ≤ 2 * (A * ‖v‖ * ‖q‖) := (h1 _ _).trans (by
    gcongr
    exacts [a.le_of_opNorm_le ha v, h2 q])
  linarith [norm_sub_le (T ⁅b v, q⁆) ⁅a v, T q⁆]

/-- Bounded changes of frames extend smoothly. -/
private theorem exists_contDiffOn_change [CompleteSpace 𝔸] {ℓ : Submodule ℝ V} {U : Set V}
    (hℓ : ∀ x : V, ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤) (hcl : IsClosed (ℓ : Set V)) (hU : IsOpen U)
    (hconv : Convex ℝ U) {b a : V → V →L[ℝ] 𝔸} (hb : ContDiffOn ℝ ∞ b U) (ha : ContDiffOn ℝ ∞ a U)
    {B A : ℝ} (hbB : ∀ x ∈ U, ‖b x‖ ≤ B) (haA : ∀ x ∈ U, ‖a x‖ ≤ A) {f : V → 𝔸 →L[ℝ] 𝔸}
    (hf : ∀ x ∈ U \ (ℓ : Set V), HasFDerivAt f (changeDeriv (b x) (a x) (f x)) x)
    (h1 : ∀ x ∈ U \ (ℓ : Set V), ‖f x‖ ≤ 1) :
    ∃ g : V → 𝔸 →L[ℝ] 𝔸, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U \ (ℓ : Set V)) := by
  have h5 (x) (hx : x ∈ U \ (ℓ : Set V)) : ‖changeDeriv (b x) (a x) (f x)‖ ≤ 2 * B + 2 * A :=
    norm_changeDeriv_le (hbB x hx.1) (haA x hx.1) (h1 x hx)
  exact exists_contDiffOn_of_hasFDerivAt hℓ hcl hU hconv (contDiffOn_changeDeriv hb ha) hf h5

end Equation

private theorem IsFrameChange.hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b a : V →L[ℝ] ℍ[ℝ]} {r : V → automorphisms} {v : V}
    (h : IsFrameChange (I := 𝓘(ℝ, V)) v b a r) :
    HasFDerivAt (fun v => toClm (r v)) (changeDeriv b a (toClm (r v))) v := by
  have h1 := ((contMDiffAt_toClm h.contMDiffAt).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun q => ?_)
  have h2 := (h1.clm_apply (hasFDerivAt_const q v)).fderiv
  have h3 := h.mfderiv_apply q w
  rw [mfderiv_eq_fderiv] at h3
  have h4 := congrArg (fun L : V →L[ℝ] ℍ[ℝ] => L w) h2
  refine Eq.trans ?_ ((h4.symm.trans h3).trans (changeDeriv_apply b a (toClm (r v)) w q).symm)
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]} {D : Set M} {r s : M → automorphisms} {y : M}

/-- The pull-back of a smooth frame along a smooth map from a vector space. -/
private theorem IsSmoothFrame.exists_potential (hr : IsSmoothFrame α D r y) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : V → M} {v₀ : V} (hv : φ v₀ = y)
    (hφ : ∀ᶠ v in 𝓝 v₀, ContMDiffAt 𝓘(ℝ, V) I ∞ φ v) :
    ∃ b : V → V →L[ℝ] ℍ[ℝ], ∀ᶠ v in 𝓝 v₀, ContDiffAt ℝ ∞ b v ∧ (φ v ∈ D →
      IsFrameChange (I := 𝓘(ℝ, V)) v (b v) ((α (φ v)).comp (mfderiv 𝓘(ℝ, V) I φ v))
        fun v => r (φ v)) := by
  subst hv
  obtain ⟨e, b, h⟩ := hr
  refine ⟨fun v => (b (e (φ v))).comp (fderiv ℝ (fun v => e (φ v)) v), ?_⟩
  filter_upwards [hφ, hφ.self_of_nhds.continuousAt.eventually h] with v hv h
  have h1 : ContDiffAt ℝ ∞ (fun v => e (φ v)) v := (h.1.comp v hv).contDiffAt
  refine ⟨(h.2.1.comp v h1).clm_comp (h1.fderiv_right (m := ∞) (by simp)), fun hD => ?_⟩
  have h2 := (h.2.2 hD).comp hv
  have h3 := mfderiv_comp v (h.1.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))
  exact (congrArg (fun L : V →L[ℝ] E => IsFrameChange (I := 𝓘(ℝ, V)) v ((b (e (φ v))).comp L)
    ((α (φ v)).comp (mfderiv 𝓘(ℝ, V) I φ v)) fun v => r (φ v))
      (mfderiv_eq_fderiv.symm.trans h3)).mpr h2

/-- Smooth frames are unique at the points where the connection is given, up to smooth functions. -/
theorem IsSmoothFrame.hasSmoothChange (hD : IsOpen D) (hy : y ∈ D) (hr : IsSmoothFrame α D r y)
    (hs : IsSmoothFrame α D s y) : HasSmoothChange I D r s y := by
  obtain ⟨_, _, hr⟩ := hr
  obtain ⟨_, _, hs⟩ := hs
  refine ⟨fun z => (r z)⁻¹ * s z, ?_⟩
  filter_upwards [hr, hs, hD.mem_nhds hy] with z h1 h2 hz
  exact ⟨((h1.2.2 hz).inv.mul (h2.2.2 hz)).contMDiffAt, fun _ => (mul_inv_cancel_left _ _).symm⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {e : OpenPartialHomeomorph M (X × ℂ)}

/-- **Smooth frames are unique** near a submanifold of codimension two, up to smooth functions, if
they are so near the points off it. -/
theorem IsSmoothFrame.hasSmoothChange_of_codimension_two
    (he : ContMDiffOn I 𝓘(ℝ, X × ℂ) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ e.symm e.target) (hy : y ∈ e.source) (hDo : IsOpen D)
    (hD : Dense D) (hDe : ∀ z ∈ e.source, z ∈ D → (e z).2 ≠ 0) (hr : IsSmoothFrame α D r y)
    (hs : IsSmoothFrame α D s y)
    (h : ∀ z ∈ e.source, (e z).2 ≠ 0 → HasSmoothChange I D r s z) : HasSmoothChange I D r s y := by
  have hy' := e.map_source hy
  have hφ : ∀ᶠ v in 𝓝 (e y), ContMDiffAt 𝓘(ℝ, X × ℂ) I ∞ e.symm v := by
    filter_upwards [e.open_target.mem_nhds hy'] with v hv
    exact he'.contMDiffAt (e.open_target.mem_nhds hv)
  obtain ⟨b₁, h₁⟩ := hr.exists_potential (e.left_inv hy) hφ
  obtain ⟨b₂, h₂⟩ := hs.exists_potential (e.left_inv hy) hφ
  have hb₁ := h₁.self_of_nhds.1.continuousAt.norm.eventually_lt_const (lt_add_one _)
  have hb₂ := h₂.self_of_nhds.1.continuousAt.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.open_target.eventually_mem hy').and ((h₁.and h₂).and (hb₁.and hb₂)))
  set U := Metric.ball (e y) ε
  set ℓ : Submodule ℝ (X × ℂ) := LinearMap.ker (LinearMap.snd ℝ X ℂ)
  have hℓ (x : X × ℂ) : ℓ ⊔ Submodule.span ℝ {x} ≠ ⊤ := fun h1 => by
    have h2 := finrank_le_one (R := ℝ) x.2 fun w => by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h1.ge (Submodule.mem_top (x := (0, w))))
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have ha : a.2 = 0 := ha
      exact ⟨t, by simpa [ha] using congrArg Prod.snd hab⟩
    rw [Complex.finrank_real_complex] at h2
    omega
  -- the change of frames in coordinates
  set K : X × ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun v => toClm ((r (e.symm v))⁻¹ * s (e.symm v))
  have hK (v) (hv : v ∈ U) (hvD : e.symm v ∈ D) :
      HasFDerivAt K (changeDeriv (b₂ v) (b₁ v) (K v)) v :=
    (((hball v hv).2.1.1.2 hvD).inv.mul ((hball v hv).2.1.2.2 hvD)).hasFDerivAt
  -- it extends over the points off the subspace
  set F : X × ℂ → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := extendFrom (e.symm ⁻¹' D) K
  have hF (v) (hv : v ∈ U \ (ℓ : Set (X × ℂ))) :
      HasFDerivAt F (changeDeriv (b₂ v) (b₁ v) (F v)) v ∧ ‖F v‖ ≤ 1 ∧
        (e.symm v ∈ D → F v = K v) := by
    have hvt := (hball v hv.1).1
    obtain ⟨g, hg⟩ := h _ (e.map_target hvt) (by rw [e.right_inv hvt]; exact hv.2)
    have hφv := (he'.contMDiffAt (e.open_target.mem_nhds hvt)).continuousAt
    have h1 : ∀ᶠ w in 𝓝 v, ContDiffAt ℝ ∞ (fun w => toClm (g (e.symm w))) w ∧
        (e.symm w ∈ D → K w = toClm (g (e.symm w))) := by
      filter_upwards [hφv.eventually hg, e.open_target.mem_nhds hvt] with w hw hwt
      refine ⟨((contMDiffAt_toClm hw.1).comp w (he'.contMDiffAt
        (e.open_target.mem_nhds hwt))).contDiffAt, fun hwD => ?_⟩
      simp only [K, hw.2 hwD, inv_mul_cancel_left]
    have hdense (w) (hw : w ∈ e.target) : ∃ᶠ u in 𝓝 w, e.symm u ∈ D := by
      have h2 := e.map_target hw
      rw [← e.right_inv hw, ← e.map_nhds_eq h2, frequently_map]
      refine ((mem_closure_iff_frequently.1 (hD _)).and_eventually
        (e.open_source.mem_nhds h2)).mono fun z hz => ?_
      rw [e.left_inv hz.2]
      exact hz.1
    have h2 : F =ᶠ[𝓝 v] fun w => toClm (g (e.symm w)) := by
      filter_upwards [h1.eventually_nhds, e.open_target.mem_nhds hvt] with w hw hwt
      refine extendFrom_eq (mem_closure_iff_frequently.2 (hdense w hwt)) ?_
      refine (hw.self_of_nhds.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds hw, self_mem_nhdsWithin] with u hu huD
      exact (hu.2 huD).symm
    have h3 := h2.self_of_nhds
    refine ⟨?_, h3 ▸ ?_, fun hvD => h3.trans (h1.self_of_nhds.2 hvD).symm⟩
    · have h4 := h1.self_of_nhds.1
      have h5 : ContinuousAt (fun w => changeDeriv (b₂ w) (b₁ w) (toClm (g (e.symm w)))) v :=
        ContinuousAt.comp (f := fun w => (w, toClm (g (e.symm w))))
          (((contDiffOn_changeDeriv (fun w hw => (hball w hw).2.1.2.1.contDiffWithinAt)
            fun w hw => (hball w hw).2.1.1.1.contDiffWithinAt).continuousOn).continuousAt
              ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hv.1, mem_univ _⟩))
                (continuousAt_id.prodMk h4.continuousAt)
      have h6 := tendsto_nhds_unique_of_frequently_eq
        (h4.fderiv_right (m := 0) (by simp)).continuousAt h5 (((hdense v hvt).and_eventually
          (h1.eventually_nhds.and (Metric.isOpen_ball.mem_nhds hv.1))).mono fun w hw => ?_)
      · exact h3 ▸ ((h4.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
          h6).congr_of_eventuallyEq h2
      · obtain ⟨hwD, hw, hwU⟩ := hw
        have h7 : K =ᶠ[𝓝 w] fun w => toClm (g (e.symm w)) := by
          filter_upwards [hw, (he'.contMDiffAt (e.open_target.mem_nhds
            (hball w hwU).1)).continuousAt.eventually (hDo.mem_nhds hwD)] with u hu huD
          exact hu.2 huD
        rw [← h7.fderiv_eq, (hK w hwU hwD).fderiv, h7.self_of_nhds]
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp
  obtain ⟨G, hG, hGF⟩ := exists_contDiffOn_change (ℓ := ℓ) (f := F) hℓ
    (isClosed_singleton.preimage continuous_snd) Metric.isOpen_ball (convex_ball _ _)
    (fun v hv => (hball v hv).2.1.2.1.contDiffWithinAt)
    (fun v hv => (hball v hv).2.1.1.1.contDiffWithinAt) (fun v hv => (hball v hv).2.2.2.le)
    (fun v hv => (hball v hv).2.2.1.le) (fun v hv => (hF v hv).1) fun v hv => (hF v hv).2.1
  refine hasSmoothChange_of_toClm hD (G := fun z => G (e z)) ?_
  filter_upwards [e.open_source.mem_nhds hy, (e.continuousAt hy).eventually
    (Metric.ball_mem_nhds _ hε)] with z hz hzU
  refine ⟨(hG.contDiffAt (Metric.isOpen_ball.mem_nhds hzU)).contMDiffAt.comp z
    (he.contMDiffAt (e.open_source.mem_nhds hz)), fun hzD => ?_⟩
  have h3 : e z ∈ U \ (ℓ : Set (X × ℂ)) := ⟨hzU, hDe z hz hzD⟩
  rw [hGF h3, (hF _ h3).2.2 (by rwa [e.left_inv hz])]
  simp only [K, e.left_inv hz]

end FurtherProofs.InstantonKnot

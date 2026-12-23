/-
Functions that vanish on a link of the 3-sphere as submersions.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.CylinderData

/-!
# Functions that vanish on a link as submersions

Let a smooth complex function of the quaternions vanish on a link of the unit sphere, with a
differential that is onto on the tangent vectors of the sphere.  Near the link its zeros on the
sphere are then the points of the link, and the tangent vectors killed by its differential are the
multiples of the velocity of the link.  A function with these properties near one point of the link
can be replaced, away from the point, by one with these properties on the whole link.

## Main definition

* `FurtherProofs.SingularModel.IsSubmersive`: the differential is onto on the tangent vectors.

## Main results

* `FurtherProofs.SingularModel.IsSubmersive.eventually_exists_eq`: the zeros near a point.
* `FurtherProofs.SingularModel.exists_isSubmersive_eventuallyEq`: extension to the link.
-/

open scoped Quaternion ContDiff Topology
open Metric Filter SingularInstanton SingularInstanton.ArcLink

noncomputable section

namespace FurtherProofs.SingularModel

/-- On the vectors tangent to the sphere the differential of `ζ` at `x` is onto. -/
def IsSubmersive (ζ : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) : Prop :=
  ∀ z : ℂ, ∃ v, inner ℝ x v = (0 : ℝ) ∧ fderiv ℝ ζ x v = z

variable {ζ : ℍ[ℝ] → ℂ}

/-- Two tangent vectors killed by the differential of a submersion are proportional. -/
theorem IsSubmersive.exists_eq_smul {x u v : ℍ[ℝ]} (h : IsSubmersive ζ x) (hx : ‖x‖ = 1)
    (hu0 : u ≠ 0) (hu : inner ℝ x u = (0 : ℝ)) (hu' : fderiv ℝ ζ x u = 0)
    (hv : inner ℝ x v = (0 : ℝ)) (hv' : fderiv ℝ ζ x v = 0) : ∃ l : ℝ, v = l • u := by
  set Λ : ℍ[ℝ] →ₗ[ℝ] ℂ × ℝ := ((fderiv ℝ ζ x).prod (innerSL ℝ x)).toLinearMap
  have hΛ : Function.Surjective Λ := fun p => by
    obtain ⟨v, hv, hv'⟩ := h (p.1 - p.2 • fderiv ℝ ζ x x)
    refine ⟨v + p.2 • x, Prod.ext ?_ ?_⟩
    · simp [Λ, hv']
    · simp [Λ, inner_add_right, inner_smul_right, hv, hx]
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  rw [LinearMap.range_eq_top.2 hΛ, finrank_top, Quaternion.finrank_eq_four] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker Λ) = 1 := by
    simp [Complex.finrank_real_complex] at h1
    omega
  obtain ⟨l, hl⟩ := exists_smul_eq_of_finrank_eq_one h2 (x := ⟨u, Prod.ext hu' hu⟩)
    (fun e => hu0 (congrArg Subtype.val e)) ⟨v, Prod.ext hv' hv⟩
  exact ⟨l, (congrArg Subtype.val hl).symm⟩

/-- The velocities of a map to the sphere are tangent to the sphere. -/
theorem inner_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℍ[ℝ]}
    {x : E} (hf : DifferentiableAt ℝ f x) (hn : ∀ᶠ y in 𝓝 x, ‖f y‖ = 1) (v : E) :
    inner ℝ (f x) (fderiv ℝ f x v) = (0 : ℝ) := by
  have h := hf.hasFDerivAt.norm_sq.unique ((hasFDerivAt_const ((1 : ℝ) ^ 2) x).congr_of_eventuallyEq
    (hn.mono fun y hy => congrArg (fun r : ℝ => r ^ 2) hy))
  simpa using DFunLike.congr_fun h v

/-- The differential of a function that vanishes along a curve kills the velocity. -/
theorem fderiv_deriv_eq_zero {c : ℝ → ℍ[ℝ]} {s : ℝ} (hζ : DifferentiableAt ℝ ζ (c s))
    (hc : DifferentiableAt ℝ c s) (h0 : ∀ᶠ r in 𝓝 s, ζ (c r) = 0) :
    fderiv ℝ ζ (c s) (deriv c s) = 0 :=
  (hζ.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).unique
    ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq h0)

/-- Near a point of a curve on the sphere where a function vanishes as a submersion, its zeros on
the sphere are the points of the curve. -/
theorem IsSubmersive.eventually_exists_eq {c : ℝ → ℍ[ℝ]} {s : ℝ} (hζ : ContDiffAt ℝ ∞ ζ (c s))
    (h : IsSubmersive ζ (c s)) (hc : ContDiff ℝ ∞ c) (hn : ∀ r, ‖c r‖ = 1)
    (h0 : ∀ᶠ r in 𝓝 s, ζ (c r) = 0) (hd : deriv c s ≠ 0) {N : Set ℝ} (hN : N ∈ 𝓝 s) :
    ∀ᶠ y in 𝓝 (c s), ‖y‖ = 1 → ζ y = 0 → ∃ r ∈ N, y = c r := by
  set u := deriv c s
  have hcs : DifferentiableAt ℝ c s := hc.differentiable (by simp) s
  have hζs : DifferentiableAt ℝ ζ (c s) := hζ.differentiableAt (by simp)
  let G : ℍ[ℝ] → ℂ × ℝ × ℝ := fun y => (ζ y, ‖y‖ ^ 2, inner ℝ u y)
  have hG : ContDiffAt ℝ ∞ G (c s) :=
    hζ.prodMk ((contDiffAt_id.norm_sq ℝ).prodMk (innerSL ℝ u).contDiff.contDiffAt)
  have hG' : HasFDerivAt G ((fderiv ℝ ζ (c s)).prod ((2 • innerSL ℝ (c s)).prod (innerSL ℝ u)))
      (c s) :=
    hζs.hasFDerivAt.prodMk ((hasStrictFDerivAt_norm_sq (c s)).hasFDerivAt.prodMk
      (innerSL ℝ u).hasFDerivAt)
  have hinj : Function.Injective
      ((fderiv ℝ ζ (c s)).prod ((2 • innerSL ℝ (c s)).prod (innerSL ℝ u))).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
      obtain ⟨l, rfl⟩ := h.exists_eq_smul (hn s) hd
        (inner_deriv_eq_zero_of_norm_eq_one hn hcs.hasDerivAt) (fderiv_deriv_eq_zero hζs hcs h0)
        (v := v) (by simpa using hv.2.1) hv.1
      have := hv.2.2
      simp at this
      rcases this with h | h
      · rw [h, zero_smul]
      · exact absurd h hd
  let L := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj
    (by simp [Quaternion.finrank_eq_four, Complex.finrank_real_complex])).toContinuousLinearEquiv
  have hst := hG.hasStrictFDerivAt' (f' := (L : ℍ[ℝ] →L[ℝ] ℂ × ℝ × ℝ)) hG' (by simp)
  have hi := hst.eventually_left_inverse
  have hg : HasStrictDerivAt (fun r => inner ℝ u (c r)) (inner ℝ u u) s :=
    (innerSL ℝ u).hasStrictFDerivAt.comp_hasStrictDerivAt s
      (hc.contDiffAt.hasStrictDerivAt (by simp))
  have hm := hg.map_nhds_eq (by simpa using hd)
  have hT := image_mem_map (m := fun r => (inner ℝ u (c r) : ℝ)) (f := 𝓝 s)
    (((show ∀ᶠ r in 𝓝 s, r ∈ N from hN).and h0).and (hc.continuous.continuousAt.eventually hi))
  rw [hm] at hT
  filter_upwards [hi, ((innerSL ℝ u).continuous.continuousAt (x := c s)).preimage_mem_nhds hT]
    with y hy ⟨r, ⟨⟨hr, hr0⟩, hri⟩, hry⟩ hy1 hy0
  refine ⟨r, hr, ?_⟩
  rw [← hy, ← hri]
  congr 1
  exact Prod.ext (hy0.trans hr0.symm) (Prod.ext (by simp [G, hy1, hn]) hry.symm)

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The components of a link are smooth curves of quaternions. -/
theorem contDiff_link (i : Fin n) : ContDiff ℝ ∞ fun s => toQuaternion (Γ.link i s) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contDiff_toQuaternion.comp
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Γ.link.contMDiff i)))

/-- The velocity of a component of a link as a quaternion. -/
theorem hasDerivAt_link (i : Fin n) (t : ℝ) : HasDerivAt (fun s => toQuaternion (Γ.link i s))
    (toQuaternion (deriv (fun s => (Γ.link i s : EuclideanSpace ℝ (Fin 4))) t)) t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact hasDerivAt_toQuaternion ((contMDiff_iff_contDiff.1
    (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))).differentiable (by simp) t).hasDerivAt

/-- The velocity of a link vanishes nowhere. -/
theorem deriv_link_ne_zero (i : Fin n) (t : ℝ) :
    deriv (fun s => toQuaternion (Γ.link i s)) t ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [(hasDerivAt_link i t).deriv]
  exact fun e => Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i t)
    (Quaternion.linearIsometryEquivTuple.symm.injective
      (e.trans (map_zero Quaternion.linearIsometryEquivTuple.symm).symm))

/-- A smooth function of the quaternions that vanishes on a link as a submersion. -/
theorem exists_isSubmersive (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ ζ : ℍ[ℝ] → ℂ, ContDiff ℝ ∞ ζ ∧
      ∀ i t, ζ (toQuaternion (Γ.link i t)) = 0 ∧ IsSubmersive ζ (toQuaternion (Γ.link i t)) := by
  obtain ⟨ζ, h⟩ := GaugeAnalysis.exists_isDefiningFunction Γ
  have hs (x : ℍ[ℝ]) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun y => ζ (‖y‖⁻¹ • y)) x := by
    refine h.1.contDiffAt (mem_of_superset (isOpen_ne.mem_nhds hx) fun y (hy : y ≠ 0) => ?_)
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm hy
  let b : ContDiffBump (0 : ℍ[ℝ]) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ : ℍ[ℝ] → ℂ := fun y => (1 - b y) • ζ (‖y‖⁻¹ • y) with hψ
  have he (x : ℍ[ℝ]) (hx : ‖x‖ = 1) : ψ =ᶠ[𝓝 x] fun y => ζ (‖y‖⁻¹ • y) := by
    have h1 : x ∉ tsupport b := by
      rw [b.tsupport_eq, mem_closedBall_zero_iff, hx]
      norm_num [b]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
    simp [hψ, hy]
  refine ⟨ψ, contDiff_iff_contDiffAt.2 fun x => ?_, fun i t => ⟨?_, fun z => ?_⟩⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [b.eventuallyEq_one] with y hy
      simp [hψ, hy]
    · exact (contDiffAt_const.sub b.contDiff.contDiffAt).smul (hs x hx)
  · refine (he _ (norm_link i t)).self_of_nhds.trans ?_
    beta_reduce
    rw [norm_link, inv_one, one_smul]
    exact (h.2.1 _ (norm_link i t)).2 ⟨i, t, rfl⟩
  · obtain ⟨a, c, hac⟩ := h.2.2 i t
    obtain ⟨r, s, hrs⟩ := exists_smul_add_eq_of_im_mul_conj_ne_zero hac z
    refine ⟨r • (toQuaternion (Γ.link i t) * imUnit a) + s • (toQuaternion (Γ.link i t) * imUnit c),
      ?_, ?_⟩
    · have h0 (b : Fin 3) : inner ℝ (toQuaternion (Γ.link i t))
          (toQuaternion (Γ.link i t) * imUnit b) = (0 : ℝ) := by
        simpa [Pi.single_apply] using
          inner_self_sum_smul_mul_imUnit (toQuaternion (Γ.link i t)) (Pi.single b 1)
      rw [inner_add_right, inner_smul_right, inner_smul_right, h0, h0, mul_zero, mul_zero, add_zero]
    · rw [(he _ (norm_link i t)).fderiv_eq, map_add, map_smul, map_smul,
        fderiv_mul_imUnit h (norm_link i t), fderiv_mul_imUnit h (norm_link i t), hrs]

/-- **Extension of a defining function.** A function that vanishes on a link near one of its points,
as a submersion, agrees near the point with one that does so on the whole link. -/
theorem exists_isSubmersive_eventuallyEq {w : ℍ[ℝ] → ℂ} {i : Fin n} {t : ℝ}
    (hw : ∀ᶠ y in 𝓝 (toQuaternion (Γ.link i t)), ContDiffAt ℝ ∞ w y)
    (h0 : ∀ᶠ s in 𝓝 t, w (toQuaternion (Γ.link i s)) = 0)
    (h : IsSubmersive w (toQuaternion (Γ.link i t))) :
    ∃ ζ : ℍ[ℝ] → ℂ, ContDiff ℝ ∞ ζ ∧ ζ =ᶠ[𝓝 (toQuaternion (Γ.link i t))] w ∧
      ∀ j s, ζ (toQuaternion (Γ.link j s)) = 0 ∧ IsSubmersive ζ (toQuaternion (Γ.link j s)) := by
  obtain ⟨ψ, hψ, hψs⟩ := exists_isSubmersive Γ
  set c : ℝ → ℍ[ℝ] := fun s => toQuaternion (Γ.link i s) with hc
  have hcs : ContDiff ℝ ∞ c := contDiff_link i
  have hcd : deriv c t ≠ 0 := deriv_link_ne_zero i t
  have hn (s) : ‖c s‖ = 1 := norm_link i s
  have hwt : DifferentiableAt ℝ w (c t) := hw.self_of_nhds.differentiableAt (by simp)
  have hct : DifferentiableAt ℝ c t := hcs.differentiable (by simp) t
  -- a right inverse of the differential
  obtain ⟨e₁, he₁, he₁'⟩ := h 1
  obtain ⟨e₂, he₂, he₂'⟩ := h Complex.I
  set e : ℂ →L[ℝ] ℍ[ℝ] := Complex.reCLM.smulRight e₁ + Complex.imCLM.smulRight e₂ with he
  have hew (z : ℂ) : fderiv ℝ w (c t) (e z) = z := by
    simp [he, hc, he₁', he₂']
  have hep (z : ℂ) : inner ℝ (c t) (e z) = (0 : ℝ) := by
    simp [he, hc, inner_add_right, inner_smul_right, he₁, he₂]
  have hM : Function.Injective ((fderiv ℝ ψ (c t)).comp e).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun z hz => by
      obtain ⟨l, hl⟩ := (hψs i t).2.exists_eq_smul (hn t) hcd
        (inner_deriv_eq_zero_of_norm_eq_one hn hct.hasDerivAt)
        (fderiv_deriv_eq_zero (hψ.differentiable (by simp) _) hct
          (Eventually.of_forall fun s => (hψs i s).1)) (hep z) hz
      rw [← hew z, hl, map_smul, fderiv_deriv_eq_zero hwt hct h0, smul_zero]
  let L := (LinearEquiv.ofInjectiveEndo _ hM).toContinuousLinearEquiv
  set ξ : ℍ[ℝ] → ℂ := fun y => L.symm (ψ y) with hξdef
  have hξ : ContDiff ℝ ∞ ξ := L.symm.contDiff.comp hψ
  have hξ' (y : ℍ[ℝ]) (v : ℍ[ℝ]) : fderiv ℝ ξ y v = L.symm (fderiv ℝ ψ y v) :=
    DFunLike.congr_fun
      (L.symm.hasFDerivAt.comp y (hψ.differentiable (by simp) y).hasFDerivAt).fderiv v
  have hξe (z : ℂ) : fderiv ℝ ξ (c t) (e z) = z := by
    rw [hξ']
    exact L.symm_apply_apply z
  -- the tangent vectors at nearby points, and convex combinations of the two differentials
  let E : ℍ[ℝ] → ℂ →L[ℝ] ℍ[ℝ] := fun y => e - ((innerSL ℝ y).comp e).smulRight y
  have hE (y : ℍ[ℝ]) (z : ℂ) : E y z = e z - inner ℝ y (e z) • y := rfl
  let T : ℍ[ℝ] → ℝ → ℂ →L[ℝ] ℂ := fun y r => (r • fderiv ℝ w y + (1 - r) • fderiv ℝ ξ y).comp (E y)
  have hT : ∀ᶠ y in 𝓝 (c t), ∀ r ∈ Set.Icc (0 : ℝ) 1, Function.Injective (T y r) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ => ?_
    have hw' : ContinuousAt (fderiv ℝ w) (c t) :=
      (hw.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
    have hE' : Continuous E := continuous_const.sub
      (((ContinuousLinearMap.smulRightL ℝ ℂ ℍ[ℝ]).continuous.comp
        ((innerSL ℝ).continuous.clm_comp continuous_const)).clm_apply continuous_id)
    have hcont : ContinuousAt (fun p : ℍ[ℝ] × ℝ => T p.1 p.2) (c t, r) :=
      ((continuousAt_snd.smul (ContinuousAt.comp (x := (c t, r)) hw' continuousAt_fst)).add
        ((continuousAt_const.sub continuousAt_snd).smul (ContinuousAt.comp (x := (c t, r))
          (hξ.continuous_fderiv (by simp)).continuousAt continuousAt_fst))).clm_comp
        (hE'.continuousAt.comp continuousAt_fst)
    refine hcont.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds fun z z' hz => ?_)
    have h1 (z : ℂ) : T (c t) r z = z := by
      have : T (c t) r z = r • fderiv ℝ w (c t) (E (c t) z) +
        (1 - r) • fderiv ℝ ξ (c t) (E (c t) z) := rfl
      rw [this, hE, hep, zero_smul, sub_zero, hew, hξe, ← add_smul, add_sub_cancel, one_smul]
    rwa [h1, h1] at hz
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hw.and hT).and
    ((hψs i t).2.eventually_exists_eq (c := c) hψ.contDiffAt hcs hn
      (Eventually.of_forall fun s => (hψs i s).1) hcd h0))
  let b : ContDiffBump (c t) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hb (y : ℍ[ℝ]) (hy : y ∉ closedBall (c t) ε) : b =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 (by rwa [b.tsupport_eq])
  set ζ : ℍ[ℝ] → ℂ := fun y => b y • w y + (1 - b y) • ξ y with hζ
  have hζξ (y : ℍ[ℝ]) (hy : y ∉ closedBall (c t) ε) : ζ =ᶠ[𝓝 y] ξ := by
    filter_upwards [hb y hy] with z hz
    simp [hζ, hz]
  refine ⟨ζ, contDiff_iff_contDiffAt.2 fun y => ?_, ?_, fun j s => ?_⟩
  · by_cases hy : y ∈ closedBall (c t) ε
    · exact (b.contDiff.contDiffAt.smul (hball hy).1.1).add
        ((contDiffAt_const.sub b.contDiff.contDiffAt).smul hξ.contDiffAt)
    · exact hξ.contDiffAt.congr_of_eventuallyEq (hζξ y hy)
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp [hζ, hy]
  · set x := toQuaternion (Γ.link j s)
    have hξx : ξ x = 0 := (congrArg L.symm (hψs j s).1).trans (map_zero _)
    by_cases hy : x ∈ closedBall (c t) ε
    · obtain ⟨⟨hwx, hTx⟩, hZ⟩ := hball hy
      obtain ⟨r, hr, hr'⟩ := hZ (norm_link j s) (hψs j s).1
      have hwx0 : w x = 0 := hr' ▸ hr
      refine ⟨by simp [hζ, hwx0, hξx], fun z => ?_⟩
      obtain ⟨z', rfl⟩ := (LinearMap.injective_iff_surjective (f := (T x (b x)).toLinearMap)).1
        (hTx _ ⟨b.nonneg, b.le_one⟩) z
      have hb' : HasFDerivAt b (fderiv ℝ b x) x :=
        (b.contDiff (n := 1).differentiable (by simp) x).hasFDerivAt
      have hd := (hb'.smul (hwx.differentiableAt (by simp)).hasFDerivAt).add
        ((hb'.const_sub 1).smul (hξ.differentiable (by simp) x).hasFDerivAt)
      refine ⟨E x z', ?_, ?_⟩
      · rw [hE, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_link]
        ring
      · refine (DFunLike.congr_fun hd.fderiv _).trans ?_
        simp [hwx0, hξx, T]
    · refine ⟨(hζξ x hy).self_of_nhds.trans hξx, fun z => ?_⟩
      obtain ⟨v, hv, hv'⟩ := (hψs j s).2 (L z)
      exact ⟨v, hv, by rw [(hζξ x hy).fderiv_eq, hξ', hv', L.symm_apply_apply]⟩

end FurtherProofs.SingularModel

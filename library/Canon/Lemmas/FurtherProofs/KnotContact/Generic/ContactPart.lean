/-
Points at which a holomorphic map is tangent to the planes over the Reeb lines.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.SimilarityPrinciple
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The contact part of the derivative of a holomorphic map

The tangent space of the symplectisation is the sum of the contact plane and of the plane over the
Reeb line, both of which a cylindrical structure keeps.  The contact part of the derivative of a
holomorphic map satisfies an inequality of Cauchy-Riemann type, since the projection is constant
along the planes over the Reeb lines; so it has isolated zeros or vanishes near the point.

## Main definitions

* `KnotContact.contactPart x`: the projection to the contact plane along the plane over the line.

## Main results

* `KnotContact.contactPart_eq_zero_iff`: its kernel.
* `KnotContact.eventually_mem_reebPlane_or`: the isolated zeros.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The projection to the orthogonal complement of `p`. -/
def orthogonalPart (p : Space) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space - (‖p‖ ^ 2)⁻¹ • (innerSL ℝ p).smulRight p

/-- The projection to the contact plane along the plane over the Reeb line. -/
def contactPart (x : Phase) : Phase →L[ℝ] Phase :=
  (orthogonalPart x.2).prodMap (orthogonalPart x.2)

theorem orthogonalPart_apply (p v : Space) :
    orthogonalPart p v = v - ((‖p‖ ^ 2)⁻¹ * ⟪p, v⟫) • p := by
  simp [orthogonalPart, smul_smul]

theorem contactPart_apply (x v : Phase) :
    contactPart x v = (orthogonalPart x.2 v.1, orthogonalPart x.2 v.2) := rfl

theorem orthogonalPart_smul {c : ℝ} (hc : c ≠ 0) (p : Space) :
    orthogonalPart (c • p) = orthogonalPart p := by
  ext1 v
  rw [orthogonalPart_apply, orthogonalPart_apply, norm_smul, inner_smul_left, smul_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  congr 2
  simp
  field_simp

theorem contDiffOn_contactPart : ContDiffOn ℝ ∞ contactPart {x | x.2 ≠ 0} := by
  refine contDiffOn_clm_apply.2 fun v => ?_
  have h (w : Space) : ContDiffOn ℝ ∞ (fun x : Phase => orthogonalPart x.2 w) {x | x.2 ≠ 0} := by
    simp only [orthogonalPart_apply]
    refine contDiffOn_const.sub (ContDiffOn.fun_smul (ContDiffOn.mul ?_ ?_) contDiffOn_snd)
    · exact (contDiff_snd.norm_sq ℝ).contDiffOn.inv fun x hx => by simpa using hx
    · exact (contDiff_snd.inner ℝ contDiff_const).contDiffOn
  exact (h v.1).prodMk (h v.2)

theorem hasFDerivAt_contactPart {x : Phase} (hx : x.2 ≠ 0) :
    HasFDerivAt contactPart (fderiv ℝ contactPart x) x :=
  ((contDiffOn_contactPart.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds hx)
    ).differentiableAt (by simp)).hasFDerivAt

/-- The projection is the identity on the contact plane. -/
theorem contactPart_of_mem {x v : Phase} (hv : v ∈ contactSpace x) : contactPart x v = v := by
  ext1 <;> simp [contactPart_apply, orthogonalPart_apply, hv.1, hv.2]

theorem contactPart_mem_contactSpace {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    contactPart x v ∈ contactSpace x := by
  have h : ‖x.2‖ ≠ 0 := by simpa using hx
  constructor <;>
  · simp only [contactPart_apply, orthogonalPart_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring

/-- A vector differs from its contact part by a vector of the plane over the Reeb line. -/
theorem sub_contactPart_mem (x v : Phase) : v - contactPart x v ∈ reebPlane x :=
  mem_reebPlane.2 ⟨(‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.1⟫, (‖x.2‖ ^ 2)⁻¹ * ⟪x.2, v.2⟫, by
    ext1 <;> simp [contactPart_apply, orthogonalPart_apply]⟩

/-- The plane over the Reeb line is the kernel of the projection. -/
theorem contactPart_eq_zero_iff {x : Phase} (hx : x.2 ≠ 0) {v : Phase} :
    contactPart x v = 0 ↔ v ∈ reebPlane x := by
  refine ⟨fun h => by simpa [h] using sub_contactPart_mem x v, fun h => ?_⟩
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 h
  have h : ‖x.2‖ ≠ 0 := by simpa using hx
  ext1 <;>
  · simp only [contactPart_apply, orthogonalPart_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, Prod.fst_zero, Prod.snd_zero]
    rw [sub_eq_zero]
    congr 1
    field_simp

/-- The projection is constant along the planes over the Reeb lines. -/
theorem fderiv_contactPart_of_mem {x : Phase} (hx : x.2 ≠ 0) {v : Phase} (hv : v ∈ reebPlane x) :
    fderiv ℝ contactPart x v = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hv
  have h2 : (fun t : ℝ => contactPart (x + t • (a • x.2, b • x.2))) =ᶠ[𝓝 0]
      fun _ => contactPart x := by
    have : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * b ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by simp)
    filter_upwards [this] with t ht
    have : (x + t • ((a • x.2, b • x.2) : Phase)).2 = (1 + t * b) • x.2 := by
      simp [add_smul, mul_smul]
    simp only [contactPart, this, orthogonalPart_smul ht]
  have h3 : HasDerivAt (fun t : ℝ => contactPart (x + t • (a • x.2, b • x.2))) _ 0 :=
    (hasFDerivAt_contactPart hx).hasLineDerivAt (a • x.2, b • x.2)
  exact h3.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h2)

/-- A cylindrical structure keeps the planes over the Reeb lines. -/
theorem IsCylindrical.apply_mem_reebPlane {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : x.2 ≠ 0) {v : Phase} (hv : v ∈ reebPlane x) : J x v ∈ reebPlane x := by
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hv
  have h : ‖x.2‖ ≠ 0 := by simpa using hx
  have h1 := hJ.apply_radial x hx
  have h2 : J x (x.2, 0) = -(‖x.2‖ • (0, x.2)) := by
    rw [← smul_neg, ← hJ.apply_apply x hx, h1, ← map_smul]
    simp [smul_smul, h]
  refine mem_reebPlane.2 ⟨b * ‖x.2‖⁻¹, -(a * ‖x.2‖), ?_⟩
  have h3 : ((a • x.2, b • x.2) : Phase) = a • (x.2, 0) + b • (0, x.2) := by simp
  rw [h3, map_add, map_smul, map_smul, h1, h2]
  simp [smul_smul]

/-- A cylindrical structure commutes with the projection. -/
theorem IsCylindrical.contactPart_apply {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    contactPart x (J x v) = J x (contactPart x v) := by
  have h := (contactPart_eq_zero_iff hx).2 (hJ.apply_mem_reebPlane hx (sub_contactPart_mem x v))
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.trans (contactPart_of_mem
    (hJ.mapsTo_contact x hx _ (contactPart_mem_contactSpace hx v)))

/-- The points at which a holomorphic map is tangent to the plane over a line of the Reeb
flow are isolated, or it is tangent to these planes at all points nearby. -/
theorem eventually_mem_reebPlane_or {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → Phase} (hu : HolomorphicCurve.IsHolomorphicOn J u Ω)
    (hne : ∀ z ∈ Ω, (u z).2 ≠ 0) {z : ℂ} (hz : z ∈ Ω) :
    (∀ᶠ y in 𝓝 z, fderiv ℝ u y Complex.I ∈ reebPlane (u y)) ∨
      ∀ᶠ y in 𝓝[≠] z, fderiv ℝ u y Complex.I ∉ reebPlane (u y) := by
  set P : ℂ → Phase →L[ℝ] Phase := fun y => contactPart (u y)
  set K : ℂ → Phase →L[ℝ] Phase := fun y => J (u y)
  set D : ℂ → ℂ →L[ℝ] Phase := fderiv ℝ u
  have hP : ContDiffOn ℝ ∞ P Ω := contDiffOn_contactPart.comp hu.1 hne
  have hK : ContDiffOn ℝ ∞ K Ω := hJ.contDiffOn.comp hu.1 hne
  have hD : ContDiffOn ℝ ∞ D Ω := hu.1.fderiv_of_isOpen hΩ (by simp)
  have hh : ContDiffOn ℝ ∞ (fun y => P y (D y Complex.I)) Ω :=
    hP.clm_apply (hD.clm_apply contDiffOn_const)
  set Q : ℂ → Phase →L[ℝ] Phase →L[ℝ] Phase := fun y => fderiv ℝ contactPart (u y)
  have hQ : ContinuousOn Q Ω := by
    have h1 : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    exact (contDiffOn_contactPart.continuousOn_fderiv_of_isOpen h1 (by simp)).comp
      hu.1.continuousOn hne
  have hle : ∀ y ∈ Ω, ‖fderiv ℝ (fun y => P y (D y Complex.I)) y 1 +
      K y (fderiv ℝ (fun y => P y (D y Complex.I)) y Complex.I)‖ ≤
      (‖Q y‖ * ((‖K y‖ + 1) * ‖D y‖) + ‖fderiv ℝ K y‖) * ‖P y (D y Complex.I)‖ := by
    intro y hy
    have hPy : HasFDerivAt P ((Q y).comp (D y)) y :=
      (hasFDerivAt_contactPart (hne y hy)).comp y
        ((hu.1.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hy))
    have hDy : HasFDerivAt D (fderiv ℝ D y) y :=
      (hD.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hy)
    have hKy : HasFDerivAt K (fderiv ℝ K y) y :=
      (hK.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hy)
    have hhy : HasFDerivAt (fun y => P y (D y Complex.I)) _ y :=
      hPy.clm_apply (hDy.clm_apply (hasFDerivAt_const Complex.I y))
    have hky : HasFDerivAt (fun y => P y (D y 1)) _ y :=
      hPy.clm_apply (hDy.clm_apply (hasFDerivAt_const (1 : ℂ) y))
    have hs : fderiv ℝ D y 1 Complex.I = fderiv ℝ D y Complex.I 1 :=
      (hu.1.contDiffAt (hΩ.mem_nhds hy)).isSymmSndFDerivAt
        (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
    have he : ∀ᶠ y in 𝓝 y, P y (D y 1) + K y (P y (D y Complex.I)) = 0 := by
      filter_upwards [hΩ.mem_nhds hy] with y hy
      rw [← hJ.contactPart_apply (hne y hy), ← map_add, hu.2 y hy, map_zero]
    have he1 := (hky.add (hKy.clm_apply hhy)).unique
      ((hasFDerivAt_const (0 : Phase) y).congr_of_eventuallyEq he)
    have he2 := congrArg (fun L => L Complex.I) he1
    have he3 := eq_neg_of_add_eq_zero_left he.self_of_nhds
    have hq (v : Phase) : Q y v = Q y (P y v) := by
      have := fderiv_contactPart_of_mem (hne y hy) (sub_contactPart_mem (u y) v)
      rwa [map_sub, sub_eq_zero] at this
    have hd (v : ℂ) (hv : ‖v‖ = 1) : ‖D y v‖ ≤ ‖D y‖ := by simpa [hv] using (D y).le_opNorm v
    have hQ2 (a b : Phase) : ‖Q y a b‖ ≤ ‖Q y‖ * ‖a‖ * ‖b‖ := (Q y).le_opNorm₂ a b
    have hK2 : ‖fderiv ℝ K y Complex.I (P y (D y Complex.I))‖ ≤
        ‖fderiv ℝ K y‖ * ‖P y (D y Complex.I)‖ := by
      simpa using (fderiv ℝ K y).le_opNorm₂ Complex.I (P y (D y Complex.I))
    have hf : fderiv ℝ (fun y => P y (D y Complex.I)) y 1 +
        K y (fderiv ℝ (fun y => P y (D y Complex.I)) y Complex.I) =
        -(Q y (K y (P y (D y Complex.I))) (D y Complex.I) +
          Q y (P y (D y Complex.I)) (D y 1) + fderiv ℝ K y Complex.I (P y (D y Complex.I))) := by
      have he4 : P y (fderiv ℝ D y Complex.I 1) + Q y (D y Complex.I) (D y 1) +
          (K y (P y (fderiv ℝ D y Complex.I Complex.I) + Q y (D y Complex.I) (D y Complex.I)) +
            fderiv ℝ K y Complex.I (P y (D y Complex.I))) = 0 := by
        simpa using he2
      have h1 : fderiv ℝ (fun y => P y (D y Complex.I)) y 1 =
          P y (fderiv ℝ D y Complex.I 1) + Q y (D y 1) (D y Complex.I) := by
        rw [hhy.fderiv, ← hs]
        simp
      have h2 : fderiv ℝ (fun y => P y (D y Complex.I)) y Complex.I =
          P y (fderiv ℝ D y Complex.I Complex.I) + Q y (D y Complex.I) (D y Complex.I) := by
        rw [hhy.fderiv]
        simp
      rw [h1, h2, hq (D y 1), he3, map_neg, ← hq (D y Complex.I), eq_neg_iff_add_eq_zero, ← he4]
      simp
      abel
    rw [hf, norm_neg]
    refine norm_add₃_le.trans ?_
    have h1 := (hQ2 (K y (P y (D y Complex.I))) (D y Complex.I)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left ((K y).le_opNorm _) (norm_nonneg (Q y)))
        (hd _ Complex.norm_I) (norm_nonneg _) (by positivity))
    have h2 := (hQ2 (P y (D y Complex.I)) (D y 1)).trans
      (mul_le_mul_of_nonneg_left (hd _ norm_one) (by positivity))
    linarith
  have hc : ContinuousAt (fun y => ‖Q y‖ * ((‖K y‖ + 1) * ‖D y‖) + ‖fderiv ℝ K y‖) z := by
    have h1 := hΩ.mem_nhds hz
    have h2 := (hK.continuousOn_fderiv_of_isOpen hΩ (by simp)).continuousAt h1
    have h3 := hQ.continuousAt h1
    have h4 := hK.continuousOn.continuousAt h1
    have h5 := hD.continuousOn.continuousAt h1
    have n2 := (continuous_norm (E := ℂ →L[ℝ] Phase →L[ℝ] Phase)).continuousAt.comp h2
    have n3 := (continuous_norm (E := Phase →L[ℝ] Phase →L[ℝ] Phase)).continuousAt.comp h3
    exact (n3.mul ((h4.norm.add continuousAt_const).mul h5.norm)).add n2
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1
    ((hΩ.eventually_mem hz).and (hc.eventually_lt continuousAt_const (lt_add_one _)))
  have hVΩ : V ⊆ Ω := fun y hy => (hV y hy).1
  have h1 := HolomorphicCurve.eventually_eq_zero_or_ne hVo ((hK.mono hVΩ).of_le (by simp))
    (fun y hy => hJ.apply_apply _ (hne y (hVΩ hy))) ((hh.mono hVΩ).of_le (by simp))
    (fun y hy => (hle y (hVΩ hy)).trans
      (mul_le_mul_of_nonneg_right (hV y hy).2.le (norm_nonneg _))) hzV
  refine h1.imp (fun h => ?_) fun h => ?_
  · filter_upwards [h, hVo.mem_nhds hzV] with y hy1 hy2
    exact (contactPart_eq_zero_iff (hne y (hVΩ hy2))).1 hy1
  · filter_upwards [h, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV)] with y hy1 hy2
    exact fun h => hy1 ((contactPart_eq_zero_iff (hne y (hVΩ hy2))).2 h)

end KnotContact

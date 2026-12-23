/-
Smooth fields that restrict to the directions of a coupon.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Normal
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.PositiveFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields along coupons

A coupon is the plane in suitable coordinates near each of its points.  So its directions extend to
smooth fields on the manifold, whose integral curves are the lines of the coupon.

## Main results

* `FurtherTheory.GraphHQFT.FramedGraph.exists_partialDiffeomorph_coupon`: the coordinates.
* `FurtherTheory.GraphHQFT.FramedGraph.exists_isTangentField_coupon`: the fields.
* `FurtherTheory.GraphHQFT.FramedGraph.isMIntegralCurveOn_coupon`: their integral curves.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

/-- A smooth map on the unit square is the restriction of a smooth map. -/
theorem exists_contDiff_eqOn_couponSquare {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {h : ℝ × ℝ → V} (hh : ContDiffOn ℝ ∞ h couponSquare) :
    ∃ g, ContDiff ℝ ∞ g ∧ EqOn g h couponSquare := by
  obtain ⟨g, hg, hgh⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
    (fun q => h (q.1, (q.2 + 1) / 2)) (hh.comp (by fun_prop) fun q hq =>
      ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
  refine ⟨fun q => g (q.1, 2 * q.2 - 1), hg.comp (by fun_prop), fun q hq => ?_⟩
  refine (hgh (q.1, 2 * q.2 - 1) ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩).trans ?_
  simp

namespace FramedGraph

theorem isInteriorPoint_coupon (Ω : FramedGraph W ι κ) (c : κ) {q : ℝ × ℝ} (hq : q ∈ couponSquare) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (Ω.coupon c q) :=
  ((𝓡∂ (2 + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right
    (Ω.coupon_notMem_boundary c q hq)

/-- Near each of its points a coupon is the plane in suitable coordinates. -/
theorem exists_partialDiffeomorph_coupon (Ω : FramedGraph W ι κ) (c : κ) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ couponSquare) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ((ℝ × ℝ) × ℝ) W.W ∞,
      (q₀, (0 : ℝ)) ∈ Φ.source ∧ ∀ᶠ q in 𝓝[couponSquare] q₀, Φ (q, 0) = Ω.coupon c q := by
  set x₀ := Ω.coupon c q₀ with hx₀
  set φ := extChartAt (𝓡∂ (2 + 1)) x₀ with hφ
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint x₀ := Ω.isInteriorPoint_coupon c hq₀
  have hcont := (Ω.contMDiffOn_coupon c).continuousOn q₀ hq₀
  have hnear : ∀ᶠ q in 𝓝[couponSquare] q₀, Ω.coupon c q ∈ φ.source :=
    hcont (extChartAt_source_mem_nhds x₀)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let χ : ContDiffBump q₀ := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  have hh : ContDiffOn ℝ ∞ (fun q => χ q • φ (Ω.coupon c q)) couponSquare := by
    intro q hq
    by_cases hqρ : q ∈ Metric.ball q₀ ρ
    · have h1 : Ω.coupon c q ∈ φ.source := hρs ⟨hqρ, hq⟩
      have h2 := (contMDiffAt_extChartAt' (I := 𝓡∂ (2 + 1)) (n := ∞)
        (extChartAt_source (𝓡∂ (2 + 1)) x₀ ▸ h1)).comp_contMDiffWithinAt q
          (Ω.contMDiffOn_coupon c q hq)
      exact χ.contDiffAt.contDiffWithinAt.smul (contMDiffWithinAt_iff_contDiffWithinAt.1 h2)
    · have h1 : q ∉ tsupport χ := fun h => hqρ (by
        rw [χ.tsupport_eq] at h
        exact Metric.closedBall_subset_ball (by show ρ / 2 < ρ; linarith) h)
      have h2 : (fun q => χ q • φ (Ω.coupon c q)) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
        rw [hy, Pi.zero_apply, zero_smul]
      exact ((contDiffAt_const (c := 0)).congr_of_eventuallyEq h2).contDiffWithinAt
  obtain ⟨g, hg, hgh⟩ := exists_contDiff_eqOn_couponSquare hh
  have hgf : ∀ᶠ q in 𝓝[couponSquare] q₀, g q = φ (Ω.coupon c q) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds q₀ (show 0 < ρ / 3 by positivity))]
      with q hq hq'
    exact (hgh hq).trans (by simp only [χ.one_of_mem_closedBall hq', one_smul])
  have hg0 : g q₀ = φ x₀ := hgf.self_of_nhdsWithin hq₀
  -- the derivatives
  have htarget : φ.target ∈ 𝓝 (φ x₀) :=
    mem_interior_iff_mem_nhds.1 ((𝓡∂ (2 + 1)).isInteriorPoint_iff.1 hint)
  have hsymm : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) φ.symm (φ x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (2 + 1)))) := by
    have h := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ (2 + 1))
      (mem_extChartAt_target x₀)).hasMFDerivWithinAt
    rw [mfderivWithin_range_extChartAt_symm] at h
    exact h.hasMFDerivAt (mem_of_superset htarget (extChartAt_target_subset_range x₀))
  have hD : ∀ v, fderiv ℝ g q₀ v = chartCoords (couponVelocity (Ω.coupon c) q₀ v) := by
    intro v
    have hu : UniqueDiffWithinAt ℝ couponSquare q₀ :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q₀ hq₀
    have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (Ω.coupon c) couponSquare q₀ =
        fderivWithin ℝ (fun q => φ (Ω.coupon c q)) couponSquare q₀ := by
      rw [((Ω.contMDiffOn_coupon c).mdifferentiableOn (by simp) q₀ hq₀).mfderivWithin]
      simp [writtenInExtChartAt, hφ, hx₀, Function.comp_def, chartAt_self_eq]
      rfl
    have h2 : fderivWithin ℝ (fun q => φ (Ω.coupon c q)) couponSquare q₀ = fderiv ℝ g q₀ := by
      rw [← (hg.differentiable (by simp) q₀).fderivWithin hu]
      exact (Filter.EventuallyEq.fderivWithin_eq hgf hg0).symm
    rw [couponVelocity, h1, h2]
    rfl
  have hli := (Ω.isPositiveFrame_coupon c q₀ hq₀).linearIndependent
  set v₀ : EuclideanSpace ℝ (Fin (2 + 1)) := chartCoords (Ω.framing x₀) with hv₀
  set A : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun p => g p.1 + p.2 • v₀ with hA
  set L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (fderiv ℝ g q₀).comp (.fst ℝ (ℝ × ℝ) ℝ) + (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight v₀
    with hL
  have hA0 : A (q₀, 0) = φ x₀ := by simp [hA, hg0]
  have hAd : HasFDerivAt A L (q₀, 0) :=
    ((hg.differentiable (by simp) q₀).hasFDerivAt.comp (q₀, (0 : ℝ)) hasFDerivAt_fst).add
      ((hasFDerivAt_snd (p := (q₀, (0 : ℝ)))).smul_const v₀)
  have hLb : Function.Bijective L := by
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 ?_
      rintro ⟨⟨a, b⟩, z⟩ h
      have h1 : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
      have h2 : a • chartCoords (couponVelocity (Ω.coupon c) q₀ (1, 0)) +
          b • chartCoords (couponVelocity (Ω.coupon c) q₀ (0, 1)) + z • v₀ = 0 := by
        rw [← hD, ← hD, ← h, hL]
        show _ = fderiv ℝ g q₀ (a, b) + z • v₀
        rw [h1, map_add, map_smul, map_smul]
      have h3 := Fintype.linearIndependent_iff.1 hli ![a, b, z] (by
        rw [Fin.sum_univ_three]
        exact h2)
      have h4 := h3 0
      have h5 := h3 1
      have h6 := h3 2
      simp at h4 h5 h6
      simp [h4, h5, h6]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj⟩
  have hψ : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) (φ.symm ∘ A) (q₀, (0 : ℝ)) L := by
    rw [← hA0] at hsymm
    exact hsymm.comp (q₀, (0 : ℝ)) hAd.hasMFDerivAt
  have hAs : ContDiff ℝ ∞ A := (hg.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  have hs : ∀ᶠ p in 𝓝 (q₀, (0 : ℝ)),
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ∞ (φ.symm ∘ A) p := by
    have h1 : ∀ᶠ p in 𝓝 (q₀, (0 : ℝ)), φ.target ∈ 𝓝 (A p) := by
      have := eventually_mem_nhds_iff.2 htarget
      rw [← hA0] at this
      exact hAs.continuous.continuousAt.eventually this
    filter_upwards [h1] with p hp
    exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt hp).comp p hAs.contMDiff.contMDiffAt
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint hs (by rw [hψ.mfderiv]; exact hLb)
  refine ⟨Φ, hΦ, ?_⟩
  have h1 : ∀ᶠ q in 𝓝[couponSquare] q₀, (q, (0 : ℝ)) ∈ Φ.source :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun q : ℝ × ℝ => (q, (0 : ℝ))).continuousAt
      (Φ.open_source.mem_nhds hΦ))
  filter_upwards [h1, hgf, hnear] with q hq hq' hq''
  rw [← hΦe hq, Function.comp_apply, hA]
  simp only [zero_smul, add_zero, hq']
  exact φ.left_inv hq''

theorem uniqueDiffOn_couponSquare : UniqueDiffOn ℝ couponSquare :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)

theorem isCompact_couponSquare : IsCompact couponSquare :=
  isCompact_Icc.prod isCompact_Icc

/-- The pushforward of a constant field by a local diffeomorphism is smooth. -/
theorem contMDiffOn_pushforward
    (Φ : PartialDiffeomorph 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) ((ℝ × ℝ) × ℝ) W.W ∞) (w : (ℝ × ℝ) × ℝ) :
    ContMDiffOn (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)).tangent ∞ (fun x => (⟨x,
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) Φ (Φ.symm x) :
        (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) w⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
      Φ.target := by
  have h := Manifold.contMDiffOn_mfderiv_along (I := 𝓡∂ (2 + 1)) Φ.open_source
    Φ.contMDiffOn_toFun (ξ := fun _ => w) (by
      exact (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn)
  refine (h.comp Φ.contMDiffOn_invFun fun x hx => Φ.map_target hx).congr fun x hx => ?_
  exact congrArg (fun y => (⟨y, (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) Φ (Φ.symm x) :
    (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) w⟩ : TangentBundle (𝓡∂ (2 + 1)) W.W))
    (Φ.right_inv hx).symm

/-- A direction of a coupon is the restriction of a smooth field. -/
theorem exists_isTangentField_coupon (Ω : FramedGraph W ι κ) (c : κ) (w : ℝ × ℝ) :
    ∃ T : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x, IsTangentField T ∧ ∀ q ∈ couponSquare,
      chartCoords (T (Ω.coupon c q)) = chartCoords (couponVelocity (Ω.coupon c) q w) := by
  have hcont := (Ω.contMDiffOn_coupon c).continuousOn
  have hconv : ∀ x : W.W, Convex ℝ {v : TangentSpace (𝓡∂ (2 + 1)) x |
      (x ∈ (𝓡∂ (2 + 1)).boundary W.W → chartCoords v 0 = 0) ∧
        ∀ q ∈ couponSquare, Ω.coupon c q = x →
          chartCoords v = chartCoords (couponVelocity (Ω.coupon c) q w)} := by
    intro x v hv v' hv' a b ha hb hab
    refine ⟨fun hx => ?_, fun q hq hx => ?_⟩
    · show a * chartCoords v 0 + b * chartCoords v' 0 = 0
      rw [hv.1 hx, hv'.1 hx, mul_zero, mul_zero, add_zero]
    · show a • chartCoords v + b • chartCoords v' = _
      rw [hv.2 q hq hx, hv'.2 q hq hx, ← add_smul, hab, one_smul]
  obtain ⟨T, hT⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡∂ (2 + 1)) (n := (⊤ : ℕ∞))
    (F_fiber := EuclideanSpace ℝ (Fin (2 + 1))) (TangentSpace (𝓡∂ (2 + 1)) : W.W → Type _)
    _ hconv (fun x₀ => by
      by_cases hx₀ : x₀ ∈ Ω.coupon c '' couponSquare
      · obtain ⟨q₀, hq₀, rfl⟩ := hx₀
        obtain ⟨Φ, hΦ, hΦe⟩ := Ω.exists_partialDiffeomorph_coupon c hq₀
        obtain ⟨G, hG, hqG, hGs⟩ := mem_nhdsWithin.1 hΦe
        let G' : Set (ℝ × ℝ) := G ∩ (fun q => (q, (0 : ℝ))) ⁻¹' Φ.source
        have hG' : IsOpen G' := hG.inter (Φ.open_source.preimage (by fun_prop))
        have hcl : IsClosed (Ω.coupon c '' (couponSquare \ G')) :=
          ((isCompact_couponSquare.diff hG').image_of_continuousOn
            (hcont.mono sdiff_subset)).isClosed
        have hx₀ : Ω.coupon c q₀ ∉ Ω.coupon c '' (couponSquare \ G') := by
          rintro ⟨q, hq, h⟩
          obtain rfl := (Ω.coupon_injective c c q hq.1 q₀ hq₀ h).2
          exact hq.2 ⟨hqG, hΦ⟩
        refine ⟨Φ.target ∩ (𝓡∂ (2 + 1)).interior W.W ∩ (Ω.coupon c '' (couponSquare \ G'))ᶜ,
          inter_mem (inter_mem (Φ.open_target.mem_nhds ?_) (((𝓡∂ (2 + 1)).isOpen_interior
            (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds (Ω.isInteriorPoint_coupon c hq₀)))
              (hcl.isOpen_compl.mem_nhds hx₀), _,
          (contMDiffOn_pushforward Φ (w, 0)).mono fun x hx => hx.1.1, ?_⟩
        · rw [← hΦe.self_of_nhdsWithin hq₀]
          exact Φ.map_source hΦ
        · rintro x ⟨⟨-, hxi⟩, hxG⟩
          refine ⟨fun hx => ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hxi
            hx).elim, ?_⟩
          rintro q hq rfl
          have hqG' : q ∈ G' := by_contra fun h => hxG ⟨q, ⟨hq, h⟩, rfl⟩
          have hq0 : Φ (q, 0) = Ω.coupon c q := hGs ⟨hqG'.1, hq⟩
          have h1 : Φ.symm (Ω.coupon c q) = (q, 0) := by
            rw [← hq0]
            exact Φ.left_inv hqG'.2
          let D (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
            mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) Φ p
          show D (Φ.symm (Ω.coupon c q)) (w, 0) = _
          rw [h1]
          have h2 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (𝓡∂ (2 + 1)) Φ (q, (0 : ℝ)) (D (q, 0)) :=
            ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hqG'.2)).mdifferentiableAt
              (by simp)).hasMFDerivAt
          have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun q : ℝ × ℝ => (q, (0 : ℝ))) q
              (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) :=
            ((ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ).hasFDerivAt (x := q)).hasMFDerivAt
          have h4 := ((h2.comp q h3).hasMFDerivWithinAt (s := couponSquare)).congr_of_eventuallyEq
            (f₁ := Ω.coupon c) (by
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hG'.mem_nhds hqG')]
                with q' hq' hq''
              exact (hGs ⟨hq''.1, hq'⟩).symm) hq0.symm
          rw [couponVelocity, h4.mfderivWithin
            (uniqueDiffOn_couponSquare q hq).uniqueMDiffWithinAt]
          rfl
      · exact ⟨(Ω.coupon c '' couponSquare)ᶜ,
          (isCompact_couponSquare.image_of_continuousOn hcont).isClosed.isOpen_compl.mem_nhds hx₀,
          fun _ => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ (2 + 1)))).contMDiffOn,
          fun x hx => ⟨fun _ => rfl, fun q hq h => (hx ⟨q, hq, h⟩).elim⟩⟩)
  exact ⟨fun x => T x, ⟨T.contMDiff, fun x hx => (hT x).1 hx⟩, fun q hq => (hT _).2 q hq rfl⟩

/-- The lines of a coupon are integral curves of a field that restricts to their direction. -/
theorem isMIntegralCurveOn_coupon (Ω : FramedGraph W ι κ) (c : κ) {w : ℝ × ℝ}
    {T : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x}
    (hT : ∀ q ∈ couponSquare,
      chartCoords (T (Ω.coupon c q)) = chartCoords (couponVelocity (Ω.coupon c) q w))
    (q : ℝ × ℝ) {I : Set ℝ} (hI : ∀ σ ∈ I, q + σ • w ∈ couponSquare) :
    IsMIntegralCurveOn (fun σ : ℝ => Ω.coupon c (q + σ • w)) T I := by
  intro σ hσ
  have h1 := ((Ω.contMDiffOn_coupon c).mdifferentiableOn (by simp) _ (hI σ hσ)).hasMFDerivWithinAt
  have h2 : HasFDerivAt (fun σ : ℝ => q + σ • w) ((1 : ℝ →L[ℝ] ℝ).smulRight w) σ :=
    ((hasFDerivAt_id σ).smul_const w).const_add q
  have h3 := h1.comp σ h2.hasMFDerivAt.hasMFDerivWithinAt (fun σ hσ => hI σ hσ)
  refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  show couponVelocity (Ω.coupon c) (q + σ • w) ((1 : ℝ) • w) = (1 : ℝ) • T _
  rw [one_smul, one_smul]
  exact (hT _ (hI σ hσ)).symm

end FramedGraph

end FurtherTheory.GraphHQFT

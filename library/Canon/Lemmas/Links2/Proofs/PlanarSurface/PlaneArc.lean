/-
The plane curves that are arcs of the marked disc, and the official transversal arcs.
-/
import Canon.Lemmas.Links2.Proofs.PlanarSurface.PlaneMulticurve
import Canon.Lemmas.Links2.SimpleCurveStrands
import Canon.Lemmas.Manifold.PointsInto
import Canon.Other.Proofs.Lemmas.Skein.MarkedDisc.Arcs
import Canon.Published2.MarkedSurface.TransversalArc

/-!
# Arcs of the marked disc in plane coordinates

The proofs describe an arc of the closed unit disc with marked points by a smooth plane curve
(`Canon.discSurface.IsPlaneArc`): its ends are marked points on the unit circle, where it is not
tangent to the circle, and between them it runs through the open disc and does not meet itself.
If the two ends are one marked point, the curve leaves it along two different rays.  These are
exactly the smooth plane curves that are, between the parameters `0` and `1`, official transversal
arcs (`Published2.MarkedSurface.IsTransversalArc`) of the official marked disc
(`Published2.PlanarSurface.markedDisc`) which run through its interior and are transverse
(`Skein.IsTransverseMulticurve`) and crossingless (`Published2.MarkedSurface.IsCrossingless`).

## Main result

* `Published2.Links.PlanarSurface.isPlaneArc_iff`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open TopologicalFour (ClosedDisc)
open Surface.CircleDomain (planeEquiv)
open Skein.HomotopicMulticurves (MarkedCurve)
open Canon (SmoothDisc discSurface)
open Canon.SmoothDisc (clamp)
open Canon.MarkedSurface (endParam)
open Published2.MarkedSurface (IsCrossingless IsTransversalArc)

namespace Published2.Links.PlanarSurface

/-- At a point of the unit circle the vectors tangent to the boundary of the disc are those
perpendicular to the radius. -/
private theorem mem_boundaryTangentSpace_iff {x : ClosedDisc} (hx : ‖x.val‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) : v ∈ _root_.Manifold.boundaryTangentSpace (𝓡∂ 2) x ↔
      inner ℝ x.val (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val x v) = 0 := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val x
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ((innerSL ℝ x.val).comp D).toLinearMap
  have hle : _root_.Manifold.boundaryTangentSpace (𝓡∂ 2) x ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ε, hε, p, hp, hb, hp0, rfl⟩
    have h0 : Ioo (-ε) ε ∈ nhds (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    subst hp0
    have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) p 0 (mfderiv 𝓘(ℝ) (𝓡∂ 2) p 0) :=
      ((hp.contMDiffAt h0).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((ClosedDisc.contMDiff_val (p 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    obtain ⟨l, hl, h3⟩ : ∃ l : ℝ →L[ℝ] ℂ, l 1 = D (mfderiv 𝓘(ℝ) (𝓡∂ 2) p 0 (1 : ℝ)) ∧
        HasFDerivAt (ClosedDisc.val ∘ p) l 0 := ⟨_, rfl, (h2.comp 0 h1).hasFDerivAt⟩
    have h4 : HasDerivAt (fun t => ‖(ClosedDisc.val ∘ p) t‖ ^ 2) 0 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem h0 fun t ht => by
          simp only [Function.comp]
          rw [(ClosedDisc.isBoundaryPoint_iff (p t)).1 (hb t ht), one_pow])
    have h5 := (mul_eq_zero.1 (h3.hasDerivAt.norm_sq.unique h4)).resolve_left two_ne_zero
    rw [hl] at h5
    exact h5
  refine ⟨fun h => hle h, fun h => ?_⟩
  have hm := fun w => _root_.Manifold.mem_boundaryTangentSpace_iff (W := ClosedDisc)
    ((ClosedDisc.isBoundaryPoint_iff x).2 hx) w
  by_contra hv
  rw [hm] at hv
  obtain ⟨w, hw⟩ : ∃ w, D w = x.val := (ClosedDisc.bijective_mfderiv_val x).surjective x.val
  have h1 : L (w - (w 0 / v 0) • v) = 0 := hle ((hm _).2 (by simp [hv]))
  rw [map_sub, map_smul, show L v = 0 from h, smul_zero, sub_zero] at h1
  have h2 : L w = inner ℝ x.val x.val := congrArg (inner ℝ x.val) hw
  rw [h1, real_inner_self_eq_norm_sq, hx] at h2
  norm_num at h2

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {M : Set ClosedDisc}
  {γ : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- An arc of the disc is tangent to the boundary at an end exactly when the plane curve is
perpendicular to the radius there. -/
private theorem outward_mem_iff {c : MarkedCurve (𝓡∂ 2) ClosedDisc M} (hl : c.loop = false)
    (hγ : ContDiff ℝ ∞ γ) (hc : ∀ t ∈ Icc (0 : ℝ) 1, planeEquiv (c.toFun t).val = γ t) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hn : ‖γ t‖ = 1) :
    c.outward t ∈ _root_.Manifold.boundaryTangentSpace (𝓡∂ 2) (c.toFun t) ↔
      γ t 0 * deriv γ t 0 + γ t 1 * deriv γ t 1 = 0 := by
  have hd : MarkedCurve.domain c.loop = Icc 0 1 := by rw [hl]; rfl
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, (c.toFun u).val = planeEquiv.symm (γ u) := fun u hu => by
    rw [← hc u hu, planeEquiv.symm_apply_apply]
  have hinner : ∀ v w : EuclideanSpace ℝ (Fin 2),
      inner ℝ (planeEquiv.symm v) (planeEquiv.symm w) = v 0 * w 0 + v 1 * w 1 := fun v w => by
    refine (Complex.orthonormalBasisOneI.repr.symm.inner_map_map v w).trans ?_
    simp [PiLp.inner_apply, mul_comm]
  have hD : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val (c.toFun t)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc 0 1) t (1 : ℝ)) = planeEquiv.symm (deriv γ t) := by
    have h1 := mfderiv_comp_mfderivWithin t
      ((ClosedDisc.contMDiff_val (c.toFun t)).mdifferentiableAt (by simp))
      ((hd ▸ c.2.2.2.1 : ContMDiffOn _ _ _ c.toFun (Icc 0 1)) t ht |>.mdifferentiableWithinAt
        (by simp)) hu.uniqueMDiffWithinAt
    have h2 : HasDerivWithinAt (ClosedDisc.val ∘ c.toFun) (planeEquiv.symm (deriv γ t))
        (Icc 0 1) t := ((planeEquiv.symm.hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt).congr hval (hval t ht)
    rw [mfderivWithin_eq_fderivWithin] at h1
    have h3 := DFunLike.congr_fun h1 (1 : ℝ)
    exact h3.symm.trans (h2.derivWithin hu)
  have hx : ‖(c.toFun t).val‖ = 1 := by
    rw [hval t ht, ← hn]
    exact Complex.orthonormalBasisOneI.repr.symm.norm_map _
  have hneg : ∀ (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (v : EuclideanSpace ℝ (Fin 2)),
      inner ℝ (c.toFun t).val (D (if t = 1 then -v else v)) = 0 ↔
        inner ℝ (c.toFun t).val (D v) = 0 := fun D v => by
    split_ifs
    · rw [map_neg, inner_neg_right, neg_eq_zero]
    · rfl
  refine (mem_boundaryTangentSpace_iff hx _).trans ?_
  rw [MarkedCurve.outward, hd, ← hinner, ← hval t ht, ← hD]
  exact hneg _ _

/-- The points of a plane curve on the unit circle are the points of the arc on the boundary. -/
private theorem mem_boundary_iff {c : MarkedCurve (𝓡∂ 2) ClosedDisc M}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, planeEquiv (c.toFun t).val = γ t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c.toFun t ∈ (𝓡∂ 2).boundary ClosedDisc ↔ ‖γ t‖ = 1 := by
  rw [← hc t ht]
  exact (ClosedDisc.isBoundaryPoint_iff _).trans
    (Complex.orthonormalBasisOneI.repr.norm_map (c.toFun t).val).symm.congr_left

open Classical in
/-- **Plane arcs.** A plane curve satisfies the conditions of the proofs for an arc of the disc with
the marked points `P` exactly when it is smooth and is, between the parameters `0` and `1`, an
official transversal arc, transverse and without crossings, through the interior of the official
disc whose marked points are the points of `P` on the unit circle, read in plane coordinates. -/
theorem isPlaneArc_iff {P : Finset SmoothDisc} : discSurface.IsPlaneArc P γ ↔ ContDiff ℝ ∞ γ ∧
    ∃ c : MarkedCurve (𝓡∂ 2) ClosedDisc (Published2.PlanarSurface.markedDisc
        ((P.filter fun p => ‖p.val‖ = 1).map discDiffeomorph.toEquiv.toEmbedding)).marked,
      (IsTransversalArc c ∧ Skein.IsTransverseMulticurve {c} ∧ IsCrossingless {c} ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, c.toFun t ∉ (𝓡∂ 2).boundary ClosedDisc) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, planeEquiv (c.toFun t).val = γ t := by
  set Q := P.filter fun p => ‖p.val‖ = 1
  have hQ1 : ∀ p ∈ Q, ‖p.val‖ = 1 := fun p hp => (Finset.mem_filter.1 hp).2
  constructor
  · intro h
    have h' : discSurface.IsPlaneArc Q γ := { h with
      end_mem := fun b => Finset.mem_filter.2 ⟨h.end_mem b, by
        rw [Canon.SmoothDisc.val_clamp (h.end_norm b).le, h.end_norm b]⟩ }
    obtain ⟨-, X, c, hX, hc⟩ := isPlaneMulticurve_iff.1 (.of_arc hQ1 h')
    obtain ⟨hl, hc⟩ := hc 0
    have hinj : InjOn (c 0).toFun (Ioo 0 1) := fun t ht u hu e => h.injOn ht hu (by
      rw [← hc t (Ioo_subset_Icc_self ht), ← hc u (Ioo_subset_Icc_self hu), e])
    have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, t = endParam b := by
      rintro t (rfl | rfl)
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    have hb : ∀ b, endParam b ∈ Icc (0 : ℝ) 1 := Canon.MarkedSurface.endParam_mem_paramDomain
    refine ⟨h.smooth, c 0, ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, ?_,
      (MarkedSurface.isCrossingless_singleton_iff hl).2 hinj, fun t ht => ?_⟩, hc⟩
    · obtain ⟨b, rfl⟩ := hend t ht
      exact ⟨(MarkedSurface.mem_marked_iff hl (hb b)).2 ht,
        (mem_boundary_iff hc (hb b)).2 (h.end_norm b)⟩
    · obtain ⟨b, rfl⟩ := hend t ht
      exact (outward_mem_iff hl h.smooth hc (hb b) (h.end_norm b)).not.2 (h.end_radial b)
    · have := X.transverse
      rwa [hX] at this
    · rw [mem_boundary_iff hc (Ioo_subset_Icc_self ht)]
      exact (h.inner_norm t ht).ne
  · rintro ⟨hγ, c, ⟨hc, hX, hi, hint⟩, hval⟩
    have hl : c.loop = false := Bool.eq_false_iff.2 fun hl =>
      c.2.2.2.2.2.2 0 (.inl hl) (hc.mem_inter 0 (.inl rfl)).1
    have hb : ∀ b, endParam b ∈ Icc (0 : ℝ) 1 := Canon.MarkedSurface.endParam_mem_paramDomain
    have hb1 : ∀ b, endParam b = 0 ∨ endParam b = 1 := by
      rintro (_ | _)
      exacts [.inl rfl, .inr rfl]
    have hn : ∀ b, ‖γ (endParam b)‖ = 1 := fun b =>
      (mem_boundary_iff hval (hb b)).1 (hc.mem_inter _ (hb1 b)).2
    have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1 := fun t ht => by
      rw [← hval t ht]
      exact (Complex.orthonormalBasisOneI.repr.norm_map _).trans_le (c.toFun t).norm_val_le
    have hd : IsDiscCurve true γ := ⟨hγ, nofun,
      fun t ht => (hle t (Ioo_subset_Icc_self ht)).lt_of_ne
        ((mem_boundary_iff hval (Ioo_subset_Icc_self ht)).not.1 (hint t ht)),
      fun _ => hn, fun _ b =>
        (outward_mem_iff hl hγ hval (hb b) (hn b)).not.1 (hc.outward_notMem _ (hb1 b))⟩
    have h : discSurface.IsPlaneMulticurve Q (n := 1) (fun _ => true) fun _ => γ :=
      isPlaneMulticurve_iff.2 ⟨fun _ => hd, ⟨{c}, hX⟩, fun _ => c, rfl, fun _ => ⟨hl, hval⟩⟩
    have hinj := (MarkedSurface.isCrossingless_singleton_iff hl).1 hi
    refine ⟨hγ, h.deriv_ne 0, h.end_norm 0 rfl,
      fun b => (Finset.mem_filter.1 (h.end_mem 0 rfl b)).1, h.end_radial 0 rfl, h.inner_norm 0,
      fun t ht u hu e => hinj ht hu ?_, fun e r hr => ?_⟩
    · exact ClosedDisc.ext (planeEquiv.injective ((hval t (Ioo_subset_Icc_self ht)).trans
        (e.trans (hval u (Ioo_subset_Icc_self hu)).symm)))
    · simpa [endParam] using h.rays 0 0 rfl rfl false true e (by simp) r hr

end Published2.Links.PlanarSurface

/-
Skein functions vanish on the circle closures of split links.
-/
import Canon.Knot.SplitLink
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.DualTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereComplement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereTriangle

/-!
# Split links

A sphere between the components of a link does not separate a circle closure of the link less the
surface.  So a circle off the surface crosses it once, and skein functions are zero on the closure.

## Main results

* `FurtherProofs.InstantonKnot.Marked.IsSkeinFunction.apply_eq_zero_of_isSplitLink`
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot LaurentPolynomial

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- **Skein functions vanish on the circle closures of split links.** -/
theorem Marked.IsSkeinFunction.apply_eq_zero_of_isSplitLink {χ : Marked → ℤ[T;T⁻¹]}
    (hχ : Marked.IsSkeinFunction χ) {m : ℕ} {L : Link (𝓡 3) R3 m} (hL : L.IsSplitLink) {A : Marked}
    (hA : A.Closes L.toSphere) : χ A = 0 := by
  obtain ⟨L', p, r, S, hLL', ⟨i, hi⟩, ⟨j, hj⟩, hin, hout⟩ := hL
  have hr : 0 < r := dist_nonneg.trans_lt (hin i hi 0)
  -- a sphere in the 3-sphere, with coordinates
  let e : R3 → R3 := fun x => p + r • x
  have hdist : ∀ x, dist (e x) p = r * ‖x‖ := fun x => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  have hei : Function.Injective e := fun x y h => smul_right_injective _ hr.ne' (add_left_cancel h)
  have hes : ContDiff ℝ ∞ e := contDiff_const.add (contDiff_const_smul r)
  have heo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) e :=
    fun x => by
      have h1 : ∀ v, fderiv ℝ e x v = r • v := fun v => by
        rw [fderiv_const_add, fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
        rfl
      have h2 : (fun j => fderiv ℝ e x (EuclideanSpace.single j (1 : ℝ))) =
          fun j => r • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis j :=
        funext fun j => by rw [h1]; simp
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, h2,
        AlternatingMap.map_smul_univ, Module.Basis.det_self]
      simp [hr]
  let s : R3 → S3 := stereoInv ∘ e
  have hsi : Function.Injective s := stereoInv_injective.comp hei
  have hso : (Manifold.Orientation.euclidean 3).Preserves o3 s := fun x =>
    (preserves_stereoInv _).comp (heo x) (contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hes.contMDiff.mdifferentiableAt (by simp))
  have hss : ContMDiff (𝓡 3) (𝓡 3) ∞ s := contMDiff_stereoInv.comp hes.contMDiff
  have hsd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3)) (.of_forall fun y => hss y)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hso x))
  -- a shell off the link
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ x, |‖x‖ - 1| ≤ δ → s x ∉ L'.toSphere.carrier := by
    obtain ⟨a, ha, hmin⟩ := L'.isCompact_carrier.exists_forall_le' (f := fun q => |dist q p - r|)
      (a := 0) (by fun_prop) fun q hq => by
        obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hq
        rw [abs_pos, sub_ne_zero]
        by_cases hk : k ∈ S
        · exact (hin k hk t).ne
        · exact (hout k hk t).ne'
    refine ⟨min (1 / 2) (a / (2 * r)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), fun x hx h => ?_⟩
    rw [Link.carrier_toSphere] at h
    obtain ⟨q, hq, hqx⟩ := h
    obtain rfl := stereoInv_injective hqx
    have h1 := hmin _ hq
    have h2 := mul_le_mul_of_nonneg_left (hx.trans (min_le_right _ _)) hr.le
    have h3 : r * (a / (2 * r)) = a / 2 := by field_simp
    rw [hdist, show r * ‖x‖ - r = r * (‖x‖ - 1) by ring, abs_mul, abs_of_pos hr] at h1
    linarith
  have hshell : IsClosed (s '' {x | |‖x‖ - 1| ≤ δ}) := by
    refine (IsCompact.image ((isCompact_closedBall (0 : R3) 2).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun x hx => ?_) hss.continuous).isClosed
    rw [mem_closedBall_zero_iff]
    linarith [(abs_le.1 (show |‖x‖ - 1| ≤ δ from hx)).2]
  -- a closure along a thin tube
  obtain ⟨T, -, hTo, hT⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L'.toSphere
    hshell.isOpen_compl fun y hy => by
      rintro ⟨x, hx, rfl⟩
      exact hδ x hx hy
  obtain ⟨incl, act, h⟩ := hA.exists_isCircleClosure
    (Link.equivalent_toSphere_iff.2 hLL'.equivalent) T hTo
  have hsT : ∀ x, |‖x‖ - 1| ≤ δ → s x ∉ T.closedTube := fun x hx h' => hT h' ⟨x, hx, rfl⟩
  have hsE : T.closedTubeᶜ ⊆ T.exterior := compl_subset_compl.2 <|
    iUnion_mono fun k => image_mono (prod_mono_right ball_subset_closedBall)
  have hβ : IsSphereShell A.orientation (incl ∘ s) δ :=
    ⟨hδ0, hδ1, h.injOn.comp hsi.injOn fun x hx => hδ x (le_of_lt hx),
      fun x hx => (hsd x).comp _ _ (h.isLocalDiffeomorphAt _ (hδ x hx.le)),
      fun x hx => (h.preservesAt _ (hδ x hx.le)).comp (hso x)
        ((h.isLocalDiffeomorphAt _ (hδ x hx.le)).contMDiffAt.mdifferentiableAt (by simp))
        (hss.mdifferentiableAt (by simp))⟩
  have hsph : ∀ x ∈ sphere (0 : R3) 1, |‖x‖ - 1| ≤ δ := fun x hx => by
    rw [mem_sphere_zero_iff_norm.1 hx, sub_self, abs_zero]
    exact hδ0.le
  -- the sphere does not separate the closure less the surface
  have hS : IsClosed (s '' sphere 0 1) := ((isCompact_sphere 0 1).image hss.continuous).isClosed
  have hes' : ∀ q, ∃ x, e x = q := fun q => ⟨r⁻¹ • (q - p), by
    show p + r • r⁻¹ • (q - p) = q
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  have hrank : ∀ k : ℕ, 1 < k → 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin k)) := fun k hk => by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hk
  have : PreconnectedSpace S3 :=
    Subtype.preconnectedSpace (isPreconnected_sphere (hrank 4 (by norm_num)) 0 1)
  have hGc := h.isPathConnected_diff (S := s '' sphere 0 1) (U := s '' ball 0 1)
    (V := (s '' closedBall 0 1)ᶜ) hS (by
      rintro _ ⟨x, hx, rfl⟩
      exact interior_maximal hsE T.isCompact_closedTube.isClosed.isOpen_compl
        (hsT x (hsph x hx))) (by
      ext y
      by_cases hy : y ∈ s '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hy
        refine iff_of_true (Or.inl ⟨x, hx, rfl⟩) ?_
        rintro ⟨x', hx', e'⟩
        obtain rfl := hsi e'
        exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx')
      · simp [← ball_union_sphere, image_union, hy])
    ((convex_ball 0 1).isPreconnected.image _ hss.continuous.continuousOn)
    (Manifold3.isPreconnected_compl_image_closedBall (hrank 3 (by norm_num))
      (.of_continuous_injective_isOpenMap hss.continuous hsi hsd.isOpenMap)) (by
      obtain ⟨x, hx⟩ := hes' (L' i 0)
      refine ⟨s x, ⟨x, ?_, rfl⟩, mem_iUnion.2 ⟨i, 0, congrArg stereoInv hx.symm⟩⟩
      have h1 := hin i hi 0
      rw [← hx, hdist] at h1
      rw [mem_ball_zero_iff]
      nlinarith) (by
      obtain ⟨x, hx⟩ := hes' (L' j 0)
      refine ⟨s x, ?_, mem_iUnion.2 ⟨j, 0, congrArg stereoInv hx.symm⟩⟩
      rintro ⟨x', hx', e'⟩
      obtain rfl := hsi e'
      have h1 := hout j hj 0
      rw [← hx, hdist] at h1
      rw [mem_closedBall_zero_iff] at hx'
      nlinarith)
  have hsurf : ∀ x, |‖x‖ - 1| ≤ δ → A.surface (incl (s x)) = -1 := fun x hx =>
    h.surface_incl _ (hsE (hsT x hx))
  have hi : ContinuousOn incl L'.toSphere.carrierᶜ := fun x hx =>
    (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hTL : ∀ {t : ℝ} {w : ℂ}, w ≠ 0 → T j (t, w) ∉ L'.toSphere.carrier := fun {t w} hw h' => by
    obtain ⟨k, t', h'⟩ := mem_iUnion.1 h'
    rw [← T.core] at h'
    exact hw (T.injective h').2.1.symm
  -- a meridian, and a circle that crosses the sphere once
  have hmer : ∀ z : Circle, incl (T j (0, z)) ∈ {y | A.surface y ≠ 1} \ incl '' (s '' sphere 0 1) :=
    fun z => by
      have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
      constructor
      · rw [mem_ofPred_eq, h.surface_incl _ (T.apply_mem_exterior_iff.2 (Circle.norm_coe z).ge)]
        norm_num
      · rintro ⟨_, ⟨x, hx, rfl⟩, e'⟩
        have h1 := h.injOn (hδ x (hsph x hx)) (hTL hz) e'
        exact hsT x (hsph x hx) (h1 ▸ mem_iUnion.2 ⟨j, _, ⟨mem_univ _,
          mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩, rfl⟩)
  have hF : ContinuousOn (fun w : ℂ => A.grading (incl (T j (0, w)))) {0}ᶜ :=
    A.contMDiff_grading.continuous.comp_continuousOn
      (hi.comp ((T.continuous j).comp (by fun_prop)).continuousOn fun w hw => hTL hw)
  obtain ⟨n, c, -, -, hc, -⟩ := A.isTransverseCurve
  obtain ⟨R, K, T', ε, ρ, hR, hT'o, hT', hG, hT'c, hη⟩ := hβ.exists_isDualTube
    ((isOpen_ne_fun A.contMDiff_surface.continuous continuous_const).sdiff
      ((hS.isCompact.image_of_continuousOn (hi.mono fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hδ x (hsph x hx))).isClosed)) hGc (fun x hx => by
      refine ⟨fun h1 h2 => h1.2 ⟨s x, ⟨x, mem_sphere_zero_iff_norm.2 h2, rfl⟩, rfl⟩,
        fun h1 => ⟨fun h2 => ?_, ?_⟩⟩
      · exact absurd ((hsurf x hx.le).symm.trans h2) (by norm_num)
      · rintro ⟨_, ⟨x', hx', rfl⟩, e'⟩
        obtain rfl := hsi (h.injOn (hδ x' (hsph x' hx')) (hδ x hx.le) e')
        exact h1 (mem_sphere_zero_iff_norm.1 hx'))
    A.contMDiff_grading.continuous A.norm_grading (γ := fun z => incl (T j (0, z)))
    (hi.comp_continuous ((T.continuous j).comp (by fun_prop)) fun z => hTL (Circle.coe_ne_zero z))
    hmer ((h.grading_incl j).trans (sameClassOn_half hF fun w => A.norm_grading _).symm) c
  refine hχ.apply_eq_zero_of_isDualTube hR hT'o hT' (fun q hq => ?_) hη fun q hq => ?_
  · rcases hG q (by linarith) with h1 | ⟨x, hx, h1⟩
    · exact h1.1
    · rw [← h1, Function.comp_apply, hsurf x (hsph x hx)]
      norm_num
  · rw [hc, mem_iUnion, not_exists]
    exact hT'c q hq

end FurtherProofs.InstantonKnot

end

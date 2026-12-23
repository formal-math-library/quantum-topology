/-
A bend is a stabilisation up to ambient isotopy.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Compressor
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Heegaard.Stable.Isotopy
import Canon.Bridge.Proofs.Heegaard.Stable.TubeModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.SphereBall

/-!
# Bends are stabilisations

In the chart of a bend of a flat side `U` the model of the birth is isotopic, with support in
that chart, to the model of a stabilisation read in the coordinates of `modelCoord`. These
coordinates, compressed into a ball, give a parametrised copy of space in which the closure of
`U` is the lower half-space; the image of the bent side under the isotopy is that closure with
the tube attached.

## Main results

* `Bridge.Stable.IsFlatSide.isOpen`, `Bridge.Stable.IsFlatSide.interior_closure`.
* `Bridge.Stable.exists_isStabilisation_of_isBend`: the stabilisation.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.Bridge.Stable

open _root_.Bridge.Stable
open FurtherProofs.RationalSurgery
open Canon Canon.BirthModel Bridge.HeegaardStable

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A flat side is open. -/
theorem IsFlatSide.isOpen {U : Set M} (hU : IsFlatSide U) : IsOpen U := by
  refine disjoint_frontier_iff_isOpen.1 (disjoint_left.2 fun x hxU hx => ?_)
  obtain ⟨e, -, hxe, hex, hside⟩ := hU.2 x hxU
  simpa [hex] using (hside x hxe).1 hx

variable [IsManifold (𝓡 3) ∞ M]

/-- In a chart in which a set is the negative side of a regular function its closure is where
that function is not positive. -/
theorem mem_closure_iff_nonpos {U : Set M} {e : OpenPartialHomeomorph M Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {L : Space → ℝ} (hL : ContDiff ℝ ∞ L)
    (hreg : ∀ p, L p = 0 → fderiv ℝ L p ≠ 0) (hU : ∀ y ∈ e.source, y ∈ U ↔ L (e y) < 0)
    {x : M} (hx : x ∈ e.source) : x ∈ closure U ↔ L (e x) ≤ 0 := by
  rw [closure_eq_self_union_frontier]
  refine ⟨fun h => h.elim (fun h => ((hU x hx).1 h).le)
    fun h => (apply_eq_zero_of_mem_frontier hL.continuous hU hx h).le, fun h => ?_⟩
  rcases h.lt_or_eq with h | h
  · exact Or.inl ((hU x hx).2 h)
  obtain ⟨e', -, hxe, hex, hsub, hL'⟩ :=
    exists_chart_coord he isOpen_univ hL.contDiffOn hx (mem_univ _) h (hreg _ h)
  exact Or.inr (mem_frontier_of_apply_eq_zero
    (fun y hy => by rw [hL' y hy]; exact hU y (hsub hy)) hxe (by simp [hex]))

/-- A flat side is the interior of its closure. -/
theorem IsFlatSide.interior_closure {U : Set M} (hU : IsFlatSide U) :
    interior (closure U) = U := by
  refine Subset.antisymm (fun x hx => ?_) (hU.isOpen.subset_interior_iff.2 subset_closure)
  by_contra hxU
  obtain ⟨e, he, hxe, hex, hside⟩ :=
    hU.2 x ⟨interior_subset hx, fun h => hxU (interior_subset h)⟩
  set P : Space →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hP : ∀ p, fderiv ℝ P p ≠ 0 := fun p h => by
    rw [P.fderiv] at h
    simpa [P] using DFunLike.congr_fun h (EuclideanSpace.single 0 1)
  refine hP (e x) (IsLocalMax.fderiv_eq_zero ?_)
  have hn : e '' (interior (closure U) ∩ e.source) ∈ 𝓝 (e x) :=
    (e.isOpen_image_of_subset_source (isOpen_interior.inter e.open_source)
      inter_subset_right).mem_nhds ⟨x, ⟨hx, hxe⟩, rfl⟩
  filter_upwards [hn] with p hp
  obtain ⟨y, ⟨hy, hye⟩, rfl⟩ := hp
  have := (mem_closure_iff_nonpos he P.contDiff (fun p _ => hP p) hside hye).1 (interior_subset hy)
  simpa [P, hex] using this

/-- Above the plane the model of a stabilisation lies in the ball of radius `20`. -/
theorem norm_le_of_mem_stabilisationModel {z : Space}
    (hz : z ∈ Manifold3.stabilisationModel standardProfile) (h2 : 0 < z 2) : ‖z‖ ≤ 20 := by
  obtain ⟨-, hanti, -, hzero⟩ := standardProfile_spec
  have hn : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have ht : Manifold3.stabilisationTube z ≤ 1 / 16 := by
    rcases hz with h | h | h
    · linarith
    · linarith
    by_contra! hlt
    rw [hzero _ (by linarith)] at h
    nlinarith
  unfold Manifold3.stabilisationTube at ht
  have h1 : z 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z 0 ^ 2 + z 2 ^ 2 - 1)]
  have h02 : z 0 ^ 2 + z 2 ^ 2 - 1 ≤ 1 := by nlinarith [sq_nonneg (z 1)]
  nlinarith [norm_nonneg z]

/-- The coordinates carry the ball of radius `128` over that of radius `21`. -/
theorem norm_modelCoord_symm_le {y : Space} (hy : ‖y‖ < 21) : ‖modelCoord.symm y‖ ≤ 128 := by
  set p := modelCoord.symm y with hp
  have hyp : y = modelCoord p := (modelCoord.apply_symm_apply y).symm
  obtain ⟨e0, e1, e2⟩ := modelCoord_apply p
  have hn : ∀ q : Space, ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := fun q => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h21 : ‖modelCoord p‖ ^ 2 < 441 := by
    rw [← hyp]
    nlinarith [norm_nonneg y]
  rw [hn, e0, e1, e2, mul_pow, mul_pow, scale_bounds.2.2] at h21
  have hp1 : p 1 ^ 2 < 441 := by nlinarith [sq_nonneg (p 2), sq_nonneg (flat 1 (-1) p)]
  have hp2 : p 2 ^ 2 < 588 := by nlinarith [sq_nonneg (p 1), sq_nonneg (flat 1 (-1) p)]
  have hfl : |flat 1 (-1) p| < 25 := by
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  rw [flat_eq, abs_lt] at hfl
  have hp0 : |p 0| < 14 := by
    rw [abs_lt]
    constructor <;> by_contra! hge
    · have := strictMono_cubic.monotone hge
      simp only [cubic] at hfl
      norm_num at this
      nlinarith [sq_nonneg (p 2)]
    · have := strictMono_cubic.monotone hge
      simp only [cubic] at hfl
      norm_num at this
      nlinarith [sq_nonneg (p 1)]
  have : p 0 ^ 2 < 196 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
  nlinarith [hn p, norm_nonneg p]

variable [T2Space M]

/-- A bend of a flat side is, up to an ambient isotopy, a stabilisation of the splitting which
that side cuts. -/
theorem exists_isStabilisation_of_isBend {U V : Set M} (hU : IsFlatSide U) (hb : IsBend U V) :
    ∃ (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K₁ K₂ : Set M), IsIsotopyEnd h ∧
      Manifold3.IsStabilisation (closure U) Uᶜ K₁ K₂ ∧ h '' closure V = K₁ ∧ h '' Vᶜ = K₂ ∧
      h '' frontier V = K₁ ∩ K₂ := by
  have hV := hU.of_isBend hb
  obtain ⟨e, he, hball, hin, hout⟩ := hb
  obtain ⟨F, g, g', -, hF, hg, hg', hg0, hgl, hgr, hgf, hgs⟩ :=
    exists_isotopy_height_stabilisationModel standardProfile_spec
  obtain ⟨h, hh, hhe, hgt, hhout⟩ := exists_chartIsotopy he
    ((closedBall_subset_closedBall (by norm_num : (60 : ℝ) ≤ 128)).trans hball) hg hg' hg0 hgl hgr
    hgf
  obtain ⟨C, hCinj, hC, hC21, hCk, hC20⟩ := exists_compressor (V := Space)
  -- the parametrised copy of space
  set φ : Space → M := fun q => e.symm (modelCoord.symm (C q))
  have htgt : ∀ q, modelCoord.symm (C q) ∈ e.target := fun q =>
    hball (mem_closedBall_zero_iff.2 (norm_modelCoord_symm_le (hC21 q)))
  have hφs : ∀ q, φ q ∈ e.source ∧ modelCoord (e (φ q)) = C q := fun q =>
    ⟨e.map_target (htgt q), by rw [e.right_inv (htgt q), Homeomorph.apply_symm_apply]⟩
  have hφinj : Injective φ := fun a b hab => hCinj <| by rw [← (hφs a).2, ← (hφs b).2, hab]
  set D : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space :=
    { toEquiv := modelCoord.symm.toEquiv
      contMDiff_toFun := contDiff_modelCoord_symm.contMDiff
      contMDiff_invFun := contDiff_modelCoord.contMDiff }
  have hφd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M
      (IsLocalDiffeomorphAt.comp (𝓡 3) Space (hC q) (D.isLocalDiffeomorph _))
      (Manifold.isLocalDiffeomorphAt_chart_symm he (htgt q))
  have hsign : ∀ q, (C q 2 ≤ 0 ↔ q 2 ≤ 0) ∧ (0 ≤ C q 2 ↔ 0 ≤ q 2) := fun q => by
    obtain ⟨k, hk, hkq⟩ := hCk q
    rw [hkq]
    simp [mul_nonpos_iff_pos_imp_nonpos, mul_nonneg_iff_of_pos_left hk, hk, hk.le]
  have hflat : ∀ x, modelCoord (e x) 2 = scale * flat 1 (-1) (e x) := fun x =>
    (modelCoord_apply (e x)).2.2
  -- the closed sides in the chart
  have hcU : ∀ x ∈ e.source, x ∈ closure U ↔ modelCoord (e x) 2 ≤ 0 := fun x hx => by
    rw [mem_closure_iff_nonpos he (contDiff_flat 1 (-1)) (fun p _ => fderiv_flat_ne_zero p)
      (fun y hy => (hin y hy).1) hx, hflat]
    exact ⟨fun h => mul_nonpos_of_nonneg_of_nonpos scale_pos.le h,
      fun h => nonpos_of_mul_nonpos_right h scale_pos⟩
  have hcompl : ∀ x ∈ e.source, x ∈ Uᶜ ↔ 0 ≤ modelCoord (e x) 2 := fun x hx => by
    rw [mem_compl_iff, (hin x hx).1, not_lt, hflat, mul_nonneg_iff_of_pos_left scale_pos]
  have hcV : ∀ x ∈ e.source, x ∈ closure V ↔ height 1 (-1) 0 (e x) ≤ 0 := fun x hx =>
    mem_closure_iff_nonpos he (contDiff_height 1 (-1) 0) (fun p hp => fderiv_height_ne_zero hp)
      (fun y hy => (hin y hy).2) hx
  have hh' : ∀ x ∈ e.source,
      h x ∈ e.source ∧ (x ∈ closure V ↔
        modelCoord (e (h x)) ∈ Manifold3.stabilisationModel standardProfile) := fun x hx => by
    have ht := hgt _ (e.map_source hx)
    rw [hhe x hx, e.right_inv ht, hcV x hx, ← hF, le_iff_lt_or_eq, le_iff_lt_or_eq,
      (hgs (e x)).1, (hgs (e x)).2]
    exact ⟨e.map_target ht, Iff.rfl⟩
  have hfar : ∀ x ∉ e.source, x ∈ closure V ↔ x ∈ closure U := fun x hx => by
    have h46 : closedBall (0 : Space) 46 ⊆ e.target :=
      (closedBall_subset_closedBall (by norm_num)).trans hball
    have hKc : IsClosed (e.symm '' closedBall 0 46) :=
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono h46)).isClosed
    have hxK : x ∉ e.symm '' closedBall 0 46 := by
      rintro ⟨p, hp, rfl⟩
      exact hx (e.map_target (h46 hp))
    simp only [mem_closure_iff_frequently]
    refine frequently_congr ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hxK] with y hy
    exact mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun h =>
      hy ⟨e y, mem_closedBall_zero_iff.2 h.le, e.left_inv hys⟩
  -- the bent side after the isotopy
  have hinj : Injective h := h.injective
  have hK₁ : h '' closure V = closure U ∪ φ '' Manifold3.stabilisationModel standardProfile := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, h x = y := h.surjective y
    rw [hinj.mem_set_image, mem_union]
    by_cases hx : x ∈ e.source
    · obtain ⟨hys, hmem⟩ := hh' x hx
      rw [hmem, hcU _ hys]
      constructor
      · intro hz
        rcases le_or_gt (modelCoord (e (h x)) 2) 0 with h2 | h2
        · exact Or.inl h2
        · refine Or.inr ⟨_, hz, ?_⟩
          simp only [φ]
          rw [hC20 _ (norm_le_of_mem_stabilisationModel hz h2), Homeomorph.symm_apply_apply,
            e.left_inv hys]
      · rintro (h2 | ⟨q, hq, hqy⟩)
        · exact Or.inl h2
        · rw [← hqy, (hφs q).2]
          rcases le_or_gt (q 2) 0 with h2 | h2
          · exact Or.inl ((hsign q).1.2 h2)
          · rwa [hC20 _ (norm_le_of_mem_stabilisationModel hq h2)]
    · rw [hhout x hx, hfar x hx]
      exact ⟨Or.inl, fun h => h.resolve_right fun ⟨q, _, hq⟩ => hx (hq ▸ (hφs q).1)⟩
  have hcl : closure (closure V)ᶜ = Vᶜ := by rw [closure_compl, hV.interior_closure]
  have hK₂ : h '' Vᶜ = closure (h '' closure V)ᶜ := by
    rw [← hcl]
    exact (h.toHomeomorph.image_closure _).trans
      (congrArg closure (image_compl_eq h.toHomeomorph.bijective))
  refine ⟨h, h '' closure V, h '' Vᶜ, hh, ?_, rfl, rfl, ?_⟩
  · obtain ⟨hχ, hanti, h0, hz⟩ := standardProfile_spec
    exact ⟨φ, standardProfile, hχ, hanti, h0, hz, hφd, hφinj,
      ext fun q => by simp [hcU _ (hφs q).1, (hφs q).2, (hsign q).1],
      ext fun q => by
        show φ q ∈ Uᶜ ↔ _
        rw [hcompl _ (hφs q).1, (hφs q).2, (hsign q).2]
        rfl,
      hK₁, hK₂⟩
  · rw [← image_inter hinj, hV.isOpen.frontier_eq]
    rfl

end FurtherProofs.RationalSurgery.Bridge.Stable

end

/-
Planar surfaces in the ball as planar surfaces below a level.
-/
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Domain
import Canon.Lemmas.Knot.SliceLevel
import Canon.Lemmas.Manifold.GermExtension

/-!
# From the ball to a level

A link of `S³` bounds an embedded holed disc in the four-ball, met by the sphere transversely in
its boundary circles alone.  After a rotation the link misses the pole `(0, 0, 0, 1)`, and so
does the holed disc.  The inversion at the pole carries the ball to a half-space and the sphere,
by stereographic projection, to the bounding hyperplane; an affine change of the last coordinate
makes the holed disc a planar surface below the level `1 / 2`, whose boundary is a link of `ℝ³`.

## Main results

* `Kirby.ExoticTrace.exists_isPlanarEmbedding_of_ball`: the planar surface below the level.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}

/-- A point of the holed disc lies off the boundary circles or on one of them. -/
theorem mem_off_or_exists_eq_holeCircle {z : ℂ} (hz : z ∈ roundHoledDisc c r) :
    z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j) ∨ ∃ l t, z = holeCircle c r l t := by
  obtain ⟨hz1, hz2⟩ := hz
  by_cases hb : z ∈ ball (0 : ℂ) 1
  · by_cases hh : z ∈ ⋃ j, closedBall (c j) (r j)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hh
      have hr : ‖z - c j‖ = r j := le_antisymm (by simpa [dist_eq_norm] using hj)
        (not_lt.1 fun h => hz2 (mem_iUnion.2 ⟨j, by simpa [dist_eq_norm] using h⟩))
      refine Or.inr ⟨j.succ, -Complex.arg (z - c j), ?_⟩
      have h := Complex.norm_mul_exp_arg_mul_I (z - c j)
      rw [hr] at h
      simp [holeCircle, h]
    · exact Or.inl ⟨hb, hh⟩
  · have hn : ‖z‖ = 1 :=
      le_antisymm (by simpa using hz1) (not_lt.1 fun h => hb (by simpa using h))
    refine Or.inr ⟨0, Complex.arg z, ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hn] at h
    simpa [holeCircle] using h.symm

/-- The boundary circles of the holed disc lie in it. -/
theorem holeCircle_mem_roundHoledDisc (hd : IsRoundHoledDisc c r) (l : Fin (m + 1)) (t : ℝ) :
    holeCircle c r l t ∈ roundHoledDisc c r := by
  induction l using Fin.cases with
  | zero =>
    have h : ‖holeCircle c r 0 t‖ = 1 := by simp [holeCircle, Complex.norm_exp]
    refine ⟨by simp [h], fun hh => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hh
    have := hd.subset j (ball_subset_closedBall hj)
    simp [h] at this
  | succ j =>
    have h : holeCircle c r j.succ t ∈ sphere (c j) (r j) := by
      simp [holeCircle, Complex.norm_exp, (hd.pos j).le]
    refine ⟨ball_subset_closedBall (hd.subset j (sphere_subset_closedBall h)), fun hh => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hh
    rcases eq_or_ne i j with rfl | hij
    · exact (mem_sphere.1 h).not_lt (mem_ball.1 hi)
    · exact Set.disjoint_left.1 (hd.disjoint hij) (ball_subset_closedBall hi)
        (sphere_subset_closedBall h)

/-- **A planar surface in the ball becomes one below a level.**  Let `D` embed the holed disc in
the four-ball, meeting the sphere transversely in the boundary circles alone, which run along the
components of a link `K` of the three-sphere.  Then there are a planar surface `(f, h)` below the
level `1 / 2` and a link `k` of `ℝ³` running along its boundary circles whose image in the sphere
is isotopic to `K`. -/
theorem exists_isPlanarEmbedding_of_ball (hd : IsRoundHoledDisc c r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : roundHoledDisc c r ⊆ U) {D : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (roundHoledDisc c r))
    (himm : ∀ z ∈ roundHoledDisc c r, Function.Injective (fderiv ℝ D z))
    (hlt : ∀ z ∈ ball (0 : ℂ) 1 \ ⋃ j, closedBall (c j) (r j), ‖D z‖ < 1)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : ∀ l t, D (holeCircle c r l t) = (K l t : EuclideanSpace ℝ (Fin 4)))
    (hout₀ : ∀ z ∈ sphere (0 : ℂ) 1, 0 < fderiv ℝ (fun w => ‖D w‖ ^ 2) z z)
    (hout : ∀ j, ∀ z ∈ sphere (c j) (r j),
      fderiv ℝ (fun w => ‖D w‖ ^ 2) z (z - c j) < 0) :
    ∃ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
      (f : ℂ → EuclideanSpace ℝ (Fin 3)) (h : ℂ → ℝ), IsPlanarEmbedding c r f h ∧
        (∀ l t, k l t = f (holeCircle c r l t)) ∧ K.IsotopicB k.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the rotated surface misses the pole near the holed disc
  obtain ⟨k, A, hk, hiso⟩ := K.exists_rotate_eq_toSphere
  rw [hk] at hiso
  set P := roundHoledDisc c r
  set N : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1 with hN
  set D' : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => A (D z) with hD'
  have hDk : ∀ l t, D' (holeCircle c r l t) = Knot.stereoInv (k l t) := fun l t => by
    simp only [hD']
    rw [hK, ← Knot.Link.coe_rotate_apply K A l t, hk, Knot.Link.toSphere_apply]
  have hD'N : ∀ z ∈ P, D' z ≠ N := fun z hz h => by
    rcases mem_off_or_exists_eq_holeCircle hz with hz' | ⟨l, t, rfl⟩
    · have h1 := hlt z hz'
      rw [← A.norm_map, show A (D z) = N from h, hN] at h1
      simp at h1
    · exact Knot.stereoInv_ne_pole (k l t) ((hDk l t).symm.trans h)
  have hAs : ContDiffOn ℝ ∞ D' U := A.contDiff.comp_contDiffOn hD
  obtain ⟨V, hV, hPV, hVU, hVN⟩ : ∃ V : Set ℂ, IsOpen V ∧ P ⊆ V ∧ V ⊆ U ∧ ∀ z ∈ V, D' z ≠ N :=
    ⟨U ∩ D' ⁻¹' {N}ᶜ, hAs.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton,
      fun z hz => ⟨hsub hz, hD'N z hz⟩, inter_subset_left, fun z hz => hz.2⟩
  have hG : ContDiffOn ℝ ∞ (fun z => Knot.poleInversion (D' z)) V :=
    Knot.contDiffOn_poleInversion.comp (hAs.mono hVU) hVN
  have hG3 : ContDiffOn ℝ ∞ (fun z => Knot.poleInversion (D' z) 3) V :=
    (contDiff_euclidean.1 contDiff_id 3).comp_contDiffOn hG
  -- the heights of the surface are bounded
  obtain ⟨M, hM⟩ :=
    (isCompact_roundHoledDisc c r).exists_bound_of_continuousOn (hG3.continuousOn.mono hPV)
  obtain ⟨C, hC, hC2⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z ∈ P, 2 * |Knot.poleInversion (D' z) 3| < C :=
    ⟨2 * |M| + 1, by positivity, fun z hz => by
      have h1 : |Knot.poleInversion (D' z) 3| ≤ M := hM z hz
      linarith [le_abs_self M]⟩
  set g : ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun z =>
    Knot.toLevel C (Knot.poleInversion (D' z)) - (0, 1 / 2) with hg
  have hgV : ContDiffOn ℝ ∞ g V :=
    ((Knot.contDiff_toLevel C).comp_contDiffOn hG).sub contDiffOn_const
  obtain ⟨χ, hχ, -, hχ1, C₀, hC₀, hC₀V, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near (isCompact_roundHoledDisc c r) hV hPV
  set Φ : ℂ → EuclideanSpace ℝ (Fin 3) × ℝ := fun z => χ z • g z with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ V
    · exact hχ.contDiffAt.smul (hgV.contDiffAt (hV.mem_nhds hz))
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
      filter_upwards [hC₀.isClosed.isOpen_compl.mem_nhds fun h => hz (hC₀V h)] with w hw
      simp [hΦ, hχ0 w hw]
  have hev : ∀ z ∈ P, Φ =ᶠ[𝓝 z] g := fun z hz => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 z hz] with w hw
    simp [hΦ, hw]
  have hval : ∀ z ∈ P, Φ z = g z := fun z hz => (hev z hz).eq_of_nhds
  have hsnd : ∀ z ∈ P, (Φ z).2 = 1 / 2 + Knot.poleInversion (D' z) 3 / C := fun z hz => by
    rw [hval z hz]
    simp [hg, Knot.toLevel]
    ring
  -- a left inverse of the new surface
  set R : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4) := fun x =>
    Knot.poleInversion (Knot.ofLevel C (x + (0, 1 / 2))) with hR
  have hRg : ∀ z, R (g z) = D' z := fun z => by
    simp only [hR, hg, sub_add_cancel]
    rw [Knot.ofLevel_toLevel hC.ne', Knot.poleInversion_poleInversion]
  -- the differential of the height at the boundary
  have hd3 : ∀ z ∈ P, ‖D z‖ = 1 → ∃ a : ℝ, 0 < a ∧ ∀ v,
      fderiv ℝ (fun w => (Φ w).2) z v = a * fderiv ℝ (fun w => ‖D w‖ ^ 2) z v := by
    intro z hz hz1
    set den : ℂ → ℝ := fun w => ‖D' w‖ ^ 2 - 2 * D' w 3 + 1 with hden
    have hden0 : 0 < den z := Knot.norm_sub_pole_sq_pos (hD'N z hz)
    have hDd : DifferentiableAt ℝ D z :=
      (hD.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hD'd : DifferentiableAt ℝ D' z :=
      (hAs.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    have hdend : DifferentiableAt ℝ den z := ((hD'd.norm_sq ℝ).sub
      ((differentiableAt_euclidean.1 hD'd 3).const_mul 2)).add_const 1
    have he : (fun w => (Φ w).2) =ᶠ[𝓝 z]
        fun w => 1 / 2 + C⁻¹ * ((den w)⁻¹ * (‖D w‖ ^ 2 - 1)) := by
      filter_upwards [hev z hz, hV.mem_nhds (hPV hz)] with w hw hwV
      simp only [hw, hg, Knot.toLevel, Prod.snd_sub, Knot.poleInversion_apply_three _ (hVN w hwV)]
      simp only [hden, hD', LinearIsometryEquiv.norm_map]
      ring
    refine ⟨C⁻¹ * (den z)⁻¹, by positivity, fun v => ?_⟩
    have hF : fderiv ℝ (fun w => 1 / 2 + C⁻¹ * ((den w)⁻¹ * (‖D w‖ ^ 2 - 1))) z = _ :=
      (((((hasDerivAt_inv hden0.ne').comp_hasFDerivAt z hdend.hasFDerivAt).mul
        ((hDd.norm_sq ℝ).hasFDerivAt.sub_const 1)).const_mul C⁻¹).const_add (1 / 2)).fderiv
    rw [he.fderiv_eq, hF]
    simp [hz1, mul_assoc]
  refine ⟨k, fun z => (Φ z).1, fun z => (Φ z).2,
    ⟨hd, hΦs.fst, hΦs.snd, fun z hz w hw h => hinj hz hw (A.injective ?_), fun z hz => ?_,
      fun l t => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun j z hz => ?_⟩,
    fun l t => ?_, hiso⟩
  · have h' : g z = g w := by rw [← hval z hz, ← hval w hw]; exact h
    change D' z = D' w
    rw [← hRg z, h', hRg w]
  · have hRd : DifferentiableAt ℝ R (Φ z) := by
      have h1 : Knot.ofLevel C (Φ z + (0, 1 / 2)) ∈ ({N}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := by
        rw [hval z hz, hg]
        simp only [sub_add_cancel, Knot.ofLevel_toLevel hC.ne', mem_compl_iff,
          mem_singleton_iff, hN, Knot.poleInversion_eq_pole]
        exact hD'N z hz
      exact ((Knot.contDiffOn_poleInversion.contDiffAt
          (isOpen_compl_singleton.mem_nhds h1)).differentiableAt (by simp)).comp (Φ z)
        (((Knot.contDiff_ofLevel C).differentiable (by simp)).differentiableAt.comp _
          (differentiableAt_id.add_const _))
    have he : R ∘ Φ =ᶠ[𝓝 z] (A ∘ D) := by
      filter_upwards [hev z hz] with w hw
      simp only [Function.comp_apply, hw, hRg]
      rfl
    have hder := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hRd (hΦs.differentiable (by simp) z),
      fderiv_comp z A.differentiableAt ((hD.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt
        (by simp))] at hder
    intro v w hvw
    refine himm z hz (A.injective ?_)
    have hv := DFunLike.congr_fun hder v
    have hw := DFunLike.congr_fun hder w
    simp only [ContinuousLinearMap.comp_apply, A.fderiv] at hv hw
    change fderiv ℝ Φ z v = fderiv ℝ Φ z w at hvw
    rw [hvw, hw] at hv
    exact hv.symm
  · rw [hsnd _ (holeCircle_mem_roundHoledDisc hd l t),
      (Knot.poleInversion_apply_three_eq_zero_iff
        (hD'N _ (holeCircle_mem_roundHoledDisc hd l t))).2 (by rw [hDk]; simp)]
    simp
  · rw [hsnd z hz]
    have h1 : -(1 / 2) < Knot.poleInversion (D' z) 3 / C := by
      rw [lt_div_iff₀ hC]
      linarith [hC2 z hz, neg_abs_le (Knot.poleInversion (D' z) 3)]
    linarith
  · have hzP : z ∈ P := ⟨ball_subset_closedBall hz.1,
      fun h => hz.2 (iUnion_mono (fun j => ball_subset_closedBall) h)⟩
    rw [hsnd z hzP]
    have hn : ‖D' z‖ < 1 := by simpa [hD'] using hlt z hz
    have hneg : Knot.poleInversion (D' z) 3 < 0 :=
      lt_of_le_of_ne ((Knot.poleInversion_apply_three_nonpos_iff (hD'N z hzP)).2
          (by simpa using hn.le))
        fun h => hn.ne ((Knot.poleInversion_apply_three_eq_zero_iff (hD'N z hzP)).1 h)
    linarith [div_neg_of_neg_of_pos hneg hC]
  · obtain ⟨l, t, rfl⟩ : ∃ l t, z = holeCircle c r l t :=
      (mem_off_or_exists_eq_holeCircle ⟨sphere_subset_closedBall hz, fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        have := hd.subset i (ball_subset_closedBall hi)
        simp_all⟩).resolve_left fun h => by simp_all
    obtain ⟨a, ha, he⟩ := hd3 _ (holeCircle_mem_roundHoledDisc hd l t) (by rw [hK]; simp)
    rw [he]
    exact mul_pos ha (hout₀ _ hz)
  · obtain ⟨l, t, rfl⟩ : ∃ l t, z = holeCircle c r l t :=
      (mem_off_or_exists_eq_holeCircle ⟨ball_subset_closedBall
          (hd.subset j (sphere_subset_closedBall hz)), fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        rcases eq_or_ne i j with rfl | hij
        · exact (mem_sphere.1 hz).not_lt (mem_ball.1 hi)
        · exact Set.disjoint_left.1 (hd.disjoint hij) (ball_subset_closedBall hi)
            (sphere_subset_closedBall hz)⟩).resolve_left fun h =>
        h.2 (mem_iUnion.2 ⟨j, sphere_subset_closedBall hz⟩)
    obtain ⟨a, ha, he⟩ := hd3 _ (holeCircle_mem_roundHoledDisc hd l t) (by rw [hK]; simp)
    rw [he]
    exact mul_neg_of_pos_of_neg ha (hout j _ hz)
  · change k l t = (Φ (holeCircle c r l t)).1
    have hzP := holeCircle_mem_roundHoledDisc hd l t
    rw [hval _ hzP]
    simp only [hg, Prod.fst_sub, sub_zero, Knot.toLevel, hDk]
    rw [Knot.poleInversion_of_norm_eq_one (by simp) (Knot.stereoInv_apply_three_ne_one _),
      Knot.stereoProj_stereoInv]

end Kirby.ExoticTrace

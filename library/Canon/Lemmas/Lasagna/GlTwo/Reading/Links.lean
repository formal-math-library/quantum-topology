/-
The level links of the coned surface of a reading, as mirrored links of the diagram.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Lasagna.GlTwo.Ball.BallMap
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Step
import Canon.Lemmas.Lasagna.GlTwo.Reading.Mirror

/-!
# The links of a reading

Above all cone points the level of the coned surface of a reading is the outer link, and over a cap
the section is the inner link, both mirrored and seen through the diffeomorphisms of the reading.
The directions agree as well: the coned surface takes the equations of the diagram in the other
order, and the mirror reverses the orientation of the sphere.

## Main definitions and results

* `Lasagna.GlTwo.isImage_of_seen`: a link of space that is seen as a link of a crossed sphere.
* `Reading.isLevel_empty`, `Reading.isImage_output`: the levels at positive heights.
* `Reading.sectionView`, `Reading.isImage_sectionView`: the sections.
* `Reading.contMDiff_sectionView`: the views move smoothly.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Determinants in the frame of a point and the vectors of a map of space into its complement. -/
theorem exists_seenMap (y : E4) (A : R3 →L[ℝ] E4) : ∃ B : E4 →L[ℝ] E4,
    LinearMap.det (B : E4 →ₗ[ℝ] E4) = -frameDet (spaceTime y)
      (spaceTime (A (EuclideanSpace.single 0 1))) (spaceTime (A (EuclideanSpace.single 1 1)))
      (spaceTime (A (EuclideanSpace.single 2 1))) ∧
    ∀ z, B z = (spaceTime z).2 • y + A (spaceTime z).1 := by
  set B : E4 →L[ℝ] E4 := (((ContinuousLinearMap.snd ℝ R3 ℝ).smulRight y) +
    A.comp (ContinuousLinearMap.fst ℝ R3 ℝ)).comp (spaceTime : E4 →L[ℝ] R3 × ℝ)
  have hB : ∀ z, B z = (spaceTime z).2 • y + A (spaceTime z).1 := fun z => rfl
  refine ⟨B, ?_, hB⟩
  have h := frameDet_spaceTime_map B (spaceTime.symm (0, 1))
    (spaceTime.symm (EuclideanSpace.single 0 1, 0)) (spaceTime.symm (EuclideanSpace.single 1 1, 0))
    (spaceTime.symm (EuclideanSpace.single 2 1, 0))
  simp only [hB, ContinuousLinearEquiv.apply_symm_apply, one_smul, map_zero, add_zero, zero_smul,
    zero_add] at h
  rw [h]
  simp [frameDet, minor, stCoord]

/-- The determinant of a vector and three seen vectors. -/
theorem frameDet_seen (y : E4) (A : R3 →L[ℝ] E4) (c : ℝ) (u₀ u₁ u₂ u₃ : R3) :
    frameDet (spaceTime (c • y + A u₀)) (spaceTime (A u₁)) (spaceTime (A u₂)) (spaceTime (A u₃)) =
      c * planeDet u₁ u₂ u₃ * frameDet (spaceTime y) (spaceTime (A (EuclideanSpace.single 0 1)))
        (spaceTime (A (EuclideanSpace.single 1 1))) (spaceTime (A (EuclideanSpace.single 2 1))) := by
  obtain ⟨B, hdet, hB⟩ := exists_seenMap y A
  have h := frameDet_spaceTime_map B (spaceTime.symm (u₀, c)) (spaceTime.symm (u₁, 0))
    (spaceTime.symm (u₂, 0)) (spaceTime.symm (u₃, 0))
  simp only [hB, ContinuousLinearEquiv.apply_symm_apply, zero_smul, zero_add] at h
  rw [h, hdet]
  simp [frameDet, minor, stCoord, planeDet]
  ring

/-- A point and the vectors seen from it span four-space. -/
theorem exists_seen_eq {y : E4} {A : R3 →L[ℝ] E4}
    (h : frameDet (spaceTime y) (spaceTime (A (EuclideanSpace.single 0 1)))
      (spaceTime (A (EuclideanSpace.single 1 1))) (spaceTime (A (EuclideanSpace.single 2 1))) ≠ 0)
    (z : E4) : ∃ (c : ℝ) (u : R3), c • y + A u = z := by
  obtain ⟨B, hdet, hB⟩ := exists_seenMap y A
  obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero (B : E4 →ₗ[ℝ] E4)
    (hdet ▸ neg_ne_zero.2 h)).surjective z
  exact ⟨_, _, (hB x).symm.trans hx⟩

/-- The directions of a link are closed under positive multiples. -/
theorem smul_mem_tangents (K : SphereLink) {y : S3} {v : TangentSpace (𝓡 3) y}
    (h : (⟨y, v⟩ : TangentBundle (𝓡 3) S3) ∈ K.tangents) {c : ℝ} (hc : 0 < c) :
    (⟨y, c • v⟩ : TangentBundle (𝓡 3) S3) ∈ K.tangents := by
  obtain ⟨R, hR⟩ := exists_parametrisation K
  rw [← hR] at h ⊢
  obtain ⟨i, t, a, ha, e⟩ := h
  cases e
  exact ⟨i, t, c * a, mul_pos hc ha, by rw [smul_smul]⟩

/-- **A link of space seen as the link of a crossed sphere.**  If `G` keeps the orientation and the
points of `M` are those that the mirror of `G` sees in the link `K`, and the equations of the
surface, taken in the other order and pulled back, orient `M`, then the mirrored link is the
image of `M` under `G`. -/
theorem isImage_of_seen (φ : Ball (Manifold.Orientation.euclidean 4)) {S : Surface (𝓡 4) E4}
    {C : Set E4} (hSC : S.carrier ⊆ C) {K : SphereLink} (hK : S.Crosses φ K)
    {G : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) G)
    {M : SpaceLink}
    (hmem : ∀ x, x ∈ M.2.carrier ↔ mirrorSphere (G (Knot.stereoInv x)) ∈ K.carrier)
    (hor : ∀ i t, ∃ U g, IsSurfaceEquation S C U g ∧
      φ.sphereMap (mirrorSphere (G (Knot.stereoInv (M.2 i t)))) ∈ U ∧ ∃ a b,
        fderiv ℝ (fun x => g (φ.sphereMap (mirrorSphere (G (Knot.stereoInv x))))) (M.2 i t) a =
          (0, 1) ∧
        fderiv ℝ (fun x => g (φ.sphereMap (mirrorSphere (G (Knot.stereoInv x))))) (M.2 i t) b =
          (1, 0) ∧
        0 < planeDet (deriv (M.2 i) t) a b) :
    RoundLink.IsImage G M.round (mirrorRound K) := by
  set f₀ : R3 → S3 := fun x => G (Knot.stereoInv x)
  set y₀ : R3 → S3 := fun x => mirrorSphere (f₀ x)
  have hf₀ : ContMDiff (𝓡 3) (𝓡 3) ∞ f₀ := G.contMDiff.comp Knot.contMDiff_stereoInv
  have hy₀ : ContMDiff (𝓡 3) (𝓡 3) ∞ y₀ := mirrorSphere.contMDiff.comp hf₀
  have hfE : ContDiff ℝ ∞ fun x => (f₀ x : E4) := ((contMDiff_coe_sphere (n := 3)).comp hf₀).contDiff
  have hyE : ContDiff ℝ ∞ fun x => (y₀ x : E4) := ((contMDiff_coe_sphere (n := 3)).comp hy₀).contDiff
  have hκ : ∀ x, frameDet (spaceTime (y₀ x : E4))
      (spaceTime (fderiv ℝ (fun x => (y₀ x : E4)) x (EuclideanSpace.single 0 1)))
      (spaceTime (fderiv ℝ (fun x => (y₀ x : E4)) x (EuclideanSpace.single 1 1)))
      (spaceTime (fderiv ℝ (fun x => (y₀ x : E4)) x (EuclideanSpace.single 2 1))) < 0 := by
    intro x
    have hd : HasFDerivAt (fun x => (y₀ x : E4))
        ((mirrorIsometry.toContinuousLinearEquiv : E4 →L[ℝ] E4).comp
          (fderiv ℝ (fun x => (f₀ x : E4)) x)) x :=
      (mirrorIsometry.toContinuousLinearEquiv : E4 →L[ℝ] E4).hasFDerivAt.comp x
        (hfE.differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv, show (y₀ x : E4) = mirrorIsometry (f₀ x) from rfl]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, frameDet_mirrorIsometry, neg_neg_iff_pos]
    have hp : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3) f₀ x :=
      Manifold.Orientation.PreservesAt.comp (hG (Knot.stereoInv x)) (Knot.preserves_stereoInv x)
        (G.contMDiff.mdifferentiable (by simp) _) (Knot.contMDiff_stereoInv.mdifferentiable
          (by simp) _)
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3
      (hf₀.mdifferentiableAt (by simp))] at hp
    rw [frameDet_spaceTime]
    convert hp using 3
    funext j
    fin_cases j <;> rfl
  refine RoundLink.isImage_of_tangents ?_ ?_
  · rintro _ ⟨i, t, r, hr, rfl⟩
    set cM : ℝ → S3 := M.round.2 i
    have hcM : cM = fun s => Knot.stereoInv (M.2 i s) :=
      funext fun s => Knot.Link.Isotopy.associatedSphereLink_coe M.2 i s
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ cM := M.round.2.contMDiff i
    set f : ℝ → S3 := fun s => y₀ (M.2 i s)
    have hfs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f := hy₀.comp (M.2.contMDiff i)
    suffices key : (⟨f t, r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)⟩ : TangentBundle (𝓡 3) S3) ∈
        K.tangents by
      rw [tangents_mirrorRound]
      refine ⟨_, key, ?_⟩
      have hfe : f = mirrorSphere ∘ (G ∘ cM) := by rw [hcM]; rfl
      have e₁ := tangentMap_velocity G (hc.mdifferentiableAt (by simp) (x := t)) r
      have e₂ := tangentMap_velocity mirrorSphere
        ((G.contMDiff.comp hc).mdifferentiableAt (by simp) (x := t)) r
      rw [hfe]
      exact (congrArg _ e₂.symm).trans ((tangentMap_mirrorSphere_twice _).trans e₁.symm)
    obtain ⟨⟨y, w₀⟩, hv, hy⟩ := (hmem _).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
    change y = f t at hy
    subst hy
    obtain ⟨U, g, hg, hU, a, b, ha, hb, hab⟩ := hor i t
    set x := M.2 i t
    set A := fderiv ℝ (fun x => (y₀ x : E4)) x
    set v := deriv (M.2 i) t
    obtain ⟨W, hW, hWc, hbs, -, hWp, -⟩ := φ.exists_open'
    have hyW : (f t : E4) ∈ W := hWc (sphere_subset_closedBall (f t).2)
    have hbd : DifferentiableAt ℝ φ.toFun (f t) :=
      ((contMDiffOn_iff_contDiffOn.1 hbs).contDiffAt (hW.mem_nhds hyW)).differentiableAt (by simp)
    set D := fderiv ℝ φ.toFun (f t)
    set w : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (f t) w₀
    obtain ⟨a₀, ha₀, hframe⟩ := hK.2.1 _ hv
    have hp₁ : mfderiv (𝓡 4) (𝓡 4) φ.toFun (f t : E4) a₀ = D a₀ := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hp₂ : mfderiv (𝓡 3) (𝓡 4) φ.sphereMap (f t) w₀ = D w := by
      rw [show φ.sphereMap = fun p : S3 => φ.toFun p from rfl,
        Manifold.mfderiv_comp_coe_sphere φ.toFun (f t) hbd]
      rfl
    have hpU : φ.toFun (f t) ∈ U := hU
    obtain ⟨ht₁, ht₂⟩ := hg.tangent _ hframe hpU
    change fderiv ℝ g (φ.toFun (f t)) (mfderiv (𝓡 4) (𝓡 4) φ.toFun (f t : E4) a₀) = 0 at ht₁
    change fderiv ℝ g (φ.toFun (f t)) (mfderiv (𝓡 3) (𝓡 4) φ.sphereMap (f t) w₀) = 0 at ht₂
    rw [hp₁] at ht₁
    rw [hp₂] at ht₂
    have hA : HasFDerivAt (fun x => (y₀ x : E4)) A x :=
      (hyE.differentiable (by simp) x).hasFDerivAt
    have hgd : HasFDerivAt g (fderiv ℝ g (φ.toFun (f t))) (φ.toFun (f t)) :=
      ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have hF : HasFDerivAt (fun x => g (φ.sphereMap (y₀ x)))
        ((fderiv ℝ g (φ.toFun (f t))).comp (D.comp A)) x :=
      hgd.comp x (hbd.hasFDerivAt.comp x hA)
    rw [hF.fderiv] at ha hb
    simp only [ContinuousLinearMap.comp_apply] at ha hb
    have hS : ∀ s, φ.sphereMap (f s) ∈ S.carrier := fun s =>
      (hK.1.symm.subset (mem_image_of_mem _ ((hmem _).1 (mem_iUnion.2 ⟨i, s, rfl⟩)))).1
    have hv₀ : HasDerivAt (M.2 i) v t := ((M.2.contDiff i).differentiable (by simp) t).hasDerivAt
    have hAv : fderiv ℝ g (φ.toFun (f t)) (D (A v)) = 0 := by
      have h := hF.comp_hasDerivAt t hv₀
      refine h.unique ((hasDerivAt_const t (0 : ℝ × ℝ)).congr_of_eventuallyEq ?_)
      have hcont : ContinuousAt (fun s => φ.toFun (f s : E4)) t :=
        hbd.continuousAt.comp (x := t) (continuous_subtype_val.comp hfs.continuous).continuousAt
      filter_upwards [hcont.preimage_mem_nhds (hg.isOpen.mem_nhds hpU)] with s hs
      exact (hg.mem_iff _ ⟨hs, hSC (hS s)⟩).1 (hS s)
    have hperp : ∀ u, ⟪(f t : E4), A u⟫ = 0 := fun u => by
      have h : HasFDerivAt (fun x => ‖(y₀ x : E4)‖ ^ 2) (0 : R3 →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Eventually.of_forall fun z => by
          simp [norm_eq_of_mem_sphere])
      have e := DFunLike.congr_fun (hA.norm_sq.unique h) u
      simpa [f] using e
    have hyy : ⟪(f t : E4), (f t : E4)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    have hw : ⟪(f t : E4), w⟫ = 0 := by
      have h : w ∈ (ℝ ∙ (f t : E4))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := 3)]
        exact ⟨w₀, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
    have hκx : frameDet (spaceTime (f t : E4)) (spaceTime (A (EuclideanSpace.single 0 1)))
        (spaceTime (A (EuclideanSpace.single 1 1))) (spaceTime (A (EuclideanSpace.single 2 1))) < 0 :=
      hκ x
    have hne := hκx.ne
    change 0 < ⟪a₀, (f t : E4)⟫ at ha₀
    obtain ⟨c, u₀, hc₀⟩ := exists_seen_eq hne a₀
    obtain ⟨c', w', hw'⟩ := exists_seen_eq hne w
    have hcpos : 0 < c := by
      rw [real_inner_comm, ← hc₀, inner_add_right, inner_smul_right, hperp] at ha₀
      simpa [hyy] using ha₀
    have hc' : c' = 0 := by
      rw [← hw', inner_add_right, inner_smul_right, hperp] at hw
      simpa [hyy] using hw
    rw [hc', zero_smul, zero_add] at hw'
    have hdet : 0 < LinearMap.det (D : E4 →ₗ[ℝ] E4) :=
      det_fderiv_pos_of_euclidean_preservesAt (hWp _ hyW)
    set α := planeDet w' a b with hα
    set Δ := planeDet v a b
    have hdec : Δ • w' = α • v + planeDet v w' b • a + planeDet v a w' • b := by
      ext j
      fin_cases j <;> simp [hα, Δ, planeDet] <;> ring
    have hker : planeDet v w' b = 0 ∧ planeDet v a w' = 0 := by
      have h := congrArg (fun u => fderiv ℝ g (φ.toFun (f t)) (D (A u))) hdec
      simp only [map_add, map_smul, ha, hb, hAv, hw', ht₂, smul_zero, Prod.smul_mk, zero_add,
        smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero] at h
      exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
    rw [hker.1, hker.2, zero_smul, zero_smul, add_zero, add_zero] at hdec
    have hαpos : 0 < α := by
      have h := hg.positive _ hframe hpU (D (A b)) (D (A a)) hb ha
      change 0 < frameDet (spaceTime (mfderiv (𝓡 4) (𝓡 4) φ.toFun (f t : E4) a₀))
        (spaceTime (mfderiv (𝓡 3) (𝓡 4) φ.sphereMap (f t) w₀)) _ _ at h
      rw [hp₁, hp₂, frameDet_spaceTime_map, ← hc₀, ← hw', frameDet_seen] at h
      have h1 := pos_of_mul_pos_right h hdet.le
      have h2 : planeDet w' b a = -α := by simp [hα, planeDet]; ring
      rw [h2] at h1
      by_contra hle
      have h3 : 0 ≤ c * -α := mul_nonneg hcpos.le (by linarith [not_lt.1 hle])
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 hκx.le]
    have hveq : A v = (Δ / α) • w := by
      rw [← hw', ← map_smul]
      congr 1
      rw [div_eq_inv_mul, mul_smul, hdec, inv_smul_smul₀ hαpos.ne']
    have hvel : (r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ) : TangentSpace (𝓡 3) (f t)) =
        (r * (Δ / α)) • w₀ := by
      apply Manifold.injective_mfderiv_coe_sphere (m := 3) (f t)
      rw [mfderiv_coe_apply_mfderiv (hfs.mdifferentiableAt (by simp)) r,
        show deriv (fun s => (f s : E4)) t = A v from (hA.comp_hasDerivAt t hv₀).deriv, hveq,
        map_smul, mul_smul]
      rfl
    rw [hvel]
    exact smul_mem_tangents K hv (mul_pos hr (div_pos hab hαpos))
  · rw [carrier_mirrorRound]
    have hZ : IsClosed (y₀ '' M.2.carrier) :=
      ((Knot.Link.isCompact_carrier M.2).image hy₀.continuous).isClosed
    have hne : ∀ z ∈ K.carrier, z ≠ mirrorSphere (G Knot.spherePole) → z ∈ y₀ '' M.2.carrier := by
      intro z hz hzp
      set q := G.symm (mirrorSphere z)
      have hGq : G q = mirrorSphere z := G.toEquiv.apply_symm_apply _
      have hq : q ≠ Knot.spherePole := fun e => hzp (by rw [← e, hGq, mirrorSphere_mirrorSphere])
      have e : y₀ (Knot.stereoProj q) = z := by
        show mirrorSphere (G (Knot.stereoInv _)) = z
        rw [Knot.stereoInv_stereoProj_of_ne_spherePole hq, hGq, mirrorSphere_mirrorSphere]
      exact ⟨_, (hmem _).2 (by rw [show mirrorSphere (G (Knot.stereoInv _)) = z from e]; exact hz), e⟩
    have hall : ∀ z ∈ K.carrier, z ∈ y₀ '' M.2.carrier := by
      intro z hz
      by_cases hzp : z = mirrorSphere (G Knot.spherePole)
      · obtain ⟨R, hR⟩ := exists_parametrisation K
        have hKR : K.carrier = R.2.carrier := by
          rw [← RoundLink.proj_image_tangents, hR]
          rfl
        rw [hKR] at hz
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        refine hZ.mem_of_tendsto ((R.2.contMDiff i).continuous.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {t}ᶜ))) ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds t Real.two_pi_pos)] with s hst hs
        refine hne _ (hKR ▸ mem_iUnion.2 ⟨i, s, rfl⟩) fun e => hst ?_
        obtain ⟨k, hk⟩ := (R.2.injective (e.trans hzp.symm)).2
        rw [mem_ball, Real.dist_eq, hk, abs_mul, abs_of_pos Real.two_pi_pos] at hs
        have hk0 : k = 0 := by
          have : |(k : ℝ)| < 1 := by
            by_contra h
            nlinarith [not_lt.1 h, Real.two_pi_pos]
          rw [← Int.cast_abs] at this
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        rw [mem_singleton_iff, ← sub_eq_zero, hk, hk0]
        simp
      · exact hne z hz hzp
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hall z hz
    refine ⟨Knot.stereoInv x, ?_, (mirrorSphere_mirrorSphere _).symm⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, s, Knot.Link.Isotopy.associatedSphereLink_coe M.2 i s⟩

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [Finite ι] [DecidableEq ι]
  {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T} (Ψ : Reading P D)

omit [DecidableEq ι] in
/-- Where the map is seen in space through `F` at one height, the derivatives in space of pulled
equations are those of the equations after `F`, in the other order. -/
theorem fderiv_comp_seen {U : Set E4} {g : E4 → ℝ × ℝ}
    (hg : IsSurfaceEquation D.surface (diagramRegion D) U g) {p : P} {a : ℝ} {x : R3}
    {F : R3 → E4} (hd : (p, (x, a)) ∈ Ψ.dom) (hU : Ψ.toFun (p, (x, a)) ∈ U)
    (hF : ∀ᶠ x' in 𝓝 x, Ψ.toFun (p, (x', a)) = F x') (u : R3) :
    fderiv ℝ (fun x' => g (F x')) x u = (fderiv ℝ (Ψ.pulled g) ((p, a), x) (0, u)).swap := by
  rw [Ψ.fderiv_pulled hg (q := ((p, a), x)) hd hU, Prod.swap_swap, spacePoint_apply]
  have h : HasFDerivAt (fun x' => g (Ψ.toFun (p, (x', a))))
      ((fderiv ℝ g (Ψ.toFun (p, (x, a)))).comp ((fderiv ℝ Ψ.toFun (p, (x, a))).comp
        ((0 : R3 →L[ℝ] P).prod ((ContinuousLinearMap.id ℝ R3).prod (0 : R3 →L[ℝ] ℝ))))) x :=
    ((hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hU)).differentiableAt
      (by simp)).hasFDerivAt.comp x
      (((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hd)).differentiableAt
        (by simp)).hasFDerivAt.comp x
        ((hasFDerivAt_const p x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const a x))))
  rw [Filter.EventuallyEq.fderiv_eq (hF.mono fun x' e => (congrArg g e).symm), h.fderiv]
  rfl

omit [DecidableEq ι] in
/-- At positive heights the map does not depend on the height. -/
theorem fderiv_toFun_height {p : P} {z : R3 × ℝ} (hz : 0 < z.2) (hd : (p, z) ∈ Ψ.dom)
    (hS : Ψ.toFun (p, z) ∈ D.surface.carrier) :
    fderiv ℝ Ψ.toFun (p, z) (0, ((0 : R3), (1 : ℝ))) = 0 := by
  have hl : HasDerivAt (fun s : ℝ => (p, (z.1, z.2 + s))) ((0 : P), ((0 : R3), (1 : ℝ))) 0 :=
    (hasDerivAt_const 0 p).prodMk
      ((hasDerivAt_const 0 z.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add z.2))
  have h := (((Ψ.contDiffOn'.contDiffAt (Ψ.isOpen_dom'.mem_nhds hd)).differentiableAt
    (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine h.unique ((hasDerivAt_const (0 : ℝ)
    (Ball.standard.sphereMap (Ψ.output p (skyPoint z.1)))).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun s : ℝ => (p, (z.1, z.2 + s))) (𝓝 0) (𝓝 (p, z)) := by
    simpa using hl.continuousAt.tendsto
  filter_upwards [ht.eventually (Ψ.top' p z hz hd hS)] with s hs
  exact hs

/-- **Positive heights are levels of the surface with no point taken out.** -/
theorem isLevel_empty (p : P) {τ : ℝ} (hτ : 0 < τ) :
    Ψ.toConed.toCapped.IsLevel ∅ (p, τ) := by
  have hmem : (p, τ) ∈ (Ψ.toConed.toCapped.family ∅).dom :=
    (Ψ.toConed.toCapped.dom_family' ∅ _).2 ⟨fun i hi => absurd hi (Finset.notMem_empty i),
      fun i _ => by
        show (Ψ.centre i p).2 < τ
        linarith [Ψ.centre_add_neg' p i, Ψ.eta_pos' p]⟩
  refine ⟨hmem, hmem, ?_⟩
  rintro _ _ ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ x ⟨⟨⟨⟨hd, hU⟩, -⟩, -⟩, ⟨-, hS⟩, -⟩ y
  obtain ⟨⟨v, l⟩, hv⟩ := Ψ.transversal' _ hd hS U g hg hU y.swap
  refine ⟨v, ?_⟩
  show fderiv ℝ (Ψ.pulled g) ((p, τ), x) (0, v) = y
  have e : ((0 : P), (v, l)) = (0, (v, (0 : ℝ))) + l • ((0 : P), ((0 : R3), (1 : ℝ))) := by simp
  rw [spacePoint_apply] at hd hS
  simp only [spacePoint_apply] at hv
  rw [e, map_add, map_smul, Ψ.fderiv_toFun_height hτ hd hS, smul_zero, add_zero] at hv
  rw [Ψ.fderiv_pulled hg (q := ((p, τ), x)) hd hU]
  simp only [spacePoint_apply, Prod.fst_zero, Prod.snd_zero]
  rw [hv, Prod.swap_swap]

/-- **The levels at positive heights are the outer link, mirrored and seen from space.** -/
theorem isImage_output (p : P) {τ : ℝ} (hτ : 0 < τ) {M : SpaceLink}
    (hM : (Ψ.toConed.toCapped.family ∅).IsLevelLink (p, τ) M) :
    RoundLink.IsImage (mirrorConj (Ψ.output p)) M.round (mirrorRound T) := by
  have hpt : ∀ x, mirrorSphere (mirrorConj (Ψ.output p) (Knot.stereoInv x)) =
      Ψ.output p (skyPoint x) := fun x => by simp [skyPoint_eq]
  have hcar : ∀ x, x ∈ M.2.carrier ↔
      (p, (x, τ)) ∈ Ψ.dom ∧ Ψ.toFun (p, (x, τ)) ∈ D.surface.carrier := fun x => by
    rw [hM.1]
    exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩
  refine isImage_of_seen Ball.standard (carrier_subset_diagramRegion D) D.crosses_standard'
    (preserves_mirrorConj (Ψ.output_preserves' p)) (fun x => ?_) fun i t => ?_
  · rw [hpt, hcar]
    exact Ψ.mem_top' p (x, τ) hτ.le
  set x := M.2 i t
  obtain ⟨hd, hS⟩ := (hcar x).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨U, g, hg, hU⟩ := exists_diagramEquation D hS
  have htop := Ψ.top' p (x, τ) hτ hd hS
  have hF : ∀ᶠ x' in 𝓝 x, Ψ.toFun (p, (x', τ)) =
      Ball.standard.sphereMap (mirrorSphere (mirrorConj (Ψ.output p) (Knot.stereoInv x'))) := by
    simp only [hpt]
    exact ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto x).eventually
      htop
  have hreg := (Ψ.isLevel_empty p hτ).isRegular
  have hE : (Ψ.toConed.toCapped.family ∅).IsEquation _ (Ψ.pulled g) :=
    ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩
  have hq : ((p, τ), x) ∈ ({q : (P × ℝ) × R3 | spacePoint q ∈ Ψ.dom ∧ Ψ.toFun (spacePoint q) ∈ U} ∩
      Ψ.toConed.familyDom ∅ ×ˢ univ) ∩
        ⋂ i ∈ (∅ : Finset ι), {q | Ψ.toConed.eta q.1.1 / 2 < Ψ.toConed.away i q} :=
    ⟨⟨⟨hd, hU⟩, hreg.1, mem_univ _⟩, mem_iInter₂.2 fun i hi => absurd hi (Finset.notMem_empty i)⟩
  have hsur := hreg.2 _ _ hE x ⟨hq, (Set.ext_iff.1 hM.1 x).1 (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  obtain ⟨a, ha⟩ := hsur (1, 0)
  obtain ⟨b, hb⟩ := hsur (0, 1)
  simp only at ha hb
  refine ⟨U, g, hg, ?_, a, b, ?_, ?_, hM.2 _ _ hE i t hq a b ha hb⟩
  · rw [← hF.self_of_nhds]
    exact hU
  · rw [Ψ.fderiv_comp_seen hg hd hU hF, ha]
    rfl
  · rw [Ψ.fderiv_comp_seen hg hd hU hF, hb]
    rfl

omit [DecidableEq ι] in
/-- How space at the height `a` sees the sphere at the cone point of `i`. -/
def sectionView (i : ι) (p : P) (a : ℝ) (h : (Ψ.centre i p).2 < a) :
    S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (similarity (Ψ.centre i p).1 (a - (Ψ.centre i p).2)⁻¹ (inv_pos.2 (sub_pos.2 h))).trans
    (mirrorConj (Ψ.input i p))

omit [DecidableEq ι] in
theorem preserves_sectionView (i : ι) (p : P) (a : ℝ) (h : (Ψ.centre i p).2 < a) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Ψ.sectionView i p a h) :=
  (preserves_similarity _ _).diffeomorph_trans (preserves_mirrorConj (Ψ.input_preserves' i p))

omit [DecidableEq ι] in
theorem mirrorSphere_sectionView (i : ι) (p : P) (a : ℝ) (h : (Ψ.centre i p).2 < a) (x : R3) :
    mirrorSphere (Ψ.sectionView i p a h (Knot.stereoInv x)) =
      Ψ.input i p (skyPoint (slopeFrom (Ψ.centre i p) (x, a))) := by
  simp [sectionView, skyPoint_eq, slopeFrom]

omit [DecidableEq ι] in
/-- The views move smoothly along paths. -/
theorem contMDiff_sectionView (i : ι) {γ : ℝ → P × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, (Ψ.centre i (γ t).1).2 < (γ t).2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => Ψ.sectionView i (γ q.1).1 (γ q.1).2 (h q.1) q.2 := by
  have hp : ContDiff ℝ ∞ fun t => (γ t).1 := contDiff_fst.comp hγ
  have hc := (Ψ.centre_contDiff' i).comp hp
  have hconj := contMDiff_mirrorConj (Ψ.input_contMDiff' i)
  have hsim := contMDiff_similarity_family (v := fun t => (Ψ.centre i (γ t).1).1)
    (s := fun t => ((γ t).2 - (Ψ.centre i (γ t).1).2)⁻¹) (contDiff_fst.comp hc)
    (((contDiff_snd.comp hγ).sub (contDiff_snd.comp hc)).inv fun t => (sub_pos.2 (h t)).ne')
    (fun t => inv_pos.2 (sub_pos.2 (h t)))
  have hparam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞ fun q : ℝ × S3 => (γ q.1).1 :=
    hp.contMDiff.comp contMDiff_fst
  refine (hconj.comp (hparam.prodMk hsim)).congr fun q => ?_
  simp [sectionView]

omit [DecidableEq ι] in
/-- Over a cap the inner link lies deep in the ball. -/
theorem dist_lt_of_input_mem {i : ι} {p : P} {a : ℝ} {x : R3} (h : (Ψ.centre i p).2 < a)
    (ha : a < (Ψ.centre i p).2 + Ψ.toConed.capOf p)
    (hx : Ψ.input i p (skyPoint (slopeFrom (Ψ.centre i p) (x, a))) ∈ (L i).carrier) :
    dist (x, a) (Ψ.centre i p) < Ψ.eta p := by
  set c := Ψ.centre i p with hcd
  set s := a - c.2 with hs
  have hs0 : 0 < s := sub_pos.2 h
  set u := slopeFrom c (x, a) with hu
  have hxu : x - c.1 = s • u := by simp [hu, slopeFrom, hs, smul_inv_smul₀ (sub_pos.2 h).ne']
  have hη := Ψ.eta_pos' p
  have hτ := Ψ.tilt_pos' p
  set r := Ψ.eta p / (2 * (‖u‖ + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hru : r * (‖u‖ + 1) = Ψ.eta p / 2 := by rw [hr]; field_simp
  set z : R3 × ℝ := (c.1 + r • u, c.2 + r) with hz
  have hslope : slopeFrom c z = u := by simp [slopeFrom, hz, inv_smul_smul₀ hr0.ne']
  have hzd : dist z c = max (r * ‖u‖) r := by
    rw [Prod.dist_eq]
    simp [hz, dist_eq_norm, norm_smul, abs_of_pos hr0]
  have hlt : dist z c < Ψ.eta p := by
    rw [hzd]
    refine max_lt ?_ ?_ <;> nlinarith [norm_nonneg u]
  obtain ⟨hd, hS⟩ := (Ψ.mem_germ' p i z hlt).2 ⟨by simp [hz, ← hcd, hr0], by
    rw [← hcd, hslope]; exact hx⟩
  have hab : Ψ.tilt p * dist z c ≤ z.2 - c.2 := Ψ.above' p i z hd hS hlt
  rw [hzd, show z.2 - c.2 = r by simp [hz]] at hab
  have hu1 : Ψ.tilt p * ‖u‖ ≤ 1 := by
    have := (mul_le_mul_of_nonneg_left (le_max_left (r * ‖u‖) r) hτ.le).trans hab
    by_contra hcon
    nlinarith [not_le.1 hcon, hr0]
  obtain ⟨h8, h8'⟩ := Ψ.toConed.capOf_le p
  change 8 * _ ≤ Ψ.eta p at h8
  change 8 * _ ≤ Ψ.eta p * Ψ.tilt p at h8'
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [dist_eq_norm, show (x, a).1 - c.1 = x - c.1 from rfl, hxu, norm_smul,
      Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg u, mul_le_mul_of_nonneg_left hu1 hη.le]
  · rw [Real.dist_eq, abs_of_pos (show 0 < (x, a).2 - c.2 from hs0)]
    show a - c.2 < Ψ.eta p
    linarith [Ψ.toConed.capOf_pos p]

/-- **The sections are the inner links, mirrored and seen from the cone points.** -/
theorem isImage_sectionView {i : ι} {p : P} {a : ℝ}
    (hq : (p, a) ∈ (Ψ.toConed.toCapped.sect i).dom) {M : SpaceLink}
    (hM : (Ψ.toConed.toCapped.sect i).IsLevelLink (p, a) M) :
    RoundLink.IsImage (Ψ.sectionView i p a hq.1) M.round (mirrorRound (L i)) := by
  have hpt := Ψ.mirrorSphere_sectionView i p a hq.1
  have hcar : ∀ x, x ∈ M.2.carrier ↔
      ((p, (x, a)) ∈ Ψ.dom ∧ Ψ.toFun (p, (x, a)) ∈ D.surface.carrier) ∧
        dist (x, a) (Ψ.centre i p) < Ψ.eta p := fun x => by
    rw [hM.1]
    rfl
  refine isImage_of_seen (D.ball i) (carrier_subset_diagramRegion D) (D.crosses' i)
    (Ψ.preserves_sectionView i p a hq.1) (fun x => ?_) fun j t => ?_
  · rw [hpt, hcar]
    refine ⟨fun hx => ((Ψ.mem_germ' p i (x, a) hx.2).1 hx.1).2, fun hx => ?_⟩
    have hlt := Ψ.dist_lt_of_input_mem hq.1 hq.2 hx
    exact ⟨(Ψ.mem_germ' p i (x, a) hlt).2 ⟨hq.1, hx⟩, hlt⟩
  set x := M.2 j t
  obtain ⟨⟨hd, hS⟩, hlt⟩ := (hcar x).1 (mem_iUnion.2 ⟨j, t, rfl⟩)
  obtain ⟨U, g, hg, hU⟩ := exists_diagramEquation D hS
  have hF : ∀ᶠ x' in 𝓝 x, Ψ.toFun (p, (x', a)) =
      (D.ball i).sphereMap (mirrorSphere (Ψ.sectionView i p a hq.1 (Knot.stereoInv x'))) := by
    simp only [hpt]
    exact ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).tendsto x).eventually
      (Ψ.germ' p i (x, a) hlt hd hS)
  have hreg := Ψ.toConed.toCapped.sect_regular' i _ hq
  have hE : (Ψ.toConed.toCapped.sect i).IsEquation _ (Ψ.pulled g) :=
    ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩
  have hqU : ((p, a), x) ∈ ({q : (P × ℝ) × R3 | spacePoint q ∈ Ψ.dom ∧ Ψ.toFun (spacePoint q) ∈ U} ∩
      Ψ.toConed.sectDom i ×ˢ univ) ∩ {q | Ψ.toConed.away i q < Ψ.toConed.eta q.1.1} :=
    ⟨⟨⟨hd, hU⟩, hq, mem_univ _⟩, hlt⟩
  have hsur := hreg.2 _ _ hE x ⟨hqU, (Set.ext_iff.1 hM.1 x).1 (mem_iUnion.2 ⟨j, t, rfl⟩)⟩
  obtain ⟨a', ha⟩ := hsur (1, 0)
  obtain ⟨b, hb⟩ := hsur (0, 1)
  simp only at ha hb
  refine ⟨U, g, hg, ?_, a', b, ?_, ?_, hM.2 _ _ hE j t hqU a' b ha hb⟩
  · rw [← hF.self_of_nhds]
    exact hU
  · rw [Ψ.fderiv_comp_seen hg hd hU hF, ha]
    rfl
  · rw [Ψ.fderiv_comp_seen hg hd hU hF, hb]
    rfl

end Reading

end Lasagna.GlTwo

end

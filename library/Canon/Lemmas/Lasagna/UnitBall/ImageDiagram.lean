/-
Diagrams moved by isotopies of the closed ball.
-/
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear

/-!
# Diagrams moved by isotopies of the closed ball

Every stage of an isotopy of the closed ball relative to its boundary preserves orientation,
maps the open ball into itself and carries a lasagna diagram to a diagram with the same links.

## Main results

* `Lasagna.IsBallIsotopy.preservesAt`: the stages preserve orientation.
* `Lasagna.IsBallIsotopy.exists_image_diagram`: the image of a diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Bundle

noncomputable section

namespace Lasagna

variable {f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

namespace IsBallIsotopy

theorem contDiff_apply (hf : IsBallIsotopy f) (s : ℝ) : ContDiff ℝ ∞ (f s) :=
  hf.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem mapsTo_ball (hf : IsBallIsotopy f) (s : ℝ) : MapsTo (f s) (ball 0 1) (ball 0 1) := by
  intro x hx
  have hx' := (hf.bijOn s).mapsTo (ball_subset_closedBall hx)
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx') fun h => ?_)
  have h1 : f s (f s x) = f s x := hf.fix_sphere s _ (mem_sphere_zero_iff_norm.2 h)
  have h2 : f s x = x := (hf.bijOn s).injOn hx' (ball_subset_closedBall hx) h1
  rw [h2] at h
  exact (mem_ball_zero_iff.1 hx).ne h

theorem det_fderiv_pos (hf : IsBallIsotopy f) (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) : 0 < (fderiv ℝ (f s) x).det := by
  have hne : ∀ t, (fderiv ℝ (f t) x).det ≠ 0 := fun t =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
      (fderiv ℝ (f t) x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (hf.bijective_fderiv t x hx))).ne_zero
  have hcd : ContDiff ℝ 0 fun t => fderiv ℝ (f t) x :=
    ContDiff.fderiv (f := f) (g := fun _ : ℝ => x) (n := 0) (m := 1) (hf.contDiff.of_le (by simp))
      contDiff_const (by norm_num)
  have hc : Continuous fun t => (fderiv ℝ (f t) x).det :=
    ContinuousLinearMap.continuous_det.comp hcd.continuous
  have h0 : (fderiv ℝ (f 0) x).det = 1 := by
    have : f 0 = _root_.id := funext hf.map_zero
    rw [this, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := s) (b := 0) hc continuous_const
    (not_lt.1 hle) (h0 ▸ zero_le_one)
  exact hne t ht

theorem preservesAt (hf : IsBallIsotopy f) (s : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) (f s) x := by
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective
      (fderiv ℝ (f s) x : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (hf.bijective_fderiv s x hx)).toContinuousLinearEquiv
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.euclidean_preserves_of_det_pos A
    (hf.det_fderiv_pos s hx) x
  refine ⟨B, fun v => (hB v).trans ?_, hBo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, A.fderiv]
  rfl

/-- The differential fixes the vectors tangent to the sphere. -/
theorem fderiv_sphereVec (hf : IsBallIsotopy f) (s : ℝ)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    fderiv ℝ (f s) (v.proj : EuclideanSpace ℝ (Fin 4)) (sphereVec v) = sphereVec v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : MDifferentiableAt (𝓡 3) (𝓡 4)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) v.proj :=
    (contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (𝓡 4) (𝓡 4) (f s) (v.proj : EuclideanSpace ℝ (Fin 4)) :=
    ((hf.contDiff_apply s).contMDiff _).mdifferentiableAt (by simp)
  have he : (f s ∘ fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q : EuclideanSpace ℝ (Fin 4))) =
      fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)) :=
    funext fun q => hf.fix_sphere s _ q.2
  have h := mfderiv_comp v.proj hg hd
  rw [he] at h
  have h' := DFunLike.congr_fun h v.2
  rw [← mfderiv_eq_fderiv]
  exact h'.symm

/-- At the sphere the radial component of the image of the outward normal is positive. -/
theorem inner_fderiv_pos (hf : IsBallIsotopy f) (s : ℝ)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {w : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < inner ℝ w (v.proj : EuclideanSpace ℝ (Fin 4))) :
    0 < inner ℝ (fderiv ℝ (f s) (v.proj : EuclideanSpace ℝ (Fin 4)) w)
      (v.proj : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set p : EuclideanSpace ℝ (Fin 4) := (v.proj : EuclideanSpace ℝ (Fin 4))
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
  have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := sphere_subset_closedBall v.proj.2
  set L := fderiv ℝ (f s) p
  -- vectors orthogonal to `p` are fixed
  have hperp : ∀ u, inner ℝ p u = (0 : ℝ) → L u = u := fun u hu => by
    obtain ⟨z, hz⟩ : u ∈ (mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        v.proj).range := by
      rw [range_mvfderiv_subtypeVal (n := 3) v.proj]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
    rw [← hz]
    exact hf.fderiv_sphereVec s ⟨v.proj, z⟩
  have hdec : ∀ u, L u = inner ℝ p u • L p + (u - inner ℝ p u • p) := fun u => by
    rw [← hperp (u - inner ℝ p u • p) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring),
      map_sub, map_smul]
    abel
  have hdot : ∀ u, inner ℝ p (L u) = inner ℝ p u * inner ℝ p (L p) := fun u => by
    rw [hdec, inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp]
    ring
  have h0 : 0 ≤ inner ℝ p (L p) := by
    have hmax : IsLocalMaxOn (fun y => inner ℝ p (f s y)) (closedBall 0 1) p :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by
        show inner ℝ p (f s y) ≤ inner ℝ p (f s p)
        rw [hf.fix_sphere s p v.proj.2, real_inner_self_eq_norm_sq, hp, one_pow]
        exact (real_inner_le_norm _ _).trans (by
          rw [hp, one_mul]
          exact mem_closedBall_zero_iff.1 ((hf.bijOn s).mapsTo hy))
    have hd : HasFDerivWithinAt (fun y => inner ℝ p (f s y)) ((innerSL ℝ p).comp L)
        (closedBall 0 1) p :=
      ((innerSL ℝ p).hasFDerivAt.comp p
        (((hf.contDiff_apply s).differentiable (by simp)) p).hasFDerivAt).hasFDerivWithinAt
    have hcone : -p ∈ posTangentConeAt (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p := by
      refine mem_posTangentConeAt_of_segment_subset
        ((convex_closedBall _ _).segment_subset hpc ?_)
      simp
    have h := hmax.hasFDerivWithinAt_nonpos hd hcone
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_neg] at h
    exact sub_nonpos.1 (sub_le_iff_le_add.2 (neg_le_iff_add_nonneg.1 h))
  have hne : inner ℝ p (L p) ≠ 0 := fun h => by
    obtain ⟨u, hu⟩ := (hf.bijective_fderiv s p hpc).2 p
    have h1 := hdot u
    rw [show L u = p from hu, real_inner_self_eq_norm_sq, hp, h] at h1
    norm_num at h1
  rw [real_inner_comm, hdot]
  rw [real_inner_comm] at hw
  exact mul_pos hw (lt_of_le_of_ne h0 hne.symm)

/-- **The image of a diagram under a stage of an isotopy of the closed ball.** -/
theorem exists_image_diagram (hf : IsBallIsotopy f) (s : ℝ) {ι : Type} [Finite ι]
    {L : ι → SphereLink} {T : SphereLink} (D : Diagram L T) :
    ∃ D' : Diagram L T, IsImageUnder (f s) D.ball D.surface D'.ball D'.surface ∧
      D'.surface.boundary = f s '' D.surface.boundary := by
  have hinj : InjOn (f s) (closedBall 0 1) := (hf.bijOn s).injOn
  have hsm : ContMDiff (𝓡 4) (𝓡 4) ∞ (f s) := (hf.contDiff_apply s).contMDiff
  have hmd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (f s) x := hsm.mdifferentiable (by simp)
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    hsm.contMDiffOn (hinj.mono D.carrier_subset') fun x hx => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact (hf.bijective_fderiv s x (D.carrier_subset' hx)).1
  rw [tangentMapWithin_univ] at hSf hSn
  choose b hb using fun i => (D.ball i).exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_ball (D.image_subset' i) hsm.contMDiffOn (hinj.mono ball_subset_closedBall)
    (fun x hx _ => hf.preservesAt s (ball_subset_closedBall hx))
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have himg : ∀ i, (b i).image = f s '' (D.ball i).image := fun i => by
    rw [Ball.image, Ball.image, hb, image_comp]
  have hbc : ∀ i, (D.ball i).image ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun i => (D.image_subset' i).trans ball_subset_closedBall
  have hsph : ∀ i, (b i).sphereMap = f s ∘ (D.ball i).sphereMap := fun i => by
    funext p
    show (b i).toFun p = _
    rw [hb]
    rfl
  have htan : ∀ i (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      tangentMap (𝓡 3) (𝓡 4) (b i).sphereMap v =
        tangentMap (𝓡 4) (𝓡 4) (f s) (tangentMap (𝓡 3) (𝓡 4) (D.ball i).sphereMap v) :=
    fun i v => by
    rw [hsph]
    exact tangentMap_comp_at v (hmd _) ((D.ball i).mdifferentiableAt_sphereMap v.proj)
  refine ⟨{
    ball := b
    surface := S
    disjoint' := fun i k h => by
      show Disjoint (b i).image (b k).image
      rw [himg, himg, disjoint_iff_inter_eq_empty, ← hinj.image_inter (hbc i) (hbc k),
        (D.disjoint' h).inter_eq, image_empty]
    inter_image' := fun i => by
      rw [hSc, himg, ← hinj.image_inter D.carrier_subset' (hbc i), D.inter_image' i, hsph,
        image_comp]
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    image_subset' := fun i => by
      rw [himg]
      exact ((hf.mapsTo_ball s).mono (D.image_subset' i) subset_rfl).image_subset
    carrier_subset' := by
      rw [hSc]
      exact ((hf.bijOn s).mapsTo.mono D.carrier_subset' subset_rfl).image_subset
    crosses_standard' := ⟨?_, fun v hv => ?_, ?_⟩
    boundary_eq' := ?_ }, ⟨fun i p _ => congrFun (hb i) p, hSc.symm, hSf.symm, hSn.symm⟩, hSb⟩
  · have hr : range (D.ball i).sphereMap ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      range_subset_iff.2 fun p =>
        hbc i (mem_image_of_mem (D.ball i).toFun (sphere_subset_closedBall p.2))
    rw [hSc, hsph, range_comp, ← hinj.image_inter D.carrier_subset' hr,
      (D.crosses' i).1, image_comp]
  · obtain ⟨a, ha, hfr⟩ := (D.crosses' i).2.1 v hv
    refine ⟨a, ha, hSf ▸ ⟨_, hfr, Prod.ext ?_ (htan i v).symm⟩⟩
    rw [hb]
    exact (tangentMap_comp_at (I := 𝓡 4)
      (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hmd _) ((D.ball i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan, hSn]
    exact ⟨_, (D.crosses' i).2.2 ⟨v, hv, rfl⟩, rfl⟩
  · have h := D.crosses_standard'.1
    rw [show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe] at h ⊢
    rw [← h, hSc]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      have he : f s x = x := hinj ((hf.bijOn s).mapsTo (D.carrier_subset' hx))
        (D.carrier_subset' hx) (hf.fix_sphere s _ hz)
      rw [he] at hz ⊢
      exact ⟨hx, hz⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨z, hz, hf.fix_sphere s z hz'⟩, hz'⟩
  · obtain ⟨a, ha, hfr⟩ := D.crosses_standard'.2.1 v hv
    refine ⟨fderiv ℝ (f s) v.proj a, hf.inner_fderiv_pos s v ha,
      hSf ▸ ⟨_, hfr, Prod.ext ?_ ?_⟩⟩
    · show (⟨f s (v.proj : EuclideanSpace ℝ (Fin 4)),
          mfderiv (𝓡 4) (𝓡 4) (f s) (v.proj : EuclideanSpace ℝ (Fin 4))
            (mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : EuclideanSpace ℝ (Fin 4)) a)⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(v.proj : EuclideanSpace ℝ (Fin 4)),
          mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : EuclideanSpace ℝ (Fin 4))
            (fderiv ℝ (f s) v.proj a)⟩
      rw [mfderiv_id, hf.fix_sphere s _ v.proj.2, mfderiv_eq_fderiv]
      rfl
    · show (⟨f s (v.proj : EuclideanSpace ℝ (Fin 4)),
          mfderiv (𝓡 4) (𝓡 4) (f s) (v.proj : EuclideanSpace ℝ (Fin 4)) (sphereVec v)⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), sphereVec v⟩
      rw [hf.fix_sphere s _ v.proj.2, mfderiv_eq_fderiv]
      exact congrArg (fun c => (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), c⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) (hf.fderiv_sphereVec s v)
  · rintro _ ⟨v, hv, rfl⟩
    rw [hSn]
    refine ⟨_, D.crosses_standard'.2.2 ⟨v, hv, rfl⟩, ?_⟩
    show (⟨f s (v.proj : EuclideanSpace ℝ (Fin 4)),
        mfderiv (𝓡 4) (𝓡 4) (f s) (v.proj : EuclideanSpace ℝ (Fin 4)) (sphereVec v)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
      ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), sphereVec v⟩
    rw [hf.fix_sphere s _ v.proj.2, mfderiv_eq_fderiv]
    exact congrArg (fun c => (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), c⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) (hf.fderiv_sphereVec s v)
  · rw [hSb, D.boundary_eq', image_union, image_iUnion]
    refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun i => by rw [hsph, image_comp])
    rw [image_image]
    exact image_congr fun p _ => hf.fix_sphere s _ p.2

end IsBallIsotopy

end Lasagna

end

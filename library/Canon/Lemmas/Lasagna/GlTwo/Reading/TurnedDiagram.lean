/-
Diagrams turned by linear isometries.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Turned diagrams

A linear isometry of space of positive determinant turns a diagram to a diagram over the turned
links: the balls are conjugated, so that a round ball stays round, and the surface is the image.

## Main results

* `Lasagna.GlTwo.exists_turned`: the turned diagram, with the turn carrying one to the other.
* `Lasagna.GlTwo.isRadial_turned`: a radial diagram is turned to a radial one.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {R : E4 ≃ₗᵢ[ℝ] E4} {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- The linear isometry as a diffeomorphism. -/
private abbrev turnMap (R : E4 ≃ₗᵢ[ℝ] E4) : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
  R.toContinuousLinearEquiv.toDiffeomorph

/-- A ball conjugated by the isometry. -/
theorem exists_turnedBall (hR : 0 < LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ b' : Ball (Manifold.Orientation.euclidean 4), ∀ x, b'.toFun (R x) = R (b.toFun x) := by
  have hf := Manifold.Orientation.euclidean_preserves_of_det_pos R.toContinuousLinearEquiv hR
  have hd : ∀ A : E4 ≃ₗᵢ[ℝ] E4, MDifferentiable (𝓡 4) (𝓡 4) (turnMap A) := fun A =>
    (turnMap A).mdifferentiable (by simp)
  have hf' : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4)
      (turnMap R.symm) :=
    Manifold.Orientation.Preserves.of_inverse hf R.apply_symm_apply (hd R) (hd R.symm)
  obtain ⟨U, hUo, hUb, hUs, hUi, hUp, hUI⟩ := b.exists_open'
  refine ⟨⟨fun x => R (b.toFun (R.symm x)), R '' U, R.toHomeomorph.isOpenMap U hUo,
    fun x hx => ⟨R.symm x, hUb (by
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]),
      R.apply_symm_apply x⟩, ?_, ?_, ?_, fun p _ => BoundarylessManifold.isInteriorPoint⟩,
    fun x => by simp only [R.symm_apply_apply]⟩
  · refine (turnMap R).contMDiff.comp_contMDiffOn
      (hUs.comp (turnMap R.symm).contMDiff.contMDiffOn ?_)
    rintro _ ⟨u, hu, rfl⟩
    show R.symm (R u) ∈ U
    rwa [R.symm_apply_apply]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have h' := R.injective h
    simp only [R.symm_apply_apply] at h'
    rw [hUi hu hw h']
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := hp
    have hq : R.symm (R u) ∈ U := by rwa [R.symm_apply_apply]
    have hbd : MDifferentiableAt (𝓡 4) (𝓡 4) b.toFun (R.symm (R u)) :=
      (hUs.contMDiffAt (hUo.mem_nhds hq)).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (hf _)
      (Manifold.Orientation.PreservesAt.comp (hUp _ hq) (hf' _) hbd (hd R.symm _))
      (hd R _) (hbd.comp (R u) (hd R.symm _))

/-- Differentials of maps that commute with the isometry. -/
theorem tangentMap_turn {a b : E4 → E4} (h : ∀ x, b (R x) = R (a x)) {w : TangentBundle (𝓡 4) E4}
    (ha : MDifferentiableAt (𝓡 4) (𝓡 4) a w.proj)
    (hb : MDifferentiableAt (𝓡 4) (𝓡 4) b (R w.proj)) :
    tangentMap (𝓡 4) (𝓡 4) b (tangentMap (𝓡 4) (𝓡 4) (turnMap R) w) =
      tangentMap (𝓡 4) (𝓡 4) (turnMap R) (tangentMap (𝓡 4) (𝓡 4) a w) := by
  have hd : MDifferentiable (𝓡 4) (𝓡 4) (turnMap R) := (turnMap R).mdifferentiable (by simp)
  have e : b ∘ (turnMap R) = (turnMap R) ∘ a := funext h
  exact (tangentMap_comp_at w hb (hd _)).symm.trans
    ((congrArg (fun F => tangentMap (𝓡 4) (𝓡 4) F w) e).trans
      (tangentMap_comp_at w (hd _) ha))

/-- Differentials of spheres that commute with the isometry and its map of the sphere. -/
theorem tangentMap_sphere_turn {a b : S3 → E4} (h : ∀ p, b (g p) = R (a p))
    {v : TangentBundle (𝓡 3) S3} (ha : MDifferentiableAt (𝓡 3) (𝓡 4) a v.proj)
    (hb : MDifferentiableAt (𝓡 3) (𝓡 4) b (g v.proj)) :
    tangentMap (𝓡 3) (𝓡 4) b (tangentMap (𝓡 3) (𝓡 3) g v) =
      tangentMap (𝓡 4) (𝓡 4) (turnMap R) (tangentMap (𝓡 3) (𝓡 4) a v) := by
  have hd : MDifferentiable (𝓡 4) (𝓡 4) (turnMap R) := (turnMap R).mdifferentiable (by simp)
  have e : b ∘ g = (turnMap R) ∘ a := funext h
  exact (tangentMap_comp_at v hb (g.mdifferentiable (by simp) _)).symm.trans
    ((congrArg (fun F => tangentMap (𝓡 3) (𝓡 4) F v) e).trans
      (tangentMap_comp_at v (hd _) ha))

/-- The image of a crossing is a crossing along the turned link. -/
theorem crosses_turn (hg : ∀ p : S3, R p = g p) {S : Surface (𝓡 4) E4}
    {b b' : Ball (Manifold.Orientation.euclidean 4)} (hb : ∀ x, b'.toFun (R x) = R (b.toFun x))
    {K K' : SphereLink} (hK : K.IsMappedTo g K') (h : S.Crosses b K) :
    (S.push (turnMap R)).Crosses b' K' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ p, b'.sphereMap (g p) = R (b.sphereMap p) := fun p => by
    show b'.toFun (g p : E4) = _
    rw [← hg, hb]
    rfl
  have hsv := fun v : TangentBundle (𝓡 3) S3 => tangentMap_sphere_turn hs
    (b.mdifferentiableAt_sphereMap v.proj) (b'.mdifferentiableAt_sphereMap (g v.proj))
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · show R '' S.carrier ∩ range b'.sphereMap = b'.sphereMap '' K'.carrier
    have hcomp : b'.sphereMap ∘ g = R ∘ b.sphereMap := funext hs
    have hrange : range b'.sphereMap = range (R ∘ b.sphereMap) :=
      hcomp ▸ (g.surjective.range_comp b'.sphereMap).symm
    rw [OrientedFramedLink.carrier_eq_image hK, ← image_comp, hcomp, hrange, range_comp,
      ← image_inter R.injective, h1, image_comp]
  · obtain ⟨v₀, hv₀, rfl⟩ := hK.1 ▸ hv
    obtain ⟨a, ha, hfr⟩ := h2 v₀ hv₀
    have hp : (v₀.proj : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall v₀.proj.2
    refine ⟨R a, ?_, ⟨_, hfr, Prod.ext ?_ (hsv v₀).symm⟩⟩
    · show 0 < inner ℝ (R a) (g v₀.proj : E4)
      rwa [← hg, LinearIsometryEquiv.inner_map_map]
    · have hgp : R (v₀.proj : E4) ∈ closedBall (0 : E4) 1 := by
        rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
      refine (tangentMap_turn (w := ⟨(v₀.proj : E4), a⟩) hb (b.mdifferentiableAt_toFun hp)
        (b'.mdifferentiableAt_toFun hgp)).symm.trans ?_
      have e : tangentMap (𝓡 4) (𝓡 4) (turnMap R) (⟨(v₀.proj : E4), a⟩ :
          TangentBundle (𝓡 4) E4) = ⟨(g v₀.proj : E4), R a⟩ :=
        Bundle.TotalSpace.ext (hg _) (heq_of_eq (by
          show mfderiv (𝓡 4) (𝓡 4) (turnMap R) (v₀.proj : E4) a = R a
          rw [mfderiv_eq_fderiv]
          exact DFunLike.congr_fun R.toContinuousLinearEquiv.fderiv a))
      rw [e]
      rfl
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨v₀, hv₀, rfl⟩ := hK.2 ▸ hv
    exact ⟨_, h3 (mem_image_of_mem _ hv₀), (hsv v₀).symm⟩

variable {L L' : ι → SphereLink} {T T' : SphereLink}

/-- **The turned diagram.** -/
theorem exists_turned (hR : 0 < LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (hg : ∀ p : S3, R p = g p)
    (hgo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (D : Lasagna.Diagram L T) (hL : ∀ i, (L i).IsMappedTo g (L' i)) (hT : T.IsMappedTo g T') :
    ∃ D' : Lasagna.Diagram L' T', (∀ i x, (D'.ball i).toFun (R x) = R ((D.ball i).toFun x)) ∧
      D'.surface.carrier = R '' D.surface.carrier ∧
      D'.surface.normal = tangentMap (𝓡 4) (𝓡 4) R.toContinuousLinearEquiv.toDiffeomorph ''
        D.surface.normal ∧
      Carries R.toContinuousLinearEquiv.toDiffeomorph (Equiv.refl ι) (fun _ => g) g D D' := by
  choose b hb using fun i => exists_turnedBall hR (D.ball i)
  have hRc : R '' closedBall 0 1 = closedBall 0 1 := by rw [R.image_closedBall, map_zero]
  have hs : ∀ i p, (b i).sphereMap (g p) = R ((D.ball i).sphereMap p) := fun i p => by
    show (b i).toFun (g p : E4) = _
    rw [← hg, hb]
    rfl
  have himg : ∀ i, (b i).image = R '' (D.ball i).image := fun i => by
    rw [Ball.image, Ball.image, ← image_comp,
      show (R : E4 → E4) ∘ (D.ball i).toFun = (b i).toFun ∘ R from funext fun x => (hb i x).symm,
      image_comp, hRc]
  have hsimg : ∀ i, (b i).sphereMap '' (L' i).carrier =
      R '' ((D.ball i).sphereMap '' (L i).carrier) := fun i => by
    rw [OrientedFramedLink.carrier_eq_image (hL i), image_image, image_image]
    exact image_congr fun p _ => hs i p
  have hstd : ∀ x : E4, Ball.standard.toFun (R x) = R (Ball.standard.toFun x) := fun _ => rfl
  have hTimg : Ball.standard.sphereMap '' T'.carrier =
      R '' (Ball.standard.sphereMap '' T.carrier) := by
    rw [OrientedFramedLink.carrier_eq_image hT, image_image, image_image]
    exact image_congr fun p _ => (hg p).symm
  refine ⟨{
    ball := b
    surface := D.surface.push (turnMap R)
    disjoint' := fun i j h => by
      show Disjoint (b i).image (b j).image
      rw [himg, himg]
      exact Set.disjoint_image_of_injective R.injective (D.disjoint' h)
    inter_image' := fun i => by
      show R '' D.surface.carrier ∩ _ = _
      rw [himg, hsimg, ← image_inter R.injective, D.inter_image']
    crosses' := fun i => crosses_turn hg (hb i) (hL i) (D.crosses' i)
    image_subset' := fun i => by
      rw [himg, show Metric.ball (0 : E4) 1 = R '' Metric.ball 0 1 by
        rw [R.image_ball, map_zero]]
      exact image_mono (D.image_subset' i)
    carrier_subset' := by
      rw [← hRc]
      exact image_mono D.carrier_subset'
    crosses_standard' := crosses_turn hg hstd hT D.crosses_standard'
    boundary_eq' := by
      show R '' D.surface.boundary = _
      rw [D.boundary_eq', image_union, image_iUnion, hTimg]
      simp only [hsimg] }, hb, rfl, rfl, ?_⟩
  exact Carries.of_isCarriedTo
    ⟨rfl, rfl, rfl, fun i => (himg i).symm, fun i p => (hs i p).symm, fun _ => hgo, hL⟩
    (Manifold.Orientation.euclidean_preserves_of_det_pos R.toContinuousLinearEquiv hR)
    hRc hg hgo hT

/-- **A radial diagram is turned to a radial one.** -/
theorem isRadial_turned (hg : ∀ p : S3, R p = g p) {K K' : SphereLink}
    (hK : K.IsMappedTo g K') {D : Lasagna.Diagram (fun _ : Unit => K) K}
    {D' : Lasagna.Diagram (fun _ : Unit => K') K'}
    (hb : ∀ i x, (D'.ball i).toFun (R x) = R ((D.ball i).toFun x))
    (hc : D'.surface.carrier = R '' D.surface.carrier)
    (hn : D'.surface.normal = tangentMap (𝓡 4) (𝓡 4) R.toContinuousLinearEquiv.toDiffeomorph ''
      D.surface.normal) (hD : D.IsRadial) : D'.IsRadial := by
  obtain ⟨r, h0, h1, hball, hcar, hnor⟩ := hD
  refine ⟨r, h0, h1, fun p hp => ?_, ?_, ?_⟩
  · have hq : R.symm p ∈ closedBall (0 : E4) 1 := by
      rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
    have h := hb () (R.symm p)
    rwa [R.apply_symm_apply, hball _ hq, map_smul, R.apply_symm_apply] at h
  · rw [hc, hcar]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
      exact ⟨g p, OrientedFramedLink.carrier_eq_image hK ▸ mem_image_of_mem _ hp, t, ht,
        by rw [map_smul, hg]⟩
    · rintro ⟨_, hp, t, ht, rfl⟩
      obtain ⟨p, hp', rfl⟩ := (OrientedFramedLink.carrier_eq_image hK).subset hp
      exact ⟨t • (p : E4), ⟨p, hp', t, ht, rfl⟩, by rw [map_smul, hg]⟩
  · have hcoe : ∀ x : S3, MDifferentiableAt (𝓡 3) (𝓡 4) (fun y : S3 => (y : E4)) x := fun x =>
      (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
    have hsm : ∀ (t : ℝ) (x : E4), MDifferentiableAt (𝓡 4) (𝓡 4) (fun y : E4 => t • y) x :=
      fun t x => ((contDiff_id.const_smul t).contMDiff (n := 1) x).mdifferentiableAt one_ne_zero
    have key : ∀ (t : ℝ) (v : TangentBundle (𝓡 3) S3),
        tangentMap (𝓡 4) (𝓡 4) (fun y : E4 => t • y)
          (tangentMap (𝓡 3) (𝓡 4) (fun y : S3 => (y : E4)) (tangentMap (𝓡 3) (𝓡 3) g v)) =
          tangentMap (𝓡 4) (𝓡 4) (turnMap R) (tangentMap (𝓡 4) (𝓡 4) (fun y : E4 => t • y)
            (tangentMap (𝓡 3) (𝓡 4) (fun y : S3 => (y : E4)) v)) := fun t v => by
      rw [tangentMap_sphere_turn (fun p => (hg p).symm) (hcoe _) (hcoe _),
        tangentMap_turn (fun x => (map_smul R t x).symm) (hsm t _) (hsm t _)]
    rw [hn, hnor]
    ext x
    constructor
    · rintro ⟨_, ⟨v, hv, t, ht, rfl⟩, rfl⟩
      exact ⟨_, hK.2 ▸ mem_image_of_mem _ hv, t, ht, (key t v).symm⟩
    · rintro ⟨_, hv, t, ht, rfl⟩
      obtain ⟨v, hv', rfl⟩ := hK.2 ▸ hv
      exact ⟨_, ⟨v, hv', t, ht, rfl⟩, (key t v).symm⟩

end Lasagna.GlTwo

end

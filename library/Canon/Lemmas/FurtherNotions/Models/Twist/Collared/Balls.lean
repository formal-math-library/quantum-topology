/-
Collars of the input balls of a straight diagram.
-/
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.GlTwo.Reading.Insertion
import Canon.Lemmas.Lasagna.Twist.Collar
import Canon.Lemmas.FurtherNotions.Models.Twist.Collared.Germ
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyUnion

/-!
# Collars of the input balls

A diagram is carried, by a diffeomorphism of the space which is supported near the input balls
and fixes their spheres, to a diagram with the same balls which have collars in which the surface
is the product of the link with an interval.  The value does not change.

## Main results

* `Lasagna.Surface.Crosses.of_image`: crossings transported along a map.
* `Lasagna.Diagram.exists_collar_family`: the family at one ball.
* `Lasagna.Diagram.IsStraight.exists_collars`: collars of all balls of a straight diagram.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A surface which contains the image of another near a sphere crosses the image of the sphere
along the same link. -/
theorem Surface.Crosses.of_image {M S : Surface (𝓡 4) E4}
    {φ ψ : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink} {Φ : E4 → E4}
    (h : M.Crosses φ K) (hΦ : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) Φ x)
    (hψ : ∀ p ∈ closedBall (0 : E4) 1, ψ.toFun p = Φ (φ.toFun p))
    (hc : ∀ p, ψ.sphereMap p ∈ S.carrier ↔ φ.sphereMap p ∈ M.carrier)
    (hf : ∀ q ∈ M.frames, q.1.proj ∈ range φ.sphereMap →
      Prod.map (tangentMap (𝓡 4) (𝓡 4) Φ) (tangentMap (𝓡 4) (𝓡 4) Φ) q ∈ S.frames)
    (hn : ∀ u ∈ M.normal, u.proj ∈ range φ.sphereMap →
      tangentMap (𝓡 4) (𝓡 4) Φ u ∈ S.normal) : S.Crosses ψ K := by
  have hs : ψ.sphereMap = Φ ∘ φ.sphereMap := funext fun p => hψ p (sphere_subset_closedBall p.2)
  have ht : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 3) (𝓡 4) ψ.sphereMap v =
        tangentMap (𝓡 4) (𝓡 4) Φ (tangentMap (𝓡 3) (𝓡 4) φ.sphereMap v) := fun v => by
    rw [hs]
    exact tangentMap_comp_at v (hΦ _) (φ.mdifferentiableAt_sphereMap v.proj)
  refine ⟨Subset.antisymm ?_ ?_, fun v hv => ?_, ?_⟩
  · rintro _ ⟨hx, p, rfl⟩
    obtain ⟨k, hk, hkp⟩ := h.1.subset ⟨(hc p).1 hx, p, rfl⟩
    exact ⟨k, hk, by rw [hs, comp_apply, comp_apply, hkp]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hc p).2 (h.1.symm.subset (mem_image_of_mem _ hp)).1, p, rfl⟩
  · obtain ⟨a, ha, hfr⟩ := h.2.1 v hv
    refine ⟨a, ha, ?_⟩
    have hp : (v.proj : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall v.proj.2
    have heq : EqOn ψ.toFun (Φ ∘ φ.toFun) (closedBall (0 : E4) 1) := fun p hp => hψ p hp
    have hdφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ.toFun (v.proj : E4) := φ.mdifferentiableAt_toFun hp
    have hdψ : MDifferentiableAt (𝓡 4) (𝓡 4) ψ.toFun (v.proj : E4) := ψ.mdifferentiableAt_toFun hp
    have hdc : MDifferentiableAt (𝓡 4) (𝓡 4) (Φ ∘ φ.toFun) (v.proj : E4) := (hΦ _).comp _ hdφ
    let u : TangentBundle (𝓡 4) E4 := ⟨(v.proj : E4), a⟩
    have e : tangentMap (𝓡 4) (𝓡 4) ψ.toFun u =
        tangentMap (𝓡 4) (𝓡 4) Φ (tangentMap (𝓡 4) (𝓡 4) φ.toFun u) :=
      (tangentMap_eq_of_eqOn_closedBall heq (v := u) hp hdψ hdc).trans
        (tangentMap_comp_at u (hΦ _) hdφ)
    have := hf _ hfr ⟨v.proj, rfl⟩
    rw [show (⟨ψ.toFun v.proj, mfderiv (𝓡 4) (𝓡 4) ψ.toFun v.proj a⟩ :
      TangentBundle (𝓡 4) E4) = tangentMap (𝓡 4) (𝓡 4) ψ.toFun u from rfl, e,
      ht]
    exact this
  · rintro _ ⟨w, hw, rfl⟩
    rw [ht]
    exact hn _ (h.2.2 (mem_image_of_mem _ hw)) ⟨w.proj, rfl⟩

/-- A stage of a supported family of four-space keeps the orientation. -/
private theorem preservesAt_stage {O : Set E4} {Θ : ℝ → E4 → E4}
    (h : Manifold.IsSupportedFamily O Θ) (t : ℝ) (x : E4) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) (Θ t) x := by
  let A : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective (fderiv ℝ (Θ t) x : E4 →ₗ[ℝ] E4)
    (h.bijective_fderiv t x)).toContinuousLinearEquiv
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.euclidean_preserves_of_det_pos A
    (h.det_fderiv_pos t x) x
  refine ⟨B, fun v => (hB v).trans ?_, hBo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, A.fderiv]
  rfl

/-- The two vectors of a positive basis of a surface have one base point. -/
private theorem proj_snd_of_mem_frames (S : Surface (𝓡 4) E4)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    q.2.proj = q.1.proj := by
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, -, -, hfr, -⟩ := S.exists_parametrization'
  rw [hfr] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  rfl

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- **The family at one ball.**  A family supported in a given neighbourhood of a ball, which
fixes its sphere and keeps it, whose last stage carries the surface to one for which the ball has
a collar in the neighbourhood.  This is stated for every surface which agrees with the image
there. -/
theorem Diagram.exists_collar_family (D : Diagram L T) (i : ι) {Ω : Set E4} (hΩ : IsOpen Ω)
    (hiΩ : (D.ball i).image ⊆ Ω) :
    ∃ Ξ : ℝ → E4 → E4, Manifold.IsSupportedFamily Ω Ξ ∧
      (∀ t p, Ξ t ((D.ball i).sphereMap p) = (D.ball i).sphereMap p) ∧
      (∀ t x, Ξ t x ∈ (D.ball i).image ↔ x ∈ (D.ball i).image) ∧
      ∃ (B : Ball (Manifold.Orientation.euclidean 4)) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ B.image ⊆ Ω ∧
        (∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = B.toFun (ρ • p)) ∧
        ∀ S : Surface (𝓡 4) E4,
          (∀ x ∈ Ω, x ∈ S.carrier ↔ x ∈ Ξ 1 '' D.surface.carrier) →
          (∀ q ∈ D.surface.frames, q.1.proj ∈ Ω →
            Prod.map (tangentMap (𝓡 4) (𝓡 4) (Ξ 1)) (tangentMap (𝓡 4) (𝓡 4) (Ξ 1)) q ∈
              S.frames) →
          (∀ u ∈ D.surface.normal, u.proj ∈ Ω →
            tangentMap (𝓡 4) (𝓡 4) (Ξ 1) u ∈ S.normal) →
          S.Crosses (D.ball i) (L i) ∧ S.Crosses B (L i) ∧
            S.carrier ∩ B.image = B.toFun '' (L i).cone ρ := by
  have hstd : Ball.standard.sphereMap = Subtype.val := rfl
  -- the ball extended to the space
  obtain ⟨U, hU, hUc, hb, hinj, hdet⟩ := GlTwo.det_fderiv_ball_pos (D.ball i)
  obtain ⟨Θ₀, hΘ₀, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball hU hUc hb hinj
    (fun x hx => (LinearEquiv.ofIsUnitDet (v := Module.finBasis ℝ E4)
      (v' := Module.finBasis ℝ E4) (f := (fderiv ℝ (D.ball i).toFun x).toLinearMap)
      (by rw [LinearMap.det_toMatrix]; exact (hdet x hx).ne'.isUnit)).bijective)
    (hdet 0 (hUc (mem_closedBall_self zero_le_one)))
  obtain ⟨Θ₀', hΘ₀', hinv⟩ := hΘ₀.exists_inverse
  set Φ := Θ₀ 1 with hΦdef
  set Φ' := Θ₀' 1 with hΦ'def
  have hleft : ∀ x, Φ' (Φ x) = x := fun x => (hinv 1 x).1
  have hright : ∀ x, Φ (Φ' x) = x := fun x => (hinv 1 x).2
  have hmd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) Φ x :=
    (hΘ₀.contDiff 1).contMDiff.mdifferentiable (by simp)
  have hmd' : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) Φ' x :=
    (hΘ₀'.contDiff 1).contMDiff.mdifferentiable (by simp)
  have hball : ∀ p ∈ closedBall (0 : E4) 1, (D.ball i).toFun p = Φ p := fun p hp =>
    (hev.self_of_nhdsSet p hp).symm
  have hball' : ∀ p ∈ closedBall (0 : E4) 1, p = Φ' ((D.ball i).toFun p) := fun p hp => by
    rw [hball p hp, hleft]
  have himg : (D.ball i).image = Φ '' closedBall (0 : E4) 1 := image_congr hball
  -- the surface seen from the ball
  obtain ⟨M, hMc, hMb, hMf, hMn⟩ := D.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    (hΘ₀'.contDiff 1).contMDiff.contMDiffOn (hΘ₀'.bijective 1).1.injOn fun x _ => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact (hΘ₀'.bijective_fderiv 1 x).1
  rw [tangentMapWithin_univ] at hMf hMn
  have hMmem : ∀ x, x ∈ M.carrier ↔ Φ x ∈ D.surface.carrier := fun x => by
    rw [hMc]
    exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, hright], fun h => ⟨_, h, hleft x⟩⟩
  have hX : M.Crosses Ball.standard (L i) := (D.crosses' i).of_image (Φ := Φ') hmd' hball'
    (fun p => by
      rw [hMmem]
      show Φ (p : E4) ∈ _ ↔ (D.ball i).toFun p ∈ _
      rw [hball p (sphere_subset_closedBall p.2)])
    (fun q hq _ => hMf ▸ mem_image_of_mem _ hq) fun u hu _ => hMn ▸ mem_image_of_mem _ hu
  have hTb : Subtype.val '' (L i).carrier ⊆ M.boundary := by
    rintro _ ⟨p, hp, rfl⟩
    refine hMb ▸ ⟨(D.ball i).sphereMap p, ?_, (hball' p (sphere_subset_closedBall p.2)).symm⟩
    rw [D.boundary_eq']
    exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩)
  have hnear : ∀ q ∈ Subtype.val '' (L i).carrier,
      ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' (L i).carrier := by
    rintro _ ⟨p, -, rfl⟩
    let C : Set E4 := sphere (0 : E4) 1 ∪ ⋃ j : {j // j ≠ i}, (D.ball j).image
    have hC : IsClosed C :=
      isClosed_sphere.union (isClosed_iUnion_of_finite fun j => (Ball.isCompact_image _).isClosed)
    have hpi : Φ (p : E4) ∈ (D.ball i).image :=
      himg ▸ mem_image_of_mem Φ (sphere_subset_closedBall p.2)
    have hpC : Φ (p : E4) ∉ C := by
      rintro (h | h)
      · exact (mem_ball_zero_iff.1 (D.image_subset' i hpi)).ne (mem_sphere_zero_iff_norm.1 h)
      · obtain ⟨⟨j, hj⟩, hjp⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (D.disjoint' hj) hjp hpi
    filter_upwards [((hΘ₀.contDiff 1).continuous.tendsto (p : E4)).eventually
      (hC.isOpen_compl.mem_nhds hpC)] with x hx hxb
    rw [hMb] at hxb
    obtain ⟨y, hy, rfl⟩ := hxb
    rw [show Θ₀ 1 (Θ₀' 1 y) = y from hright y] at hx
    rw [D.boundary_eq'] at hy
    rcases hy with ⟨q, -, rfl⟩ | hy
    · exact absurd (Or.inl q.2) hx
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
      rcases eq_or_ne j i with rfl | hji
      · exact ⟨q, hq, hball' q (sphere_subset_closedBall q.2)⟩
      · exact absurd (show (D.ball j).sphereMap q ∈ C from Or.inr (mem_iUnion.2
          ⟨⟨j, hji⟩, mem_image_of_mem _ (sphere_subset_closedBall q.2)⟩)) hx
  have hout : ∀ x ∈ M.carrier, 1 ≤ ‖x‖ := fun x hx => by
    by_contra h
    have hxb : x ∈ closedBall (0 : E4) 1 := mem_closedBall_zero_iff.2 (not_le.1 h).le
    obtain ⟨p, -, hp⟩ := (D.inter_image' i).subset
      ⟨(hMmem x).1 hx, himg ▸ mem_image_of_mem Φ hxb⟩
    rw [← hleft x, ← hp, Ball.sphereMap, ← hball' p (sphere_subset_closedBall p.2),
      norm_eq_of_mem_sphere] at h
    exact h le_rfl
  have hO : IsOpen (Φ ⁻¹' Ω) := hΩ.preimage (hΘ₀.contDiff 1).continuous
  have hDO : closedBall (0 : E4) 1 ⊆ Φ ⁻¹' Ω := fun x hx => hiΩ (himg ▸ mem_image_of_mem Φ hx)
  obtain ⟨Θ, M', hΘ, hΘS, hΘB, hM'c, hM'f, hM'n, hX', hev'⟩ :=
    M.exists_straight_outside hX hTb hnear hout hO (sphere_subset_closedBall.trans hDO)
  -- the family in the space
  obtain ⟨Ξ, hΞ, hΞΦ⟩ := hΘ.exists_conj hO (hΘ₀.contDiff 1).contDiffOn
    (hΘ₀.bijective 1).1.injOn fun x _ => hΘ₀.bijective_fderiv 1 x
  rw [image_preimage_eq Ω (hΘ₀.bijective 1).2] at hΞ
  refine ⟨Ξ, hΞ, fun t p => ?_, fun t x => ?_, ?_⟩
  · show Ξ t ((D.ball i).toFun p) = (D.ball i).toFun p
    rw [hball p (sphere_subset_closedBall p.2), hΞΦ t p (hDO (sphere_subset_closedBall p.2)),
      hΘS t p p.2]
  · rw [himg]
    refine ⟨fun h => ?_, ?_⟩
    · have hx : x ∈ Ω := (hΞ.mem_iff t x).1 (hiΩ (himg ▸ h))
      obtain ⟨y, rfl⟩ := (hΘ₀.bijective 1).2 x
      rw [hΞΦ t y hx] at h
      exact mem_image_of_mem Φ ((hΘB t y).1 (((hΘ₀.bijective 1).1.mem_set_image).1 h))
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Θ t y, (hΘB t y).2 hy, (hΞΦ t y (hDO hy)).symm⟩
  -- the radius of the collar
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : E4) 1).exists_cthickening_subset_open hO hDO
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  obtain ⟨a, ⟨hcar, hcr⟩, ha1, haδ⟩ :=
    (hev'.and (Ioo_mem_nhdsGT (show (1 : ℝ) < δ + 1 by linarith))).exists
  have ha0 : 0 < a := zero_lt_one.trans ha1
  obtain ⟨B, hB⟩ := (Ball.affine 0 a ha0).exists_image isOpen_univ (subset_univ _)
    (hΘ₀.contDiff 1).contMDiff.contMDiffOn (hΘ₀.bijective 1).1.injOn
    (fun x _ _ => preservesAt_stage hΘ₀ 1 x)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have hBf : ∀ p, B.toFun p = Φ (a • p) := fun p => by
    rw [hB]
    simp [Ball.affine, hΦdef]
  have haimg : (fun p : E4 => a • p) '' closedBall (0 : E4) 1 = closedBall 0 a := by
    rw [image_smul, smul_unitClosedBall, Real.norm_of_nonneg ha0.le]
  have hBimg : B.image = Φ '' closedBall (0 : E4) a := by
    rw [Ball.image, ← haimg, image_image]
    exact image_congr fun p _ => hBf p
  have haO : closedBall (0 : E4) a ⊆ Φ ⁻¹' Ω :=
    (closedBall_subset_closedBall haδ.le).trans hδO
  refine ⟨B, a⁻¹, inv_pos.2 ha0, inv_lt_one_of_one_lt₀ ha1,
    hBimg ▸ image_subset_iff.2 haO, fun p hp => ?_, fun S hSc hSf hSn => ?_⟩
  · rw [hBf, smul_inv_smul₀ ha0.ne', hball p hp]
  -- the surface in the neighbourhood is the image of the straightened one
  have hkey : ∀ u : TangentBundle (𝓡 4) E4, u.proj ∈ Ω → tangentMap (𝓡 4) (𝓡 4) Φ
      (tangentMap (𝓡 4) (𝓡 4) (Θ 1) (tangentMap (𝓡 4) (𝓡 4) Φ' u)) =
        tangentMap (𝓡 4) (𝓡 4) (Ξ 1) u := fun u hu => by
    have hmΘ : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (Θ 1) x :=
      (hΘ.contDiff 1).contMDiff.mdifferentiable (by simp)
    have he : Ξ 1 =ᶠ[𝓝 u.proj] Φ ∘ (Θ 1 ∘ Φ') := by
      filter_upwards [hΩ.mem_nhds hu] with z hz
      have h := hΞΦ 1 (Φ' z) (by rw [mem_preimage, hright]; exact hz)
      rwa [show Θ₀ 1 (Φ' z) = z from hright z] at h
    rw [← tangentMap_comp_at u (hmΘ _) (hmd' _),
      ← tangentMap_comp_at u (hmd _) ((hmΘ _).comp _ (hmd' _))]
    refine Bundle.TotalSpace.ext he.self_of_nhds.symm (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) (Φ ∘ (Θ 1 ∘ Φ')) u.proj u.2 = mfderiv (𝓡 4) (𝓡 4) (Ξ 1) u.proj u.2
    rw [he.mfderiv_eq]
    rfl
  have hback : ∀ z, Φ (Θ 1 (Φ' z)) ∈ Ω ↔ z ∈ Ω := fun z => by
    rw [show Φ (Θ 1 (Φ' z)) ∈ Ω ↔ Θ 1 (Φ' z) ∈ Φ ⁻¹' Ω from Iff.rfl, hΘ.mem_iff,
      mem_preimage, hright]
  have hc : ∀ y, Φ y ∈ Ω → (Φ y ∈ S.carrier ↔ y ∈ M'.carrier) := fun y hy => by
    rw [hSc _ hy, hM'c, hMc, image_image]
    have hval : ∀ z ∈ Ω, Ξ 1 z = Φ (Θ 1 (Φ' z)) := fun z hz => by
      have h := hΞΦ 1 (Φ' z) (by rw [mem_preimage, hright]; exact hz)
      rwa [show Θ₀ 1 (Φ' z) = z from hright z] at h
    constructor
    · rintro ⟨z, hz, e⟩
      rw [hval z ((hΞ.mem_iff 1 z).1 (e ▸ hy))] at e
      exact ⟨z, hz, (hΘ₀.bijective 1).1 e⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, hval z ((hback z).1 hy)⟩
  have hf : ∀ q ∈ M'.frames, Φ q.1.proj ∈ Ω →
      Prod.map (tangentMap (𝓡 4) (𝓡 4) Φ) (tangentMap (𝓡 4) (𝓡 4) Φ) q ∈ S.frames := by
    rw [hM'f, hMf]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hpΩ
    have h1 : p.1.proj ∈ Ω := (hback _).1 hpΩ
    have h2 : p.2.proj ∈ Ω := proj_snd_of_mem_frames _ hp ▸ h1
    simp only [Prod.map]
    rw [hkey _ h1, hkey _ h2]
    exact hSf p hp h1
  have hn : ∀ u ∈ M'.normal, Φ u.proj ∈ Ω → tangentMap (𝓡 4) (𝓡 4) Φ u ∈ S.normal := by
    rw [hM'n, hMn]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hpΩ
    have h1 : p.proj ∈ Ω := (hback _).1 hpΩ
    rw [hkey _ h1]
    exact hSn p hp h1
  have hsph : ∀ (φ : Ball (Manifold.Orientation.euclidean 4)), φ.image ⊆ Φ ⁻¹' Ω →
      ∀ x ∈ range φ.sphereMap, Φ x ∈ Ω := by
    rintro φ hφ _ ⟨p, rfl⟩
    exact hφ (mem_image_of_mem _ (sphere_subset_closedBall p.2))
  have hst := hsph Ball.standard (by rintro _ ⟨p, hp, rfl⟩; exact hDO hp)
  have haf : (Ball.affine 0 a ha0).image ⊆ Φ ⁻¹' Ω := by
    rintro _ ⟨p, hp, rfl⟩
    refine haO ?_
    simp only [Ball.affine, zero_add]
    exact haimg ▸ mem_image_of_mem _ hp
  refine ⟨hX'.of_image hmd hball (fun p => ?_) (fun q hq h => hf q hq (hst _ h))
    (fun u hu h => hn u hu (hst _ h)), (hcr ha0).of_image hmd (fun p _ => by
      rw [hB]; rfl) (fun p => ?_) (fun q hq h => hf q hq (hsph _ haf _ h))
    (fun u hu h => hn u hu (hsph _ haf _ h)), ?_⟩
  · show (D.ball i).toFun p ∈ _ ↔ (p : E4) ∈ _
    rw [hball p (sphere_subset_closedBall p.2)]
    exact hc _ (hst _ ⟨p, rfl⟩)
  · show B.toFun p ∈ _ ↔ (Ball.affine 0 a ha0).toFun p ∈ _
    rw [hB]
    exact hc _ (hsph _ haf _ ⟨p, rfl⟩)
  · rw [hBimg]
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      obtain ⟨q, hq, t, ht, rfl⟩ := hcar.subset ⟨(hc y (haO hy)).1 hx, hy⟩
      refine ⟨(t / a) • (q : E4), ⟨q, hq, t / a, ⟨?_, (div_le_one ha0).2 ht.2⟩, rfl⟩, ?_⟩
      · rw [inv_eq_one_div, div_le_div_iff_of_pos_right ha0]
        exact ht.1
      · rw [hBf, smul_smul, mul_div_cancel₀ t ha0.ne']
    · rintro ⟨_, ⟨q, hq, t, ht, rfl⟩, rfl⟩
      have hmem := hcar.symm.subset ⟨q, hq, a * t, ⟨?_, mul_le_of_le_one_right ha0.le ht.2⟩, rfl⟩
      · rw [hBf, smul_smul]
        exact ⟨(hc _ (haO hmem.2)).2 hmem.1, mem_image_of_mem Φ hmem.2⟩
      · have := mul_le_mul_of_nonneg_left ht.1 ha0.le
        rwa [mul_inv_cancel₀ ha0.ne'] at this

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **Collars of all balls of a straight diagram.**  A straight diagram has the value of one with
the same balls which is straight at the same radius and whose balls have disjoint collars; the
surfaces correspond under a homeomorphism of the space which fixes the unit sphere. -/
theorem Diagram.IsStraight.exists_collars {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} {T : SphereLink} {E : Diagram L T} {r : ℝ} (hE : E.IsStraight r)
    (hball : ∀ i, (E.ball i).image ⊆ Metric.ball 0 r) (A : Theory.{v} R N) :
    ∃ (E' : Diagram L T) (B : ι → Ball (Manifold.Orientation.euclidean 4)) (ρ : ι → ℝ)
      (h : E4 ≃ₜ E4), E'.IsStraight r ∧ E'.ball = E.ball ∧ (∀ i, E'.IsCollar i (B i) (ρ i)) ∧
      (Pairwise fun i j => Disjoint (B i).image (B j).image) ∧
      (∀ p ∈ sphere (0 : E4) 1, h p = p) ∧ h '' E.surface.carrier = E'.surface.carrier ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
        DirectSum.of (fun p => A.space T p) (E'.surface.degree N d) (A.evaluate E' d v) =
          DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) := by
  -- disjoint neighbourhoods of the balls
  obtain ⟨δ, hδ, hdis⟩ : ∃ δ > (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening δ (E.ball i).image) (thickening δ (E.ball j).image) := by
    have h : ∀ p : ι × ι, ∃ δ > (0 : ℝ), p.1 ≠ p.2 →
        Disjoint (thickening δ (E.ball p.1).image) (thickening δ (E.ball p.2).image) := fun p => by
      by_cases hp : p.1 = p.2
      · exact ⟨1, one_pos, fun h => absurd hp h⟩
      · obtain ⟨δ, hδ, h⟩ := (E.disjoint' hp).exists_thickenings (Ball.isCompact_image _)
          (Ball.isCompact_image _).isClosed
        exact ⟨δ, hδ, fun _ => h⟩
    choose e he hed using h
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p, δ ≤ e p :=
      eventually_all.2 fun p => eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (he p))
    obtain ⟨δ, hδe, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, fun i j hij => (hed (i, j) hij).mono (thickening_mono (hδe (i, j)) _)
      (thickening_mono (hδe (i, j)) _)⟩
  let Ω : ι → Set E4 := fun i => thickening δ (E.ball i).image ∩ Metric.ball 0 r
  have hΩ : ∀ i, IsOpen (Ω i) := fun i => isOpen_thickening.inter isOpen_ball
  have hΩd : Pairwise (Disjoint on Ω) := fun i j hij =>
    (hdis i j hij).mono inter_subset_left inter_subset_left
  choose Ξ hΞ hΞsph hΞimg B ρ hρ0 hρ1 hBΩ hbeq hS using fun i =>
    E.exists_collar_family i (hΩ i) (subset_inter (self_subset_thickening hδ _) (hball i))
  obtain ⟨F, hF, hFΞ⟩ := Manifold.exists_supportedFamily_iUnion hΩd hΞ
  have hFr : Manifold.IsSupportedFamily (Metric.ball (0 : E4) r) F :=
    hF.mono (iUnion_subset fun i => inter_subset_right)
  obtain ⟨F', hF', hinv⟩ := hFr.exists_inverse
  have hkeep : ∀ {G : ℝ → E4 → E4}, Manifold.IsSupportedFamily (Metric.ball (0 : E4) r) G →
      ∀ t, MapsTo (G t) (closedBall (0 : E4) 1) (closedBall 0 1) := fun hG t x hx => by
    by_cases hxr : x ∈ Metric.ball (0 : E4) r
    · exact ball_subset_closedBall (ball_subset_ball hE.lt_one.le (hG.mapsTo t hxr))
    · rwa [hG.eq_of_notMem t hxr]
  have hfix : ∀ t, ∀ x : E4, r ≤ ‖x‖ → F t x = x := fun t x hx =>
    hFr.eq_of_notMem t fun h => (mem_ball_zero_iff.1 h).not_ge hx
  have hiso : IsBallIsotopy F := ⟨hFr.1, hFr.2.1,
    fun t x hx => hfix t x (by rw [mem_sphere_zero_iff_norm.1 hx]; exact hE.lt_one.le),
    fun t => ⟨hkeep hFr t, (hFr.bijective t).1.injOn,
      fun x hx => ⟨F' t x, hkeep hF' t hx, (hinv t x).2⟩⟩,
    fun t x _ => hFr.bijective_fderiv t x⟩
  obtain ⟨E₁, hE₁, -⟩ := hiso.exists_image_diagram 1 E
  -- on each neighbourhood the family is the one of the ball
  have hmemΩ : ∀ i, (E.ball i).image ⊆ Ω i := fun i =>
    subset_inter (self_subset_thickening hδ _) (hball i)
  have hbimg : ∀ i, F 1 '' (E.ball i).image = (E.ball i).image := fun i => by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [hFΞ i 1 x (hmemΩ i hx)]
      exact (hΞimg i 1 x).2 hx
    · obtain ⟨x, rfl⟩ := (hΞ i).bijective 1 |>.2 y
      have hx := (hΞimg i 1 x).1 hy
      exact ⟨x, hx, hFΞ i 1 x (hmemΩ i hx)⟩
  have hbsph : ∀ i p, F 1 ((E.ball i).sphereMap p) = (E.ball i).sphereMap p := fun i p =>
    (hFΞ i 1 _ (hmemΩ i (mem_image_of_mem _ (sphere_subset_closedBall p.2)))).trans (hΞsph i 1 p)
  have hi₁ : ∀ i, (E₁.ball i).image = (E.ball i).image := fun i => by
    rw [Ball.image, image_congr (hE₁.1 i), ← image_image (F 1)]
    exact hbimg i
  have hs₁ : ∀ i, (E₁.ball i).sphereMap = (E.ball i).sphereMap := fun i =>
    funext fun p => (hE₁.1 i p (sphere_subset_closedBall p.2)).trans (hbsph i p)
  have hloc : ∀ i, ∀ u : TangentBundle (𝓡 4) E4, u.proj ∈ Ω i →
      tangentMap (𝓡 4) (𝓡 4) (F 1) u = tangentMap (𝓡 4) (𝓡 4) (Ξ i 1) u := fun i u hu => by
    have he : F 1 =ᶠ[𝓝 u.proj] Ξ i 1 := by
      filter_upwards [(hΩ i).mem_nhds hu] with z hz using hFΞ i 1 z hz
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) (F 1) u.proj u.2 = mfderiv (𝓡 4) (𝓡 4) (Ξ i 1) u.proj u.2
    rw [he.mfderiv_eq]
    rfl
  have hS₁ := fun i => hS i E₁.surface
    (fun x hx => by
      rw [← hE₁.2.1]
      constructor <;> rintro ⟨z, hz, rfl⟩
      · have hzΩ : z ∈ Ω i := by
          by_contra hn
          obtain ⟨y, hy⟩ := ((hΞ i).bijective 1).2 (F 1 z)
          have hyΩ : y ∈ Ω i := ((hΞ i).mem_iff 1 y).1 (hy ▸ hx)
          rw [← hFΞ i 1 y hyΩ] at hy
          exact hn ((hFr.bijective 1).1 hy ▸ hyΩ)
        exact ⟨z, hz, (hFΞ i 1 z hzΩ).symm⟩
      · exact ⟨z, hz, hFΞ i 1 z (((hΞ i).mem_iff 1 z).1 hx)⟩)
    (fun q hq hqΩ => hE₁.2.2.1.subset ⟨q, hq, Prod.ext (hloc i _ hqΩ)
      (hloc i _ (proj_snd_of_mem_frames _ hq ▸ hqΩ))⟩)
    fun u hu huΩ => hE₁.2.2.2.subset ⟨u, hu, hloc i u huΩ⟩
  let E' : Diagram L T :=
    { ball := E.ball
      surface := E₁.surface
      disjoint' := E.disjoint'
      inter_image' := fun i => by
        have h := E₁.inter_image' i
        rwa [hi₁, hs₁] at h
      crosses' := fun i => (hS₁ i).1
      image_subset' := E.image_subset'
      carrier_subset' := E₁.carrier_subset'
      crosses_standard' := E₁.crosses_standard'
      boundary_eq' := by simpa only [hs₁] using E₁.boundary_eq' }
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toEquiv := ⟨F 1, F' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
      contMDiff_toFun := (hFr.contDiff 1).contMDiff
      contMDiff_invFun := (hF'.contDiff 1).contMDiff }
  have hnrm : ∀ x : E4, r ≤ ‖F 1 x‖ ↔ r ≤ ‖x‖ := fun x =>
    ⟨fun h => not_lt.1 fun hlt =>
      (mem_ball_zero_iff.1 (hFr.mapsTo 1 (mem_ball_zero_iff.2 hlt))).not_ge h,
      fun h => by rwa [hfix 1 x h]⟩
  refine ⟨E', B, ρ, f.toHomeomorph,
    ⟨hE.pos, hE.lt_one, ?_, ?_, hE.image_subset⟩, rfl,
    fun i => ⟨hρ0 i, hρ1 i, (hBΩ i).trans (inter_subset_right.trans
      (ball_subset_ball hE.lt_one.le)), hbeq i, (hS₁ i).2.1, (hS₁ i).2.2⟩,
    fun i j hij => (hΩd hij).mono (hBΩ i) (hBΩ j), fun p hp => hiso.fix_sphere 1 p hp,
    hE₁.2.1, fun d v => ?_⟩
  · show E₁.surface.carrier ∩ {x | r ≤ ‖x‖} = T.cone r
    rw [← hE₁.2.1, ← hE.carrier_inter]
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      have hz' : r ≤ ‖z‖ := (hnrm z).1 hx
      rw [hfix 1 z hz']
      exact ⟨hz, hz'⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨x, hx, hfix 1 x hxr⟩, hxr⟩
  · obtain ⟨-, -, -, C, hC, hCr, hid⟩ := hFr
    have hT : ∀ u : TangentBundle (𝓡 4) E4, r ≤ ‖u.proj‖ →
        tangentMap (𝓡 4) (𝓡 4) (F 1) u = u := fun u hu => by
      have he : F 1 =ᶠ[𝓝 u.proj] _root_.id := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
          (fun h => (mem_ball_zero_iff.1 (hCr h)).not_ge hu)] with z hz using hid 1 z hz
      refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) (F 1) u.proj u.2 = u.2
      rw [he.mfderiv_eq, mfderiv_id]
      rfl
    show E₁.surface.normal ∩ {u | r ≤ ‖u.proj‖} = T.coneFraming r
    rw [← hE₁.2.2.2, ← hE.normal_inter]
    ext u
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hu⟩
      have hu' : r ≤ ‖z.proj‖ := (hnrm _).1 hu
      rw [hT z hu'] at hu ⊢
      exact ⟨hz, hu⟩
    · rintro ⟨hu, hur⟩
      exact ⟨⟨u, hu, hT u hur⟩, hur⟩
  · refine (A.of_evaluate_eq_of_isCarriedTo E E' (f := f) (e := Equiv.refl _)
      (g := fun _ => Diffeomorph.refl _ _ ∞)
      ⟨hE₁.2.1, hE₁.2.2.1, hE₁.2.2.2, hbimg, hbsph,
        fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => (L i).isMappedTo_refl⟩
      (fun x => preservesAt_stage hFr 1 x) (hiso.bijOn 1).image_eq
      (fun p hp => hiso.fix_sphere 1 p hp)
      fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm).trans
      (by rw [koszulSign_refl, Units.val_one, one_smul]; rfl)

end Lasagna

end

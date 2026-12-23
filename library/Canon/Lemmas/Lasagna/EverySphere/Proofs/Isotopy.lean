/-
Isotopic lasagna diagrams in arbitrary 4-balls have equal maps.
-/
import Canon.Lemmas.Lasagna.EverySphere.Proofs.Laws
import Canon.Lemmas.Lasagna.SurfaceFrames
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Isotopic diagrams in any 4-ball

## Main results

* `Lasagna.Theory.of_value_eq_of_isIsotopicRel`: diagrams that are isotopic rel boundary have equal
  maps.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function FurtherTheorems.LinksInSpheres

noncomputable section

namespace Lasagna

universe v w

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {ι : Type} {B : FourBall} {X : ι → LinkInSphere} {Y : LinkInSphere}

namespace BallDiagram

/-- The image of a diagram under a diffeomorphism of the ball that keeps the removed balls and fixes
the boundary spheres. -/
theorem exists_push [Finite ι] (D : BallDiagram B X Y) {f : B.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ B.carrier}
    (hf : B.orientation.Preserves B.orientation f) (ho : ∀ x, f (D.outer x) = D.outer x)
    (hr : ∀ i, f '' D.removed i = D.removed i) (hi : ∀ i x, f (D.inner i x) = D.inner i x) :
    ∃ D' : BallDiagram B X Y, D'.removed = D.removed ∧ D'.outer = D.outer ∧ D'.inner = D.inner ∧
      D'.surface = D.surface.push f := by
  obtain ⟨bd, L, F, hFS, hY, hF⟩ := D.exists_filling'
  have hbd : bd.IsMappedTo f bd := by
    refine (hY.comp_iff (D.isBoundary'.1.mdifferentiable (by simp))
      fun x => f.mdifferentiable (by simp) _).1 ?_
    rwa [show f ∘ D.outer = D.outer from funext ho]
  refine ⟨⟨D.removed, D.surface.push f, D.outer, D.inner, D.isBoundary', bd, L, F.push f hf hbd,
    congrArg (Surface.push f) hFS, hY, fun i => ⟨?_, ?_⟩⟩, rfl, rfl, rfl, rfl⟩
  · exact ((F.ball i).image_push f hf).trans ((hF i).1 ▸ hr i)
  · obtain ⟨g, hg, hX, hgi⟩ := (hF i).2
    exact ⟨g, hg, hX, fun x => (hi i x).symm.trans (congrArg f (hgi x))⟩

/-- The boundary of the surface of a diagram. -/
theorem boundary_eq [Finite ι] (D : BallDiagram B X Y) : D.surface.boundary =
    D.outer '' Y.link.carrier ∪ ⋃ i, D.inner i '' (X i).link.carrier := by
  obtain ⟨bd, L, F, hFS, hY, hF⟩ := D.exists_filling'
  rw [← hFS, F.boundary_eq', OrientedFramedLink.carrier_eq_image hY]
  refine congrArg (_ ∪ ·) (iUnion_congr fun i => ?_)
  obtain ⟨g, hg, hX, hgi⟩ := (hF i).2
  rw [OrientedFramedLink.carrier_eq_image hX, image_image]
  exact image_congr fun x _ => (hgi x).symm

/-- A reading has the boundary of the surface. -/
theorem IsReading.boundary_eq [Finite ι] {D : BallDiagram B X Y}
    {j : B.carrier → EuclideanSpace ℝ (Fin 4)} {k : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L : ι → SphereLink} {T : SphereLink}
    {D₀ : Diagram L T} (h : D.IsReading j k k₀ D₀) :
    D₀.surface.boundary = j '' D.surface.boundary := by
  rw [D₀.boundary_eq', D.boundary_eq, image_union, image_iUnion,
    OrientedFramedLink.carrier_eq_image h.outer.2.1, image_image, image_image]
  congr 1
  · exact image_congr fun x _ => (h.outer.2.2 x).symm
  · refine iUnion_congr fun i => ?_
    rw [OrientedFramedLink.carrier_eq_image (h.inner i).2.1, image_image, image_image]
    exact image_congr fun x _ => ((h.inner i).2.2 x).symm

/-- Diagrams with the same points and the same tangent planes and with homotopic framings have
isotopic readings. -/
theorem IsReading.isIsotopicRel [Finite ι] {D D' : BallDiagram B X Y}
    {j : B.carrier → EuclideanSpace ℝ (Fin 4)} {k : ∀ i, (X i).sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {k₀ : Y.sphere.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {L : ι → SphereLink} {T : SphereLink}
    {D₀ D₀' : Diagram L T} (h : D.IsReading j k k₀ D₀) (h' : D'.IsReading j k k₀ D₀')
    (hb : ∀ i, EqOn (D₀.ball i).toFun (D₀'.ball i).toFun (closedBall 0 1))
    (hc : D.surface.carrier = D'.surface.carrier) (hfr : D.surface.frames = D'.surface.frames)
    {H : ℝ → ∀ x : B.carrier, TangentSpace (𝓡∂ 4) x}
    (hH : ContinuousOn
      (fun x : ℝ × B.carrier => (⟨x.2, H x.1 x.2⟩ : TangentBundle (𝓡∂ 4) B.carrier))
      (Icc 0 1 ×ˢ D'.surface.carrier))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D'.surface.frames,
      (show EuclideanSpace ℝ (Fin 4) from H t p.1.proj) ∉
        Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))))
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ D'.surface.boundary, H t x = H 0 x)
    (h0 : D.surface.normal =
      (fun x => (⟨x, H 0 x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier)
    (h1 : D'.surface.normal =
      (fun x => (⟨x, H 1 x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier) :
    D₀.IsIsotopicRel D₀' := by
  have hj := h'.isUnitBall
  set Q : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun t y =>
    mfderiv (𝓡∂ 4) (𝓡 4) j (hj.inv y) (H t (hj.inv y)) with hQ
  have hQj : ∀ t x, Q t (j x) = mfderiv (𝓡∂ 4) (𝓡 4) j x (H t x) := fun t x => by
    rw [hQ]
    dsimp only
    rw [hj.inv_apply]
  have hn' : ∀ t, tangentMap (𝓡∂ 4) (𝓡 4) j ''
      ((fun x => (⟨x, H t x⟩ : TangentBundle (𝓡∂ 4) B.carrier)) '' D'.surface.carrier) =
      (fun y => (⟨y, Q t y⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ''
        D₀'.surface.carrier := fun t => by
    rw [← h'.surface.1, image_image, image_image]
    exact image_congr fun x _ => congrArg (Bundle.TotalSpace.mk (j x)) (hQj t x).symm
  refine ⟨hb, fun _ => Diffeomorph.refl _ _ ∞, Q, contDiff_snd, fun _ => rfl,
    fun _ _ => ⟨rfl, fun _ => rfl⟩, ?_, ?_, ?_, fun t ht p hp => ?_, fun t ht y hy => ?_, ?_, ?_⟩
  · rw [Diffeomorph.coe_refl, image_id, ← h.surface.1, ← h'.surface.1, hc]
  · rw [Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id, ← h.surface.2.1,
      ← h'.surface.2.1, hfr]
  · refine ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous).comp
      (hj.contMDiff.continuous_tangentMap (by simp))).comp_continuousOn (hH.comp
        (f := fun x : ℝ × EuclideanSpace ℝ (Fin 4) => (x.1, hj.inv x.2))
        (continuousOn_fst.prodMk (hj.contMDiffOn_inv.continuousOn.comp continuousOn_snd
          fun x hx => D₀'.carrier_subset' hx.2)) ?_)
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [← h'.surface.1] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨ht, ?_⟩
    show hj.inv (j x) ∈ D'.surface.carrier
    rwa [hj.inv_apply]
  · rw [← h'.surface.2.1] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have key := tangentMap_notMem_span_of_injective (I' := 𝓡 4) j (v := ⟨q.1.proj, H t q.1.proj⟩)
      (a := q.1) (b := q.2) rfl (D'.surface.proj_snd_eq_of_mem_frames hq)
      (hj.bijective_mfderiv _).1 (hn t ht q hq)
    rw [Prod.map_fst, tangentMap_proj, hQj]
    exact key
  · rw [h'.boundary_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hQj, hQj, hbd t ht x hx]
  · rw [Diffeomorph.coe_refl, tangentMap_id, image_id, ← h.surface.2.2, h0, hn']
  · rw [← h'.surface.2.2, h1, hn']

end BallDiagram

/-- **Isotopic diagrams.**  Diagrams that are isotopic rel boundary have equal maps. -/
theorem Theory.of_value_eq_of_isIsotopicRel {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    [Fintype ι] [LinearOrder ι] {D D' : BallDiagram B X Y} (h : D.IsIsotopicRel D') (d : ι → ℤ × ℤ)
    (v : ∀ i, A.space (standardLink (X i)) (d i)) :
    DirectSum.of (fun p => A.space (standardLink Y) p) (D'.surface.degree N d) (A.value D' d v) =
      DirectSum.of (fun p => A.space (standardLink Y) p) (D.surface.degree N d)
        (A.value D d v) := by
  obtain ⟨hr, ho, hi, F, H, hF, hF0, hFb, hFc, hFf, hH, hHn, hHb, hn0, hn1⟩ := h
  have hFo : B.orientation.Preserves B.orientation (F 1) :=
    B.orientation.preserves_of_diffeomorph_family F hF (Diffeomorph.ext hF0) 1
  obtain ⟨D₁, hr₁, ho₁, hi₁, hS₁⟩ := D.exists_push hFo (hFb 1).1 (fun i => ((hFb 1).2 i).1)
    fun i => ((hFb 1).2 i).2
  -- the image of `D` has the same map
  have h₁ := A.of_value_eq_of_isCarriedTo D D₁ (F 1) (Equiv.refl ι)
    (fun i => Diffeomorph.refl (𝓡 3) (X i).sphere.carrier ∞)
    (Diffeomorph.refl (𝓡 3) Y.sphere.carrier ∞)
    ⟨fun i => (((hFb 1).2 i).1).trans (congrFun hr₁ i).symm, by rw [hS₁]; rfl, by rw [hS₁]; rfl,
      by rw [hS₁]; rfl, fun i x => (((hFb 1).2 i).2 x).trans (congrFun (congrFun hi₁ i) x).symm,
      fun x => ((hFb 1).1 x).trans (congrFun ho₁ x).symm⟩ hFo
    (fun i => Manifold.Orientation.preserves_diffeomorph_refl _)
    (fun i => (X i).link.isMappedTo_refl)
    (Manifold.Orientation.preserves_diffeomorph_refl _) Y.link.isMappedTo_refl d d v v
    fun i => congrArg _ (A.sphereTransport_refl (d i) (v i)).symm
  rw [koszulSign_refl, Units.val_one, one_smul, A.sphereTransport_refl] at h₁
  rw [← h₁]
  -- the framing of the image is homotopic to that of `D'`
  obtain ⟨j, hj⟩ := B.exists_isUnitBall'
  obtain ⟨b, hb⟩ := D'.exists_ball
  obtain ⟨k, k₀, L, T, D₀, hD, hDb⟩ := D₁.exists_isReading hj
    fun i => (hb i).trans (congrFun (hr.symm.trans hr₁.symm) i)
  obtain ⟨k', k₀', L', T', D₀', hD', hDb'⟩ := D'.exists_isReading hj hb
  have hbb : ∀ i, EqOn (D₀.ball i).toFun (D₀'.ball i).toFun (closedBall 0 1) :=
    fun i p hp => (hDb i p hp).trans (hDb' i p hp).symm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hD.eq_of_eqOn hD' (ho₁.trans ho) (hi₁.trans hi) hbb
  refine of_eq_of_apply_eq (fun p => A.coordinate k₀ hD'.outer.1 hD'.outer.2.1 p) ?_
  rw [A.of_coordinate_value hD', A.of_coordinate_value hD]
  exact A.evaluate_isotopic' D₀ D₀' (hD.isIsotopicRel hD' hbb (by rw [hS₁]; exact hFc)
    (by rw [hS₁]; exact hFf) hH hHn hHb (by rw [hS₁]; exact hn0) hn1) d _

end Lasagna

end

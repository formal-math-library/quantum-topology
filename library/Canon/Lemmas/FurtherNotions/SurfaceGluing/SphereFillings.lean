/-
Every surface that consists of round spheres with two marked points each is filled by round balls.
-/
import Canon.Lemmas.DefectTQFT.RT.Rays
import Canon.Lemmas.FurtherTheory.FRSGluing.CutUnique
import Canon.Lemmas.FurtherTheory.FRSGluing.Lagrangian.Assembly
import Canon.Lemmas.FurtherTheory.FRSGluing.MarkTransport
import Canon.FurtherNotions.SurfaceGluing.ForkBalls

/-!
# Fillings of round spheres

Two surfaces that consist of round spheres with marked points of the same colours are diffeomorphic
through the parametrisations of the spheres, and fillings by round balls are carried along.  So
every such surface has fillings by balls with all coupons.

## Main results

* `FurtherNotions.SurfaceGluing.exists_diffeomorph_spheres`: the diffeomorphism of the surfaces.
* `FurtherNotions.SurfaceGluing.IsBallReading.readRays`: the balls of the other surface.
* `FurtherNotions.SurfaceGluing.exists_isBallReading_of_isSpheres`,
  `FurtherNotions.SurfaceGluing.exists_isOutwardArcBalls_of_isSpheres`: the fillings exist.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set
open DefectTQFT DefectTQFT.MappingCylinder DefectTQFT.RoundSphere
open DefectTQFT.FRS (pole)
open FurtherTheory.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

section Diffeomorph

variable {C : Type u} {H H' : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier}
  {sphere' : ι → S2 → H'.surface.carrier} {U U' : ι → C}

/-- A diffeomorphism that matches the spheres carries the rays of the marked points. -/
theorem sameRays_spheres (h : IsSpheres sphere U U') (h' : IsSpheres sphere' U U')
    {g : H.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ H'.surface.carrier}
    (hg : ∀ i u, g (sphere i u) = sphere' i u) :
    SameRays (MarkedPoint.map g '' H.marks) H'.marks := by
  have key : ∀ i b, ∃ m ∈ H.marks, ∃ m' ∈ H'.marks, m.pt = sphere i (ofSpace (pole b)) ∧
      m'.pt = g m.pt ∧ m'.positive = m.positive ∧ m'.colour = m.colour ∧
        ∃ c > (0 : ℝ), (m'.vec : EuclideanSpace ℝ (Fin 2)) =
          c • (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec : EuclideanSpace ℝ (Fin 2)) := fun i b => by
    obtain ⟨m, hm, hp, hs, hc, r, hr, hv⟩ := h.marks i b
    obtain ⟨m', hm', hp', hs', hc', r', hr', hv'⟩ := h'.marks i b
    refine ⟨m, hm, m', hm', hp, hp'.trans ((hg i _).symm.trans (congrArg g hp.symm)),
      hs'.trans hs.symm, hc'.trans hc.symm, r' * r⁻¹, mul_pos hr' (inv_pos.2 hr), ?_⟩
    let A : H.surface.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun x =>
      mfderiv (𝓡 2) (𝓡 2) g x
    have h1 : A (sphere i (ofSpace (pole b))) (poleVec (M := H.surface) (sphere i) b) =
        poleVec (M := H'.surface) (sphere' i) b :=
      (mfderiv_poleVec (M := H.surface) (N := H'.surface) (g.mdifferentiable (by simp) _)
        (h.oriented i _).mdifferentiableAt).trans (congrArg (poleVec (M := H'.surface) · b)
          (funext (hg i)))
    have h2 : A m.pt m.vec = r • poleVec (M := H'.surface) (sphere' i) b := by
      rw [hp, ← h1, ← map_smul]
      exact congrArg _ hv
    show (m'.vec : EuclideanSpace ℝ (Fin 2)) = (r' * r⁻¹) • A m.pt m.vec
    rw [h2, smul_smul, inv_mul_cancel_right₀ hr.ne']
    exact hv'
  refine ⟨?_, fun q hq => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, b, hi⟩ := h.marks_only p hp
    obtain ⟨m, hm, m', hm', e, e1, e2, e3, c, hc, hv⟩ := key i b
    obtain rfl := H.injOn_pt hm hp (e.trans hi.symm)
    exact ⟨m', hm', e1, e2, e3, c, hc, hv⟩
  · obtain ⟨i, b, hi⟩ := h'.marks_only q hq
    obtain ⟨m, hm, m', hm', e, e1, e2, e3, c, hc, hv⟩ := key i b
    obtain rfl := H'.injOn_pt hm' hq (e1.trans ((congrArg g e).trans ((hg i _).trans hi.symm)))
    exact ⟨_, mem_image_of_mem _ hm, e1.symm, e2.symm, e3.symm, c⁻¹, inv_pos.2 hc,
      (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) hv.symm)⟩

/-- **Round spheres are determined by the colours of their marked points**, up to a diffeomorphism
that matches them. -/
theorem exists_diffeomorph_spheres (h : IsSpheres sphere U U') (h' : IsSpheres sphere' U U') :
    ∃ g : H.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ H'.surface.carrier,
      H.surface.orientation.Preserves H'.surface.orientation g ∧
      ∀ i u, g (sphere i u) = sphere' i u := by
  choose i u hiu using h.surjective
  have hg : ∀ j v, sphere' (i (sphere j v)) (u (sphere j v)) = sphere' j v := fun j v => by
    obtain ⟨h1, h2⟩ := h.injective _ _ _ _ (hiu (sphere j v))
    rw [h1, h2]
  have hb : Function.Bijective fun y => sphere' (i y) (u y) := by
    refine ⟨fun y z e => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := h'.injective _ _ _ _ e
      rw [← hiu y, ← hiu z, h1, h2]
    · obtain ⟨j, v, rfl⟩ := h'.surjective y
      exact ⟨sphere j v, hg j v⟩
  have spec : ∀ y, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun y => sphere' (i y) (u y)) y ∧
      H.surface.orientation.PreservesAt H'.surface.orientation (fun y => sphere' (i y) (u y))
        y := fun y => by
    obtain ⟨j, v, rfl⟩ := h.surjective y
    have he : ∀ᶠ w in 𝓝 v, sphere' (i (sphere j w)) (u (sphere j w)) = sphere' j w :=
      Filter.Eventually.of_forall (hg j)
    have hd := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := fun y => sphere' (i y) (u y))
      (CutPieces.isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2)
        (N := H.surface) (Filter.Eventually.of_forall fun w => h.oriented j w))
      (CutPieces.isLocalDiffeomorphAt_of_isOrientedAt (M := ClosedOrientedManifold.sphere 2)
        (N := H'.surface) (Filter.Eventually.of_forall fun w => h'.oriented j w)) he
    exact ⟨hd, (h.oriented j v).2.of_comp_right ((h'.oriented j v).2.congr_of_eventuallyEq
      (Filter.EventuallyEq.symm he)) (hd.mdifferentiableAt (by simp))
        (h.oriented j v).mdifferentiableAt⟩
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun y => (spec y).1) hb, fun y => (spec y).2,
    hg⟩

/-- A diffeomorphism of round spheres carries the Lagrangian subspaces. -/
theorem comap_lagrangian_spheres (h' : IsSpheres sphere' U U')
    (g : H.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ H'.surface.carrier) :
    H.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = H'.lagrangian :=
  SetLike.ext fun a => by
    rw [h'.eq_zero a]
    exact iff_of_true (zero_mem _) (zero_mem _)

end Diffeomorph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H H' : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier}
  {sphere' : ι → S2 → H'.surface.carrier} {U U' : ι → C} {label : ι → Arrow C}
  {shape : unitSquare → ℝ × ℝ × ℝ} {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}

/-- Balls with one arc are balls with bands along their axes. -/
theorem isArcReading_iff {δ : ℝ} : IsArcReading sphere U U' coupon B Ψ δ ↔ δ ∈ Ioo (0 : ℝ) 1 ∧
    IsBallReading sphere U U' (fun i => Arrow.mk (coupon i)) (fun q : unitSquare =>
      (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) B Ψ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h8, h1, h2, h3, h4, h5, h6, h7, h9⟩,
    fun ⟨h8, h1, h2, h3, h4, h5, h6, h7, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

variable {g : H.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ H'.surface.carrier}
  (hg : H.surface.orientation.Preserves H'.surface.orientation g)
  (hL : H.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) = H'.lagrangian)
  (hr : SameRays (MarkedPoint.map g '' H.marks) H'.marks)
  (hs : ∀ i u, g (sphere i u) = sphere' i u)
include hs

/-- Balls of one surface are balls of the other. -/
theorem IsBallReading.readRays (h : IsBallReading sphere U U' label shape B Ψ) :
    IsBallReading sphere' U U' label shape
      (MappingCylinder.readRays hr (B.relabelOut (rayIso g hg hL))) Ψ where
  isOpen := h.isOpen
  injective := h.injective
  range_eq := h.range_eq
  contMDiff := h.contMDiff
  preserves := h.preserves
  outEnd i u := by
    rw [← hs]
    exact (congrArg (fun y => Ψ (B.toBordismB.outEnd y)) (g.symm_apply_apply _)).trans
      (h.outEnd i u)
  figure_fst := (congrArg Prod.fst (figure_reframeOut _ _ _ _)).trans h.figure_fst
  figure_snd := (congrArg Prod.snd (figure_reframeOut _ _ _ _)).trans h.figure_snd

/-- Balls with one arc of one surface are balls of the other. -/
theorem isOutwardArcBalls_readRays
    (h : FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' coupon B) :
    FurtherTheory.FRSGluing.IsOutwardArcBalls sphere' U U' coupon
      (MappingCylinder.readRays hr (B.relabelOut (rayIso g hg hL))) := by
  obtain ⟨hw, Ψ, δ, h⟩ := isOutwardArcBalls_iff.1 h
  obtain ⟨hδ, h⟩ := isArcReading_iff.1 h
  exact isOutwardArcBalls_iff.2 ⟨hw, Ψ, δ, isArcReading_iff.2 ⟨hδ, h.readRays hg hL hr hs⟩⟩

omit hs

/-- **Round spheres are filled by balls with two bands from one base of a coupon**, for all
morphisms on the coupons. -/
theorem exists_isBallReading_of_isSpheres [Finite ι] (h : IsSpheres sphere U U')
    (f : ∀ i, 𝟙_ C ⟶ U i ⊗ U' i) : ∃ B : DecoratedCobordism DecoratedSurface.empty H,
      B.weight = 0 ∧ ∃ Ψ, IsBallReading sphere U U' (fun i => Arrow.mk (f i)) sector B Ψ := by
  obtain ⟨H₀, sphere₀, B, h₀, hw, Ψ, hB⟩ := exists_isBallReading U U' f
  obtain ⟨g, hg, hs⟩ := exists_diffeomorph_spheres h₀ h
  exact ⟨_, hw, Ψ, hB.readRays hg (comap_lagrangian_spheres h g) (sameRays_spheres h₀ h hs) hs⟩

/-- **Round spheres are filled by balls with one arc**, for all morphisms on the coupons. -/
theorem exists_isOutwardArcBalls_of_isSpheres [Finite ι] (h : IsSpheres sphere U U')
    (coupon : ∀ i, (U' i)ᘁ ⟶ U i) : ∃ B : DecoratedCobordism DecoratedSurface.empty H,
      FurtherTheory.FRSGluing.IsOutwardArcBalls sphere U U' coupon B := by
  obtain ⟨H₀, sphere₀, B, h₀, hB⟩ := exists_isOutwardArcBalls U U' coupon
  obtain ⟨g, hg, hs⟩ := exists_diffeomorph_spheres h₀ h
  exact ⟨_, isOutwardArcBalls_readRays hg (comap_lagrangian_spheres h g)
    (sameRays_spheres h₀ h hs) hs hB⟩

end FurtherNotions.SurfaceGluing

end

/-
Tangent vectors of a thickened strip in its coordinates.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Strip
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Tangent vectors of a thickened strip in coordinates

The coordinates of a strip and the height are coordinates of the thickened surface.  A curve and a
field along it in these coordinates give a framed curve.

## Main definitions

* `FurtherTheory.CornerGeneration.frameAt`: the tangent vector with given coordinates.
* `FurtherTheory.CornerGeneration.coordVector`: the coordinates of a tangent vector.

## Main results

* `FurtherTheory.CornerGeneration.IsStrip.isFramedCurve_frameAt`: framed curves from coordinates.
* `FurtherTheory.CornerGeneration.IsStrip.coordVector_curveVelocity`: the velocity.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

/-- The strip times the line of heights. -/
def spaceRegion (M : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | (q.1, q.2.1) ∈ stripRegion M}

/-- Derivatives within the region of the coordinates are unique. -/
theorem uniqueDiffOn_spaceRegion {M : Set ℝ} (hM : _root_.IsClosed M) :
    UniqueDiffOn ℝ (spaceRegion M) := by
  have h1 : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ))) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have h2 : IsOpen ({q : ℝ × ℝ × ℝ | q.1 = 1} ∩ {q | q.2.1 ∈ M})ᶜ :=
    ((isClosed_singleton.preimage continuous_fst).inter
      (hM.preimage (continuous_fst.comp continuous_snd))).isOpen_compl
  refine (congrArg (UniqueDiffOn ℝ) (?_ : _ = _)).mp (h1.inter h2)
  ext q
  simp only [spaceRegion, stripRegion, mem_inter_iff, mem_prod, mem_univ, and_true, mem_compl_iff,
    mem_ofPred_eq, not_and]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The point of the thickened surface with the coordinates `q`. -/
def spacePoint (P : ℝ × ℝ → S) (q : ℝ × ℝ × ℝ) : S × ℝ :=
  (P (q.1, q.2.1), q.2.2)

/-- The tangent vector with the coordinates `v` at the point with the coordinates `q`. -/
def frameAt (M : Set ℝ) (P : ℝ × ℝ → S) (q v : ℝ × ℝ × ℝ) :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  tangentMapWithin 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spacePoint P) (spaceRegion M) ⟨q, v⟩

/-- The coordinates of a tangent vector. -/
def coordVector (X Y : S → ℝ) (z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : ℝ × ℝ × ℝ :=
  mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) z.proj z.2

variable {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}

namespace IsStrip

variable (h : IsStrip M X Y P)
include h

/-- The coordinates are smooth. -/
theorem contMDiff_coord :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (coord X Y) :=
  (h.contMDiff_fst.comp _root_.contMDiff_fst).prodMk_space
    ((h.contMDiff_snd.comp _root_.contMDiff_fst).prodMk_space _root_.contMDiff_snd)

/-- The point depends smoothly on its coordinates. -/
theorem contMDiffOn_spacePoint :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (spacePoint P) (spaceRegion M) := by
  refine ContMDiffOn.prodMk (h.contMDiffOn_point.comp (ContDiff.contMDiff ?_).contMDiffOn
    fun q hq => hq) (ContDiff.contMDiff ?_).contMDiffOn
  · fun_prop
  · fun_prop

/-- The coordinates of a point lie in the region. -/
theorem coord_mem (p : S × ℝ) : coord X Y p ∈ spaceRegion M := h.mem_region p.1

/-- The point with given coordinates has these coordinates. -/
theorem coord_spacePoint {q : ℝ × ℝ × ℝ} (hq : q ∈ spaceRegion M) :
    coord X Y (spacePoint P q) = q :=
  Prod.ext (h.fst_point _ hq) (Prod.ext (h.snd_point _ hq) rfl)

/-- A point is the one with its coordinates. -/
theorem spacePoint_coord (p : S × ℝ) : spacePoint P (coord X Y p) = p :=
  Prod.ext (h.point_coord p.1) rfl

/-- A tangent vector is the one with its coordinates. -/
theorem frameAt_coordVector (z :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    frameAt M P (coord X Y z.proj) (coordVector X Y z) = z := by
  have h1 := ((h.contMDiffOn_spacePoint.mdifferentiableOn (by simp)) _
    (h.coord_mem z.proj)).hasMFDerivWithinAt
  have h2 := (h.contMDiff_coord.mdifferentiableAt (by simp) (x := z.proj)).hasMFDerivAt
  have h3 := h1.comp z.proj (h2.hasMFDerivWithinAt (s := univ)) fun p _ => h.coord_mem p
  have h4 : spacePoint P ∘ coord X Y = id := funext h.spacePoint_coord
  rw [h4] at h3
  have h5 := hasMFDerivAt_unique (hasMFDerivWithinAt_univ.1 h3) (hasMFDerivAt_id z.proj)
  refine tangentBundle_ext (h.spacePoint_coord _) ?_
  exact congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ) =>
    L z.2) h5

/-- The tangent vector with given coordinates has these coordinates. -/
theorem coordVector_frameAt (hM : _root_.IsClosed M) {q : ℝ × ℝ × ℝ} (hq : q ∈ spaceRegion M)
    (v : ℝ × ℝ × ℝ) : coordVector X Y (frameAt M P q v) = v := by
  have h1 := ((h.contMDiffOn_spacePoint.mdifferentiableOn (by simp)) _ hq).hasMFDerivWithinAt
  have h2 := (h.contMDiff_coord.mdifferentiableAt (by simp) (x := spacePoint P q)).hasMFDerivAt
  have h3 := h2.comp_hasMFDerivWithinAt q h1
  have h4 := h3.congr_of_eventuallyEq (f₁ := id) (eventually_nhdsWithin_of_forall fun p hp =>
    (h.coord_spacePoint hp).symm) (h.coord_spacePoint hq).symm
  have h5 := (uniqueDiffOn_spaceRegion hM q hq).uniqueMDiffWithinAt.eq h4
    (hasMFDerivAt_id q).hasMFDerivWithinAt
  exact congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L v) h5

/-- The differentials of the coordinates are injective. -/
theorem injective_mfderiv_coord (p : S × ℝ) : Function.Injective
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) p) := by
  intro v w hvw
  have h1 := h.frameAt_coordVector ⟨p, v⟩
  have h2 := h.frameAt_coordVector ⟨p, w⟩
  have h3 : coordVector X Y ⟨p, v⟩ = coordVector X Y ⟨p, w⟩ := hvw
  rw [← h3] at h2
  exact eq_of_heq (Bundle.TotalSpace.mk.inj (h1.symm.trans h2)).2

/-- Independence of two tangent vectors may be read off their coordinates. -/
theorem linearIndependent_iff {p : S × ℝ}
    {v w : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p} :
    LinearIndependent ℝ ![v, w] ↔
      LinearIndependent ℝ ![coordVector X Y ⟨p, v⟩, coordVector X Y ⟨p, w⟩] := by
  simp only [LinearIndependent.pair_iff]
  refine forall₂_congr fun a b => imp_congr_left ?_
  rw [← (h.injective_mfderiv_coord p).eq_iff, map_zero, map_add, map_smul, map_smul]
  rfl

/-- Continuous coordinates give continuous tangent vectors. -/
theorem continuousOn_frameAt [IsManifold (𝓡∂ 2) ∞ S] (hM : _root_.IsClosed M) {Z : Type*}
    [TopologicalSpace Z] {Γ Φ : Z → ℝ × ℝ × ℝ} {s : Set Z} (hΓ : ContinuousOn Γ s)
    (hΦ : ContinuousOn Φ s) (hm : MapsTo Γ s (spaceRegion M)) :
    ContinuousOn (fun z => frameAt M P (Γ z) (Φ z)) s :=
  (h.contMDiffOn_spacePoint.continuousOn_tangentMapWithin (by simp)
    (uniqueDiffOn_spaceRegion hM).uniqueMDiffOn).comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).symm.continuous.comp_continuousOn
      (hΓ.prodMk hΦ)) hm

/-- The coordinates of the velocity. -/
theorem coordVector_curveVelocity {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t) :
    coordVector X Y ⟨(F t).proj, curveVelocity F s t⟩ =
      derivWithin (fun t => coord X Y (F t).proj) s t := by
  have h1 := curveVelocity_comp_map (J' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (φ := coord X Y)
    (G := fun t => ⟨coord X Y (F t).proj, (0 : ℝ × ℝ × ℝ)⟩)
    (fun p => h.contMDiff_coord.mdifferentiableAt (by simp)) hs ht hF fun r _ => rfl
  refine h1.symm.trans ?_
  show mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => coord X Y (F t).proj) s t (1 : ℝ) = _
  rw [mfderivWithin_eq_fderivWithin]
  rfl

/-- A curve and a field along it, in coordinates, give a framed curve. -/
theorem isFramedCurve_frameAt [IsManifold (𝓡∂ 2) ∞ S] (hM : _root_.IsClosed M)
    {γ φ : ℝ → ℝ × ℝ × ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hγ : ContDiffOn ℝ ∞ γ s)
    (hφ : ContinuousOn φ s) (hm : MapsTo γ s (spaceRegion M))
    (hli : ∀ t ∈ s, LinearIndependent ℝ ![derivWithin γ s t, φ t]) :
    IsFramedCurve (fun t => frameAt M P (γ t) (φ t)) s := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun t => (frameAt M P (γ t) (φ t)).proj) s :=
    h.contMDiffOn_spacePoint.comp hγ.contMDiffOn hm
  refine ⟨h1, h.continuousOn_frameAt hM hγ.continuousOn hφ hm, fun t ht => ?_⟩
  rw [h.linearIndependent_iff, h.coordVector_curveVelocity (hs t ht) ht
    ((h1 t ht).mdifferentiableWithinAt (by simp))]
  have h2 := h.coordVector_frameAt hM (hm ht) (φ t)
  have h3 : derivWithin (fun t => coord X Y (frameAt M P (γ t) (φ t)).proj) s t =
      derivWithin γ s t :=
    derivWithin_congr (fun r hr => h.coord_spacePoint (hm hr)) (h.coord_spacePoint (hm ht))
  rw [h3]
  refine (congrArg (fun w => LinearIndependent ℝ ![derivWithin γ s t, w]) h2).mpr (hli t ht)

/-- The coordinates of a tangent vector of the thickened surface. -/
theorem mfderiv_coord (p : S × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) p w =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X p.1 w.1, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1 w.1, w.2) := by
  have h0 := (h.contMDiff_coord.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
  have h1 := (((h.contMDiff_fst.mdifferentiableAt (by simp) (x := p.1)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I' := 𝓘(ℝ, ℝ)) p)))
  have h2 := (((h.contMDiff_snd.mdifferentiableAt (by simp) (x := p.1)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I' := 𝓘(ℝ, ℝ)) p)))
  have k : ∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (L ∘ coord X Y) p _ := fun L => L.hasMFDerivAt.comp p h0
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ => L w)
      (hasMFDerivAt_unique (k (.fst ℝ ℝ (ℝ × ℝ))) h1)
  · exact congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ => L w)
      (hasMFDerivAt_unique (k ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ)))) h2)
  · exact congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ => L w)
      (hasMFDerivAt_unique (k ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))))
        (hasMFDerivAt_snd p))

/-- Vertical vectors have vertical coordinates. -/
theorem coordVector_vertical (p : S × ℝ) (r : ℝ) :
    coordVector X Y ⟨p, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ = (0, 0, r) := by
  refine (h.mfderiv_coord p (0, r)).trans ?_
  exact Prod.ext (map_zero _) (Prod.ext (map_zero _) rfl)

/-- Vertical coordinates give vertical vectors. -/
theorem frameAt_vertical {q : ℝ × ℝ × ℝ} (hq : q ∈ spaceRegion M) (r : ℝ) :
    frameAt M P q (0, 0, r) = ⟨spacePoint P q, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩ := by
  have h1 := h.frameAt_coordVector ⟨spacePoint P q, ((0 : EuclideanSpace ℝ (Fin 2)), r)⟩
  rw [h.coordVector_vertical, h.coord_spacePoint hq] at h1
  exact h1

end IsStrip

end FurtherTheory.CornerGeneration

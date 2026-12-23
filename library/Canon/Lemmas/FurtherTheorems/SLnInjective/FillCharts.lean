/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPort
import Canon.Lemmas.FurtherTheorems.SLnInjective.StarMaps
import Canon.Lemmas.Skein.EndNormal.Coords
import Canon.Lemmas.Skein.HalfPlaneJacobian
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.StripGluing

/-!
# The coordinates of the thickened faces as charts

The coordinates of a thickened face are a chart of an open set over the open face, over the window
at the port of an interior edge, and, on the half-space, over that at the port of a boundary edge.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceCharts.isOpenChart_face`: the chart over the open face.
* `FurtherTheorems.SLnInjective.IsFaceCharts.isOpenChart_port`: the chart at an interior edge.
* `FurtherTheorems.SLnInjective.IsFaceCharts.isOpenChart_wall`: the chart at a boundary edge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {φ : N → N'} {U V : Set N}

/-- A local diffeomorphism at the points of an open set which is injective there is a chart. -/
theorem isOpenChart_of_isLocalDiffeomorphAt (hU : IsOpen U) (hinj : InjOn φ U)
    (h : ∀ q ∈ U, IsLocalDiffeomorphAt J J' ∞ φ q) : IsOpenChart J J' φ U where
  isOpen := hU
  contMDiffOn q hq := (h q hq).contMDiffAt.contMDiffWithinAt
  injOn := hinj
  injective_mfderiv q hq := ((h q hq).mfderivToContinuousLinearEquiv (by simp)).injective
  isOpen_image O hO hOo := Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hOo
    fun q hq => h q (hO hq)

/-- A shear over a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_shearMap {j : N → N'} {g : N → ℝ} {p : N × ℝ}
    (hj : IsLocalDiffeomorphAt J J' ∞ j p.1) (hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g) :
    IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℝ)) (J'.prod 𝓘(ℝ, ℝ)) ∞ (shearMap j g) p := by
  let Φ : (N × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (N × ℝ) :=
    { toFun := shearMap id g
      invFun := shearMap id fun z => -g z
      left_inv := fun q => Prod.ext rfl (by simp [shearMap])
      right_inv := fun q => Prod.ext rfl (by simp [shearMap])
      contMDiff_toFun := contMDiff_shearMap contMDiff_id hg
      contMDiff_invFun := contMDiff_shearMap contMDiff_id
        (contDiff_neg.contMDiff.comp hg) }
  exact IsLocalDiffeomorphAt.comp _ _ (Φ.isLocalDiffeomorph p)
    (IsLocalDiffeomorphAt.prodMap (z := p.2 + g p.1) hj
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))

end General

/-- The half-plane squeezed into the half-window at the port of the side `k`. -/
def toHalfPort (k : Fin 3) (y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨toPort k y.1, squeeze_zero.ge.trans (strictMono_squeeze.monotone y.2)⟩

/-- The half-plane is squeezed by an oriented chart. -/
theorem isOrientedHalfDisc_toHalfPort (k : Fin 3) :
    IsOrientedHalfDisc halfPlaneOrientation (toHalfPort k) := by
  refine ⟨?_, fun x => ?_, fun x _ y _ h =>
    Subtype.ext (toPort_injective k (congrArg Subtype.val h)), fun x => ?_⟩
  · rw [Manifold.contMDiff_modelSpace_iff]
    refine (contDiff_toPort k).contDiffOn.congr ?_
    rintro _ ⟨x, rfl⟩
    rw [Function.comp_apply, Function.comp_apply, (𝓡∂ 2).left_inv]
    rfl
  · have hd : ∀ i, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => squeeze (w i))
        ((1 / (1 + x.1 i ^ 2) / Real.pi) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x.1 := fun i =>
      (hasDerivAt_squeeze (x.1 i)).comp_hasFDerivAt
        (f := fun w : EuclideanSpace ℝ (Fin 2) => w i) x.1
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    refine (preservesAt_halfPlane_of_hasFDerivAt (Q := toPort k) (fun y => rfl) x (hd 0)
      ((hd 1).const_add (portPlace k)) ?_).2
    simpa using mul_pos (squeeze_deriv_pos (x.1 0)) (squeeze_deriv_pos (x.1 1))
  · rw [Surface.HalfSpace.mem_boundary_iff]
    exact ⟨fun h => strictMono_squeeze.injective (Eq.trans h squeeze_zero.symm),
      fun h => (congrArg squeeze h).trans squeeze_zero⟩

/-- The open window of half-width `1/2` at the port of the side `k`. -/
def openWindow (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2}

/-- The window is open. -/
theorem isOpen_openWindow (k : Fin 3) : IsOpen (openWindow k) := by
  have hc : ∀ i : Fin 2, Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact (isOpen_lt (hc 0).abs continuous_const).inter
    (isOpen_lt ((hc 1).sub continuous_const).abs continuous_const)

/-- The squeezed plane is the open window. -/
theorem exists_toPort_eq_of_mem {k : Fin 3} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openWindow k) :
    ∃ v, toPort k v = p := by
  refine ⟨!₂[Real.tan (Real.pi * p 0), Real.tan (Real.pi * (p 1 - portPlace k))], ?_⟩
  ext i
  fin_cases i
  · exact squeeze_tan (abs_lt.1 hp.1)
  · show portPlace k + squeeze (Real.tan (Real.pi * (p 1 - portPlace k))) = p 1
    rw [squeeze_tan (abs_lt.1 hp.2)]
    ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {c : EuclideanSpace ℝ (Fin 2) → S} {ε : Fin 3 → ℝ}

/-- The thickened coordinates are a local diffeomorphism where those of the surface are. -/
theorem isLocalDiffeomorphAt_thickChart {p : EuclideanSpace ℝ (Fin 3)}
    (h : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ c !₂[p 0, p 1]) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (thickChart c ε) p := by
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun q : EuclideanSpace ℝ (Fin 2) => heightTilt ε (q 1) :=
    ((contDiff_heightTilt ε).comp
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contMDiff
  exact IsLocalDiffeomorphAt.comp _ _ (Manifold.Orientation.Preserves.isLocalDiffeomorph
    preserves_splitEuclidean isOrientedBall_splitEuclidean.1 p)
    (isLocalDiffeomorphAt_shearMap (p := (!₂[p 0, p 1], p 2)) h hg)

/-- The thickened coordinates on the half-space are a local diffeomorphism where those of the
surface are. -/
theorem isLocalDiffeomorphAt_halfThickChart {p : EuclideanHalfSpace 2 × ℝ}
    (h : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => c y.1) p.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (halfThickChart c ε) p :=
  isLocalDiffeomorphAt_shearMap h (((contDiff_heightTilt ε).comp
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff).contMDiff.comp
    (𝓡∂ 2).contMDiff)

variable [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

namespace IsFaceCharts

variable (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
include hk

/-- The chart of a face is a local diffeomorphism over the open face. -/
theorem isLocalDiffeomorphAt {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) p := by
  refine Manifold.Orientation.PreservesAt.isLocalDiffeomorphAt (hk.preservesAt f p hp)
    BoundarylessManifold.isInteriorPoint ?_
  filter_upwards [(isOpen_lt continuous_const
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mem_nhds hp] with q hq
  exact hk.contMDiffAt f q hq

/-- The chart of a face is a local diffeomorphism in the window at an interior edge. -/
theorem isLocalDiffeomorphAt_port (hb : ¬ lam.IsBoundaryEdge (lam.side f k))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ openWindow k) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) p := by
  obtain ⟨v, rfl⟩ := exists_toPort_eq_of_mem hp
  exact Manifold.isLocalDiffeomorphAt_of_comp_right
    (Manifold.Orientation.Preserves.isLocalDiffeomorph (preserves_toPort k)
      (contDiff_toPort k).contMDiff v)
    (Manifold.Orientation.PreservesAt.isLocalDiffeomorphAt (hk.preservesAt_toPort hb v).2
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun w => (hk.preservesAt_toPort hb w).1))

/-- On the half-plane the chart of a face is a local diffeomorphism over the open face. -/
theorem isLocalDiffeomorphAt_half {y : EuclideanHalfSpace 2} (hy : 0 < y.1 0) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) y := by
  have h1 := isOrientedHalfDisc_id.isLocalDiffeomorphAt_comp_symm (z := y.1) hy
  have h2 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (ψ := fun y : EuclideanHalfSpace 2 => κ f y.1) h1 (hk.isLocalDiffeomorphAt (f := f) hy) ?_
  · have h3 : (id ∘ (𝓡∂ 2).symm) y.1 = y := (𝓡∂ 2).left_inv y
    rwa [h3] at h2
  · filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).mem_nhds hy] with q hq
    have h3 : (𝓡∂ 2) ((𝓡∂ 2).symm q) = q := (𝓡∂ 2).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hq.le)
    exact congrArg (κ f) h3

/-- On the half-plane the chart of a face is a local diffeomorphism in the window at a boundary
edge. -/
theorem isLocalDiffeomorphAt_wall (hb : lam.IsBoundaryEdge (lam.side f k))
    {y : EuclideanHalfSpace 2} (hy : y.1 ∈ openWindow k) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) y := by
  rcases y.2.lt_or_eq with h0 | h0
  · exact hk.isLocalDiffeomorphAt_half h0
  obtain ⟨v, hv⟩ := exists_toPort_eq_of_mem hy
  have hv0 : v 0 = 0 := strictMono_squeeze.injective
    ((congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hv).trans
      (h0.symm.trans squeeze_zero.symm))
  obtain ⟨x, rfl⟩ : ∃ x : EuclideanHalfSpace 2, toHalfPort k x = y :=
    ⟨⟨v, hv0.ge⟩, Subtype.ext hv⟩
  have hsm : ∀ z, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1)
      (toHalfPort k z) := fun z => by
    rcases (toHalfPort k z).2.lt_or_eq with h | h
    · exact (hk.isLocalDiffeomorphAt_half h).contMDiffAt
    · refine (hk.boundary_port f k hb _ h.symm ?_).1
      show portPlace k + squeeze (z.1 1) - portPlace k ∈ _
      rw [add_sub_cancel_left]
      exact squeeze_mem _
  have hj := (isOrientedHalfDisc_toHalfPort k).isLocalDiffeomorphAt x
  refine Manifold.isLocalDiffeomorphAt_of_comp_right hj
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
      (fun z => (hsm z).comp z ((isOrientedHalfDisc_toHalfPort k).1 z)) ?_ ?_)
  · have h1 : halfPlaneOrientation.PreservesAt o (fun y : EuclideanHalfSpace 2 => κ f y.1)
        (toHalfPort k x) := (hk.boundary_port f k hb _ h0.symm (by
      show portPlace k + squeeze (x.1 1) - portPlace k ∈ _
      rw [add_sub_cancel_left]
      exact squeeze_mem _)).2
    obtain ⟨A, hA, -⟩ := h1
    have h2 : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => κ f y.1)
        (toHalfPort k x)) := by
      rw [show ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => κ f y.1)
        (toHalfPort k x)) = ⇑A from funext fun v => (hA v).symm]
      exact A.bijective
    rw [mfderiv_comp x ((hsm x).mdifferentiableAt (by simp)) (hj.contMDiffAt.mdifferentiableAt
      (by simp))]
    exact h2.comp (hj.mfderivToContinuousLinearEquiv (by simp)).bijective
  · refine Eventually.of_forall fun z hz => Surface.IdealTriangulation.edgeSet_subset_boundary hb
      (hk.toPort_mem_edgeSet ((Surface.HalfSpace.mem_boundary_iff _).1 hz))

/-- The chart of a face is injective on the half-window at a port. -/
theorem injOn_halfWindow : InjOn (κ f) {p | 0 ≤ p 0 ∧ p ∈ openWindow k} := by
  have hmem : ∀ p ∈ openWindow k, p 0 = 0 → κ f p ∈ lam.edgeSet (lam.side f k) := fun p hp h0 => by
    obtain ⟨v, rfl⟩ := exists_toPort_eq_of_mem hp
    exact hk.toPort_mem_edgeSet (strictMono_squeeze.injective (Eq.trans h0 squeeze_zero.symm))
  rintro p ⟨hp0, hp⟩ q ⟨hq0, hq⟩ h
  rcases hp0.lt_or_eq with hp0 | hp0 <;> rcases hq0.lt_or_eq with hq0 | hq0
  · exact hk.injOn f hp0 hq0 h
  · exact absurd (h ▸ hmem q hq hq0.symm) (hk.notMem_edgeSet f hp0 _)
  · exact absurd (h ▸ hmem p hp hp0.symm) (hk.notMem_edgeSet f hq0 _)
  · obtain ⟨τ, hτ, hside⟩ := hk.exists_side f k
    have hline : ∀ p : EuclideanSpace ℝ (Fin 2), 0 = p 0 →
        (!₂[0, portPlace k + (p 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = p := fun p hp => by
      ext i
      fin_cases i
      · exact hp
      · exact add_sub_cancel _ _
    have h1 := hside _ (abs_lt.1 hp.2)
    have h2 := hside _ (abs_lt.1 hq.2)
    rw [hline p hp0] at h1
    rw [hline q hq0, ← h] at h2
    have h3 := hτ.injOn (abs_lt.1 hp.2) (abs_lt.1 hq.2) (h1.param_eq h2)
    ext i
    fin_cases i
    · exact hp0.symm.trans hq0
    · exact sub_left_injective h3

/-- **The chart over an open face.** -/
theorem isOpenChart_face (f : F) (ε : Fin 3 → ℝ) :
    IsOpenChart (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε) {p | 0 < p 0} :=
  isOpenChart_of_isLocalDiffeomorphAt
    (isOpen_lt continuous_const
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)
    (hk.injOn_thickChart f ε) fun _ hp => isLocalDiffeomorphAt_thickChart
      (hk.isLocalDiffeomorphAt hp)

/-- **The chart at the port of an interior edge.** -/
theorem isOpenChart_port (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) (ε : Fin 3 → ℝ) :
    IsOpenChart (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε)
      {p | !₂[p 0, p 1] ∈ openWindow k} := by
  refine isOpenChart_of_isLocalDiffeomorphAt ?_
    (SLnInjective.injOn_thickChart (fun p hp q hq h => ?_) ε)
    fun p hp => isLocalDiffeomorphAt_thickChart (hk.isLocalDiffeomorphAt_port hb hp)
  · exact (isOpen_openWindow k).preimage planeCoordinates.continuous
  · obtain ⟨v, rfl⟩ := exists_toPort_eq_of_mem hp
    obtain ⟨w, rfl⟩ := exists_toPort_eq_of_mem hq
    rw [hk.injective_toPort hb h]

/-- **The chart at the port of a boundary edge.** -/
theorem isOpenChart_wall (hb : lam.IsBoundaryEdge (lam.side f k)) (ε : Fin 3 → ℝ) :
    IsOpenChart ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) ε)
      {p | p.1.1 ∈ openWindow k} := by
  refine isOpenChart_of_isLocalDiffeomorphAt ?_ ?_
    fun p hp => isLocalDiffeomorphAt_halfThickChart (hk.isLocalDiffeomorphAt_wall hb hp)
  · exact (isOpen_openWindow k).preimage (continuous_subtype_val.comp continuous_fst)
  · rintro ⟨y, h⟩ hy ⟨z, h'⟩ hz he
    have h1 : κ f y.1 = κ f z.1 := congrArg Prod.fst he
    have h2 : h + heightTilt ε (y.1 1) = h' + heightTilt ε (z.1 1) := congrArg Prod.snd he
    obtain rfl : y = z := Subtype.ext (hk.injOn_halfWindow ⟨y.2, hy⟩ ⟨z.2, hz⟩ h1)
    rw [add_right_cancel h2]

end IsFaceCharts

end FurtherTheorems.SLnInjective

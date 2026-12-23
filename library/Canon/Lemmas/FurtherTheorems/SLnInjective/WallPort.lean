/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceChartDefs
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.HalfPlanesGluing

/-!
# Half-discs at the ports of the boundary edges

The half-plane chart of a face is, at the port of a boundary edge, a chart of the surface with
boundary.  Squeezing the places into the window of the port gives a half-disc at the wall.

## Main definitions

* `FurtherTheorems.SLnInjective.portDisc`: the half-disc.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceCharts.isOrientedHalfDisc_portDisc`: it is a half-disc.
* `FurtherTheorems.SLnInjective.IsFaceCharts.injective_portDisc`: it is injective.
-/

open scoped Manifold ContDiff Topology
open Set Skein Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The half-disc at a port: the distance from the edge is scaled by `r` and the place is given by
the function `g`. -/
def portDisc {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (r : ℝ) (g : ℝ → ℝ)
    (x : EuclideanHalfSpace 2) : S :=
  c !₂[r * x.1 0, g (x.1 1)]

section Plane

variable {a g : ℝ → ℝ}

/-- The map of the plane given by functions of the two coordinates. -/
def gridMap (a g : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[a (z 0), g (z 1)]

/-- The map is smooth if the functions are. -/
theorem contDiff_gridMap (ha : ContDiff ℝ ∞ a) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (gridMap a g) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ha.comp (contDiff_euclidean.1 contDiff_id 0)
  · exact hg.comp (contDiff_euclidean.1 contDiff_id 1)

/-- The map preserves orientation if the functions increase. -/
theorem det_fderiv_gridMap_pos (ha : ContDiff ℝ ∞ a) (ha' : ∀ y, 0 < deriv a y)
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ (gridMap a g) z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hp : ∀ j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasFDerivWithinAt_euclidean (t := univ)).1
    ((contDiff_gridMap ha hg).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have h2 : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      fderiv ℝ (gridMap a g) z v i = ![deriv a (z 0) * v 0, deriv g (z 1) * v 1] i := by
    intro v i
    have h3 := (h1 i).hasFDerivAt Filter.univ_mem
    fin_cases i
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
        (h3.unique (((ha.differentiable (by simp) (z 0)).hasDerivAt).comp_hasFDerivAt z (hp 0)))
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v)
        (h3.unique (((hg.differentiable (by simp) (z 1)).hasDerivAt).comp_hasFDerivAt z (hp 1)))
  rw [HalfPlaneBoundary.det_eq]
  simp only [h2]
  simpa using mul_pos (ha' (z 0)) (hg' (z 1))

end Plane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

namespace IsFaceCharts

variable {f : F} {k : Fin 3} {r : ℝ} {g : ℝ → ℝ}

/-- The chart of a face on the half-plane with boundary is smooth and preserves orientation over
the open face and at the ports of the boundary edges. -/
theorem contMDiffAt_half (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {x : EuclideanHalfSpace 2} (hx : |x.1 1 - portPlace k| < 1 / 2) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) x ∧
      halfPlaneOrientation.PreservesAt o (fun y : EuclideanHalfSpace 2 => κ f y.1) x := by
  rcases eq_or_lt_of_le x.2 with h0 | h0
  · exact hk.boundary_port f k hb x h0.symm (abs_lt.1 hx)
  · have h1 := hk.contMDiffAt f x.1 h0
    have hi := HalfPlanes.contMDiff_incl 2
    refine ⟨h1.comp x (hi x), ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (g := κ f) (f := HalfPlanes.incl 2)
      (hk.preservesAt f x.1 h0) (HalfPlanes.preserves_incl 2 _ x) (h1.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))

/-- The open half-plane goes off the boundary. -/
theorem notMem_boundary (hk : IsFaceCharts o lam κ) {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    κ f p ∉ (𝓡∂ 2).boundary S := by
  intro h
  obtain ⟨x, hx0, hxp⟩ := (hk.image_eq f).subset (mem_image_of_mem _ hp)
  obtain ⟨e, -, he⟩ := IdealTriangulation.mem_boundary_iff.1 h
  rw [← hxp] at he
  exact lam.faceMap_notMem_edgeSet_of_pos hx0 e he

/-- At a port the line is on the edge. -/
theorem mem_edgeSet (hk : IsFaceCharts o lam κ) {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 = 0)
    (hx : |p 1 - portPlace k| < 1 / 2) : κ f p ∈ lam.edgeSet (lam.side f k) := by
  obtain ⟨τ, -, hτ⟩ := hk.exists_side f k
  have h1 := IdealTriangulation.mem_edgeSet_iff_isSidePoint.2 ⟨f, k, _, rfl, hτ _ (abs_lt.1 hx)⟩
  have e : !₂[0, portPlace k + (p 1 - portPlace k)] = p := by
    ext i
    fin_cases i
    · exact hp.symm
    · simp
  rwa [e] at h1

/-- A point of the half-plane chart at a port is on the boundary if it is on the line. -/
theorem mem_boundary_iff (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ p 0) (hx : |p 1 - portPlace k| < 1 / 2) :
    κ f p ∈ (𝓡∂ 2).boundary S ↔ p 0 = 0 :=
  ⟨fun h => by_contra fun h0 => hk.notMem_boundary (lt_of_le_of_ne hp (Ne.symm h0)) h,
    fun h0 => IdealTriangulation.edgeSet_subset_boundary hb (hk.mem_edgeSet h0 hx)⟩

/-- The half-plane chart is injective at a port. -/
theorem eq_of_apply_eq_port (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 ≤ p 0) (hq : 0 ≤ q 0)
    (hpx : |p 1 - portPlace k| < 1 / 2) (hqx : |q 1 - portPlace k| < 1 / 2)
    (h : κ f p = κ f q) : p = q := by
  have hiff := (hk.mem_boundary_iff hb hp hpx).symm.trans (h ▸ hk.mem_boundary_iff hb hq hqx)
  by_cases h0 : p 0 = 0
  · have h0' := hiff.1 h0
    obtain ⟨τ, hτ, hs⟩ := hk.exists_side f k
    have e : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p 0 = 0 →
        !₂[0, portPlace k + (p 1 - portPlace k)] = p := fun {p} h0 => by
      ext i
      fin_cases i
      · exact h0.symm
      · simp
    have h1 := hs _ (abs_lt.1 hpx)
    have h2 := hs _ (abs_lt.1 hqx)
    rw [e h0] at h1
    rw [e h0', ← h] at h2
    have h3 := hτ.injOn (abs_lt.1 hpx) (abs_lt.1 hqx) (h1.param_eq h2)
    ext i
    fin_cases i
    · exact h0.trans h0'.symm
    · exact sub_left_injective h3
  · exact hk.injOn f (lt_of_le_of_ne hp (Ne.symm h0))
      (lt_of_le_of_ne hq fun h => h0 (hiff.2 h.symm)) h

/-- The half-disc at the port of a boundary edge is injective. -/
theorem injective_portDisc (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    (hr : 0 < r) (hg : Function.Injective g) (hgk : ∀ y, |g y - portPlace k| < 1 / 2) :
    Function.Injective (portDisc (κ f) r g) := by
  intro x y hxy
  have h := hk.eq_of_apply_eq_port hb (p := !₂[r * x.1 0, g (x.1 1)])
    (q := !₂[r * y.1 0, g (y.1 1)]) (mul_nonneg hr.le x.2) (mul_nonneg hr.le y.2) (hgk _) (hgk _)
    hxy
  have h0 : r * x.1 0 = r * y.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : g (x.1 1) = g (y.1 1) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hr.ne' h0
  · exact hg h1

/-- **The half-disc at the port of a boundary edge.** -/
theorem isOrientedHalfDisc_portDisc (hk : IsFaceCharts o lam κ)
    (hb : lam.IsBoundaryEdge (lam.side f k)) (hr : 0 < r) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) (hgk : ∀ y, |g y - portPlace k| < 1 / 2) :
    IsOrientedHalfDisc o (portDisc (κ f) r g) := by
  have hr1 : ContDiff ℝ ∞ fun x : ℝ => r * x := contDiff_const.mul contDiff_id
  have hr2 : ∀ y, 0 < deriv (fun x : ℝ => r * x) y := fun y => by simpa using hr
  let σ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    ⟨gridMap (fun x => r * x) g x.1, mul_nonneg hr.le x.2⟩
  have hσ : ∀ y ∈ range (𝓡∂ 2), (𝓡∂ 2) (σ ((𝓡∂ 2).symm y)) = gridMap (fun x => r * x) g y := by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    rfl
  have hs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ σ := by
    rw [Manifold.contMDiff_modelSpace_iff]
    exact (contDiff_gridMap hr1 hg).contDiffOn.congr fun y hy => hσ y hy
  have hσo : halfPlaneOrientation.Preserves halfPlaneOrientation σ :=
    (Manifold.Orientation.preserves_ofModel_iff _ hs.continuous
      ((contDiff_gridMap hr1 hg).differentiable (by simp)) fun y hy => hσ y hy).2
      fun _ => det_fderiv_gridMap_pos hr1 hr2 hg hg' _
  have hc : ∀ x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) (σ x) ∧
      halfPlaneOrientation.PreservesAt o (fun y : EuclideanHalfSpace 2 => κ f y.1) (σ x) :=
    fun x => hk.contMDiffAt_half hb (hgk _)
  refine ⟨fun x => (hc x).1.comp x (hs x), fun x => ?_, ?_, fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (g := fun y : EuclideanHalfSpace 2 => κ f y.1)
      (f := σ) (hc x).2 (hσo x) ((hc x).1.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  · exact (hk.injective_portDisc hb hr (strictMono_of_deriv_pos hg').injective hgk).injOn
  · refine (hk.mem_boundary_iff hb (p := !₂[r * x.1 0, g (x.1 1)]) (mul_nonneg hr.le x.2)
      (hgk _)).trans ?_
    exact mul_eq_zero.trans (or_iff_right hr.ne')

/-- **Functions on a face.**  A smooth function of the coordinates of a face which vanishes near the
edges is a smooth function on the surface. -/
theorem exists_contMDiff_eq (hk : IsFaceCharts o lam κ) (f : F) {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv : ContDiff ℝ ∞ v) {d : ℝ} (hd : 0 < d) (h0 : ∀ p, p 0 < d → v p = 0) :
    ∃ u : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ p, 0 < p 0 → u (κ f p) = v p) ∧
      ∀ s ∉ κ f '' {p | 0 < p 0}, u s = 0 := by
  set X := gridMap Real.exp id with hX
  have hid : ∀ y, 0 < deriv (id : ℝ → ℝ) y := fun y => by simp
  have hexp : ∀ y, 0 < deriv Real.exp y := fun y => by simpa using Real.exp_pos y
  have hXs : ContDiff ℝ ∞ X := contDiff_gridMap Real.contDiff_exp contDiff_id
  have hXo : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) X :=
    (Manifold.Orientation.preserves_ofModel_iff _ hXs.continuous
      (hXs.differentiable (by simp)) fun y hy => rfl).2
      fun _ => det_fderiv_gridMap_pos Real.contDiff_exp hexp contDiff_id hid _
  have hpos : ∀ q, 0 < X q 0 := fun q => Real.exp_pos _
  have hs : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (κ f ∘ X) := fun q =>
    (hk.contMDiffAt f _ (hpos q)).comp q hXs.contMDiff.contMDiffAt
  have hinj : Function.Injective (κ f ∘ X) := fun q q' h => by
    have h1 := hk.injOn f (hpos q) (hpos q') h
    ext i
    fin_cases i
    · exact Real.exp_injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1)
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1 : X q 1 = X q' 1)
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (κ f ∘ X) := fun q => by
    obtain ⟨A, hA, -⟩ := Manifold.Orientation.PreservesAt.comp (g := κ f) (f := X)
      (hk.preservesAt f _ (hpos q)) (hXo q)
      ((hk.contMDiffAt f _ (hpos q)).mdifferentiableAt (by simp))
      (hXs.contMDiff.mdifferentiableAt (by simp))
    have : (mfderiv (𝓡 2) (𝓡∂ 2) (κ f ∘ X) q : _ → _) = A := funext fun v => (hA v).symm
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hs q) ?_
    rw [this]
    exact A.bijective
  have hsurj : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → X !₂[Real.log (p 0), p 1] = p :=
    fun p hp => by
      ext i
      fin_cases i
      · exact Real.exp_log hp
      · rfl
  have hK : IsClosed ((κ f ∘ X) '' {q | d ≤ X q 0}) := by
    have : (κ f ∘ X) '' {q | d ≤ X q 0} = κ f '' {p | d ≤ p 0} := by
      ext s
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨X q, hq, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        have h1 := hsurj p (hd.trans_le hp)
        exact ⟨_, show d ≤ X _ 0 by rw [h1]; exact hp, congrArg (κ f) h1⟩
    rw [this]
    exact hk.isClosed_image f d hd
  refine ⟨Function.extend (κ f ∘ X) (v ∘ X) 0,
    Manifold.contMDiff_extend_zero_of_isClosed_image hloc hinj (hv.comp hXs).contMDiff hK
      fun q hq => h0 _ (not_le.1 hq), fun p hp => ?_, fun s hs' => ?_⟩
  · have h1 := hinj.extend_apply (v ∘ X) 0 !₂[Real.log (p 0), p 1]
    rwa [Function.comp_apply, Function.comp_apply, hsurj p hp] at h1
  · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hs' ⟨X q, hpos q, hq⟩

end IsFaceCharts

end FurtherTheorems.SLnInjective

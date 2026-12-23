/-
When a diagram of the skein category of a surface is a ribbon diagram over the surface.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.Lemmas.Links2.Proofs.SkeinCategory.Objects
import Canon.Lemmas.RibbonGraph.TangleBridge.Param
import Canon.RibbonGraph.InManifold
import Canon.RibbonGraph.Surface.Diagram

/-!
# The diagrams of the skein category and ribbon diagrams over a surface

The proofs draw the diagrams of the skein category of a surface `M` as embedded ribbon graphs of
`M × ℝ`: framed arcs and circles, whose framing vectors lie in the bands, and parametrised squares
(`Canon.SkeinDiagram`). The official ribbon diagrams over the surface are coloured abstract ribbon
graphs drawn in `M × [0, 1]`, whose framing vectors are normals of the bands
(`RibbonGraphB.SurfaceDiagram`). This file says when two such diagrams, and when their boundaries,
are the same.

## Main definitions

* `Published2.Links.SkeinCategory.IsSamePoint`, `Published2.Links.SkeinCategory.PointsMatch`: a
  point of a family is a point of a boundary, a family of points is a boundary.
* `Published2.Links.SkeinCategory.SurfaceMatch`: a diagram of the skein category is a ribbon
  diagram over the surface.
* `Published2.Links.SkeinCategory.HasUpwardCoupons`: the coupons of a diagram of the skein category
  are upward in some parametrisation, as those of ribbon diagrams.

## Main results

* `Published2.Links.SkeinCategory.exists_pointsMatch`,
  `Published2.Links.SkeinCategory.exists_pointsMatch'`: every family of points is a boundary, and
  every boundary is a family of points.
* `Published2.Links.SkeinCategory.SurfaceMatch.hasUpwardCoupons`: only diagrams with upward coupons
  are ribbon diagrams.
-/

universe v u

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject SkeinDiagram)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas IsSameCoupon det3 dirParam outward
  spaceDeriv unitSquare)
open RibbonSkein.OtherBridge (labelArrow)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

section Points

variable {V : Type*} {U : Opens M}

/-- The point `i` of the family `X` **is the point** `a` of a boundary: it has the same place,
colour and direction, and the vertical vector in its direction, its framing vector, which lies in
the band of a ribbon, and that of `a`, which is a normal of the band, are a right-handed basis. -/
structure IsSamePoint (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) (i : Fin X.size)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × V × Bool) : Prop where
  proj_eq : a.1.proj = (X.point i).proj
  colour_eq : a.2.1 = X.colour i
  upward_eq : a.2.2 = X.upward i
  framing_pos : 0 < det3 (0, 0, outward (X.upward i))
    (((X.point i).2 : ℝ × ℝ).1, ((X.point i).2 : ℝ × ℝ).2, 0)
    ((a.1.2 : ℝ × ℝ).1, (a.1.2 : ℝ × ℝ).2, 0)

/-- The family `X` of framed, coloured and directed points **is the boundary** `A`: every point of
the one is a point of the other. -/
structure PointsMatch (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V) :
    Prop where
  exists_mem : ∀ i, ∃ a ∈ A.pts, IsSamePoint X i a
  exists_index : ∀ a ∈ A.pts, ∃ i, IsSamePoint X i a

/-- The family with every framing vector turned by a quarter, at the points directed upwards
anticlockwise for `c = 1` and clockwise for `c = -1`. -/
private def turned (c : ℝ) (hc : c ≠ 0) (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) :
    SkeinObject V 𝓘(ℝ, ℝ × ℝ) M where
  size := X.size
  point i := ⟨(X.point i).proj, ((-(c * outward (X.upward i) * ((X.point i).2 : ℝ × ℝ).2),
    c * outward (X.upward i) * ((X.point i).2 : ℝ × ℝ).1) : ℝ × ℝ)⟩
  injective_proj := X.injective_proj
  framing_ne_zero i h := X.framing_ne_zero i (by
    have ho : outward (X.upward i) ≠ 0 := by cases X.upward i <;> simp [outward]
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h1' : ((X.point i).2 : ℝ × ℝ).2 = 0 := by simpa [hc, ho] using h1
    have h2' : ((X.point i).2 : ℝ × ℝ).1 = 0 := by simpa [hc, ho] using h2
    exact Prod.ext h2' h1')
  colour := X.colour
  upward := X.upward

/-- A framing vector, its direction and the vector turned by a quarter are a basis. -/
private theorem det3_turned (b : Bool) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < det3 (0, 0, outward b) (v.1, v.2, 0)
      (-(1 * outward b * v.2), 1 * outward b * v.1, 0) := by
  have h : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra! h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext h1 h2)
  cases b <;> simp only [det3, outward] <;> norm_num <;> nlinarith

/-- **Every family of points is a boundary.** -/
theorem exists_pointsMatch (X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M) :
    ∃ A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) V, PointsMatch X A := by
  have key : ∀ i, IsSamePoint X i ((turned 1 one_ne_zero X).point i, X.colour i, X.upward i) :=
    fun i => ⟨rfl, rfl, rfl, det3_turned _ (X.framing_ne_zero i)⟩
  refine ⟨pointSet (turned 1 one_ne_zero X), fun i => ⟨_, ⟨i, rfl⟩, key i⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i, key i⟩

/-- **Every boundary is a family of points.** -/
theorem exists_pointsMatch' (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) V) :
    ∃ X : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M, PointsMatch X A := by
  obtain ⟨X, rfl⟩ := pointSet_surjective A
  have key : ∀ i, IsSamePoint (turned (-1) (by simp) X) i (X.point i, X.colour i, X.upward i) :=
    fun i => ⟨rfl, rfl, rfl, by
      have h := det3_turned (X.upward i) (X.framing_ne_zero i)
      simp only [det3, turned] at h ⊢
      linarith⟩
  refine ⟨turned (-1) (by simp) X, fun i => ⟨_, ⟨i, rfl⟩, key i⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨i, key i⟩

end Points

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-- The diagram `T` of the skein category **is the ribbon diagram** `D` over the surface. The
strands of `T` are the ribbons of `D`, run in their directions, and the coupons of `T` are those of
`D` up to their parametrisation, with the same colours. Velocity and band vector of `T` and framing
vector of `D` are a right-handed basis, so that the framing vectors of `D` are normals of the bands
of `T` on their front sides. -/
structure SurfaceMatch {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} (T : SkeinDiagram X Y)
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V} (D : SurfaceDiagram U A B) where
  /-- The ribbon of a strand. -/
  ribbon : T.graph.Strand ≃ Fin D.graph.ribbons
  /-- The coupon of the ribbon diagram for a coupon of the graph. -/
  coupon : Fin T.graph.numCoupons ≃ Fin D.graph.coupons
  annular_eq : ∀ e, D.graph.annular (ribbon e) = e.isLeft
  colour_eq : ∀ e, D.colouring.ribbon (ribbon e) = T.graph.strandColour e
  strand_eq : ∀ e, ∀ t ∈ T.graph.domain e,
    D.strand (ribbon e) (dirParam (D.graph.dir (ribbon e)) t) = T.graph.curve e t
  framing_pos : ∀ e, ∀ t ∈ T.graph.domain e,
    0 < det3 (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ (T.graph.velocity e t))
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ ((T.graph.band e t).2 : (ℝ × ℝ) × ℝ))
      (D.framing (ribbon e) (dirParam (D.graph.dir (ribbon e)) t))
  arrow_eq : ∀ c, Arrow.mk (D.colouring.coupon (coupon c)) = labelArrow (T.graph.label c)
  isSameCoupon : ∀ c, IsSameCoupon (fun q : unitSquare => T.graph.coupon c q)
    (unitSquare.domRestrict (D.plaque (coupon c)))

/-- The diagram `T` of the skein category **has upward coupons**: each has a smooth parametrisation
for which the height grows from the bottom base to the top base, as the official coupons. -/
def HasUpwardCoupons {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} (T : SkeinDiagram X Y) : Prop :=
  ∀ c, ∃ K : ℝ × ℝ → M × ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞ K ∧
    (∀ q ∈ unitSquare, Function.Injective (spaceDeriv K q) ∧ 0 < (spaceDeriv K q (0, 1)).2.2) ∧
      IsSameCoupon (fun q : unitSquare => T.graph.coupon c q) (unitSquare.domRestrict K)

/-- Only diagrams with upward coupons are ribbon diagrams. -/
theorem SurfaceMatch.hasUpwardCoupons {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {T : SkeinDiagram X Y}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V} {D : SurfaceDiagram U A B} (m : SurfaceMatch T D) :
    HasUpwardCoupons T := fun c =>
  ⟨D.plaque (m.coupon c), (D.plaque_contMDiff _).1.prodMk (D.plaque_contMDiff _).2.contMDiff,
    fun q hq => ⟨D.plaque_immersion _ q hq, D.plaque_upward _ q hq⟩, m.isSameCoupon c⟩

end Published2.Links.SkeinCategory

end

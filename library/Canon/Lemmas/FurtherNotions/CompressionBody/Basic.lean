/-
The compression body of a family of circles on a surface.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.CompressionBody.Polar

/-!
# Compression bodies

Let `δ` be disjoint circles on a surface `X`.  Their compression body is the product `X × [0, 1]`
with a two-handle attached along the circle `δ i × 1` for each `i`.  It is a smooth manifold whose
boundary consists of the bottom `X × 0` and of the surface that comes from the top by surgery along
the circles; for a compact surface with boundary, `X` is its interior.

A handle is `ℂ × [0, 1]`, attached off its axis: near the circle `δ i × 1` the product, without
this circle, is parametrised by a tube `Circle × ℝ → X` of the circle and the polar coordinates
about it, so the corners are rounded.

## Main definitions

* `FurtherNotions.IsTubeFamily δ a`: the maps `a i` are disjoint tubes of the circles `δ i`.
* `FurtherNotions.CompressionBody δ`: the compression bodies of the circles.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}

/-- The maps `a i` are open embeddings of the cylinder with disjoint images, whose middle circles
are the circles `δ i`. -/
structure IsTubeFamily (δ : ι → Circle → X) (a : ι → Circle × ℝ → X) : Prop where
  /-- The maps are local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (a i)
  /-- The maps are injective. -/
  injective : ∀ i, Injective (a i)
  /-- The images are disjoint. -/
  disjoint : Pairwise fun i k => Disjoint (range (a i)) (range (a k))
  /-- The middle circles are the given ones. -/
  range_core : ∀ i, (range fun u => a i (u, 0)) = range (δ i)

/-- The circles in the top of the product. -/
def topCircles (δ : ι → Circle → X) : Set (X × I) :=
  {p | p.2 = 1 ∧ ∃ i, p.1 ∈ range (δ i)}

/-- The handle at a circle, off its axis, as a part of the product. -/
def attachingMap (a : Circle × ℝ → X) (p : ℂ × I) : X × I :=
  Prod.map a id (polarCorner p)

section Attaching

variable {δ : ι → Circle → X} {b : Circle × ℝ → X} {a : ι → Circle × ℝ → X}

/-- The attaching map is a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_attachingMap
    (hb : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ b) {p : ℂ × I} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt productModel productModel ∞ (attachingMap b) p :=
  (isLocalDiffeomorphAt_polarCorner hp).comp productModel (X × I)
    ((hb _).prodMap ((Diffeomorph.refl (𝓡∂ 1) I ∞).isLocalDiffeomorph _))

omit [ChartedSpace ℂ X] in
/-- Near the axis the attaching map takes values near the circle in the top. -/
theorem eventually_attachingMap_mem (hb : Continuous b) {V : Set (X × I)}
    (hV : ∀ u, V ∈ 𝓝 (b (u, 0), (1 : I))) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s : I, attachingMap b (w, s) ∈ V := by
  have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), (1 : I)), ∀ u ∈ (univ : Set Circle), (b (u, q.1), q.2) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _ =>
      (((hb.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
        (continuous_snd.comp continuous_fst)).tendsto ((0, 1), u)).eventually (hV u)
  have h2 : Continuous fun p : ℂ × I => (‖p.1‖ * (2 * p.2 - 1), cornerLevel p) :=
    (by fun_prop : Continuous fun p : ℂ × I => ‖p.1‖ * (2 * (p.2 : ℝ) - 1)).prodMk
      continuous_cornerLevel
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ (univ : Set I), ∀ u ∈ (univ : Set Circle),
      (b (u, ‖w‖ * (2 * s - 1)), cornerLevel (w, s)) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun s _ =>
      (h2.tendsto (0, s)).eventually (by
        rwa [show (‖((0 : ℂ), s).1‖ * (2 * ((0 : ℂ), s).2 - 1), cornerLevel ((0 : ℂ), s)) =
          ((0 : ℝ), (1 : I)) from Prod.ext (by simp) (cornerLevel_zero s)])
  filter_upwards [h3] with w hw s
  exact hw s (mem_univ _) _ (mem_univ _)

/-- The handles avoid the circles in the top. -/
theorem IsTubeFamily.attachingMap_notMem (h : IsTubeFamily δ a) (i : ι) {p : ℂ × I}
    (hp : p.1 ≠ 0) : attachingMap (a i) p ∉ topCircles δ := by
  rintro ⟨h1, k, hk⟩
  rw [← h.range_core k] at hk
  obtain ⟨u, hu : a k (u, 0) = a i (polarCorner p).1⟩ := hk
  obtain rfl : k = i := by
    by_contra hki
    exact disjoint_left.1 (h.disjoint hki) ⟨_, hu⟩ (mem_range_self _)
  exact (mapsTo_polarCorner hp).2 (congrArg Prod.snd (h.injective k hu)).symm h1

/-- The handles are embedded disjointly. -/
theorem IsTubeFamily.attachingMap_inj (h : IsTubeFamily δ a) {i k : ι} {p r : ℂ × I}
    (hp : p.1 ≠ 0) (hr : r.1 ≠ 0) (hpr : attachingMap (a i) p = attachingMap (a k) r) :
    i = k ∧ p = r := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpr
  obtain rfl : i = k := by
    by_contra hik
    exact disjoint_left.1 (h.disjoint hik) ⟨_, h1⟩ (mem_range_self _)
  exact ⟨rfl, injOn_polarCorner hp hr (Prod.ext (h.injective i h1) h2)⟩

end Attaching

/-- A *compression body* of the circles `δ` on the surface `X`: a smooth manifold with boundary that
consists of the product `X × [0, 1]` and of a two-handle for each circle, attached along the circle
in the top. -/
structure CompressionBody (δ : ι → Circle → X) where
  /-- The manifold. -/
  carrier : Type u
  /-- Its topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- It is a Hausdorff space. -/
  [t2Space : T2Space carrier]
  /-- Its charts. -/
  [chartedSpace : ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) carrier]
  /-- It is a smooth manifold with boundary. -/
  [isManifold : IsManifold productModel ∞ carrier]
  /-- The tubes of the circles along which the handles are attached. -/
  tube : ι → Circle × ℝ → X
  /-- They are disjoint tubes of the circles. -/
  isTubeFamily : IsTubeFamily δ tube
  /-- The product, off the circles in the top. -/
  product : X × I → carrier
  /-- The handles. -/
  handle : ι → ℂ × I → carrier
  /-- The handles are in place of the circles in the top. -/
  isHandleAttachment :
    IsHandleAttachment (topCircles δ) (fun i => attachingMap (tube i)) product handle

instance {δ : ι → Circle → X} (C : CompressionBody δ) : TopologicalSpace C.carrier :=
  C.topologicalSpace

instance {δ : ι → Circle → X} (C : CompressionBody δ) : T2Space C.carrier :=
  C.t2Space

instance {δ : ι → Circle → X} (C : CompressionBody δ) :
    ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) C.carrier :=
  C.chartedSpace

instance {δ : ι → Circle → X} (C : CompressionBody δ) : IsManifold productModel ∞ C.carrier :=
  C.isManifold

end FurtherNotions

end

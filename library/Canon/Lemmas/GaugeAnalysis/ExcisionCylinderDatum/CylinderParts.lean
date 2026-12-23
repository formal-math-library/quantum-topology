/-
The classes, the perturbation terms and the sphere data of a cylinder with two ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SphereCircleMarking
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.TimedAtlas
import Canon.Lemmas.GaugeAnalysis.ExcisionDuals
import Canon.Lemmas.Supplements.Excision.ProductChart

/-!
# The parts of a cylinder with two ends

Along the projection to the three-manifold its classes become classes of the line times it that
restrict to them on each slice.  The two half cylinders are disjoint, closed far out and have a
compact part between them.  The circle times the sphere with the product metric and no
perturbation gives auxiliary data for every group of classes, as nothing is critical there, and
the winding of its circle is a class that is not zero.

## Main definitions

* `GaugeAnalysis.ExcisionCylinderDatum.cylinderClasses`: the classes along the projection.
* `GaugeAnalysis.ExcisionCylinderDatum.plainEndTerm`: a cut off perturbation and no other.
* `GaugeAnalysis.ExcisionCylinderDatum.sphereData`: data on the circle times the sphere.

## Main results

* `GaugeAnalysis.ExcisionCylinderDatum.cylinderClasses_apply`: the restriction to a slice.
* `GaugeAnalysis.ExcisionCylinderDatum.isCompact_between`, `isClosed_far`: the ends.
* `GaugeAnalysis.ExcisionCylinderDatum.angleClass_apply_circleLoop`: the class is not zero.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionCylinderDatum

open scoped Manifold ContDiff Topology
open Set InstantonWeb FarTopology.Excision
open FarTopology.Excision.CircleModel (onceAround winding_onceAround)
open Supplements.Excision (exists_productChart)
open GaugeAnalysis.Excision (classPullback apply_congr)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-! ### The ends -/

section Ends

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  (e : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W)

/-- The half cylinders of the times before `-1` and after `1` are disjoint. -/
theorem disjoint_ends : Disjoint (e '' (Iio (-1) ×ˢ univ)) (e '' (Ioi 1 ×ˢ univ)) := by
  refine (disjoint_image_iff e.injective).2 (disjoint_left.2 ?_)
  rintro ⟨t, y⟩ ⟨h, -⟩ ⟨h', -⟩
  simp only [mem_Iio] at h
  simp only [mem_Ioi] at h'
  linarith

/-- The part between the times `-2` and `2` is compact when the three-manifold is. -/
theorem isCompact_between [CompactSpace M] :
    IsCompact (e '' (Iio (-2) ×ˢ univ) ∪ e '' (Ioi 2 ×ˢ univ))ᶜ := by
  have h : (e '' (Iio (-2) ×ˢ univ) ∪ e '' (Ioi 2 ×ˢ univ))ᶜ =
      e '' (Icc (-2) 2 ×ˢ (univ : Set M)) := by
    rw [← image_union]
    refine (image_compl_eq e.bijective).symm.trans (congrArg _ ?_)
    ext ⟨t, y⟩
    simp
  rw [h]
  exact (isCompact_Icc.prod isCompact_univ).image e.continuous

/-- Their far parts are closed. -/
theorem isClosed_far {T : Set ℝ} (hT : IsClosed T) : IsClosed (e '' (T ×ˢ (univ : Set M))) :=
  e.toHomeomorph.isClosedMap _ (hT.prod isClosed_univ)

/-- A point of a slice is in the line times a set exactly when it is in the set. -/
theorem mem_image_slice_iff (w : Set M) (t : ℝ) (y : M) :
    e (t, y) ∈ e '' (univ ×ˢ w) ↔ y ∈ w :=
  e.injective.mem_set_image.trans (by simp)

/-- The line times the curve of a link is a surface with boundary on the line times the link. -/
theorem isSurface_cylinder [IsManifold (𝓡 4) ∞ W] (L : TwistedLink)
    (e : (ℝ × L.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) :
    IsClosed (e '' (univ ×ˢ L.curve)) ∧
      (∀ m ∈ e '' (univ ×ˢ L.curve) \ e '' (univ ×ˢ L.link),
        ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, m ∈ ψ.source ∧
          ∀ y ∈ ψ.source, y ∈ e '' (univ ×ˢ L.curve) ↔ ψ y 2 = 0 ∧ ψ y 3 = 0) ∧
      ∀ m ∈ e '' (univ ×ˢ L.curve) ∩ e '' (univ ×ˢ L.link),
        ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ W, m ∈ ψ.source ∧
          (∀ y ∈ ψ.source, y ∈ e '' (univ ×ˢ L.link) ↔ ψ y 2 = 0 ∧ ψ y 3 = 0) ∧
            ((∀ y ∈ ψ.source, y ∈ e '' (univ ×ˢ L.curve) ↔
              ψ y 1 = 0 ∧ ψ y 3 = 0 ∧ ψ y 2 ∈ Ici 0) ∨
              ∀ y ∈ ψ.source, y ∈ e '' (univ ×ˢ L.curve) ↔ ψ y 0 = 0 ∧ ψ y 1 = 0) := by
  refine ⟨e.toHomeomorph.isClosedMap _ (isClosed_univ.prod L.isLinkLocus.1), ?_, ?_⟩
  · rintro _ ⟨⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩, h⟩
    obtain ⟨φ, hφ, hyφ, hC⟩ := L.isLinkLocus.2.1 y ⟨hy, fun h' => h ⟨_, ⟨trivial, h'⟩, rfl⟩⟩
    obtain ⟨ψ, hψ, hmem, h⟩ :=
      exists_productChart (e.isLocalDiffeomorph (t, y)) hφ hyφ Filter.univ_mem
    refine ⟨ψ, hψ, hmem, fun m hm => ?_⟩
    obtain ⟨⟨s, x⟩, -, hx, rfl, he⟩ := h m hm
    rw [mem_image_slice_iff, hC x hx, he]
    rfl
  · rintro _ ⟨⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩, h⟩
    obtain ⟨φ, hφ, hyφ, hC⟩ := L.isLinkLocus.2.2 y ⟨hy, (mem_image_slice_iff e _ t y).1 h⟩
    obtain ⟨ψ, hψ, hmem, h⟩ :=
      exists_productChart (e.isLocalDiffeomorph (t, y)) hφ hyφ Filter.univ_mem
    refine ⟨ψ, hψ, hmem, fun m hm => ?_, .inl fun m hm => ?_⟩ <;>
    obtain ⟨⟨s, x⟩, -, hx, rfl, he⟩ := h m hm
    · rw [mem_image_slice_iff, (hC x hx).1, he]
      rfl
    · rw [mem_image_slice_iff, (hC x hx).2, he]
      rfl

/-- The classes of the three-manifold along the projection. -/
def cylinderClasses : signClasses M →+ signClasses W :=
  AddMonoidHom.mk'
    (classPullback ⟨fun w => (e.symm w).2, continuous_snd.comp e.symm.continuous⟩)
    fun _ _ => rfl

/-- They restrict to the classes on each slice. -/
theorem cylinderClasses_apply (s : signClasses M) (c : ℝ) (x : M) (γ : Path x x)
    (δ : Path (e (c, x)) (e (c, x))) (hδ : ∀ u, δ u = e (c, γ u)) :
    (cylinderClasses e s).1 (e (c, x)) δ = s.1 x γ :=
  apply_congr s _ γ fun u => by
    show (e.symm (δ u)).2 = γ u
    rw [hδ, e.symm_apply_apply]

end Ends

/-- A cut off perturbation of an end and no other. -/
def plainEndTerm {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S w : Set M} (A : BifoldAtlas 3 (𝓡 3) M S) : EndTerm A w where
  cutoff s := Real.smoothTransition (2 * s - 1)
  bump _ := 0
  auxiliary := []
  contDiff := ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), contDiff_const⟩
  cutoff_near := ⟨1 / 2, by norm_num, fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  bump_near _ _ := rfl
  far _ hs := ⟨Real.smoothTransition.one_of_one_le (by linarith), rfl⟩

/-! ### The circle times the sphere -/

/-- Data on the circle times the sphere with the product metric, no perturbation and any field. -/
def sphereData (φ : AddSubgroup (signClasses SphereCircle.Y))
    (ξ : OrbifoldField SphereCircle.sphereMetric) : TwistedFloerData SphereCircle.sphereLink φ where
  bifold :=
    { atlas := SphereCircle.sphereAtlas
      isPositive := fun c x _ => SphereCircle.frameSign_chartAt c x
      isOriented := SphereCircle.isOriented_sphereAtlas }
  isConvex _ := convex_univ
  metric := SphereCircle.sphereMetric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := (Supplements.isGoodUpTo_iff_isGoodOver SphereCircle.isOriented_sphereAtlas
    fun _ => convex_univ).2 fun c h => absurd h (SphereCircle.not_mem_criticalSet c)
  actsFreely c _ h := absurd h (SphereCircle.not_mem_criticalSet c)
  field := ξ

/-- The winding of the circle of the circle times the sphere. -/
def angleClass : signClasses SphereCircle.Y :=
  TorusModel.windingClass
    ⟨fun y => (SphereCircle.parts y).1, continuous_fst.comp SphereCircle.continuous_parts⟩

/-- The circle over the north pole. -/
def circleLoop : Path (SphereCircle.point (1, SphereCircle.north))
    (SphereCircle.point (1, SphereCircle.north)) :=
  onceAround.map (f := fun u => SphereCircle.point (u, SphereCircle.north))
    (Knot.UnknotSurgery.toCarrier.continuous.comp (by fun_prop))

/-- It winds once. -/
theorem angleClass_apply_circleLoop : angleClass.1 _ circleLoop = 1 := by
  show (CircleModel.winding _ : ZMod 2) = 1
  rw [TorusModel.winding_congr _ onceAround fun t => by
    show (SphereCircle.parts (SphereCircle.point (onceAround t, SphereCircle.north))).1 = _
    rw [SphereCircle.parts_point]]
  exact winding_onceAround

end GaugeAnalysis.ExcisionCylinderDatum

end

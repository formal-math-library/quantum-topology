/-
The exterior of a knot as a bordered manifold.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.FloerAnalysis.BasedCobordism
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeComplement
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube

/-!
# The exterior of a knot as a bordered manifold

The exterior of a knot in a closed oriented three-manifold is a compact oriented three-manifold
whose boundary is the torus of the tube, parametrised by the parallels and the meridians.

## Main result

* `FurtherProofs.ContactClass.DualCore.exists_exterior`
-/

open scoped Manifold ContDiff Real
open Set Topology FloerAnalysis BorderedFloer GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

section Torus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- Two points of the plane have one image on the torus of a tube when they differ by integers. -/
theorem tubeTorus_eq_iff (x y : ℝ × ℝ) :
    tubeTorus T x = tubeTorus T y ↔ ∃ i j : ℤ, x = y + ((i : ℝ), (j : ℝ)) := by
  have h1 : (∃ k : ℤ, 2 * π * x.1 - 2 * π * y.1 = k * (2 * π)) ↔ ∃ i : ℤ, x.1 = y.1 + i :=
    exists_congr fun k => ⟨fun h => mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith),
      fun h => by rw [h]; ring⟩
  have h2 : (Circle.exp (2 * π * x.2) : ℂ) = Circle.exp (2 * π * y.2) ↔ ∃ j : ℤ, x.2 = y.2 + j := by
    rw [Circle.coe_inj, Circle.exp_eq_exp]
    exact exists_congr fun k => ⟨fun h => mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith),
      fun h => by rw [h]; ring⟩
  rw [tubeTorus, tubeTorus, T.apply_eq_iff, h1, h2]
  constructor
  · rintro ⟨-, ⟨j, hj⟩, i, hi⟩
    exact ⟨i, j, Prod.ext hi hj⟩
  · rintro ⟨i, j, h⟩
    exact ⟨rfl, ⟨j, congrArg Prod.snd h⟩, i, congrArg Prod.fst h⟩

/-- The plane is mapped onto the torus of the tube. -/
theorem range_tubeTorus : range (tubeTorus T) = T.boundaryTorus 0 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective ⟨w, hw⟩
    refine ⟨(t / (2 * π), s / (2 * π)), ?_⟩
    have h : ∀ a : ℝ, 2 * π * (a / (2 * π)) = a := fun a => by field_simp
    rw [tubeTorus, h, h, hs]

end Torus

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} (T : Knot.Tube K)

/-- The interior of the exterior is open in the manifold, which orients it. -/
private theorem nonempty_orientation_exterior :
    Nonempty (TopManifold.Orientation 3 ↥T.exterior) := by
  have hi : ∀ y : T.exterior, y ∈ TopManifold.manifoldInterior 3 ↥T.exterior ↔
      (y : X.carrier) ∈ T.closedTubeᶜ := fun y => by
    rw [mem_compl_iff, T.closedTube_eq]
    refine ⟨fun hy hc => hc.elim y.2 fun hc => hy (T.boundary_exterior ▸ hc), fun hy _ hb => ?_⟩
    rw [T.boundary_exterior] at hb
    exact hy (Or.inr hb)
  let ι : ↥(TopManifold.manifoldInterior 3 ↥T.exterior) → X.carrier := fun y => (y : T.exterior)
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    convert T.isClosed_closedTube.isOpen_compl using 1
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (hi y.1).1 y.2, fun hx => ?_⟩
    have hx' : x ∈ T.exterior := fun h => hx (T.closedTube_eq ▸ Or.inl h)
    exact ⟨⟨⟨x, hx'⟩, (hi ⟨x, hx'⟩).2 hx⟩, rfl⟩
  obtain ⟨ν⟩ := Manifold.isOrientableB_iff_nonempty_rOrientation.1 ⟨X.orientation⟩
  rw [finrank_euclideanSpace_fin] at ν
  obtain ⟨μ, -⟩ := TopManifold.ROrientation.exists_map_eq ι hι ν
  refine ⟨⟨μ.toFun, fun x => ?_⟩⟩
  have : Nonempty (TopManifold.manifoldInterior 3 ↥T.exterior) := ⟨x⟩
  obtain ⟨e, hx, he⟩ := AlgebraicTopology.exists_chart_target_eq_univ
    ((hι.toOpenPartialHomeomorph ι).trans (chartAt (EuclideanSpace ℝ (Fin 3)) (ι x))) (x := x)
    (by simp)
  exact ⟨e, hx, he, AlgebraicTopology.homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    μ.isLocallyConsistent (fun y => (μ.toFun y).span_eq_top) e hx⟩

/-- **The exterior of a knot is a bordered manifold.** -/
theorem exists_exterior :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior) (_ : IsManifold (𝓡∂ 3) ∞ ↥T.exterior)
      (φ : ℝ × ℝ → ↥T.exterior), (∀ x, (φ x : X.carrier) = tubeTorus T x) ∧
        IsBorderedStructure ((𝓡∂ 3).boundary ↥T.exterior) φ := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 + 1))) X.carrier := X.chartedSpace
  have : IsManifold (𝓡 (2 + 1)) ∞ X.carrier := X.isManifold
  obtain ⟨cs, hM, -⟩ := Manifold.exists_manifold_superlevel (m := 2) (H := levelFn T)
    (contMDiff_levelFn T) (mem_exterior_iff T) fun x => surjective_mfderiv_levelFn T
  have hφ : ∀ x, tubeTorus T x ∈ T.exterior := fun x =>
    T.boundaryTorus_subset_exterior 0 (range_tubeTorus T ▸ mem_range_self x)
  have hb : TopManifold.boundary 3 ↥T.exterior = (𝓡∂ 3).boundary ↥T.exterior :=
    TopManifold.boundary_eq_modelBoundary
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  have hE := T.isTopologicalManifold_exterior
  refine ⟨cs, hM, fun x => ⟨_, hφ x⟩, fun x => rfl, hE, inferInstance,
    isConnected_iff_connectedSpace.1 ⟨⟨_, hφ 0⟩, T.isPreconnected_exterior⟩,
    nonempty_orientation_exterior T, hb, ?_, ?_, fun x y => ?_⟩
  · exact ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk hφ
  · rw [← hb, T.boundary_exterior_knot]
    ext y
    rw [mem_preimage, ← range_tubeTorus]
    exact exists_congr fun x => Subtype.ext_iff
  · rw [Subtype.mk.injEq]
    exact tubeTorus_eq_iff T x y

end FurtherProofs.ContactClass.DualCore

end

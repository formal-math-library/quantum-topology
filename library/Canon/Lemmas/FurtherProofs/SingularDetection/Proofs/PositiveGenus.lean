/-
The rank of the instanton homology of a closure of a knot of positive genus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceTheory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.VisibleClosure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Twist
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureCurve
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureRank

/-!
# Closures of knots of positive genus

In the closure of a knot by the exterior of a Seifert surface of least genus the capped surface has
an eigenvalue that is not zero, if the genus is positive and the curve of the bundle is the
diagonal.  A twist along the surface of the closure carries the curve that is used here to the
diagonal.  So its homology too has dimension at least four, and the parts for the values `2` and
`-2` of a point have dimension at least two.

## Main results

* `FurtherProofs.SingularDetection.exists_twist`
* `FurtherProofs.SingularDetection.two_le_finrank_maxGenEigenspace`
-/

open scoped Manifold ContDiff Topology
open Set Module InstantonFloer.Admissible FurtherProofs.InstantonKnot
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior FarTopology.Excision
open Canon (SeifertSurface SphereThree toSphereThree)

noncomputable section

namespace FurtherProofs.SingularDetection

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) SphereThree 1} (T : Knot.Tube K)

/-- Away from the torus part the map dual to the surface is constant. -/
private theorem exists_eventually_surfaceDual_eq : ∃ p, ∀ᶠ q in 𝓝 p, surfaceDual T q = -1 := by
  let x : exteriorInterior T :=
    ⟨T 0 (0, 3), (apply_mem_exteriorInterior_iff T 0 3).2 (by norm_num)⟩
  refine ⟨(gluing T).inl x, ?_⟩
  rw [← (gluing T).isOpenEmbedding_inl.map_nhds_eq, Filter.eventually_map]
  have h1 : ContinuousAt (fun y : exteriorInterior T => shellLevel T y.1) x :=
    ContinuousAt.comp (f := Subtype.val) (x := x)
      (contMDiffAt_shellLevel T (t := 0) (w := 3) (by norm_num)).continuousAt
      continuous_subtype_val.continuousAt
  filter_upwards [h1.eventually (gt_mem_nhds (show shellLevel T x.1 < 1 / 3 by
    show shellLevel T (T 0 (0, 3)) < _
    rw [(shell_data T).1]
    norm_num))] with y hy
  show outerDual T y = -1
  rw [outerDual, squareHeight, levelCut_of_le hy.le]
  simp

/-- The curve in the closure of a knot is a circle over the middle of the annulus. -/
private theorem range_middleCircle_const : range (middleCircle T (.const 1)) = closureCurve T := by
  have h1 : Circle.exp Real.pi = -1 := Circle.ext (by simp [Circle.coe_exp])
  refine congrArg range (funext fun z => ((closurePoint_of_mem T ?_).trans ?_).symm)
  · exact h1 ▸ (middlePoint (.const 1) z).2
  · exact congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint 1 · z) h1.symm))

/-- **A twist of the closure** carries the curve to the diagonal. -/
theorem exists_twist [ConnectedSpace (Closed T)] (o : Manifold.Orientation (𝓡 3) (Closed T)) :
    ∃ R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T, o.Preserves o R ∧
      R '' closureCurve T = range (middleCircle T .id) := by
  obtain ⟨R, h1, -, h2⟩ := MonopoleKnot.exists_twist T
  obtain ⟨p, hp⟩ := exists_eventually_surfaceDual_eq T
  have h3 : R =ᶠ[𝓝 p] id := hp.mono fun q hq => by
    by_cases h : q ∈ range (gluing T).inr
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨y', e, e0, e1, e2⟩ := h1 y
      rw [hq, mul_neg_one, neg_neg] at e0
      rw [e, id, show y' = y from Subtype.ext (by
        rw [← torusPoint_torusCoord y'.1, ← torusPoint_torusCoord y.1, Circle.ext e0, e1, e2])]
    · exact (h2 q h).1
  refine ⟨R, fun q => ((o.preservesAt_id p).congr_of_eventuallyEq h3.symm
    ).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) isPreconnected_univ
      (fun y _ => R.isLocalDiffeomorph y) trivial trivial, ?_⟩
  rw [← range_middleCircle_const, ← range_comp]
  refine congrArg range (funext fun z => ?_)
  obtain ⟨y', e, e0, e1, e2⟩ := h1 (middlePoint (.const 1) z)
  have h4 : torusCoord 0 y'.1 = z := Circle.ext (e0.trans (by
    rw [show surfaceDual T ((gluing T).inr (middlePoint (.const 1) z)) = _ from
      surfaceDual_middleCircle T (.const 1) z, mul_neg, neg_neg,
      show torusCoord 0 (middlePoint (.const 1) z).1 = 1 from torusCoord_zero _ _ _, Circle.coe_one,
      one_mul]))
  refine e.trans (congrArg (gluing T).inr (Subtype.ext ?_))
  rw [← torusPoint_torusCoord y'.1, e1, e2, h4]
  exact congrArg₂ (torusPoint z) (torusCoord_one _ _ _) (torusCoord_two _ _ _)

variable {T} {k : Canon.Knot} {F : SeifertSurface k.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {P : Canon.Sutured.Piece SphereThree} {φ : SphereThree → ℂ} {g : ℕ}

variable (L : Laws) (hX : Canon.Sutured.IsSurfaceExterior F τ P φ)
  (hT : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
  (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
  (hF : Knot.IsSeifertSurface K (toSphereThree '' F.carrier))
  (hS : Surface.IsOfType (toSphereThree '' F.carrier) g 1 0) (hg : k.1.HasSeifertGenus g)
  (hFg : F.HasGenus g) (hpos : 0 < g)
include L hX hT ho hF hS hg hFg hpos

/-- On the closure with the diagonal the capped surface has an eigenvalue that is not zero. -/
private theorem exists_four_le_finrank_homology (o : Manifold.Orientation (𝓡 3) (Closed T)) :
    ∃ (a : FloerData o (range (middleCircle T .id))) (d : OrientationData a),
      4 ≤ finrank ℂ d.homology := by
  have : ConnectedSpace (Closed T) := PropertyP.connectedSpace_closed T hX hT
  have h1 := isOddSurface_closedAngle hX hT ho hF hS
  obtain ⟨c, hV⟩ := L.isSurfaceTheory.isVisibility.isInductive.closedAngle T o hX hT hg hFg hpos
  obtain ⟨κ, ⟨-, _, _, a, d, x, hx0, -, hx⟩, hκ⟩ := hV o _ h1.isOdd
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := h1.marked o) d
  obtain ⟨δ, hδ⟩ := d.exists_degree_eq_sub h1.isTransverseCurve
  obtain ⟨Z, hZ, -⟩ := d.exists_turn hδ
  have h2 : PropertyP.complexity (PropertyP.closedAngle T φ) = 2 * g := by
    rw [PropertyP.complexity, h1.isOfType.eulerCharacteristic_eq_of_compact.2]
    push_cast
    ring
  refine ⟨a, d, four_le_finrank_of_turn (hZ _) (z := κ (PropertyP.closedAngle T φ)) ?_
    ((Submodule.ne_bot_iff _).2 ⟨x, hx _ h1.toIsCircleMap, hx0⟩)⟩
  rw [hκ, h2]
  exact_mod_cast (mul_pos two_pos hpos).ne'

/-- The parts of the homology for the values `2` and `-2` of a point have dimension at least two,
for every orientation of the closure that extends that of the exterior. -/
private theorem two_le_finrank_of_preserves {o : Manifold.Orientation (𝓡 3) (Closed T)}
    (hp : ((Manifold.sphereOrientation 3).restrictOpens (exteriorInterior T)).Preserves o
      (gluing T).inl) {a : FloerData o (closureCurve T)} (d : OrientationData a) {p : ℂ}
    (h2p : p = 2 ∨ p = -2) : 2 ≤ finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) := by
  have : ConnectedSpace (Closed T) := PropertyP.connectedSpace_closed T hX hT
  obtain ⟨b, d', h1⟩ := exists_four_le_finrank_homology L hX hT ho hF hS hg hFg hpos o
  obtain ⟨R, hR, hRc⟩ := exists_twist T o
  have h2 := isOddSurface_dual ho hp
  have hw := range_middleCircle_const T ▸ h2 (.const 1)
  have h5 : BoundsModTwo (symmDiff (R '' closureCurve T) (range (middleCircle T .id))) := by
    rw [hRc, symmDiff_self]
    exact boundsModTwo_empty
  obtain ⟨e, -⟩ :=
    L.exists_equiv_of_diffeomorph (A := hw.marked _) (B := (h2 .id).marked _) R hR h5 d d'
  have h3 : finrank ℂ d.homology = 2 * finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) :=
    finrank_homology_eq L (A := hw.marked _) hw d h2p
  have h4 : 4 ≤ finrank ℂ d.homology := h1.trans e.finrank_eq.ge
  omega

/-- **Knots of positive genus.**  The parts of the homology of the closure by the exterior of a
Seifert surface of least genus, for the values `2` and `-2` of a point, have dimension at least
two. -/
theorem two_le_finrank_maxGenEigenspace
    {a : FloerData (seifertClosure (isSeifertMap_surfaceAngle T hX hT ho hF)).orientation
      (closureCurve T)} (d : OrientationData a) {p : ℂ} (hp : p = 2 ∨ p = -2) :
    2 ≤ finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) :=
  two_le_finrank_of_preserves L hX hT ho hF hS hg hFg hpos
    (preserves_seifertClosure (isSeifertMap_surfaceAngle T hX hT ho hF)) d hp

end FurtherProofs.SingularDetection

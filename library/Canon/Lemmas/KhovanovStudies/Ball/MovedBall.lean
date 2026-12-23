/-
Cobordisms of linked balls moved by isotopies of the outer ball.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.CarriedTo
import Canon.Lemmas.FloerLinks.Ball.CompositeSurface
import Canon.Lemmas.FoamCategories.Ball.Framing
import Canon.Lemmas.FoamCategories.Ball.StraightenedComposite
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# Moved inner balls

An isotopy of the outer ball that fixes a neighbourhood of its boundary carries every cobordism to
another one, wherever it takes the inner ball.  So cobordisms with different embeddings can be
carried to each other.

## Main results

* `KhovanovStudies.Ball.moved`: the moved cobordism.
* `KhovanovStudies.Ball.isCarriedTo_moved`: the isotopy carries the cobordism to it.
* `KhovanovStudies.Ball.exists_equivalent_and_embedding_ne`: two positions of the inner ball.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Set Function Filter Metric Manifold FoamCat FloerLinks.LinkedBall
open AdditionalLemmas.LinkedBalls

noncomputable section

namespace KhovanovStudies.Ball

/-- A diffeomorphism of a ball that fixes a neighbourhood of its sphere keeps the orientation. -/
theorem preserves_of_fixed_near_boundary {Y : BallLink} {U : Set Y.space} (hU : IsOpen U)
    (hbU : (𝓡∂ 4).boundary Y.space ⊆ U) (ψ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (hfix : ∀ y ∈ U, ψ y = y) : Y.orientation.Preserves Y.orientation ψ := fun y => by
  obtain ⟨κ⟩ := nonempty_unitCoordinates Y
  have himage : κ.inv '' closedBall 0 1 = univ := eq_univ_of_forall fun z =>
    ⟨κ.toFun z, mem_closedBall_zero_iff.2 (κ.norm_le z), κ.inv_toFun z⟩
  have huniv : IsPreconnected (univ : Set Y.space) := himage ▸
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).isPreconnected.image _
      κ.contMDiffOn_inv.continuousOn
  have hs : ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 := by simp
  have h₀ : Y.orientation.PreservesAt Y.orientation ψ (κ.inv (EuclideanSpace.single 0 1)) :=
    (Orientation.preservesAt_id Y.orientation _).congr_of_eventuallyEq (eventually_of_mem
      (hU.mem_nhds (hbU ((κ.mem_boundary_iff _).2 (by rw [κ.toFun_inv _ hs.le, hs]))))
      fun z hz => (hfix z hz).symm)
  exact h₀.of_isPreconnected huniv (fun z _ => (ψ.contMDiff z).of_le (by simp))
    (fun z _ => (ψ.mfderivToContinuousLinearEquiv (by simp) z).bijective) (mem_univ _)
    (mem_univ y)

section Moved

variable {X Y : BallLink} {framed : Bool} {U : Set Y.space}

/-- **The moved cobordism.**  A diffeomorphism of the outer ball fixed near its sphere carries
the inner ball, the surface and the framing of a cobordism to those of another one with the same
ends. -/
def moved (f : BallCobordism X Y framed) (hU : IsOpen U) (hbU : (𝓡∂ 4).boundary Y.space ⊆ U)
    (T : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) (hT : ∀ y ∈ U, T y = y) : BallCobordism X Y framed :=
  have hd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y) := fun y =>
    (T.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hb : ∀ y ∈ (𝓡∂ 4).boundary Y.space, T y = y := fun y hy => hT y (hbU hy)
  have hlink : ∀ y ∈ Y.link.carrier, T y = y := fun y hy => hb y (Y.link_subset_boundary' hy)
  have hreg : T '' (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ =
      ((fun x => T (f.embedding x)) '' (𝓡∂ 4).interior X.space)ᶜ := by
    rw [image_compl_eq (f := ⇑T) T.bijective, image_image]
  { embedding := fun x => T (f.embedding x)
    contMDiff_embedding' := T.contMDiff.comp f.contMDiff_embedding'
    injective_embedding' := T.injective.comp f.injective_embedding'
    preserves_embedding' := fun x =>
      Orientation.PreservesAt.comp (preserves_of_fixed_near_boundary hU hbU T hT _)
        (f.preserves_embedding' x) ((T.contMDiff _).mdifferentiableAt (by simp))
        ((f.contMDiff_embedding' x).mdifferentiableAt (by simp))
    range_subset_interior' := by
      rintro _ ⟨x, rfl⟩
      refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
      have hf : (𝓡∂ 4).IsBoundaryPoint (f.embedding x) :=
        Eq.subst (motive := fun y => (𝓡∂ 4).IsBoundaryPoint y) (T.injective (hb _ h)) h
      exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (f.range_subset_interior' (mem_range_self x)) hf
    surface := f.surface.mapImmersion T T.contMDiff T.injective hd
    surface_subset' := (image_mono f.surface_subset').trans hreg.subset
    boundary_eq' := by
      show T '' f.surface.boundary = _
      rw [f.boundary_eq', image_union, image_congr hlink, image_id', image_image]
    collar_outer' := by
      have h := IsCollaredAlong.map f.collar_outer' (fun i => Y.link.contMDiff i) T hd
      rw [hreg, (image_congr hb).trans (image_id' _),
        show (fun i t => T (Y.link i t)) = fun i t => Y.link i t from funext fun i => funext
          fun t => hlink _ (mem_iUnion.2 ⟨i, t, rfl⟩)] at h
      exact h
    collar_inner' := by
      have h := IsCollaredAlong.map f.collar_inner'
        (fun i => f.contMDiff_embedding'.comp (X.link.contMDiff i)) T hd
      rw [hreg, image_image] at h
      exact h
    inner := f.inner
    outer := f.outer
    framing := tangentMap (𝓡∂ 4) (𝓡∂ 4) T '' f.framing
    isFraming' := f.isFraming_image (T.contMDiff.comp f.contMDiff_embedding') T hb fun _ _ => rfl }

/-- An isotopy that is fixed near the outer sphere carries a cobordism to the moved one. -/
theorem isCarriedTo_moved (f : BallCobordism X Y framed) {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
    (hU : IsOpen U) (hbU : (𝓡∂ 4).boundary Y.space ⊆ U) (hψ : IsIsotopyFixing U ψ) :
    IsCarriedTo f (moved f hU hbU (ψ 1) (hψ.2.2 1)) :=
  ⟨U, ψ, hU, hbU, hψ, fun _ => rfl, rfl, rfl, rfl⟩

/-- An isotopy fixed near the outer sphere carries a cobordism to one whose inner ball is the moved
one. -/
theorem exists_equivalent_of_isotopy (f : BallCobordism X Y framed)
    {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hU : IsOpen U)
    (hbU : (𝓡∂ 4).boundary Y.space ⊆ U) (hψ : IsIsotopyFixing U ψ) :
    ∃ g : BallCobordism X Y framed, (∀ x, g.embedding x = ψ 1 (f.embedding x)) ∧
      g.surface.carrier = ψ 1 '' f.surface.carrier ∧ IsCarriedTo f g :=
  ⟨_, fun _ => rfl, rfl, isCarriedTo_moved f hU hbU hψ⟩

end Moved

section Unknot

open FoamCat.UnitBall

/-- The points of the round unknot in the sphere. -/
theorem sphereCurve_unknot_apply (t : ℝ) :
    (sphereCurve Knot.unknot 0 t) 0 = Real.cos t ∧ (sphereCurve Knot.unknot 0 t) 3 = 0 := by
  have e : (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 2 ^ 2 := by
    linear_combination 4 * Real.sin_sq_add_cos_sq t
  constructor <;>
    simp [sphereCurve, Knot.stereoInv, Knot.stereoVec, Knot.unknot, Knot.unknotCurve,
      EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_four, e]

/-- **Two positions of the inner ball.**  Cobordisms of the ball with the unknot with different
embeddings can be carried to each other. -/
theorem exists_equivalent_and_embedding_ne :
    ∃ f g : BallCobordism (BallLink.unitBall Knot.unknot) (BallLink.unitBall Knot.unknot),
      (∃ x, f.embedding x ≠ g.embedding x) ∧ IsCarriedTo f g := by
  set a : ℝ → ℝ := fun u => Real.smoothTransition (4 * (3 / 4 - u)) with ha
  have has : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  let ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := fun τ =>
    BareShell.angleTurnDiffeo (fun u => -(τ * a u)) (contDiff_const.mul has).neg
  have hopen : IsOpen {x : Pt | 3 / 4 < ‖val x‖ ^ 2} :=
    isOpen_lt continuous_const (contMDiff_val.continuous.norm.pow 2)
  have hsub : (𝓡∂ 4).boundary Pt ⊆ {x : Pt | 3 / 4 < ‖val x‖ ^ 2} := fun x hx => by
    show (3 / 4 : ℝ) < _
    rw [(isBoundaryPoint_iff x).1 hx]
    norm_num
  have hψ : IsIsotopyFixing {x : Pt | 3 / 4 < ‖val x‖ ^ 2} ψ :=
    ⟨contMDiff_angleTurn_param has, fun x => angleTurn_eq_self (by simp), fun τ x hx =>
      angleTurn_eq_self (by
        show -(τ * a (‖val x‖ ^ 2)) = 0
        rw [ha]
        show -(τ * Real.smoothTransition (4 * (3 / 4 - ‖val x‖ ^ 2))) = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [show (3 / 4 : ℝ) < _ from hx]),
          mul_zero, neg_zero])⟩
  obtain ⟨g, hg, -, hfg⟩ := exists_equivalent_of_isotopy
    (BallCobordism.radial Knot.unknot) hopen hsub hψ
  refine ⟨_, g, ⟨UnitBall.link Knot.unknot 0 0, fun h => ?_⟩, hfg⟩
  have h' : half (UnitBall.link Knot.unknot 0 0) = ψ 1 (half (UnitBall.link Knot.unknot 0 0)) :=
    h.trans (hg _)
  have hv : val (half (UnitBall.link Knot.unknot 0 0)) =
      (1 / 2 : ℝ) • sphereCurve Knot.unknot 0 0 := coe_half _
  have h3 := congrArg (fun y : Pt => val y 3) h'
  have hu : a (‖val (half (UnitBall.link Knot.unknot 0 0))‖ ^ 2) = 1 := by
    rw [hv, norm_smul, norm_sphereCurve, ha]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  change val _ 3 = val (BareShell.angleTurn (fun u => -(1 * a u)) _) 3 at h3
  rw [show val (BareShell.angleTurn (fun u => -(1 * a u))
    (half (UnitBall.link Knot.unknot 0 0))) = _ from BareShell.coe_angleTurn _ _, hu, hv] at h3
  simp [BareShell.turn, (sphereCurve_unknot_apply 0).1, (sphereCurve_unknot_apply 0).2] at h3
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])).ne' h3

end Unknot

end KhovanovStudies.Ball

end

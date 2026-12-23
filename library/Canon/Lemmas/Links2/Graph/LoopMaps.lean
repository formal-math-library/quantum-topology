/-
The maps of a loop and the half turn of an annulus.
-/
import Canon.Lemmas.Links2.Graph.Annulus
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Manifold.Orientation.Prod
import Canon.Published2.GraphRealization.Map
import Canon.Surface.Homeotopy
import Canon.Surface.Torus

/-!
# Maps of a loop and the half turn of an annulus

The open annulus `S¹ × ℝ` is the surface of a loop on the sphere.  Its half turn interchanges the
two ends and reverses the loop.

## Main definitions and results

* `Published2.GraphMap.reverseLoop`: the map that reverses a loop.
* `Published2.GraphMap.collapseLoop`: the map that collapses a loop to its vertex.
* `Published2.GraphMap.spurLoop`: the map that runs along a loop, back, and along it again.
* `Published2.GraphMap.homotopic_spurLoop`: it is homotopic to the identity.
* `Published2.GraphMap.annulusOrientation`: an orientation of the annulus.
* `Published2.GraphMap.halfTurn`: the half turn of the annulus.
* `Published2.GraphMap.halfTurn_mem`: it preserves the orientations of the annulus.
* `Published2.GraphMap.exists_annulus`: it reverses the loop.
-/

open Manifold Module
open scoped ContDiff

namespace Published2.GraphMap

open GraphHomology

/-- The map of a loop that reverses its direction. -/
def reverseLoop : GraphMap sphereLoop.toLinkGraph sphereLoop.toLinkGraph where
  onVertex x := x
  onEdge e := [!e]
  isEdgePath_onEdge _ := ⟨rfl, rfl⟩
  onEdge_reverse _ := rfl

/-- The map of a loop that collapses it to its vertex. -/
def collapseLoop : GraphMap sphereLoop.toLinkGraph sphereLoop.toLinkGraph where
  onVertex x := x
  onEdge _ := []
  isEdgePath_onEdge _ := rfl
  onEdge_reverse _ := rfl

/-- The map of a loop that runs along it, back, and along it once more. -/
def spurLoop : GraphMap sphereLoop.toLinkGraph sphereLoop.toLinkGraph where
  onVertex x := x
  onEdge e := [e, !e, e]
  isEdgePath_onEdge _ := ⟨rfl, rfl, rfl, rfl⟩
  onEdge_reverse e := by cases e <;> rfl

/-- The orientation of the open annulus as the product of the circle, run counterclockwise, and the
line, oriented by `1`. -/
noncomputable def annulusOrientation : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
  Surface.circleOrientation.prod (.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)

/-- The differential of the inversion of the circle at its fixed point. -/
private theorem mfderiv_inv_exp_zero (v : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) (Circle.exp 0) v = -v := by
  have he := isLocalDiffeomorph_circleExp (n := ∞)
  have hi : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => z⁻¹) (Circle.exp 0) :=
    (contMDiff_id.inv (n := ∞) _).mdifferentiableAt (by simp)
  obtain ⟨s, rfl⟩ := ((he 0).mfderivToContinuousLinearEquiv (by simp)).surjective v
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0) :=
    ((he 0).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (-(0 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0) := by rwa [neg_zero]
  have h3 := (hi.hasMFDerivAt.comp 0 h1).mfderiv
  rw [show (fun z : Circle => z⁻¹) ∘ Circle.exp = Circle.exp ∘ fun t => -t from
    funext fun t => (Circle.exp_neg t).symm,
    (h2.comp 0 (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).neg.hasMFDerivAt).mfderiv] at h3
  exact (DFunLike.congr_fun h3 s).symm.trans (map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0) s)

/-- The half turn `(z, t) ↦ (z⁻¹, -t)` of the open annulus. -/
noncomputable def halfTurn : Circle × ℝ ≃ₜ Circle × ℝ :=
  (Homeomorph.inv Circle).prodCongr (Homeomorph.neg ℝ)

private theorem mfderiv_halfTurn (v : EuclideanSpace ℝ (Fin 1) × ℝ) :
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) halfTurn (Circle.exp 0, 0) v = -v := by
  have h := mfderiv_prodMap (p := (Circle.exp 0, (0 : ℝ))) (I := 𝓡 1) (J := 𝓡 1) (I' := 𝓘(ℝ, ℝ))
    (J' := 𝓘(ℝ, ℝ)) (f := fun z : Circle => z⁻¹) (g := fun t : ℝ => -t)
    ((contMDiff_id.inv (n := ∞) _).mdifferentiableAt (by simp))
    (contMDiff_id.neg.mdifferentiableAt (n := ∞) (by simp))
  exact (DFunLike.congr_fun h v).trans (Prod.ext (mfderiv_inv_exp_zero v.1) (DFunLike.congr_fun
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).neg.hasMFDerivAt.mfderiv v.2))

/-- The half turn preserves the orientations of the annulus. -/
theorem halfTurn_mem (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ)) :
    halfTurn ∈ Surface.homeoGroup o ∅ := by
  have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ halfTurn :=
    contMDiff_fst.inv.prodMk contMDiff_snd.neg
  let D : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) :=
    ⟨halfTurn.toEquiv, hs, hs⟩
  refine ⟨Orientation.homeomorphPreserves_of_forall_preservesAt
    (fun x _ => hs.mdifferentiableAt (by simp)) fun x _ => ?_, fun x hx => ?_, Set.image_empty _⟩
  · refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => D.isLocalDiffeomorph y) (Set.mem_univ (Circle.exp 0, 0)) ?_
      (Set.mem_univ x)
    refine ⟨LinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1) × ℝ),
      fun v => (mfderiv_halfTurn v).symm, ?_⟩
    let g : Circle × ℝ → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ))) := o.toFun
    have h0 : halfTurn (Circle.exp 0, 0) = (Circle.exp 0, 0) := by simp [halfTurn]
    refine Eq.trans ((Orientation.PreservesAt.reindex_map_eq_self_iff _ rfl
      (g (Circle.exp 0, 0))).2 ?_) (congrArg g h0.symm)
    have h : (LinearEquiv.neg ℝ (M := EuclideanSpace ℝ (Fin 1) × ℝ) :
        (EuclideanSpace ℝ (Fin 1) × ℝ) →ₗ[ℝ] _) = (-1 : ℝ) • LinearMap.id := by
      ext x <;> simp
    rw [h, LinearMap.det_smul, LinearMap.det_id]
    simp
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx

open Published2.Graph Published2.FatGraph Realization unitInterval

/-- The annulus is the surface of a loop, which the half turn reverses. -/
theorem exists_annulus : ∃ e : Thickening sphereLoop ≃ₜ Circle × ℝ,
    ∀ p, e (spine sphereLoop (reverseLoop.realize p)) = halfTurn (e (spine sphereLoop p)) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_sphereLoop
  let k : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  refine ⟨h.trans (k.prodCongr (.refl ℝ)), fun p => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t, edgePoint sphereLoop.toLinkGraph true t = p := by
    rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨b | b, t, rfl⟩
    · exact ⟨0, edgePoint_zero true⟩
    · exact ⟨_, edgePoint_reverse false t⟩
    · exact ⟨t, rfl⟩
  have h1 : reverseLoop.realize (edgePoint _ true t) = edgePoint _ true (σ t) := by
    refine Eq.trans ?_ (edgePoint_reverse false t).symm
    refine Eq.trans ?_ (motion_add (reverseLoop.isEdgePath_onEdge true) (i := 0) one_pos t)
    exact congrArg (motion _ _ _) (by simp [reverseLoop])
  have h2 : ((σ t : ℝ) : AddCircle (1 : ℝ)) = -((t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [coe_symm_eq, AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  rw [h1]
  refine Prod.ext ?_ ?_
  · change k (h _).1 = (k (h _).1)⁻¹
    rw [hh, hh, h2, AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_neg]
  · change (h _).2 = -(h _).2
    rw [hh, hh, neg_zero]

/-- The place at the time `t` of the map that runs along a loop, back, and along it again. -/
private noncomputable def spur (t : ℝ) : ℝ := max (min (3 * t) (2 - 3 * t)) (3 * t - 2)

private theorem realize_spurLoop (e : Bool) (t u : I) (hu : (u : ℝ) = spur t) :
    spurLoop.realize (edgePoint _ e t) = edgePoint _ e u := by
  have h (i : ℕ) (hi : i < 3) (s : I) (hs : (t : ℝ) = (i + s) / 3) :
      spurLoop.realize (edgePoint _ e t) = edgePoint sphereLoop.toLinkGraph [e, !e, e][i] s := by
    refine Eq.trans ?_ (motion_add (spurLoop.isEdgePath_onEdge e) hi s)
    exact congrArg (motion _ _ _) (by rw [hs]; exact mul_div_cancel₀ _ three_ne_zero)
  rw [spur] at hu
  by_cases h1 : (t : ℝ) ≤ 1 / 3
  · rw [min_eq_left (by linarith), max_eq_left (by linarith [t.2.1])] at hu
    exact h 0 (by simp) u (by simp [hu])
  · by_cases h2 : (t : ℝ) ≤ 2 / 3
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hu
      refine (h 1 (by simp) (σ u) (by simp [hu]; ring)).trans ?_
      cases e
      · exact edgePoint_reverse false u
      · exact edgePoint_reverse true u
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)] at hu
      exact h 2 (by simp) u (by simp [hu])

private theorem spur_mem (t : I) : spur t ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨t, h0, h1⟩ := t
  simp only [spur]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

private theorem spur_symm (t : I) : spur (1 - t) = 1 - spur t := by
  obtain ⟨t, h0, h1⟩ := t
  simp only [spur, max_def, min_def]
  split_ifs <;> linarith

/-- The map that runs along a loop, back, and along it again is homotopic to the identity. -/
theorem homotopic_spurLoop : spurLoop.realize.Homotopic (.id _) := by
  let F (t s : I) : I := ⟨(1 - s) * spur t + s * t,
    (convex_Icc (0 : ℝ) 1) (spur_mem t) t.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
  have hF : Continuous fun p : I × I => F p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    unfold spur
    fun_prop
  let H : C(Realization sphereLoop.toLinkGraph, C(I, Realization sphereLoop.toLinkGraph)) :=
    Realization.lift (fun v => .const _ (vertex _ v))
      (fun e => ContinuousMap.curry
        ⟨fun p => edgePoint _ e (F p.1 p.2), (continuous_edgePoint e).comp hF⟩)
      (fun e => by
        ext1 s
        refine (congrArg (edgePoint _ e) (Subtype.ext ?_)).trans (edgePoint_zero e)
        simp [F, spur])
      (fun e t => by
        ext1 s
        refine Eq.trans (congrArg (edgePoint _ _) (Subtype.ext ?_)) (edgePoint_reverse e _)
        simp [F, spur_symm]
        ring)
      fun e => ContinuousMap.continuous _
  refine ⟨⟨H.uncurry.comp .prodSwap, fun p => ?_, fun p => ?_⟩⟩
  · rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · rfl
    · exact (realize_spurLoop e t _ (by simp [F])).symm
  · rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · rfl
    · exact congrArg (edgePoint _ e) (Subtype.ext (by simp [F]))

end Published2.GraphMap

/-
The deformations of a joined curve that a torus moves, as the fibres of a bundle.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.CoverNodes
import Canon.Lemmas.GromovWitten.FixedMaps.DefFibre

/-!
# The moving deformations of a joined curve

A torus turns the spheres of a curve that is put together along a graph, and so it acts on the
infinitesimal deformations of this curve.  Those that it moves smooth the nodes at which edges end.
Such a node is smoothed in the tensor product of the tangent lines at its branches, so the moving
deformations form the fibre of `defBundle`.

## Main definitions

* `GromovWitten.CurveGraph.IsJoined.defCoordinates`: the coordinates of a deformation at the nodes.
* `GromovWitten.CurveGraph.IsJoined.defEquiv`: the moving deformations as a fibre.

## Main result

* `GromovWitten.CurveGraph.IsJoined.defEquiv_deformationAction`: the action of the torus.
-/

open Canon.Models.RiemannSphereOnePoint Function GromovWitten.FixedMaps RiemannSurface Set
  StableMappingClass.Moduli
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint TensorProduct

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph.IsJoined

variable {V E : Type} [DecidableEq V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {i : ∀ v, (C v).carrier → D.carrier} {j : E → OnePoint ℂ → D.carrier}
  (hD : Γ.IsJoined C D i j)

/-- The tangent vector of the curve of a vertex at the end of an edge there.  A deformation smooths
this node by the tensor product of this vector with the tangent vector `1` of the sphere. -/
def endVector (s : Γ.CurveEnd) : Deformations D →ₗ[ℂ] ℂ :=
  (curveDeriv (i _) ((C _).mark (endMark s)) 1 * curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹ •
    smoothingCoordinate (hD.coverNode (.inl s))

/-- The coordinate of the tensor product of tangent vectors by which a deformation smooths the node
of two edges. -/
def pointCoordinate (v : Γ.DoublePoint) : Deformations D →ₗ[ℂ] ℂ :=
  (∏ s ∈ Γ.edgeEnds v.1, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹ •
    smoothingCoordinate (hD.coverNode (.inr v))

variable [Fintype V] {c : E → ℂ}

variable (c) in
/-- The **coordinates of the moving deformations** of a joined curve. -/
def defCoordinates : Deformations D →ₗ[ℂ] (Γ.defBundle c).fibre C :=
  LinearMap.pi fun
    | ⟨false, s, _⟩ => hD.endVector s
    | ⟨true, v, _⟩ => LinearMap.pi fun _ : Unit => hD.pointCoordinate v

variable {ζ : atlas ℂ D.carrier → ℂ → ℂ} (hr : IsRotation D.specialSet j c ζ)

/-- **The torus acts on the coordinates by their weights.** -/
theorem defCoordinates_deformationAction (x : Deformations D) :
    hD.defCoordinates c (deformationAction ⟨ζ, hr.mem⟩ x) =
      (Γ.defBundle c).torusAction C (hD.defCoordinates c x) := by
  have h (y : Γ.CurveEnd ⊕ Γ.DoublePoint) :
      smoothingCoordinate (hD.coverNode y) (deformationAction ⟨ζ, hr.mem⟩ x) =
        Γ.nodeWeight c y * smoothingCoordinate (hD.coverNode y) x := by
    rw [← hD.zeroWeight_coverNode hr]
    exact map_smul (LinearMap.mul' ℂ ℂ) _ (x.2 (hD.coverNode y))
  funext y
  obtain ⟨b, y⟩ := y
  cases b with
  | false =>
    obtain ⟨s, -⟩ := y
    exact (congrArg (_ * ·) (h (.inl s))).trans (mul_left_comm _ _ _)
  | true =>
    obtain ⟨v, -⟩ := y
    exact funext fun _ => (congrArg (_ * ·) (h (.inr v))).trans (mul_left_comm _ _ _)

/-- **The coordinates determine a moving deformation and are arbitrary.** -/
theorem bijective_defCoordinates (hc : ∀ x, Γ.nodeWeight c x ≠ 0) :
    Bijective ((hD.defCoordinates c).domRestrict
      (LinearMap.range (deformationAction ⟨ζ, hr.mem⟩))) := by
  have h1 (s : Γ.CurveEnd) : (curveDeriv (i _) ((C _).mark (endMark s)) 1 *
      curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero
      (curveDeriv_ne_zero (hD.curve _ s.2).1 (hD.curve _ s.2).2.injective _)
      (curveDeriv_ne_zero (hD.cover _).1 (hD.cover _).2.injective _))
  have h2 (v : Γ.DoublePoint) :
      (∏ s ∈ Γ.edgeEnds v.1, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ =>
      curveDeriv_ne_zero (hD.cover _).1 (hD.cover _).2.injective _)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    obtain ⟨h3, h4⟩ := hr.mem_range_deformationAction.1 x.2
    refine Prod.ext h3 (funext fun l => ?_)
    by_cases hl : ∃ y, hD.coverNode y = l
    · obtain ⟨y | y, rfl⟩ := hl
      · exact smoothingCoordinate_eq_zero.1
          ((mul_eq_zero.1 (congrFun hx ⟨false, y, ()⟩)).resolve_left (h1 y))
      · exact smoothingCoordinate_eq_zero.1
          ((mul_eq_zero.1 (congrFun (congrFun hx ⟨true, y, ()⟩) ())).resolve_left (h2 y))
    · exact h4 l (hD.zeroWeight_of_ne_coverNode hr (not_exists.1 hl))
  · intro b
    let a : Γ.CurveEnd ⊕ Γ.DoublePoint → ℂ := Sum.elim
      (fun s => (curveDeriv (i _) ((C _).mark (endMark s)) 1 *
        curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹⁻¹ * (show ℂ from b ⟨false, s, ()⟩))
      fun v => (∏ s ∈ Γ.edgeEnds v.1, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹⁻¹ *
        b ⟨true, v, ()⟩ ()
    let x : Deformations D := (0, fun l => extend hD.coverNode a 0 l • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    have hx (y) : smoothingCoordinate (hD.coverNode y) x = a y := by
      change LinearMap.mul' ℂ ℂ
        (extend hD.coverNode a 0 (hD.coverNode y) • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
      rw [hD.injective_coverNode.extend_apply, map_smul, LinearMap.mul'_apply, mul_one, smul_eq_mul,
        mul_one]
    refine ⟨⟨x, hr.mem_range_deformationAction.2 ⟨rfl, fun l hl => ?_⟩⟩, ?_⟩
    · change extend hD.coverNode a 0 l • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0
      rw [extend_apply' _ _ _ fun ⟨y, hy⟩ => hc y (by
        rw [← hD.zeroWeight_coverNode hr, hy, hl]), Pi.zero_apply, zero_smul]
    · funext y
      obtain ⟨s, y⟩ := y
      cases s with
      | false =>
        obtain ⟨y, -⟩ := y
        exact (congrArg (_ * ·) (hx (.inl y))).trans (mul_inv_cancel_left₀ (h1 y) _)
      | true =>
        obtain ⟨y, -⟩ := y
        exact funext fun _ =>
          (congrArg (_ * ·) (hx (.inr y))).trans (mul_inv_cancel_left₀ (h2 y) _)

/-- **The deformations of a joined curve that the torus moves**, as the fibre of `defBundle`. -/
def defEquiv (hc : ∀ x, Γ.nodeWeight c x ≠ 0) :
    LinearMap.range (deformationAction ⟨ζ, hr.mem⟩) ≃ₗ[ℂ] (Γ.defBundle c).fibre C :=
  .ofBijective _ (hD.bijective_defCoordinates hr hc)

/-- The torus acts on the moving deformations as on the fibre. -/
theorem defEquiv_deformationAction (hc : ∀ x, Γ.nodeWeight c x ≠ 0)
    (x : LinearMap.range (deformationAction ⟨ζ, hr.mem⟩)) :
    hD.defEquiv hr hc ⟨deformationAction ⟨ζ, hr.mem⟩ x, LinearMap.mem_range_self _ _⟩ =
      (Γ.defBundle c).torusAction C (hD.defEquiv hr hc x) :=
  hD.defCoordinates_deformationAction hr x

end GromovWitten.CurveGraph.IsJoined

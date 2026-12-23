/-
The representations of a torus on the deformations of joined curves.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DefCoordinates
import Canon.Lemmas.GromovWitten.CurveGraph.TorusField

/-!
# The torus on the deformations of a joined curve

The curves that are put together along a graph are made of the stable curves at its vertices.  The
infinitesimal deformations of such a curve that a torus moves form a bundle over the product of the
moduli spaces of these stable curves.

## Main definition

* `GromovWitten.CurveGraph.movingDeformations`: the deformations that the torus moves.

## Main results

* `GromovWitten.CurveGraph.JoinedCurve.Iso.defCoordinates_map`: isomorphisms and coordinates.
* `GromovWitten.CurveGraph.hasBundle_movingDeformations`: the bundle of the moving deformations.
-/

open Canon.Models.RiemannSphereOnePoint Filter GromovWitten.FixedMaps RiemannSurface
  StableMappingClass.Moduli Topology
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] [Fintype E] {n : ℕ} {Γ : CurveGraph V E n}

namespace JoinedCurve

variable {A A' : JoinedCurve Γ}

/-- **Isomorphisms of joined curves** act on the coordinates of the deformations as on the fibres of
`defBundle`. -/
theorem Iso.defCoordinates_map [Fintype V] [Nonempty A.domain.carrier] (I : A.Iso A') (c : E → ℂ)
    (x : Deformations A.domain) :
    A'.isJoined.defCoordinates c (I.isPart.pushDeformations x) =
      (Γ.defBundle c).map I.part I.isNodalIso (A.isJoined.defCoordinates c x) := by
  classical
  have hA := A.isJoined
  have hA' := A'.isJoined
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) I.domain.toEquiv := I.domain.mdifferentiable_toFun
  have hj' (s : E × Bool) : curveDeriv (A'.cover s.1) (endPoint s.2) 1 =
      curveDeriv I.domain.toEquiv (A.cover s.1 (endPoint s.2)) 1 *
        curveDeriv (A.cover s.1) (endPoint s.2) 1 := by
    rw [← funext (I.domain_cover s.1)]
    exact curveDeriv_comp_one (hd _) ((hA.cover _).1 _)
  have hi' {v : V} (hv : ¬ Γ.IsPoint v) (z : (A.part v).carrier) :
      curveDeriv (A'.curve v) ((I.part v).toEquiv z) 1 * curveDeriv (I.part v).toEquiv z 1 =
        curveDeriv I.domain.toEquiv (A.curve v z) 1 * curveDeriv (A.curve v) z 1 := by
    have hφ' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (I.part v).toEquiv := (I.part v).mdifferentiable_toFun
    rw [← curveDeriv_comp_one ((hA'.curve v hv).1 _) (hφ' _),
      ← curveDeriv_comp_one (hd _) ((hA.curve v hv).1 _)]
    exact congrArg (curveDeriv · z 1) (funext (I.domain_curve v hv)).symm
  have h0 (s : E × Bool) : curveDeriv (A'.cover s.1) (endPoint s.2) 1 ≠ 0 :=
    curveDeriv_ne_zero (hA'.cover _).1 (hA'.cover _).2.injective _
  have hk {k k'} {p q : A.domain.carrier}
      (h : s((A.domain.node k).1, (A.domain.node k).2) = s(p, q))
      (h' : s((A'.domain.node k').1, (A'.domain.node k').2) =
        s(I.domain.toEquiv p, I.domain.toEquiv q)) :
      smoothingCoordinate k' (I.isPart.pushDeformations x) = curveDeriv I.domain.toEquiv p 1 *
        curveDeriv I.domain.toEquiv q 1 * smoothingCoordinate k x := by
    rw [I.isPart.smoothingCoordinate_pushDeformations _ (k := k)
      (by rw [MapsNode, h, h', Sym2.map_mk])]
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, congrArg (· * _) (mul_comm _ _)]
  funext y
  obtain ⟨s, y⟩ := y
  cases s with
  | false =>
    obtain ⟨y, -⟩ := y
    have h := hk (hA.coverNode_inl y) (k' := hA'.coverNode (.inl y)) (by
      rw [hA'.coverNode_inl y, I.domain_curve _ y.2, I.domain_cover, (I.isNodalIso _).2])
    have h1 := hi' y.2 ((A.part _).mark (endMark y))
    rw [← (I.isNodalIso _).2] at h1
    have h2 := curveDeriv_ne_zero (hA.curve _ y.2).1 (hA.curve _ y.2).2.injective
      ((A.part _).mark (endMark y))
    have h3 := curveDeriv_ne_zero (hA'.curve _ y.2).1 (hA'.curve _ y.2).2.injective
      ((A'.part _).mark (endMark y))
    have h4 := h0 y.1
    rw [hj'] at h4
    have h5 := (curveDeriv (I.part _).toEquiv ((A.part _).mark (endMark y))).map_smul
      ((curveDeriv (A.curve _) ((A.part _).mark (endMark y)) 1 *
          curveDeriv (A.cover y.1.1) (endPoint y.1.2) 1)⁻¹ *
            smoothingCoordinate (hA.coverNode (.inl y)) x) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h5
    refine Eq.trans ?_ h5.symm
    change (curveDeriv (A'.curve _) ((A'.part _).mark (endMark y)) 1 *
        curveDeriv (A'.cover y.1.1) (endPoint y.1.2) 1)⁻¹ * smoothingCoordinate _ _ = _
    rw [h, hj', smul_eq_mul]
    have h6 := left_ne_zero_of_mul h4
    have h7 := right_ne_zero_of_mul h4
    field_simp
    linear_combination -smoothingCoordinate (hA.coverNode (.inl y)) x * h1
  | true =>
    obtain ⟨y, -⟩ := y
    obtain ⟨s, s', hs, hv, hn⟩ := hA.coverNode_inr y
    obtain ⟨r, r', hr, hv', hn'⟩ := hA'.coverNode_inr y
    have h := hk hn (k' := hA'.coverNode (.inr y)) (by
      rw [hn', I.domain_cover, I.domain_cover]
      have hp : ({r, r'} : Set (E × Bool)) = {s, s'} := by
        rw [← Finset.coe_pair, ← hv', hv, Finset.coe_pair]
      rcases Set.pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap])
    refine funext fun _ => ?_
    change (∏ s ∈ Γ.edgeEnds y.1, curveDeriv (A'.cover s.1) (endPoint s.2) 1)⁻¹ *
        smoothingCoordinate _ _ =
      (∏ s ∈ Γ.edgeEnds y.1, curveDeriv (A.cover s.1) (endPoint s.2) 1)⁻¹ *
        smoothingCoordinate _ x
    have h1 := h0 s
    have h2 := h0 s'
    rw [h, hv, Finset.prod_pair hs, Finset.prod_pair hs]
    rw [hj'] at h1 h2 ⊢
    rw [hj']
    have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    have h5 := left_ne_zero_of_mul h2
    have h6 := right_ne_zero_of_mul h2
    field_simp

open Classical in
/-- The **image of a deformation** of a joined curve under an isomorphism.  The empty curve has no
deformations. -/
def Iso.pushDeformations (I : A.Iso A') : Deformations A.domain →ₗ[ℂ] Deformations A'.domain :=
  if _ : Nonempty A.domain.carrier then I.isPart.pushDeformations else 0

omit [Fintype E] in
theorem Iso.pushDeformations_eq [Nonempty A.domain.carrier] (I : A.Iso A') :
    I.pushDeformations = I.isPart.pushDeformations :=
  dif_pos _

/-- **The torus acts naturally** on the deformations. -/
theorem Iso.pushDeformations_deformationAction (hΓ : Γ.IsConnected) (c : E → ℂ) (I : A.Iso A')
    (x : Deformations A.domain) :
    I.pushDeformations (deformationAction ⟨A.torusField c, (A.isRotation hΓ c).mem⟩ x) =
      deformationAction ⟨A'.torusField c, (A'.isRotation hΓ c).mem⟩ (I.pushDeformations x) := by
  by_cases h : Nonempty A.domain.carrier
  · rw [I.pushDeformations_eq]
    exact I.isPart.pushDeformations_deformationAction (I.fieldValue_torusField hΓ c) x
  · rw [Iso.pushDeformations, dif_neg h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end JoinedCurve

/-- The **infinitesimal deformations of the joined curves that the torus moves**.  They smooth the
nodes at which edges end: a node of an edge with a curve by the tensor product of a tangent vector
of the curve with that of the sphere given by its coordinate.  The deformations converge if these
tangent vectors do so, and the coordinates at the nodes of two edges. -/
def movingDeformations (hΓ : Γ.IsConnected) (c : E → ℂ) : Γ.joinedCurves.Representation where
  space := fun A : JoinedCurve Γ =>
    LinearMap.range (deformationAction ⟨A.torusField c, (A.isRotation hΓ c).mem⟩)
  action := fun A : JoinedCurve Γ =>
    (deformationAction ⟨A.torusField c, (A.isRotation hΓ c).mem⟩).rangeRestrict ∘ₗ
      Submodule.subtype _
  map := fun {A A' : JoinedCurve Γ} (I : A.Iso A') => I.pushDeformations.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (I.pushDeformations_deformationAction hΓ c x).symm⟩)
  map_action := fun {A A' : JoinedCurve Γ} (I : A.Iso A') x =>
    Subtype.ext (I.pushDeformations_deformationAction hΓ c x.1)
  TendsTo := fun {A : JoinedCurve Γ} {D : ℕ → JoinedCurve Γ} h x x₀ =>
    (∀ s : Γ.CurveEnd, (tangentBundle (endMark s)).TendsToVector (h _)
      (fun k => (D k).isJoined.endVector s (x k).1) (A.isJoined.endVector s x₀.1)) ∧
    ∀ v, Tendsto (fun k => (D k).isJoined.pointCoordinate v (x k).1) atTop
      (𝓝 (A.isJoined.pointCoordinate v x₀.1))

/-- **The deformations of the joined curves that the torus moves** form the bundle `defBundle`. -/
theorem hasBundle_movingDeformations [Fintype V] (hΓ : Γ.IsConnected) {c : E → ℂ}
    (hc : ∀ x, Γ.nodeWeight c x ≠ 0) :
    (movingDeformations hΓ c).HasBundle (Γ.defBundle c) := by
  refine ⟨fun A : JoinedCurve Γ => A.isJoined.defEquiv (A.isRotation hΓ c) hc,
    fun (A : JoinedCurve Γ) x => A.isJoined.defEquiv_deformationAction (A.isRotation hΓ c) hc x,
    fun {A A' : JoinedCurve Γ} (I : A.Iso A') x => ?_,
    fun {A : JoinedCurve Γ} {D : ℕ → JoinedCurve Γ} {h} H x x₀ => ⟨fun hx i => ?_,
      fun hx => ⟨fun s => hx ⟨false, s, ()⟩, fun v => ?_⟩⟩⟩
  · by_cases h : Nonempty A.domain.carrier
    · refine Eq.trans ?_ (I.defCoordinates_map c x.1)
      rw [← I.pushDeformations_eq]
      rfl
    · refine funext fun y => (h ?_).elim
      obtain ⟨b, y⟩ := y
      cases b with
      | false => exact ⟨A.cover y.1.1.1 ∞⟩
      | true =>
        obtain ⟨s, -⟩ := Finset.card_pos.1 (y.1.2.2 ▸ two_pos)
        exact ⟨A.cover s.1 ∞⟩
  · obtain ⟨b, i⟩ := i
    cases b with
    | false => exact hx.1 i.1
    | true =>
      exact (CurveBundle.tendsToVector_trivial_iff (H i.1.1)).2
        (tendsto_pi_nhds.2 fun _ => hx.2 i.1)
  · exact tendsto_pi_nhds.1 ((CurveBundle.tendsToVector_trivial_iff (H v.1)).1
      (hx ⟨true, v, ()⟩)) ()

end GromovWitten.CurveGraph

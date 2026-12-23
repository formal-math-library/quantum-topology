/-
The deformations and obstructions of a fixed map to a toric threefold that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.FixedPart
import Canon.Lemmas.GromovWitten.FixedMaps.StableField
import Canon.Lemmas.GromovWitten.ToricMaps.FixedForms
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedField
import Canon.Lemmas.GromovWitten.ToricMaps.MapGraphValue
import Canon.Lemmas.GromovWitten.ToricMaps.TangentFormSpace

/-!
# The virtual tangent space of a fixed map in weight zero

Let `f : C → X` be a stable map to a toric threefold that the torus fixes.  The tangent space `T¹`
and the obstruction space `T²` of the space of stable maps at `f` are given by the exact sequence
`0 → Aut C → H⁰(C, f^*TX) → T¹ → Def C → H¹(C, f^*TX) → T² → 0`.

For generic parameters the map of `Aut C` is bijective in weight `0`, and `H¹(C, f^*TX)` has no part
of weight `0`.  So the torus fixes no obstruction, and the tangent vectors that it fixes are the
deformations of the curves at the vertices of the graph of `f`.  These are the tangent vectors of
the space of fixed maps.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.virtualTangent_weight_zero`
-/

open Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
open GromovWitten.FixedMaps
open scoped Manifold OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten

/-- **Stable parts of a curve have no infinitesimal automorphisms.** -/
theorem FixedMaps.IsPart.apply_eq_zero_of_mem_range {g m n : ℕ} {C : StableNodalCurve g m}
    {D : NodalCurve n} {i : C.carrier → D.carrier} (hi : IsPart (toNodalCurve C) D i)
    {v : atlas ℂ D.carrier → ℂ → ℂ} (hv : v ∈ vectorFieldsVanishing D.specialSet)
    (E : atlas ℂ D.carrier) {z : ℂ} (hz : E.1.symm z ∈ range i) : v E z = 0 := by
  by_cases hzE : z ∈ E.1.target
  · obtain ⟨x, hx⟩ := hz
    have : Nonempty C.carrier := ⟨x⟩
    have := C.compactSpace
    set F := hi.isOpenEmbedding.toOpenPartialHomeomorph i
    have hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F F.source := hi.mdifferentiable.mdifferentiableOn
    have h1 : tensorMap (-1) F.symm v ∈ vectorFieldsVanishing (toNodalCurve C).specialSet := by
      refine ⟨tensorMap_mem_vectorFields hF isClosed_univ
        (fun _ _ _ => differentiableAt_of_mem_vectorFields hv.1)
        fun x _ => isTensorAt_of_mem_vectorFields hv.1 x, fun x hx => ?_⟩
      refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left (hv.2 _ ?_) _
      rw [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      exact (hi.mem_specialSet_iff x).2 hx
    have h2 : tensorMap (-1) F.symm v = 0 := funext₂ fun e w => by
      have h3 := three_le_genus_add_ncard C (e.1.symm w)
      rw [union_comm, ← range_branch_eq] at h3
      exact apply_eq_zero_of_mem_connectedComponent (toNodalCurve C).finite_specialSet h1
        (x := e.1.symm w) h3 e mem_connectedComponent
    rw [← tensorMap_symm_tensorMap (E := F.symm) (mdifferentiableOn_symm_of_holomorphic hF) hF hzE
      (by simp [F, ← hx]) (isTensorAt_of_mem_vectorFields hv.1 _), h2]
    exact indicator_apply_eq_zero.2 fun _ => zero_mul _
  · exact (hv.1 E E).2.1 hzE

namespace ToricTriangulation.MapGraph

open CurveGraph

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} {L : X.MapGraph V E n}
  {u : Fin 3 → ℂ}

variable (L) in
/-- The **differential** of the map `f` of a joined curve `C` to `X`, from the infinitesimal
automorphisms of `C` to the sections of `f^*TX`. -/
def differential (A : JoinedCurve L.toCurveGraph) :
    vectorFieldsVanishing A.domain.specialSet →ₗ[ℂ] tangentSections A.domain.node (L.toMap A) :=
  mapDifferential (L.mdifferentiable_toMap A) fun y hy => .inl (by
    rwa [NodalCurve.mem_branchSet_iff_exists_pair, ← mem_branches_iff])

/-- For generic parameters the torus moves the smoothings of the nodes on the spheres. -/
theorem nodeWeight_speed_ne_zero [Fintype E] (hu : X.IsGeneric u) (x : L.CurveEnd ⊕ L.DoublePoint) :
    L.nodeWeight (L.speed u) x ≠ 0 := by
  obtain s | v := x
  exacts [endWeight_speed_ne_zero hu s.1, sum_endWeight_ne_zero hu v.2.2]

/-- **The virtual tangent space at a fixed map** `f : C → X` in weight `0`, for generic parameters:
the differential of `f` is bijective from the part of `Aut C` to that of `H⁰(C, f^*TX)`, the part of
`Def C` is the sum of the deformations of the curves at the vertices, and that of `H¹(C, f^*TX)` is
zero. -/
theorem virtualTangent_weight_zero [Fintype V] [Fintype E] (hL : L.IsConnected)
    (A : JoinedCurve L.toCurveGraph) (hu : X.IsGeneric u) :
    BijOn (L.differential A)
      (LinearMap.ker (fieldAction ⟨A.torusField (L.speed u), (A.isRotation hL _).mem⟩))
      (LinearMap.ker (tangentSectionAction (L.mdifferentiable_toMap A)
        (isTorusField_toMap A hL u))) ∧
    BijOn (IsPart.gluedDeformations fun v : {v // ¬ L.IsPoint v} => A.isJoined.isPart hL v.2) univ
      (LinearMap.ker (deformationAction ⟨A.torusField (L.speed u), (A.isRotation hL _).mem⟩)) ∧
    LinearMap.ker (tangentObstructionAction (L.mdifferentiable_toMap A) (L.toMap_node A)
      (isTorusField_toMap A hL u)) = ⊥ := by
  have hr := A.isRotation hL (L.speed u)
  have hd (k : E) : L.degree k ≠ 0 := (L.degree_pos k).ne'
  have hS : branches A.domain.node ⊆ A.domain.specialSet := fun y hy => .inl (by
    rwa [NodalCurve.mem_branchSet_iff_exists_pair, ← mem_branches_iff])
  refine ⟨?_, ?_, ?_⟩
  · refine bijOn_mapDifferential _ hS _ (e := L.side) hr hu hd (toMap_cover A)
      fun v hv E' z hz => ?_
    obtain ⟨⟨v', x⟩ | ⟨k, x⟩, hx⟩ := A.isJoined.bijective.2 (E'.1.symm z)
    exacts [(A.isJoined.isPart hL v'.2).apply_eq_zero_of_mem_range hv E' ⟨x, hx⟩,
      (hz k ⟨x, hx⟩).elim]
  · let F := A.isJoined.fixedEquiv hr hL (nodeWeight_speed_ne_zero hu)
    exact ⟨fun x _ => (F x).2, fun x _ y _ h => F.injective (Subtype.ext h), fun y hy =>
      ⟨F.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (F.apply_symm_apply ⟨y, hy⟩)⟩⟩
  · have := finite_tangentForms (node := A.domain.node) (L.mdifferentiable_toMap A)
    exact ker_tangentObstructionAction _ _ _ hS (e := L.side) hr hu hd (toMap_cover A)

end ToricTriangulation.MapGraph

end GromovWitten

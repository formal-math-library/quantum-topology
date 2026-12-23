/-
The representations of a torus on the deformations of the domains of fixed stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DefFibre
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations
import Canon.Lemmas.GromovWitten.VirtualClass.PolarVectorLimit

/-!
# The torus on the deformations of the domain of a fixed map

## Main definition

* `GromovWitten.FixedMaps.NaturalRepresentation.movingDeformations`: the infinitesimal deformations
  that the torus moves.

## Main results

* `GromovWitten.FixedMaps.tendsTo_movingDeformations_iff`: their convergence.
* `GromovWitten.FixedMaps.hasFibres_defBundle`: their bundle.
-/

open Filter Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) {t : ℂ}

/-- The **infinitesimal deformations of the domains that the torus moves**.  They smooth the nodes
at which covers end: a node of a cover with a curve by the tensor product of a tangent vector of the
curve with that of the cover given by its coordinate.  The deformations converge if these tangent
vectors do so, and the coordinates at the nodes of two covers. -/
def NaturalRepresentation.movingDeformations (t : ℂ) : NaturalRepresentation Γ m where
  space A := LinearMap.range (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩)
  action A := (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩).rangeRestrict ∘ₗ
    Submodule.subtype _
  map {A A'} I := I.isIso.pushDeformations.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (I.isIso.pushDeformations_deformationAction (I.fieldValue_torusField t) x).symm⟩)
  map_action I x :=
    Subtype.ext (I.isIso.pushDeformations_deformationAction (I.fieldValue_torusField t) x.1)
  TendsTo {A D} h x x₀ :=
    (∀ s : CurveEnd Γ m, (tangentBundle (endMark s)).TendsToVector (h _)
      (fun k => (D k).isAssembly.endVector s (x k).1) (A.isAssembly.endVector s x₀.1)) ∧
    ∀ v, Tendsto (fun k => (D k).isAssembly.pointCoordinate v (x k).1) atTop
      (𝓝 (A.isAssembly.pointCoordinate v x₀.1))

variable {Γ m} in
/-- Deformations that the torus moves converge when their vectors in `defBundle` do. -/
theorem tendsTo_movingDeformations_iff (ht : t ≠ 0) {A : AssembledMap Γ m}
    {D : ℕ → AssembledMap Γ m} {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (H : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (h v)) (x x₀) :
    (NaturalRepresentation.movingDeformations Γ m t).TendsTo h x x₀ ↔
      (defBundle Γ m t).TendsToVector h
        (fun k => (D k).isAssembly.defEquiv ((D k).isRotation t) ht (x k))
        (A.isAssembly.defEquiv (A.isRotation t) ht x₀) := by
  refine ⟨fun hx i => ?_, fun hx => ⟨fun s => hx ⟨false, s, ()⟩, fun v => ?_⟩⟩
  · obtain ⟨b, i⟩ := i
    cases b with
    | false => exact hx.1 i.1
    | true =>
      exact (CurveBundle.tendsToVector_trivial_iff (H i.1.1)).2
        (tendsto_pi_nhds.2 fun _ => hx.2 i.1)
  · exact tendsto_pi_nhds.1 ((CurveBundle.tendsToVector_trivial_iff (H v.1)).1
      (hx ⟨true, v, ()⟩)) ()

/-- **The deformations of the domains that the torus moves** form the bundle `defBundle`. -/
theorem hasFibres_defBundle (ht : t ≠ 0) :
    (defBundle Γ m t).HasFibres (.movingDeformations Γ m t) :=
  ⟨fun A => A.isAssembly.defEquiv (A.isRotation t) ht,
    fun A x => A.isAssembly.defEquiv_deformationAction (A.isRotation t) ht x,
    fun {A A'} I _ => A.isAssembly.defEquiv_map A'.isAssembly ht (A.isRotation t) (A'.isRotation t)
      I.isIso I.isNodalIso I.domain_curve I.domain_cover rfl, tendsTo_movingDeformations_iff ht⟩

end GromovWitten.FixedMaps

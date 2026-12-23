/-
The sections of the tangent bundle along the covers of a fixed map, and their values at the ends.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.NormalClass
import Canon.Lemmas.GromovWitten.ToricSpace.TorusField

/-!
# Values of sections at the ends of covers

A stable map to a toric threefold that the torus fixes has a graph.  The curve of a vertex is mapped
to a fixed point, and the sphere of an edge covers an invariant curve.  So a section of the pulled
back tangent bundle is given by a vector for every vertex and a section on every sphere, which agree
at the ends of the edges.  Here we study the difference of the two at the ends.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.coverSections`: the sections on the sphere of an edge.
* `GromovWitten.ToricTriangulation.MapGraph.endDifference`: the difference at the ends.
* `GromovWitten.ToricTriangulation.MapGraph.partAction`, `MapGraph.endAction`: the torus.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.isTorusField_coverMap`: the torus turns the spheres.
* `GromovWitten.ToricTriangulation.MapGraph.endDifference_partAction`: the difference respects the
  torus.
-/

open Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace RiemannSurface

/-- The identity carries a vector field to itself. -/
theorem tensorMap_id {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] {v : atlas ℂ X → ℂ → ℂ} (hv : v ∈ vectorFields X) :
    tensorMap (-1) (IsOpenEmbedding.id.toOpenPartialHomeomorph (id : X → X)).symm v = v := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · refine (indicator_of_mem (s := e.1.target ∩ _) ⟨hz, by simp⟩ _).trans ((tensorAlong_eq (e := e)
      (isTensorAt_of_mem_vectorFields hv _) (mdifferentiableAt_atlas_symm e.2 hz)
      (e.1.map_target hz)).trans ?_)
    have h : e.1 ∘ e.1.symm =ᶠ[𝓝 z] id := by
      filter_upwards [e.1.open_target.mem_nhds hz] with w hw using e.1.right_inv hw
    change v e (e.1 (e.1.symm z)) * deriv (e.1 ∘ e.1.symm) z ^ (-1 : ℤ) = v e z
    rw [h.deriv_eq, deriv_id, one_zpow, mul_one, e.1.right_inv hz]
  · exact (indicator_of_notMem (fun h => hz h.1) _).trans ((hv e e).2.1 hz).symm

end RiemannSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.FixedMaps

/-- A rotation of the sphere, as a rotation of the only sphere in a surface. -/
theorem isRotation_sphereField (r : ℂ) :
    IsRotation (∅ : Set (OnePoint ℂ)) (fun _ : Unit => id) (fun _ => r) (sphereField 0 r 0) where
  mem := ⟨sphereField_mem, fun _ h => h.elim⟩
  mdifferentiable _ := mdifferentiable_id
  isOpenEmbedding _ := .id
  disjoint _ _ h := (h rfl).elim
  preimage_subset _ := empty_subset _
  tensorMap_eq _ := tensorMap_id sphereField_mem
  eq_zero _ _ h := (h () ⟨_, rfl⟩).elim

/-- A rotation of the sphere is zero at its ends. -/
theorem fieldDerivative_sphereField_endPoint (r : ℂ) (s : OnePoint ℂ → ℂ) (b : Bool) :
    fieldDerivative (sphereField 0 r 0) s (endPoint b) = 0 := by
  refine mul_eq_zero_of_left ?_ _
  cases b
  exacts [fieldValue_sphereField_zero .., (fieldValue_sphereField_infty ..).trans neg_zero]

end GromovWitten.FixedMaps

namespace GromovWitten.ToricTriangulation.MapGraph

open FixedMaps

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The **sections of the pulled back tangent bundle** on the sphere of an edge. -/
abbrev coverSections (k : E) : Submodule ℂ (Fin X.numTriangles → Fin 3 → OnePoint ℂ → ℂ) :=
  tangentSections (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ) (Γ.coverMap k)

/-- The value of a section at an end of an edge, in the frame of its triangle. -/
def endValue (s : E × Bool) : Γ.coverSections s.1 →ₗ[ℂ] Fin 3 → ℂ where
  toFun w i := w.1 (Γ.place (Γ.ends s.1 s.2)) i (endPoint s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The **difference at the ends of the edges** of given sections on their spheres and given vectors
at the vertices. -/
def endDifference :
    ((V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k) →ₗ[ℂ] E × Bool → Fin 3 → ℂ where
  toFun x s := Γ.endValue s (x.2 s.1) - x.1 (Γ.ends s.1 s.2)
  map_add' x y := funext fun s => by
    rw [Prod.snd_add, Pi.add_apply, map_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c x := funext fun s => by
    rw [Prod.smul_snd, Pi.smul_apply, map_smul]
    exact (smul_sub c _ _).symm

variable {Γ}

/-- **The torus turns the sphere of an edge.** -/
theorem isTorusField_coverMap (k : E) : IsTorusField (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ)
    (Γ.coverMap k) u (sphereField 0 (Γ.speed u k) 0) :=
  .of_isRotation (isRotation_sphereField _) (by rintro _ (⟨x, -⟩ | ⟨x, -⟩) <;> exact x.elim)
    (mdifferentiable_coverMap k) (e := fun _ => Γ.side k) (d := fun _ => Γ.degree k)
    (fun _ _ => rfl) (fun _ => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'))
    fun y h => (h () ⟨y, rfl⟩).elim

variable (Γ)

/-- The torus on the sections on the sphere of an edge. -/
def coverAction (k : E) : Module.End ℂ (Γ.coverSections k) :=
  tangentSectionAction (mdifferentiable_coverMap k) (isTorusField_coverMap u k)

/-- The torus on vectors at the vertices and sections on the spheres. -/
def partAction : Module.End ℂ ((V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k) :=
  LinearMap.prodMap (.pi fun v => (X.torusField u (Γ.place v)).toLinearMap ∘ₗ .proj v)
    (.pi fun k => Γ.coverAction u k ∘ₗ .proj k)

/-- The torus on the vectors at the ends of the edges. -/
def endAction : Module.End ℂ (E × Bool → Fin 3 → ℂ) :=
  .pi fun s => (X.torusField u (Γ.place (Γ.ends s.1 s.2))).toLinearMap ∘ₗ .proj s

variable {Γ}

theorem endValue_coverAction (s : E × Bool) (w : Γ.coverSections s.1) :
    Γ.endValue s (Γ.coverAction u s.1 w) =
      X.torusField u (Γ.place (Γ.ends s.1 s.2)) (Γ.endValue s w) := by
  funext i
  have h : Γ.coverMap s.1 (endPoint s.2) ∈ (chart (Γ.place (Γ.ends s.1 s.2))).source := by
    rw [coverMap_endPoint, fixedPoint_mem_source]
  refine (tangentSectionAction_apply (mdifferentiable_coverMap s.1) (isTorusField_coverMap u s.1) w
    i h).trans ?_
  rw [fieldDerivative_sphereField_endPoint, sub_zero]
  rfl

/-- **The difference at the ends respects the torus.** -/
theorem endDifference_partAction (x : (V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k) :
    Γ.endDifference (Γ.partAction u x) = Γ.endAction u (Γ.endDifference x) := by
  funext s
  refine (congrArg (· - _) (endValue_coverAction u s (x.2 s.1))).trans ?_
  exact (map_sub (X.torusField u (Γ.place (Γ.ends s.1 s.2))) _ _).symm

end GromovWitten.ToricTriangulation.MapGraph

/-
Isomorphisms and limits of differentials on joined curves.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormCoordinates
import Canon.Lemmas.GromovWitten.ToricMaps.ObstructionRepresentation
import Canon.Lemmas.GromovWitten.VirtualClass.PoleLimit

/-!
# Isomorphisms and limits of differentials on joined curves

Let `f` be a stable map to the toric threefold `X` that is given along a graph.  The regular
differentials of its curve with values in `f^*T^*X` are given by differentials on the curves at the
vertices and on the spheres.  Here we show that this respects isomorphisms of the curves and limits.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.coverPart_pullForms`,
  `GromovWitten.ToricTriangulation.MapGraph.vertexPart_pullForms`: isomorphisms.
* `GromovWitten.ToricTriangulation.MapGraph.tendsToForm_iff`: limits.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- In a finite-dimensional space of functions all linear forms respect pointwise convergence. -/
theorem tendsto_dual_of_injective {W S α : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ι : W →ₗ[ℂ] S → ℂ} (hι : Injective ι) {l : Filter α} {x : α → W}
    {x₀ : W} (h : Tendsto (fun a => ι (x a)) l (𝓝 (ι x₀))) (φ : Module.Dual ℂ W) :
    Tendsto (fun a => φ (x a)) l (𝓝 (φ x₀)) := by
  let : TopologicalSpace W := .induced ι inferInstance
  have := topologicalAddGroup_induced ι
  have := continuousSMul_induced ι
  have := T2Space.of_injective_continuous hι continuous_induced_dom
  refine (φ.continuous_of_finiteDimensional.tendsto x₀).comp ?_
  rw [nhds_induced]
  exact tendsto_comap_iff.2 h

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph (JoinedCurve)
open FixedMaps (poleBundle poleMap_poleSum poleSum)

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n)
  {A A' : JoinedCurve L.toCurveGraph} (I : A.Iso A')

/-- The restriction to the curve of a vertex under an isomorphism. -/
theorem vertexForm_pullForms {v : V} (hv : ¬ L.IsPoint v) (l : Fin 3)
    (θ : tangentForms A'.domain.node (L.toMap A')) :
    L.vertexForm A hv l (L.pullForms I θ) =
      (poleMap (L.endMarks v) (I.part v) (I.isNodalIso v)).symm (L.vertexForm A' hv l θ) := by
  refine Subtype.ext ?_
  change pullForm (A.curve v) (pullForm I.domain.toEquiv (θ.1 (L.place v) l)) =
    pullForm (I.part v).toEquiv (pullForm (A'.curve v) (θ.1 (L.place v) l))
  rw [← pullForm_comp (i := I.domain.toEquiv) (A.isJoined.curve v hv).1
    I.domain.mdifferentiable_toFun (θ.2.1.1 _ _), ← pullForm_comp (h := (I.part v).toEquiv)
      (I.part v).mdifferentiable_toFun (A'.isJoined.curve v hv).1 (θ.2.1.1 _ _)]
  exact congrArg (pullForm · _) (funext (I.domain_curve v hv))

/-- The restriction to a sphere under an isomorphism. -/
theorem coverForm_pullForms [Finite E] (k : E) (θ : tangentForms A'.domain.node (L.toMap A')) :
    L.coverForm A k (L.pullForms I θ) = L.coverForm A' k θ := by
  refine Subtype.ext (funext₂ fun σ l => funext fun e => ?_)
  change indicator _ (pullForm (A.cover k) (pullForm I.domain.toEquiv (θ.1 σ l)) e) = indicator _ _
  have h : I.domain.toEquiv ∘ A.cover k = A'.cover k := funext (I.domain_cover k)
  rw [← pullForm_comp (i := I.domain.toEquiv) (A.isJoined.cover k).1
    I.domain.mdifferentiable_toFun (θ.2.1.1 _ _), h]

variable [Fintype E]

/-- **The part on the spheres** under an isomorphism. -/
theorem coverPart_pullForms (θ : tangentForms A'.domain.node (L.toMap A')) :
    L.coverPart A (L.pullForms I θ) = L.coverPart A' θ :=
  Subtype.ext (funext fun k => L.coverForm_pullForms I k θ)

/-- **The part on the curves of the vertices** under an isomorphism. -/
theorem vertexPart_pullForms (v : {v // ¬ L.IsPoint v}) (l : Fin 3)
    (θ : tangentForms A'.domain.node (L.toMap A')) :
    regularMap (I.part v) (I.isNodalIso v) (L.vertexPart A (L.pullForms I θ) v l) =
      L.vertexPart A' θ v l := by
  have h := (LinearEquiv.eq_symm_apply _).1 (L.vertexForm_pullForms I v.2 l θ)
  rw [L.vertexForm_eq_poleSum A v, L.vertexForm_eq_poleSum A' v, poleMap_poleSum] at h
  exact congrArg Prod.fst ((poleSum _ _).injective h)

/-- The coefficients of a differential on the spheres. -/
def coverCoefficients : L.coverForms →ₗ[ℂ]
    E × Fin X.numTriangles × Fin 3 × atlas ℂ (OnePoint ℂ) × ℂ → ℂ where
  toFun η s := (η.1 s.1).1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_coverCoefficients : Injective L.coverCoefficients := fun _ _ h =>
  Subtype.ext (funext fun k => Subtype.ext (funext₂ fun σ l => funext₂ fun e z =>
    congrFun h (k, σ, l, e, z)))

/-- **Limits** of differentials are limits of their parts. -/
theorem tendsToForm_iff [FiniteDimensional ℂ L.coverForms] {D : ℕ → JoinedCurve L.toCurveGraph}
    {h : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (hh : ∀ v, ¬ L.IsPoint v → IsNearLimit (A.part v) (fun k => (D k).part v) (h v))
    {θ : ∀ k, tangentForms (D k).domain.node (L.toMap (D k))}
    {θ₀ : tangentForms A.domain.node (L.toMap A)} :
    L.TendsToForm h θ θ₀ ↔
      (∀ (v : {v // ¬ L.IsPoint v}) l, (hodgeBundle _ _).TendsToVector (h v)
        (fun k => L.vertexPart (D k) (θ k) v l) (L.vertexPart A θ₀ v l)) ∧
      ∀ φ : Module.Dual ℂ L.coverForms,
        Tendsto (fun k => φ (L.coverPart (D k) (θ k))) atTop (𝓝 (φ (L.coverPart A θ₀))) := by
  have h1 : (∀ φ : Module.Dual ℂ L.coverForms,
      Tendsto (fun k => φ (L.coverPart (D k) (θ k))) atTop (𝓝 (φ (L.coverPart A θ₀)))) ↔
        ∀ i, Tendsto (fun k => L.coverForm (D k) i (θ k)) atTop (𝓝 (L.coverForm A i θ₀)) := by
    refine ⟨fun H i => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun σ => tendsto_pi_nhds.2 fun l =>
      tendsto_pi_nhds.2 fun e => tendsto_pi_nhds.2 fun z =>
        H (LinearMap.proj (i, σ, l, e, z) ∘ₗ L.coverCoefficients)), fun H =>
          tendsto_dual_of_injective (W := L.coverForms) L.injective_coverCoefficients
            (tendsto_pi_nhds.2 ?_)⟩
    rintro ⟨i, σ, l, e, z⟩
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1
      (tendsto_subtype_rng.1 (H i)) σ) l) e) z
  have h2 (v : {v // ¬ L.IsPoint v}) (l : Fin 3) :
      (poleBundle _ (L.endMarks v.1)).TendsToVector (h v)
        (fun k => L.vertexForm (D k) v.2 l (θ k)) (L.vertexForm A v.2 l θ₀) ↔
      (hodgeBundle _ _).TendsToVector (h v) (fun k => L.vertexPart (D k) (θ k) v l)
        (L.vertexPart A θ₀ v l) ∧
      Tendsto (fun k => L.laterResidues v.1 l (L.coverPart (D k) (θ k))) atTop
        (𝓝 (L.laterResidues v.1 l (L.coverPart A θ₀))) := by
    simp only [L.vertexForm_eq_poleSum]
    exact tendsToVector_poleSum_iff (hh v v.2)
  refine ⟨fun H => ⟨fun v l => ((h2 v l).1 (tendsToVector_of_tendsToForm (hh v v.2)
    (finite_range _) (H.vertexForm v v.2 l))).1, h1.2 H.coverForm⟩, fun H =>
      ⟨fun v hv l => tendsToForm_of_tendsToVector (hh v hv) ((h2 ⟨v, hv⟩ l).2 ⟨H.1 ⟨v, hv⟩ l, ?_⟩),
        h1.1 H.2⟩⟩
  exact tendsto_pi_nhds.2 fun x => H.2 (LinearMap.proj x ∘ₗ L.laterResidues v l)

end GromovWitten.ToricTriangulation.MapGraph

/-
The torus on the differentials with values in the cotangent bundle on a joined curve.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormCoordinates
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedField
import Canon.Lemmas.GromovWitten.ToricMaps.SphereFormAction

/-!
# The torus in the coordinates of a differential on a joined curve

Let `f` be a stable map to the toric threefold `X` that the torus fixes, given along a graph.  The
regular differentials of its curve with values in `f^*T^*X` are given by three regular differentials
of the curve at every vertex and by differentials on the spheres.  The torus multiplies the former
by its weights in the chart of the triangle of the vertex.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.vertexPart_formAction`: the curves at the
  vertices.
* `GromovWitten.ToricTriangulation.MapGraph.coverPart_formAction`: the spheres.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- **The pull-back of a Lie derivative** of a differential to an open part. -/
theorem RiemannSurface.pullForm_lieDerivative {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [Nonempty Z]
    {i : Z → Y} (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    {ξ : atlas ℂ Y → ℂ → ℂ} (hξ : ξ ∈ vectorFields Y) {U : Set Y} (hU : IsOpen U)
    {θ : atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ formsOn U) {e : atlas ℂ Z} {z : ℂ} (hz : z ∈ e.1.target)
    (hzU : i (e.1.symm z) ∈ U) :
    pullForm i (lieDerivative 1 ξ θ) e z = lieDerivative 1
      (tensorMap (-1) (hi.toOpenPartialHomeomorph i).symm ξ) (pullForm i θ) e z := by
  rw [pullForm_eq_tensorMap hi, pullForm_eq_tensorMap hi]
  set E : atlas ℂ Y := ⟨chartAt ℂ (i (e.1.symm z)), chart_mem_atlas ℂ (i (e.1.symm z))⟩
  have h : DifferentiableAt ℂ (θ E) (E.1 (i (e.1.symm z))) := (hθ E E).1.differentiableAt
    ((E.1.isOpen_inter_preimage_symm hU).mem_nhds ⟨mem_chart_target ℂ _, by
      rwa [mem_preimage, E.1.left_inv (mem_chart_source ℂ _)]⟩)
  exact tensorMap_lieDerivative (E := (hi.toOpenPartialHomeomorph i).symm)
    (hd.mdifferentiableOn (s := univ)) hξ ⟨hz, by simp⟩ (.of_forall (isTensorAt_of_mem_formsOn hθ))
    h

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y Z κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] [Finite κ]
  {node : κ → Y × Y} {f : Y → X.ComplexPoints} {u : Fin 3 → ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- The torus on the restriction of a differential to a part. -/
theorem pullForm_tangentFormAction [Nonempty Z] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ)
    (θ : tangentForms node f) {i : Z → Y} (hi : IsOpenEmbedding i)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) {σ : Fin X.numTriangles} (l : Fin 3) {e : atlas ℂ Z} {z : ℂ}
    (hz : z ∈ e.1.target) (hσ : f (i (e.1.symm z)) ∈ (chart σ).source)
    (hb : i (e.1.symm z) ∉ branches node) :
    pullForm i ((tangentFormAction hf hn hξ θ).1 σ l) e z =
      -X.torusWeight u σ (l + 1) * pullForm i (θ.1 σ l) e z -
        lieDerivative 1 (tensorMap (-1) (hi.toOpenPartialHomeomorph i).symm ξ)
          (pullForm i (θ.1 σ l)) e z := by
  rw [← pullForm_lieDerivative hi hd hξ.mem_vectorFields
    (isOpen_preimage_source_diff hf.continuous σ) (θ.2.1.1 σ l) hz ⟨hσ, hb⟩]
  refine (pullForm_congr (θ' := -X.torusWeight u σ (l + 1) • θ.1 σ l - lieDerivative 1 ξ (θ.1 σ l))
    fun e' he' => tangentFormAction_apply hf hn hξ θ l ⟨e'.1.map_source he', ?_⟩).trans ?_
  · rw [mem_preimage, e'.1.left_inv he']
    exact ⟨hσ, hb⟩
  · rw [map_sub, map_smul]
    rfl

namespace MapGraph

open FixedMaps (poleSum)

variable {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n) (hL : L.IsConnected)
  (u : Fin 3 → ℂ) (A : CurveGraph.JoinedCurve L.toCurveGraph)

section

variable [Finite E]

/-- The **torus on the regular differentials** with values in the pulled back cotangent bundle. -/
abbrev formAction : Module.End ℂ (tangentForms A.domain.node (L.toMap A)) :=
  tangentFormAction (L.mdifferentiable_toMap A) (L.toMap_node A) (isTorusField_toMap A hL u)

/-- **The torus on the restriction to the curve of a vertex.** -/
theorem vertexForm_formAction {v : V} (hv : ¬ L.IsPoint v) (l : Fin 3)
    (θ : tangentForms A.domain.node (L.toMap A)) : L.vertexForm A hv l (L.formAction hL u A θ) =
      -X.torusWeight u (L.place v) (l + 1) • L.vertexForm A hv l θ := by
  obtain ⟨h1, h2⟩ := A.isJoined.curve v hv
  have := nonempty_carrier (A.part v)
  refine Subtype.ext (funext₂ fun e z => ?_)
  by_cases hz : z ∈ e.1.target ∩
      e.1.symm ⁻¹' (branches (A.part v).node ∪ (A.part v).mark '' L.endMarks v)ᶜ
  · have h0 : tensorMap (-1) (h2.toOpenPartialHomeomorph (A.curve v)).symm
        (A.torusField (L.speed u)) = 0 := funext₂ fun e z => indicator_apply_eq_zero.2 fun _ =>
      mul_eq_zero_of_left ((A.isRotation hL (L.speed u)).eq_zero _ _ fun k => by
        rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
        rintro ⟨x, hx⟩
        exact A.isJoined.curve_ne_cover hv (e.1.symm z) k x hx.symm) _
    refine (pullForm_tangentFormAction (L.mdifferentiable_toMap A) (L.toMap_node A)
      (isTorusField_toMap A hL u) θ h2 h1 l hz.1 (L.toMap_curve_mem_source A hv _) fun h =>
        hz.2 ((A.isJoined.mem_branches_curve hv).1 h)).trans ?_
    rw [h0, lieDerivative]
    simp only [Pi.zero_apply, zero_mul, deriv_zero, mul_zero, add_zero, sub_zero]
    rfl
  · exact ((Subtype.prop (L.vertexForm A hv l _)).1 e e).2.1 hz |>.trans
      (((Subtype.prop (-X.torusWeight u (L.place v) (l + 1) • L.vertexForm A hv l θ)).1 e e).2.1
        hz).symm

/-- **The torus on the restriction to a sphere.** -/
theorem coverForm_formAction (k : E) (θ : tangentForms A.domain.node (L.toMap A)) :
    L.coverForm A k (L.formAction hL u A θ) = L.sphereFormAction u k (L.coverForm A k θ) := by
  obtain ⟨h1, h2⟩ := A.isJoined.cover k
  refine Subtype.ext (funext₂ fun σ l => funext₂ fun e z => ?_)
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (L.coverMap k ⁻¹' (chart σ).source \
      {((0 : ℂ) : OnePoint ℂ), ∞})
  · have hσ : L.toMap A (A.cover k (e.1.symm z)) ∈ (chart σ).source := by
      rw [toMap_cover]
      exact hz.2.1
    have hev : (L.coverForm A k θ).1 σ l e =ᶠ[𝓝 z] pullForm (A.cover k) (θ.1 σ l) e := by
      filter_upwards [(e.1.isOpen_inter_preimage_symm (toFinite
        {((0 : ℂ) : OnePoint ℂ), ∞}).isClosed.isOpen_compl).mem_nhds ⟨hz.1, hz.2.2⟩] with w hw
      exact L.coverForm_apply A k θ σ l e hw.2
    refine (L.coverForm_apply A k _ σ l e hz.2.2).trans ((pullForm_tangentFormAction
      (L.mdifferentiable_toMap A) (L.toMap_node A) (isTorusField_toMap A hL u) θ h2 h1 l hz.1 hσ
        fun h => ?_).trans ?_)
    · have h3 : e.1.symm z ∈ A.cover k ⁻¹' A.endSet := .inl h
      rw [A.cover_preimage_endSet] at h3
      exact hz.2.2 h3
    · refine Eq.trans ?_ (tangentPoleAction_apply _ _ _ _ _ l hz).symm
      rw [(A.isRotation hL (L.speed u)).tensorMap_eq k, lieDerivative, lieDerivative, hev.deriv_eq,
        hev.self_of_nhds]
  · exact ((Subtype.prop (L.coverForm A k _)).1 σ l e e).2.1 hz |>.trans
      (((Subtype.prop (L.sphereFormAction u k (L.coverForm A k θ))).1 σ l e e).2.1 hz).symm

end

variable [Fintype E]

/-- **The torus on the regular parts**: it multiplies them by its weights at the vertices. -/
theorem vertexPart_formAction (θ : tangentForms A.domain.node (L.toMap A))
    (v : {v // ¬ L.IsPoint v}) (l : Fin 3) : L.vertexPart A (L.formAction hL u A θ) v l =
      -X.torusWeight u (L.place v) (l + 1) • L.vertexPart A θ v l :=
  congrArg Prod.fst (((poleSum (L.endMarks v.1) (A.part v)).symm.congr_arg
    (L.vertexForm_formAction hL u A v.2 l θ)).trans (map_smul _ _ _))

/-- **The torus on the restrictions to the spheres.** -/
theorem coverPart_formAction (θ : tangentForms A.domain.node (L.toMap A)) :
    L.coverPart A (L.formAction hL u A θ) = L.coverFormAction u (L.coverPart A θ) :=
  Subtype.ext (funext fun k => L.coverForm_formAction hL u A k θ)

end MapGraph

end GromovWitten.ToricTriangulation

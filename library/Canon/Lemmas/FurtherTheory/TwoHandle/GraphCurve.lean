/-
Graphs over the first angle of the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCircles

/-!
# Graphs on the torus

The graph `y = φ x` of a smooth function `φ` that grows by whole turns is an embedded circle of the
torus of two angles, parametrised by the first angle, with the velocity `1 + φ' i` and a connected
complement.

## Main definitions

* `FloerAnalysis.TorusCircles.graphCurve f`: the graph of a map of the circle to itself.

## Main results

* `FloerAnalysis.TorusCircles.velocity_graphCurve`: its velocity.
* `FloerAnalysis.TorusCircles.isSmoothEmbedding_graphCurve`: it is smoothly embedded.
* `FloerAnalysis.TorusCircles.isPreconnected_compl_graphCurve`: it does not separate the torus.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.TorusCircles

/-- The graph of a map of the circle to itself, as a family of one circle of the torus. -/
def graphCurve (f : Circle → Circle) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk u (f u)

variable {f : Circle → Circle} {φ : ℝ → ℝ}

/-- The points of the graph. -/
theorem mem_range_graphCurve {i : Fin 1} {q : AngleTorus} :
    q ∈ range (graphCurve f i) ↔ q.2 = f q.1 :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The graph as a projection from the plane. -/
theorem graphCurve_exp (h : ∀ θ, f (Circle.exp θ) = Circle.exp (φ θ)) (i : Fin 1) (θ : ℝ) :
    graphCurve f i (Circle.exp θ) = AngleTorus.proj ((θ : ℂ) + (φ θ : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, graphCurve, h]

/-- The velocity of the graph. -/
theorem velocity_graphCurve (h : ∀ θ, f (Circle.exp θ) = Circle.exp (φ θ)) (i : Fin 1) {x φ' : ℝ}
    (hφ : HasDerivAt φ φ' x) :
    velocity (graphCurve f i) (Circle.exp x) = 1 + (φ' : ℂ) * Complex.I := by
  have h1 : HasDerivAt (fun θ : ℝ => x + θ) 1 0 := (hasDerivAt_id 0).const_add x
  have h2 : HasDerivAt (fun θ : ℝ => φ (x + θ)) φ' 0 :=
    HasDerivAt.comp_const_add x 0 (by rwa [add_zero])
  have h3 := AngleTorus.deriv_chartAt_of_eq_proj (c := graphCurve f i) (s := Circle.exp x)
    (φ := fun θ : ℝ => ((x + θ : ℝ) : ℂ) + (φ (x + θ) : ℂ) * Complex.I)
    (fun θ => by rw [← Circle.exp_add, graphCurve_exp h])
    (h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I))
  unfold velocity
  simpa using h3

/-- The graph is a smoothly embedded circle. -/
theorem isSmoothEmbedding_graphCurve (h : ∀ θ, f (Circle.exp θ) = Circle.exp (φ θ))
    (hφ : ContDiff ℝ ∞ φ) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCurve f i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h)
    (AngleTorus.contMDiff_of_eq_proj (graphCurve_exp h i)
      (Complex.ofRealCLM.contDiff.add ((Complex.ofRealCLM.contDiff.comp hφ).mul contDiff_const)))
    fun s hs => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective s
      have h' : velocity (graphCurve f i) (Circle.exp x) = 0 := hs
      rw [velocity_graphCurve h i (hφ.differentiable (by simp) x).hasDerivAt] at h'
      simpa using congrArg Complex.re h'

/-- The graph does not separate the torus. -/
theorem isPreconnected_compl_graphCurve (hf : Continuous f) (i : Fin 1) :
    IsPreconnected (range (graphCurve f i))ᶜ := by
  have h : (range (graphCurve f i))ᶜ =
      (fun a : Circle × Circle => AngleTorus.mk a.1 (a.2 * f a.1)) '' (univ ×ˢ {1}ᶜ) := by
    ext q
    simp only [mem_compl_iff, mem_range_graphCurve, mem_image, mem_prod, mem_univ, true_and,
      mem_singleton_iff, Prod.exists]
    constructor
    · exact fun hq => ⟨q.1, q.2 * (f q.1)⁻¹, fun e => hq (mul_inv_eq_one.1 e),
        Prod.ext rfl (inv_mul_cancel_right _ _)⟩
    · rintro ⟨u, v, hv, rfl⟩ e
      exact hv (mul_eq_right.1 e)
  rw [h]
  exact (isPreconnected_univ.prod (isPreconnected_circle_compl 1)).image _
    (AngleTorus.continuous_mk continuous_fst
      (continuous_snd.mul (hf.comp continuous_fst))).continuousOn

end FloerAnalysis.TorusCircles

end

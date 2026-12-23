/-
Cubes of resolutions exist if the cobordisms of their geometry are regular.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeModels

/-!
# Cubes of resolutions from regular data

Let the links of the vertices of a cube of resolutions have auxiliary data with tame perturbations
for which the cobordisms between them are regular, without secondary perturbations.  Then these are
the data of a cube of resolutions in singular instanton homology.

## Main result

* `CubeGeometry.nonempty_resolutionCubeData`: the cube of resolutions.
-/

open Set SingularInstanton Diagram
open scoped Quaternion

namespace FurtherProofs.SingularCube

/-- The zero function is a holonomy perturbation if there is one. -/
private theorem isHolonomyPerturbation_zero {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    (h : IsHolonomyPerturbation V G A₀ f) : IsHolonomyPerturbation V G A₀ 0 := by
  obtain ⟨F, C, hF, -⟩ := h
  exact ⟨F, C, hF, 0, by simp [perturbationSequences, summable_zero], by ext; simp⟩

/-- The zero function is a tame perturbation if there is one. -/
private theorem isTame_zero {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ}
    (h : IsTame V G A₀ f) : IsTame V G A₀ 0 := by
  obtain ⟨hV, F, C, hF, -⟩ := h
  exact ⟨hV, F, C, hF, 0, by simp [perturbationSequences, summable_zero], fun _ _ => by simp⟩

/-- **Cubes of resolutions from regular data.** -/
theorem CubeGeometry.nonempty_resolutionCubeData {P : PD} {o : P.Orientation}
    (G : CubeGeometry P o) {M : (P.Crossing → Fin 2) → Form}
    {A : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairPath}
    (hA : ∀ v u, u ≤ v → IsSingularModelAlong (G.pairSurface v u) G.sheet (A v u) ∧
      HoldsAtEnds (A v u) (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M v k x)
        (fun A => ∀ x, A.1 x = 0 ∧ ∀ k, A.2 k x = M u k x) ∧
      ∀ t, ∀ x ∈ sliceComplement (G.pairSurface v u) G.sheet t, ∀ k,
        curvatureElectric (A v u) t k x = 0 ∧ curvatureForm (A v u t).2 k x = 0)
    (aux : ∀ v, AuxData (G.vertexBall v).arcLink (M v))
    (metric_aux : ∀ v, (aux v).metric = G.metric (vertexIndex v))
    (isTame : ∀ v, IsTame (G.vertexBall v).arcLink.complement (aux v).metric (M v)
      (aux v).perturbation)
    (hbase : ∀ v, (baseFramings (aux v) (G.field (vertexIndex_ne_two v))).Nonempty)
    (isTransverse : ∀ v u, u ≤ v → ∀ c : CobordismData (G.pairSurface v u) (aux v) (aux u),
      c.sheet = G.sheet → c.metric = G.pairMetric (vertexIndex v) (vertexIndex u) →
        c.model = A v u → c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse) :
    Nonempty (ResolutionCubeData P o) := by
  choose base hbase using hbase
  have hp (v : P.Crossing → Fin 2) : IsHolonomyPerturbation (G.vertexBall v).arcLink.complement
      (aux v).metric (M v) 0 := isHolonomyPerturbation_zero (aux v).isAdmissible.2.2.2.1
  exact ⟨G.toData M aux metric_aux isTame base hbase
    (fun v u h => G.cobordismData h (metric_aux v) (metric_aux u) (hA v u h).1 (hA v u h).2.1 (hp v)
      (hp u)) (fun _ _ _ => rfl) (fun v u _ => ⟨isTame_zero (isTame v), isTame_zero (isTame u)⟩)
    (fun v u h => isTransverse v u h _ rfl rfl rfl rfl rfl) (fun _ _ _ => rfl)
    fun v u h p _ => .of_forall fun q hq k => (hA v u h).2.2 q.1 q.2 hq k⟩

end FurtherProofs.SingularCube

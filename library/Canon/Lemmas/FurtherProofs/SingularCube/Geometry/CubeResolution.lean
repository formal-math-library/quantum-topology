/-
Cubes of resolutions exist in singular instanton homology.
-/
import Canon.Lemmas.InstantonFloer.SheetEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.GenericEnds
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.CubeExists
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseFramings

/-!
# The cube of resolutions of a diagram

Every diagram of a link in the three-sphere has a cube of resolutions with auxiliary data for which
all its cobordisms are regular.  The data of the vertices are chosen one after the other, against
the order of the cube, so that the cobordisms from the earlier vertices are regular.

## Main result

* `FurtherProofs.SingularCube.nonempty_resolutionCubeData`
-/

open Set SingularInstanton Diagram
open scoped Manifold Quaternion
open FurtherProofs.Orbifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- **Choices along a well-founded relation**: each one depends on the earlier ones. -/
private theorem exists_forall_of_wellFounded {ι : Type*} {α : ι → Type*} [∀ i, Nonempty (α i)]
    {r : ι → ι → Prop} (hr : WellFounded r) {q : ∀ i j, α i → α j → Prop}
    (h : ∀ j (f : ∀ i, α i), ∃ x, ∀ i, r i j → q i j (f i) x) :
    ∃ f : ∀ i, α i, ∀ i j, r i j → q i j (f i) (f j) := by
  classical
  choose g hg using h
  let F (j : ι) (f : ∀ i, r i j → α i) (i : ι) : α i :=
    if hi : r i j then f i hi else Classical.arbitrary _
  let f (j : ι) : α j := hr.fix (fun j f => g j (F j f)) j
  refine ⟨f, fun i j hij => ?_⟩
  have h1 : f j = g j (F j fun i _ => f i) := hr.fix_eq (fun j f => g j (F j f)) j
  have h2 := hg j (F j fun i _ => f i) i hij
  rw [h1]
  simpa only [F, hij, dif_pos] using h2

namespace CubeGeometry

variable {P : PD} {o : P.Orientation} (G : CubeGeometry P o)
include G

/-- **Cubes of resolutions exist** with all their data. -/
private theorem nonempty_data : Nonempty (ResolutionCubeData P o) := by
  obtain ⟨M, A, hM, hA⟩ := G.exists_models
  have hG {v u : P.Crossing → Fin 2} (h : u ≤ v) : IsGeometry (G.vertexBall v).arcLink
      (G.vertexBall u).arcLink (G.metric (vertexIndex v)) (G.metric (vertexIndex u)) (M v) (M u)
      (G.pairSurface v u) G.sheet (G.pairMetric (vertexIndex v) (vertexIndex u)) (A v u) :=
    { isSurface := G.isSurface_pairSurface h
      surface_ends := G.pairSurface_ends h
      isSheet := G.isSheet h
      exists_equation := fun _ => (G.isSheet h).exists_isSurfaceFunctionOn
      sheet_ends := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      isOrbifoldMetricAlong := G.isOrbifoldMetricAlong_pairMetric h
      metric_ends := ⟨fun t ht x _ _ => by rw [(G.pairMetric_ends h).1 t ht],
        fun t ht x _ _ => by rw [(G.pairMetric_ends h).2 t ht]⟩
      isSingularModelAlong := (hA v u h).1
      model_ends := ⟨fun t ht x _ => (hA v u h).2.1.1 t ht x,
        fun t ht x _ => (hA v u h).2.1.2 t ht x⟩
      model_flat := fun p _ => .of_forall fun q hq k => (hA v u h).2.2 q.1 q.2 hq k }
  let T {v u : P.Crossing → Fin 2} (a₁ : AuxData (G.vertexBall v).arcLink (M v))
      (a₀ : AuxData (G.vertexBall u).arcLink (M u)) : Prop :=
    ∀ c : CobordismData (G.pairSurface v u) a₁ a₀, c.sheet = G.sheet →
      c.metric = G.pairMetric (vertexIndex v) (vertexIndex u) → c.model = A v u →
        c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse
  let α (v : P.Crossing → Fin 2) : Type := {a : AuxData (G.vertexBall v).arcLink (M v) //
    a.metric = G.metric (vertexIndex v) ∧
      IsTame (G.vertexBall v).arcLink.complement a.metric (M v) a.perturbation ∧ T a a}
  have hα (u : P.Crossing → Fin 2) {ι : Type} [Finite ι] (v : ι → P.Crossing → Fin 2)
      (hv : ∀ i, u ≤ v i) (a : ∀ i, α (v i)) : ∃ b : α u, ∀ i, T (a i).1 b.1 := by
    obtain ⟨f, hf, h1, h2, h3⟩ := exists_isTransverse
      (G.isOrbifoldMetric_metric (vertexIndex_ne_two u)) (hM u)
      (hG (le_refl u)) (fun i => (a i).1) (fun i => (a i).2.2.1)
      (h' := fun i => by simpa only [(a i).2.1] using hG (hv i))
    exact ⟨⟨⟨_, f, M u, hf⟩, rfl, h1, h2⟩, h3⟩
  have (u : P.Crossing → Fin 2) : Nonempty (α u) :=
    let ⟨b, _⟩ := hα u (Empty.elim : Empty → _) (fun i => i.elim) fun i => i.elim
    ⟨b⟩
  obtain ⟨a, ha⟩ := exists_forall_of_wellFounded (α := α)
    (wellFounded_gt (α := P.Crossing → Fin 2))
    (q := fun v u a b => T a.1 b.1) fun u a => by
      obtain ⟨b, hb⟩ := hα u (fun v : {v // u < v} => v.1) (fun v => v.2.le) fun v => a v.1
      exact ⟨b, fun v hv => hb ⟨v, hv⟩⟩
  refine G.nonempty_resolutionCubeData hA (fun v => (a v).1) (fun v => (a v).2.1)
    (fun v => (a v).2.2.1) (fun v => (a v).1.nonempty_baseFramings (a v).2.2.1 _) fun v u h => ?_
  rcases h.eq_or_lt with rfl | h
  exacts [(a u).2.2.2, ha v u h]

end CubeGeometry

/-- **Every diagram has a cube of resolutions** with regular data. -/
theorem nonempty_resolutionCubeData {P : PD} {o : P.Orientation} {k : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) : Nonempty (ResolutionCubeData P o) :=
  let ⟨G⟩ := nonempty_cubeGeometry h
  G.nonempty_data

end FurtherProofs.SingularCube

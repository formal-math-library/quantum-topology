/-
Smooth one-forms over any orbifold of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.GivenLift
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothForms

/-!
# Smooth one-forms over any orbifold of a cobordism

The orbifold of a cobordism of links is `ℝ × S³` with the cone angle `π` along the surface.  It may
be given in another way, for instance by gluing orbifolds of pieces: then it is diffeomorphic to the
first one.  Over each of these orbifolds the smooth one-forms are the one-forms which are smooth on
the double covers of `ℝ × S³`.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.isOrbifoldForm_iff`: the smooth forms.
-/

open scoped Manifold Quaternion
open SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The manifold over an orbifold which is locally diffeomorphic to the one of cone angle `π` is the
branched double cover. -/
private theorem isCoverAt_comp_proj {j : X → ConeManifold D} {y : Cover I X}
    (hj : IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) j (proj y)) :
    D.IsCoverAt I (j ∘ proj) y := by
  obtain ⟨g, hy, -, hg, hg', h⟩ := hj.exists_lift (proj_lift (j (proj y)))
  refine ((ConeManifold.isCoverAt (g y)).comp ⟨⟨g.toPartialEquiv, g.open_source, g.open_target, hg,
    hg'⟩, hy, fun _ _ => rfl⟩).congr ?_
  filter_upwards [g.open_source.mem_nhds hy] with z hz using (h z hz).1.symm

/-- **Smooth forms over the orbifold of a cobordism**, which may be given in any way, are the smooth
forms on the double covers of `ℝ × S³`. -/
theorem IsStructureOf.isOrbifoldForm_iff [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
    {T : MetricFrame I X 4} {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4}
    {A₀ u : PairPath} {r : X → ℝ × ℍ[ℝ]} {S : Set (ℝ × ℍ[ℝ])} (hD : IsStructureOf D S G)
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S) (h : IsCobordism W G A₀ R F r) (j : X ≃ₜ ConeManifold D)
    (hj : ∀ x, IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) j x)
    (hjr : ∀ x, r x = ((j x).1, toQuaternion (j x).2)) (hu : ∀ μ, IsSmoothOver W (component u μ)) :
    IsOrbifoldForm S W G A₀ u ↔
      ∃ a, F.IsConnection a ∧ ∀ x, (r x).2 ∈ W (r x).1 → a x = readPath R r u x := by
  obtain rfl : r = cylinderPoint ∘ j := funext hjr
  have hj' (y : Cover I X) := isCoverAt_comp_proj (hj (proj y))
  exact ⟨fun hu' => hD.exists_isConnection_of_isCoverAt hj' h hW hu' hu,
    fun ⟨_, ha, ha'⟩ => hD.isOrbifoldForm_of_isCoverAt hj' j.surjective h hW ha ha'⟩

end FurtherProofs.Orbifold

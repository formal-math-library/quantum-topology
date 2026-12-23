/-
Orbifolds with ends over any model as bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Count.EndsIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsRing

/-!
# Orbifolds with ends as bordisms

Bordisms are four-orbifolds whose charts have values in the product of a line and a space of
dimension three.  Each four-orbifold with cylindrical ends is one, with other charts.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsRealisedBy`: bordisms which are given orbifolds with ends.

## Main result

* `FurtherProofs.Orbifold.Bordism.exists_isRealisedBy`: **orbifolds with ends are bordisms.**
-/

open scoped Manifold
open Set Module

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {V : F.Ends (slice N N') (endSign ι κ)}

/-- The bordism `Y` is the orbifold `M` with the ends `V`. -/
structure IsRealisedBy (Y : Bordism N N') (V : F.Ends (slice N N') (endSign ι κ))
    (j : OpenPartialHomeomorph Y.Space M) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isIdentification : Y.bundle.toMetricBundle.IsIdentification F.toMetricBundle j
  incoming_eq (i : ι) (p : ℝ × (N i).Space) : p.1 < 0 →
    j (Y.incoming i p) = (V.endAt (.inl i)).map p
  outgoing_eq (k : κ) (p : ℝ × (N' k).Space) : 0 < p.1 →
    j (Y.outgoing k p) = (V.endAt (.inr k)).map p

/-- **Orbifolds with ends are bordisms.** -/
theorem exists_isRealisedBy [I.Boundaryless] [T2Space M] (hE : finrank ℝ E = 4)
    (hM : HasIndexStep 4 I M)
    (h : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < V.time y) :
    ∃ (Y : Bordism N N') (j : OpenPartialHomeomorph Y.Space M), Y.IsRealisedBy V j := by
  let c : ModelChange I (𝓘(ℝ, ℝ).prod (𝓡 3)) := .ofLinear I _ (.ofFinrankEq (by simp [hE]))
  let W := V.carry (F.isIdentification_remodel c) rfl rfl
  have h1 : HasIndexStep 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (Remodel c M) := ⟨hM.1, hM.2⟩
  have h2 (U : Set (Remodel c M)) (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U) :
      IsClopenOnStrata (X := M) I U := fun x => by
    obtain ⟨O, s, hx, h3, h4⟩ := hU x
    exact ⟨O, s, hx, ⟨h3.1, h3.2, h3.3, h3.4, h3.5⟩, h4⟩
  exact ⟨W.toBordism h1 fun U hU hne => h U (h2 U hU) hne,
    (OpenPartialHomeomorph.refl M : OpenPartialHomeomorph (Remodel c M) M), rfl, rfl,
    (F.isIdentification_remodel c).symm, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end FurtherProofs.Orbifold.Bordism

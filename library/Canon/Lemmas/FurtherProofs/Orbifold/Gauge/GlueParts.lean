/-
Bundles over orbifolds which are covered by parts of two other orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Bundles over an orbifold which is covered by parts of two others

Let open parts of two orbifolds cover a third one.  Bundles over these two which have the same
smooth sections on the overlap are parts of one bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_glued_of_isPositive`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X X' Z : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [TopologicalSpace X']
  [OrbifoldSpace I X'] [TopologicalSpace Z] [OrbifoldSpace I Z] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I X' n} {S : MetricFrame I Z n} {a : OpenPartialHomeomorph X Z}
  {a' : OpenPartialHomeomorph X' Z}

/-- **Bundles over parts** of two orbifolds which cover a third one. -/
theorem QuaternionBundle.exists_glued_of_isPositive [T2Space X] [T2Space Z] (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (ha : T.IsPositive S a) (ha' : T'.IsPositive S a')
    (hs : a.source.Nonempty) (hs' : a'.source.Nonempty) (hZ : a.target ∪ a'.target = univ)
    (h : F'.AgreesAlong F.toMetricBundle (a'.trans a.symm)) :
    ∃ (S₁ : MetricFrame I Z n) (F₁ : QuaternionBundle S₁), S₁.IsIdentification S (.refl Z) ∧
      F.AgreesAlong F₁.toMetricBundle a ∧ F'.AgreesAlong F₁.toMetricBundle a' := by
  have := locallyCompactSpace_quotient I Z
  have := secondCountableTopology_quotient I Z
  have : T4Space Z := inferInstance
  let c : ULift.{0} Z ≃ₜ Z := Homeomorph.ulift
  let b := a.transHomeomorph c.symm
  let b' := a'.transHomeomorph c.symm
  have hb : b.target ∪ b'.target = univ := eq_univ_of_forall fun z => hZ.ge (mem_univ (c z))
  obtain ⟨O₀, T₀, F₀, h1, h2⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (a := b) (a' := b')
    hs hs' hb h
  have h4 : T₀.IsPositive S c.toOpenPartialHomeomorph := .of_forall fun z _ => by
    rcases hb.ge (mem_univ z) with hz | hz
    · refine ⟨b.symm.trans a, ⟨hz, b.map_target hz⟩, ?_, h1.isPositive.symm.trans ha⟩
      filter_upwards [b.open_target.mem_nhds hz] with w hw using a.right_inv hw
    · refine ⟨b'.symm.trans a', ⟨hz, b'.map_target hz⟩, ?_, h2.isPositive.symm.trans ha'⟩
      filter_upwards [b'.open_target.mem_nhds hz] with w hw using a'.right_inv hw
  obtain ⟨S₁, F₁, hS₁, hF₁⟩ := F₀.exists_carried h4 rfl
  exact ⟨S₁, F₁, hS₁, (h1.trans hF₁).of_eqOn (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => rfl,
    (h2.trans hF₁).of_eqOn (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => rfl⟩

end FurtherProofs.Orbifold

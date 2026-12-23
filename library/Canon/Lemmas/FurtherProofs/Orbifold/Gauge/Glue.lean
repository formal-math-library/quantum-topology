/-
Bundles over orbifolds from bundles over two parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Bundles over two parts of an orbifold

Let an orbifold be covered by two open parts.  A bundle of quaternion algebras over the first part
and one over the second part which have the same smooth sections on the overlap are the restrictions
of one bundle.  The second part may be given as an orbifold of its own.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_glued`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- **Bundles over two parts** of an orbifold which agree on the overlap. -/
theorem QuaternionBundle.exists_glued [T2Space X] (F : QuaternionBundle T)
    (F' : QuaternionBundle T') {O : Set X} (hO : IsOpen O) {j : OpenPartialHomeomorph X' X}
    (hj : T'.IsPositive T j) (hOj : O ∪ j.target = univ)
    (h : F'.AgreesAlong F.toMetricBundle (j.trans (.ofSet O hO))) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), T₁.IsIdentification T (.refl X) ∧
      F.AgreesAlong F₁.toMetricBundle (.ofSet O hO) ∧ F'.AgreesAlong F₁.toMetricBundle j := by
  obtain rfl | ⟨x₀, hx₀⟩ := O.eq_empty_or_nonempty
  · obtain ⟨T₁, F₁, h1, h2⟩ := F'.exists_carried hj (by simpa using hOj)
    exact ⟨T₁, F₁, h1, ⟨fun x hx => hx.elim, fun x hx => hx.elim⟩, h2⟩
  obtain h0 | ⟨x₁, hx₁⟩ := j.target.eq_empty_or_nonempty
  · have h1 {x : X'} (hx : x ∈ j.source) : False := (h0 ▸ j.map_source hx :)
    exact ⟨T, F, fun x _ => ⟨_, isLift_refl x, fun i z _ _ => by
      show mfderiv I I id z (T.cover.frame i z) = T.cover.frame i z
      rw [mfderiv_id]
      rfl⟩, (MetricBundle.AgreesAlong.refl F.toMetricBundle).of_eqOn (subset_univ _)
        fun _ _ => rfl, ⟨fun x hx => (h1 hx).elim, fun x hx => (h1 hx).elim⟩⟩
  let A : Opens X := ⟨O, hO⟩
  let P : Opens X := ⟨j.target, j.open_target⟩
  let i := A.openPartialHomeomorphSubtypeCoe ⟨⟨x₀, hx₀⟩⟩
  let i' := P.openPartialHomeomorphSubtypeCoe ⟨⟨x₁, hx₁⟩⟩
  have hi := (F.isIdentification_onPart (O := A) (j := i) fun _ _ => rfl).agreesAlong
  have hi' := (F.isIdentification_onPart (O := P) (j := i') fun _ _ => rfl).agreesAlong
  -- the second bundle on its part
  obtain ⟨T₂, F₂, hT₂, hF₂⟩ := F'.exists_carried (T := T.onPart P) (j := j.trans i'.symm)
    (hj.trans hi'.isPositive.symm) (eq_univ_of_forall fun p => ⟨mem_univ _, p.2⟩)
  -- the union, with another structure of an orbifold
  let v := (Homeomorph.ulift.{0} : ULift.{0} X ≃ₜ X).toOpenPartialHomeomorph
  have := locallyCompactSpace_quotient I X
  have := secondCountableTopology_quotient I X
  have : T4Space X := inferInstance
  have : Nonempty (ULift.{0} X) := ⟨⟨x₀⟩⟩
  let k := i.trans v.symm
  let k' := i'.trans v.symm
  have hk {z : ULift.{0} X} (hz : v z ∈ O) : z ∈ k.target :=
    ⟨mem_univ _, ⟨v z, hz⟩, mem_univ _, rfl⟩
  have hk' {z : ULift.{0} X} (hz : v z ∈ j.target) : z ∈ k'.target :=
    ⟨mem_univ _, ⟨v z, hz⟩, mem_univ _, rfl⟩
  have hki {z : ULift.{0} X} (hz : z ∈ k.target) : i (k.symm z) = v z :=
    congrArg v (k.right_inv hz)
  have hki' {z : ULift.{0} X} (hz : z ∈ k'.target) : i' (k'.symm z) = v z :=
    congrArg v (k'.right_inv hz)
  have h3 : F₂.AgreesAlong (F.onPart A).toMetricBundle (k'.trans k.symm) := by
    refine ((hF₂.symm.trans h).trans hi.symm).of_eqOn (fun p hp => ?_) fun p hp =>
      congrArg i.symm (j.right_inv p.2).symm
    obtain ⟨q, -, hq : q.1 = p.1⟩ := hp.2.2
    have h4 : j (j.symm p) ∈ O := by
      rw [j.right_inv p.2, ← hq]
      exact q.2
    exact ⟨⟨⟨mem_univ _, p.2⟩, j.map_target p.2, h4⟩, ⟨_, h4⟩, mem_univ _, rfl⟩
  obtain ⟨S, T₀, F₀, h1, h2⟩ := QuaternionBundle.exists_agreesAlong_union (a := k) (a' := k')
    (fun x => ⟨mem_univ _, mem_univ _⟩) (fun x => ⟨mem_univ _, mem_univ _⟩)
    (eq_univ_of_forall fun z => (hOj.ge (mem_univ (v z))).imp hk hk') h3
  have h4 : T₀.IsPositive T v := .of_forall fun z _ => by
    rcases hOj.ge (mem_univ (v z)) with hz | hz
    · refine ⟨k.symm.trans i, ⟨hk hz, mem_univ _⟩, ?_, h1.isPositive.symm.trans hi.isPositive⟩
      filter_upwards [k.open_target.mem_nhds (hk hz)] with w hw using hki hw
    · refine ⟨(k'.symm.trans (.refl P)).trans i', ⟨⟨hk' hz, mem_univ _⟩, mem_univ _⟩, ?_,
        (h2.isPositive.symm.trans hT₂.isPositive).trans hi'.isPositive⟩
      filter_upwards [k'.open_target.mem_nhds (hk' hz)] with w hw using hki' hw
  obtain ⟨T₁, F₁, hT₁, hF₁⟩ := F₀.exists_carried h4 rfl
  have hi₁ {x : X} (hx : x ∈ O) : x ∈ i.target := ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  have hi₂ {x : X} (hx : x ∈ j.target) : x ∈ i'.target := ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  exact ⟨T₁, F₁, hT₁, ((hi.symm.trans h1).trans hF₁).of_eqOn
    (fun x hx => ⟨⟨hi₁ hx, mem_univ _, mem_univ _⟩, mem_univ _⟩)
    fun x hx => (i.right_inv (hi₁ hx)).symm, ((hF₂.trans h2).trans hF₁).of_eqOn
    (fun x hx => ⟨⟨⟨hx, hi₂ (j.map_source hx)⟩, mem_univ _, mem_univ _⟩, mem_univ _⟩)
    fun x hx => (i'.right_inv (hi₂ (j.map_source hx))).symm⟩

end FurtherProofs.Orbifold

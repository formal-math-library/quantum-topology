/-
Orientations of paths of connections for tame auxiliary data.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameSlices

/-!
# Orientations of paths for tame auxiliary data

Orientations of the base point of tame auxiliary data and of a critical point give exactly one
orientation of a path that joins them.

## Main results

* `SingularInstanton.AuxData.existsUnique_isPathOrientation`: **there is exactly one**.
* `SingularInstanton.AuxData.IsPathOrientation.eq_iff`: the orientations that two pairs give.
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction
open Set SingularInstanton MeasureTheory Filter FurtherProofs.Orbifold
open Metric (sphere)

noncomputable section

namespace SingularInstanton.AuxData

set_option maxSynthPendingDepth 3

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {a : AuxData Γ M} {J : TangentField Γ.link} {β : Form}

/-- Signs of the framings of a path and of its two ends. -/
private theorem exists_areSigns (ha : IsTame Γ.complement a.metric M a.perturbation)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) :
    ∃ R₀ R₁ R : Border PairPath PairPath → ℤ → Prop,
      (cylinderData Γ.complement a.metric).AreSigns (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) a.basepoint) R₀ ∧
      (cylinderData Γ.complement a.metric).AreSigns (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) β) R₁ ∧
      (cylinderData Γ.complement a.metric).AreSigns (linearizedOperator Γ.complement a.metric
        a.perturbation (endPath a.basepoint β endTransition)) R ∧
      ∀ {p q : ℤ} {κ : Set (Border PairPath PairPath)}, IsUnit p → IsUnit q →
        (a.IsPathOrientation J β
          ((cylinderData Γ.complement a.metric).signClass (endOperator Γ.complement a.metric
              a.perturbation (unitField a.metric J.toFun) a.basepoint) R₀ p,
          (cylinderData Γ.complement a.metric).signClass (endOperator Γ.complement a.metric
              a.perturbation (unitField a.metric J.toFun) β) R₁ q) κ ↔
        κ = (cylinderData Γ.complement a.metric).signClass (linearizedOperator Γ.complement
          a.metric a.perturbation (endPath a.basepoint β endTransition)) R (p * q)) := by
  have hθ := a.isAdmissible.2.2.2.2.2.2
  obtain ⟨N, _, R, r, v, 𝒮, h⟩ := a.exists_isReadOver ha J
  let x (i : Bool) : N.ZeroTerm := i.rec
    (N.term.limitTerm (h.isSphere.isConnection_toForm hθ))
    (N.term.limitTerm (h.isSphere.isConnection_toForm hβ))
  obtain ⟨ε₀, ς, hς⟩ := SliceDatum.exists_areLimitSigns v x
  obtain ⟨K, hK⟩ := N.term.exists_areJoinedTerms (h.isSphere.isConnection_toForm hβ)
    (h.isSphere.isConnection_toForm hθ)
  exact ⟨_, _, _, h.areSigns_endOperator hθ hς (j := false) rfl,
    h.areSigns_endOperator hβ hς (j := true) rfl,
    h.areSigns_endPath hβ hς (j := true) rfl hθ (i := false) rfl hK,
    fun hp hq => h.isPathOrientation_iff hβ hς (j := true) rfl hθ (i := false) rfl hK hp hq⟩

variable {o o' : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {κ κ' : Set (Border PairPath PairPath)}

/-- **Orientations of the base point and of a critical point** give exactly one orientation of a
path that joins them. -/
theorem existsUnique_isPathOrientation (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link)
    (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation)
    (ho : o ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β) :
    ∃! κ, a.IsPathOrientation J β o κ := by
  obtain ⟨R₀, R₁, R, h₀, h₁, h, key⟩ := exists_areSigns (J := J) ha hβ.1
  obtain ⟨o₀, o₁⟩ := o
  obtain ⟨p, hp, rfl⟩ := h₀.mem_orientations_iff.1 ho.1.1
  obtain ⟨q, hq, rfl⟩ := h₁.mem_orientations_iff.1 ho.2.1
  exact ⟨_, (key hp hq).2 rfl, fun κ => (key hp hq).1⟩

namespace IsPathOrientation

variable (h : a.IsPathOrientation J β o κ) (ha : IsTame Γ.complement a.metric M a.perturbation)
  (hβ : β ∈ criticalSet Γ.complement a.metric M a.perturbation)
include h ha hβ

/-- An orientation of a path has an element. -/
theorem nonempty : κ.Nonempty := by
  obtain ⟨-, -, R, -, -, hR, -⟩ := exists_areSigns (J := J) ha hβ.1
  obtain ⟨s, hs, rfl⟩ := hR.mem_orientations_iff.1 h.1
  exact hR.exists_isFraming hs

variable (ho : o ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β)
  (ho' : o' ∈ endOrientations a J a.basepoint ×ˢ endOrientations a J β)
  (h' : a.IsPathOrientation J β o' κ')
include ho ho' h'

/-- **The orientations that two pairs give** agree if both or none of the components agree. -/
theorem eq_iff : κ = κ' ↔ (o.1 = o'.1 ↔ o.2 = o'.2) := by
  obtain ⟨R₀, R₁, R, h₀, h₁, hR, key⟩ := exists_areSigns (J := J) ha hβ.1
  obtain ⟨o₀, o₁⟩ := o
  obtain ⟨o₀', o₁'⟩ := o'
  obtain ⟨p, hp, rfl⟩ := h₀.mem_orientations_iff.1 ho.1.1
  obtain ⟨q, hq, rfl⟩ := h₁.mem_orientations_iff.1 ho.2.1
  obtain ⟨p', hp', rfl⟩ := h₀.mem_orientations_iff.1 ho'.1.1
  obtain ⟨q', hq', rfl⟩ := h₁.mem_orientations_iff.1 ho'.2.1
  rw [(key hp hq).1 h, (key hp' hq').1 h', hR.signClass_eq_iff (hp.mul hq),
    h₀.signClass_eq_iff hp, h₁.signClass_eq_iff hq]
  rcases Int.isUnit_iff.1 hp with rfl | rfl <;> rcases Int.isUnit_iff.1 hq with rfl | rfl <;>
    rcases Int.isUnit_iff.1 hp' with rfl | rfl <;> rcases Int.isUnit_iff.1 hq' with rfl | rfl <;>
    decide

/-- **The opposite orientation** of a path belongs to a pair with one opposite component. -/
theorem exists_negRow_mem (hne : o.1 ≠ o'.1 ∧ o.2 = o'.2 ∨ o.1 = o'.1 ∧ o.2 ≠ o'.2) :
    ∃ k ∈ κ, ∃ i, k.negRow i ∈ κ' := by
  obtain ⟨-, -, R, -, -, hR, -⟩ := exists_areSigns (J := J) ha hβ.1
  refine hR.hasSigns.exists_negRow_mem h.1 h'.1 fun e => ?_
  have h1 := (eq_iff h ha hβ ho ho' h').1 e
  rcases hne with h2 | h2
  exacts [h2.1 (h1.2 h2.2), h2.2 (h1.1 h2.1)]

end IsPathOrientation

end SingularInstanton.AuxData

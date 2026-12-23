import Canon.Lemmas.Links2.Proofs.LinkComplement.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairExists
import Canon.Published2.LinkHomology.LinkingNumber

/-!
# The winding of a closed curve about a component of a link

`Canon.Link.HasWinding` says that the solid angle of a component of a link grows by an integer over
each period of a curve in the 3-sphere.  For a closed curve in the complement of the link this
integer is the official linking number `Published2.LinkHomology.linkingNumber` of the curve with the
component.

## Main definitions

* `Published2.Links.LinkComplement.closedPath`: the loop that runs once along a periodic curve.

## Main results

* `Published2.Links.LinkComplement.hasWinding_toPeriodOne_iff`
-/

open scoped Manifold
open Function

noncomputable section

namespace Published2.Links.LinkComplement

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {c : ℝ → Canon.SphereThree}

/-- A closed curve of period one in the complement of a link, run through once from `0` to `1`. -/
def closedPath (hc : Continuous c) (hp : Periodic c 1)
    (hoff : ∀ s, c s ∉ K.toPeriodOne.sphereImage) :
    Path ((complementEquiv K).symm ⟨c 0, hoff 0⟩) ((complementEquiv K).symm ⟨c 0, hoff 0⟩) where
  toFun t := (complementEquiv K).symm ⟨c t, hoff t⟩
  continuous_toFun := (complementEquiv K).symm.continuous.comp
    ((hc.comp continuous_subtype_val).subtype_mk _)
  source' := rfl
  target' := congrArg (complementEquiv K).symm (Subtype.ext (by simpa using hp 0))

/-- **Windings are linking numbers.**  For every link, each of its components and each continuous
curve of period one that avoids the link, the angle of the component grows by `k` over a period
exactly when the linking number of the curve with the component is `k`. -/
theorem hasWinding_toPeriodOne_iff (i : Fin n) (hc : Continuous c) (hp : Periodic c 1)
    (hoff : ∀ s, c s ∉ K.toPeriodOne.sphereImage) (k : ℤ) :
    K.toPeriodOne.HasWinding i c k ↔
      LinkHomology.linkingNumber K.toSphere i (closedPath K hc hp hoff) = k := by
  have key : ∀ m, K.toPeriodOne.HasWinding i c m →
      LinkHomology.linkingNumber K.toSphere i (closedPath K hc hp hoff) = m := by
    rintro m ⟨θ, hθ, hm⟩
    rw [LinkHomology.linkingNumber, ← linkingEquiv_toPeriodOne, linkingEquiv_complementHomology]
    let X := complementEquiv K ((complementEquiv K).symm ⟨c 0, hoff 0⟩)
    let e := K.toPeriodOne.angleLift X i
    let l : Path X X := (closedPath K hc hp hoff).map (complementEquiv K).continuous
    let ψ : C(unitInterval, ℝ) := ⟨fun t => θ t + ((e : ℝ) - θ 0), by fun_prop⟩
    have h0 : (((e : ℝ) - θ 0 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hθ, sub_eq_zero]
      exact e.2
    have h := Canon.turns_eq e (l.map (K.toPeriodOne.componentAngle i).continuous) ψ (fun t => by
      rw [show ψ t = θ t + ((e : ℝ) - θ 0) from rfl, AddCircle.coe_add, h0, add_zero, hθ]
      rfl) (by simp [ψ])
    have h1 : ψ 1 - ψ 0 = m := by
      have h2 := hm 0
      rw [zero_add] at h2
      simp only [ψ, ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, h2]
      ring
    exact Int.cast_injective (h.trans h1)
  obtain ⟨m, hm⟩ := K.toPeriodOne.exists_hasWinding i hc hp hoff
  exact ⟨fun h => key k h, fun h => (key m hm).symm.trans h ▸ hm⟩

end Published2.Links.LinkComplement

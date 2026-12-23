/-
The number of components of unions of manifolds without closed components.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Chain
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.Connectivity

/-!
# The first function: components

The number of components of a closed manifold has a defect which is not positive on two manifolds
all of whose components meet the common boundary, and it vanishes only if the components of both
cut the boundary in the same way.

## Main results

* `UniversalPairing.defect_componentNumber`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}

/-- A union is glued along the images of the surface. -/
theorem isGluedAlong_of_isUnionAlong {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} (h : A.IsUnionAlong B a b X i j) :
    IsGluedAlong A.boundaryMap B.boundaryMap i j :=
  ⟨h.2.2.1.continuous, h.2.2.2.1.continuous, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1⟩

/-- Every component meets the boundary. -/
private theorem seamComponents_eq_univ
    (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x) :
    seamComponents A.boundaryMap = univ :=
  eq_univ_of_forall fun k => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨p, hp⟩ := hA x
    exact ⟨p, ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hp).symm⟩

/-- **The defect of the number of components.** -/
theorem defect_componentNumber (hA : ∀ x, ∃ p, A.boundaryMap p ∈ connectedComponent x)
    (hB : ∀ y, ∃ p, B.boundaryMap p ∈ connectedComponent y) :
    defect (fun P => (componentNumber P : ℝ)) (.mk A) (.mk B) ≤ 0 ∧
      (defect (fun P => (componentNumber P : ℝ)) (.mk A) (.mk B) = 0 →
        connectivityOf A = connectivityOf B) := by
  have hsA := seamComponents_eq_univ hA
  have hsB := seamComponents_eq_univ hB
  -- the doubles
  have hdouble : ∀ C : SigmaManifold S, seamComponents C.boundaryMap = univ →
      componentNumber (unionClass (.mk C) (.mk C)) =
        (univ : Set (ConnectedComponents C.carrier)).ncard := by
    intro C hC
    obtain ⟨X, a, b, i, j, h⟩ := SigmaManifold.exists_isUnion C C
    have g := isGluedAlong_of_isUnionAlong h
    rw [unionClass_mk ⟨a, b, i, j, h⟩]
    have e := g.card_connectedComponents
    rw [g.injOn_connectedComponentsMap.ncard_image, hC, compl_univ, ncard_empty] at e
    exact e
  obtain ⟨X, a, b, i, j, h⟩ := SigmaManifold.exists_isUnion A B
  have g := isGluedAlong_of_isUnionAlong h
  have e := g.card_connectedComponents
  have e' := g.symm.card_connectedComponents
  rw [hsA, hsB, compl_univ, ncard_empty, compl_univ, ncard_empty, add_zero, add_zero] at e e'
  have lA := ncard_image_le (f := g.continuous_left.connectedComponentsMap)
    (s := univ) (toFinite _)
  have lB := ncard_image_le (f := g.continuous_right.connectedComponentsMap)
    (s := univ) (toFinite _)
  have hX : componentNumber (unionClass (.mk A) (.mk B)) =
      Nat.card (ConnectedComponents X.carrier) :=
    congrArg componentNumber (unionClass_mk ⟨a, b, i, j, h⟩)
  rw [← e] at lA
  rw [← e'] at lB
  simp only [defect, hdouble A hsA, hdouble B hsB, hX]
  have lA' : (Nat.card (ConnectedComponents X.carrier) : ℝ) ≤
      (univ : Set (ConnectedComponents A.carrier)).ncard := by exact_mod_cast lA
  have lB' : (Nat.card (ConnectedComponents X.carrier) : ℝ) ≤
      (univ : Set (ConnectedComponents B.carrier)).ncard := by exact_mod_cast lB
  refine ⟨by linarith, fun h0 => ?_⟩
  have eA : (Nat.card (ConnectedComponents X.carrier) : ℝ) =
      (univ : Set (ConnectedComponents A.carrier)).ncard := by linarith
  have eB : (Nat.card (ConnectedComponents X.carrier) : ℝ) =
      (univ : Set (ConnectedComponents B.carrier)).ncard := by linarith
  have iA : InjOn g.continuous_left.connectedComponentsMap univ :=
    injOn_of_ncard_image_eq (e.symm.trans (by exact_mod_cast eA))
  have iB : InjOn g.continuous_right.connectedComponentsMap univ :=
    injOn_of_ncard_image_eq (e'.symm.trans (by exact_mod_cast eB))
  refine Prod.ext (Setoid.ext fun p q => ?_) ?_
  · change ConnectedComponents.mk (A.boundaryMap p) = ConnectedComponents.mk (A.boundaryMap q) ↔
      ConnectedComponents.mk (B.boundaryMap p) = ConnectedComponents.mk (B.boundaryMap q)
    rw [← iA.eq_iff trivial trivial, ← iB.eq_iff trivial trivial]
    simp [g.left_seam_eq]
  · change (seamComponents A.boundaryMap)ᶜ.ncard = (seamComponents B.boundaryMap)ᶜ.ncard
    rw [hsA, hsB, compl_univ, compl_univ, ncard_empty, ncard_empty]

end UniversalPairing

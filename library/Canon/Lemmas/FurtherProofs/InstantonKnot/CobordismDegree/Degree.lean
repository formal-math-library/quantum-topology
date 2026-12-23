/-
The degree of the map of a cobordism for the canonical gradings modulo two.
-/
import Canon.Lemmas.Manifold.CobordismEuler
import Canon.Lemmas.Manifold.DeRhamPeriods.OpenManifold
import Canon.Lemmas.Manifold.SignaturePointValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CompactPart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Parts
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Formula
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.InteriorForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Map
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.HarmonicRank
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedPositive

/-!
# The degree of the map of a cobordism

A compact oriented cobordism `W` from a closed connected three-manifold `N` to another one `N'`,
with an admissible unitary bundle, induces a map of instanton homology.  For the canonical gradings
modulo two its degree is the number `ι(W)`, half the sum of `χ(W)`, the signature `σ(W)` and
`b₁(N') - b₀(N') - b₁(N) + b₀(N)`.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_intCast_eq`: the index of real
  one-forms modulo two.
* `FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_map_mem_parityPart`: the degree of the
  map.
-/

open scoped Manifold ContDiff Quaternion
open Set Module AlgebraicTopology QuadraticForm

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'} {W : Type}
  [TopologicalSpace W] [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {j : N.Space ⊕ N'.Space → W}
  {f : W → X.Space} (h : X.IsCompletion oW j f) {σ : ℤ} (hσ : Manifold.IsSignature 1 oW σ)
include h hσ

/-- **The index of real one-forms** on a completed cobordism is `ι(W)` modulo two. -/
theorem IsCompletion.exists_intCast_eq : ∃ ι : ℤ, 2 * ι = eulerCharacteristic W + σ +
    (bettiNumber 1 N'.Space).toNat - (bettiNumber 0 N'.Space).toNat -
      (bettiNumber 1 N.Space).toNat + (bettiNumber 0 N.Space).toNat ∧
        ∀ i, X.HasFormIndex i → (i : ZMod 2) = ι := by
  obtain ⟨z, Q, hz, hQ, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hσ
  refine ⟨_, (h.isOrientedCobordism.eulerCharacteristic_add_eq hz hQ).symm, fun i hi => ?_⟩
  obtain ⟨oX, hoX, hf⟩ := h.exists_preserves
  obtain ⟨P, P', hP, h1, -⟩ := h.exists_isIntersectionPair hf hz hQ
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨e, -⟩ := X.exists_homotopyEquiv
    (h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding
    (h.range_eq.trans (congrArg compl (congrArg₂ (· ∪ ·)
      (iSup_unique fun i => X.incoming i '' _).symm (iSup_unique fun k => X.outgoing k '' _).symm)))
  have : LocallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
    (𝓘(ℝ, ℝ).prod (𝓡 3)).toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have := ChartedSpace.locallyConnectedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) X.Space
  have h2 := (hi m).eq_bettiNumber m.ends.isEndSystem (by simp)
    (Sum.rec (fun _ => N.marked.connectedSpace) fun _ => N'.marked.connectedSpace)
    (fun x => m.exists_time_pos (isClopen_connectedComponent (x := x)) ⟨x, mem_connectedComponent⟩)
    (hoX.of_isPositive m.agreesAlong.isPositive) hP
  have h3 : N'.frame.harmonicRank = (bettiNumber 1 N'.Space).toNat + 1 := by
    rw [N'.frame.harmonicRank_eq, Manifold.DeRhamPeriods.finrank_deRhamCohomology]
  have h4 : (bettiNumber 0 N'.Space).toNat = 1 := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N'.Space
    have := pathConnectedSpace_iff_connectedSpace.2 N'.marked.connectedSpace
    rw [bettiNumber_zero_of_pathConnectedSpace, map_one]
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique,
    if_neg (by show ¬ (-1 : ℝ) = 1; norm_num), if_pos (by show (1 : ℝ) = 1; rfl), zero_add] at h2
  rw [bettiNumber_eq_of_homotopyEquiv 0 e, bettiNumber_eq_of_homotopyEquiv 1 e, h4]
  refine h2.trans ?_
  change _ + (N'.frame.harmonicRank : ZMod 2) = _
  rw [h1, h3, Nat.card_eq_fintype_card, show Fintype.card (Unit ⊕ Unit) = 2 from rfl]
  push_cast
  linear_combination ((bettiNumber 1 X.Space).toNat + 2) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **The degree of the map of a cobordism.**  Let `W` be a compact oriented cobordism from `N` to
`N'`, two closed connected three-manifolds with admissible bundles, and let the bundle over `W` be
unitary: it has a section of imaginary units.  Then the number

`ι(W) = (χ(W) + σ(W) + b₁(N') - b₀(N') - b₁(N) + b₀(N)) / 2`

is an integer, and the map of instanton homology induced by `W` takes the part of parity `p` to the
part of parity `p + ι(W)`.

Half-cylinders can be attached to each such cobordism
(`FurtherProofs.InstantonKnot.Bordism.exists_isCompletion_isUnitSection`), and the result always
induces a map (`FurtherProofs.InstantonKnot.Bordism.exists_isInducedMap`).  All data of instanton
homology on a closed connected three-manifold belong to a slice
(`FurtherProofs.InstantonKnot.FloerSlice.ofData`). -/
theorem IsCompletion.exists_map_mem_parityPart {s : X.Space → ℍ[ℝ]}
    (hs : X.bundle.IsUnitSection s) : ∃ ι : ℤ, 2 * ι = eulerCharacteristic W + σ +
      (bettiNumber 1 N'.Space).toNat - (bettiNumber 0 N'.Space).toNat -
        (bettiNumber 1 N.Space).toNat + (bettiNumber 0 N.Space).toNat ∧
          ∀ F, X.IsInducedMap F → ∀ p, ∀ x ∈ N.orientation.parityPart p,
            F x ∈ N'.orientation.parityPart (p + ι) := by
  obtain ⟨ι, hι, h1⟩ := h.exists_intCast_eq hσ
  obtain ⟨i, hi⟩ := X.exists_hasFormIndex
  exact ⟨ι, hι, fun F hF p x hx => h1 i hi ▸ hF.mem_parityPart hi hs hx⟩

end FurtherProofs.InstantonKnot.Bordism

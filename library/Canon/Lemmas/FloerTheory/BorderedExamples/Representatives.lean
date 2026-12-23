/-
Properties of the representatives of the bordered invariants.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Represents
import Canon.Lemmas.FloerTheory.BorderedExamples.SolidTorus

/-!
# Representatives of the bordered invariants

A representative is homotopy equivalent to a module with each generator in an idempotent of `k`
pairs, as are the modules of diagrams.  It is one of a bordered manifold: a constant map is no
parametrisation of the boundary of the solid torus.  For the solid torus, with `k = 1`, invariance
gives representatives with one generator, from the standard diagram.

## Main results

* `FloerTheory.BorderedExamples.exists_card_idem_of_isTypeARepresentative`,
  `FloerTheory.BorderedExamples.exists_card_idem_of_isTypeDRepresentative`: the idempotents.
* `FloerTheory.BorderedExamples.not_representative_of_constant`: a non-example at `k = 1`.
* `FloerTheory.BorderedExamples.exists_isTypeARepresentative_solidTorus`,
  `FloerTheory.BorderedExamples.exists_isTypeDRepresentative_solidTorus`: the solid torus.
-/

open scoped Manifold ContDiff
open BorderedFloer BorderedFloer.AnalyticDiagramTest HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedExamples

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- A type A representative is homotopy equivalent to a module with each generator in an
idempotent of `k` pairs. -/
theorem exists_card_idem_of_isTypeARepresentative {M : AInfinityModule (borderedDGA Z)}
    (h : IsTypeARepresentative o φ M) :
    ∃ M' : AInfinityModule (borderedDGA Z),
      (∀ a, (M'.idem a).card = k) ∧ M.IsHomotopyEquivalent M' := by
  obtain ⟨H, -, -, hP⟩ := h
  obtain ⟨-, -, -, -, J, -, M', ⟨-, e, hi, -⟩, he⟩ := exists_of_holdsForGenericStructure H hP
  exact ⟨M', fun a => by rw [hi, CurveArcs.card_occupied], he⟩

/-- A type D representative is homotopy equivalent to a structure with each generator in an
idempotent of `k` pairs. -/
theorem exists_card_idem_of_isTypeDRepresentative {N : TypeDStructure (borderedDGA Z.reverse)}
    (h : IsTypeDRepresentative o φ N) :
    ∃ N' : TypeDStructure (borderedDGA Z.reverse),
      (∀ a, (N'.idem a).card = k) ∧ N.IsHomotopyEquivalent N' := by
  obtain ⟨H, -, -, hP⟩ := h
  obtain ⟨-, -, -, -, J, -, N', ⟨-, e, hi, -⟩, he⟩ := exists_of_holdsForGenericStructure H hP
  refine ⟨N', fun a => ?_, he⟩
  rw [hi, Finset.card_compl, Fintype.card_fin, CurveArcs.card_occupied]
  omega

/-- **Non-example at `k = 1`.**  For a constant map the compact solid torus has no representative
of either kind, as such a map does not parametrise its boundary. -/
theorem not_representative_of_constant (p : SolidModel) :
    (∀ M, ¬ IsTypeARepresentative SolidModel.orientation
        (fun _ : torusCircle.Surface => p) M) ∧
      ∀ N, ¬ IsTypeDRepresentative SolidModel.orientation
        (fun _ : torusCircle.Surface => p) N := by
  have key : ¬ IsBorderedManifold torusCircle SolidModel.orientation
      (fun _ : torusCircle.Surface => p) := fun h => by
    obtain ⟨-, hr⟩ := h.isEmbedding_boundary
    have hmem : ∀ z : ℂ, SolidModel.atAngles 1 z = p := fun z => by
      have hz : SolidModel.atAngles 1 z ∈ (𝓡∂ 3).boundary SolidModel := by
        rw [SolidModel.boundary_eq]
        exact SolidModel.norm_fst_atAngles zero_le_one le_rfl z
      rw [← hr] at hz
      obtain ⟨_, rfl⟩ := hz
      rfl
    have h' := ((SolidModel.atAngles_eq_iff one_pos le_rfl one_pos le_rfl _ _).1
      ((hmem 0).trans (hmem (Real.pi : ℂ)).symm)).2.1
    norm_num [Complex.exp_pi_mul_I] at h'
  exact ⟨fun M ⟨H, hH, _⟩ => key hH.1, fun N ⟨H, hH, _⟩ => key hH.1⟩

/-- If generic structures on diagrams give equivalent modules, as invariance says,
the solid torus has a type A representative with one generator. -/
theorem exists_isTypeARepresentative_solidTorus
    (hinv : TypeAInvariant SolidModel.orientation SolidModel.boundaryMap) :
    ∃ M : AInfinityModule (borderedDGA torusCircle), Nat.card M.Gen = 1 ∧
      (∀ a, M.idem a = {1}) ∧
      IsTypeARepresentative SolidModel.orientation SolidModel.boundaryMap M := by
  have hr := SolidModel.solidTorus_represents
  have hp := isProvinciallyAdmissible_solidTorus
  obtain ⟨-, -, -, -, J, -, ⟨M, hM⟩, h⟩ := exists_of_holdsForGenericStructure solidTorus
    (holdsForGenericStructure_and solidTorus (holdsForGenericStructure_isTypeAModule hp)
      (hinv solidTorus solidTorus hr hp hr hp))
  refine ⟨M, ?_, fun a => ?_, solidTorus, hr, hp, fun V hV hpV hVc => ?_⟩
  · obtain ⟨-, e, -, -⟩ := hM
    exact (Nat.card_congr e).trans
      (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨SolidTorusCrossing.gen⟩⟩)
  · obtain ⟨-, e, hi, -⟩ := hM
    rw [hi, generator_eq_gen (e a), occupied_gen]
  · obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and solidTorus
      (holdsForGenericStructure_isTypeAModule hp) h V hV hpV hVc
    refine ⟨G, hG, hGd, fun K hK => ?_⟩
    obtain ⟨⟨M', hM'⟩, hK'⟩ := hP K hK
    exact ⟨M', hM', hK' M M' hM hM'⟩

/-- If generic structures on diagrams give equivalent structures, as invariance says,
the solid torus has a type D representative with one generator. -/
theorem exists_isTypeDRepresentative_solidTorus
    (hinv : TypeDInvariant SolidModel.orientation SolidModel.boundaryMap) :
    ∃ N : TypeDStructure (borderedDGA torusCircle.reverse), Nat.card N.Gen = 1 ∧
      (∀ a, N.idem a = {0}) ∧
      IsTypeDRepresentative SolidModel.orientation SolidModel.boundaryMap N := by
  have hr := SolidModel.solidTorus_represents
  have hp := isProvinciallyAdmissible_solidTorus
  obtain ⟨V₀, h₁, h₂, -, J, hJ, h⟩ :=
    exists_of_holdsForGenericStructure solidTorus (hinv solidTorus solidTorus hr hp hr hp)
  obtain ⟨N, hN⟩ := exists_isTypeDStructure (J := J) ⟨V₀, h₁.mem_nhds h₂, hJ⟩
  refine ⟨N, ?_, fun a => ?_, solidTorus, hr, hp, fun V hV hpV hVc => ?_⟩
  · obtain ⟨-, e, -, -⟩ := hN
    exact (Nat.card_congr e).trans
      (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨SolidTorusCrossing.gen⟩⟩)
  · obtain ⟨-, e, hi, -⟩ := hN
    rw [hi, generator_eq_gen (e a), occupied_gen]
    decide
  · obtain ⟨G, hG, hGd, hP⟩ := h V hV hpV hVc
    refine ⟨G, hG, hGd, fun K hK => ?_⟩
    obtain ⟨N', hN'⟩ := exists_isTypeDStructure
      (J := (K : EndomorphismPath 𝓘(ℝ, ℂ) solidTorus.Surface)) ⟨V, hV.mem_nhds hpV, K.2⟩
    exact ⟨N', hN', hP K hK N N' hN hN'⟩

end FloerTheory.BorderedExamples

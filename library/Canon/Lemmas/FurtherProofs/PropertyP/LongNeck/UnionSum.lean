/-
The number of solutions on unions with long necks as a sum over pairs of solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedClass
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ApproximateSign

/-!
# The number of solutions on unions

Let every solution with insertions on a union with a long neck be near a glued pair of solutions,
and let different pairs not be near each other.  Then the number of solutions is the sum of the
signs of the pairs with trivial torus ends.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsCountData.exists_forall_insertionCount_eq_sum`: the
  number.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {κ : Type} [Fintype κ] {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ f' univ}
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist} {V V' : Set N}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {n : List (Place L.toPiece)}
  {n' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin n.length) κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin n'.length) κ ℂ} {α : Type*} [Fintype α]
  {x a : α → Fin 4 → L.toPiece → ℍ[ℝ]} {p : α → Fin n.length → L.toPiece}
  {y b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → Fin n'.length → R.toPiece} {w : ℝ}

open scoped Classical in
/-- **The number of solutions on unions with long necks** is the sum of the signs of the glued pairs
of solutions with trivial torus ends, if every solution is near one of the pairs and they are not
near each other. -/
theorem TwistedHalf.IsCountData.exists_forall_insertionCount_eq_sum
    (hL : L.IsCountData S V n P₁ C₁) (hR : R.IsCountData S' V' n' P₂ C₂)
    (ha : ∀ j, IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime (x j) (a j) (p j))
    (hb : ∀ j, IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime (y j) (b j) (p' j))
    (hxy : ∀ j m t t' z, 1 ≤ t → 1 ≤ t' → x j m (L.neck (t, z)) = y j m (R.neck (t', z)))
    (hx0 : ∀ j z, 1 < L.neckTime z → energyDensity L.toPiece.isLocalFrameOn (x j) z = 0)
    (hy0 : ∀ j z, 1 < R.neckTime z → energyDensity R.toPiece.isLocalFrameOn (y j) z = 0)
    (hw : ∀ j, charge L.toPiece.isLocalFrameOn (a j) + charge R.toPiece.isLocalFrameOn (b j) = w)
    (hclose : ∀ r : ℝ≥0, 0 < r → ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ), T₀ ≤ T →
      L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∀ B, IsSolution X.isLocalFrameOn P B →
        charge X.isLocalFrameOn B = w → ∀ z, (∀ l, z l ∈ C.domain l) → C.value pairTwist B z = 0 →
          ∃ j B' v, IsGaugeEquivalent X.frame pairTwist B B' ∧
            z = gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) v ∧ ‖v‖ ≤ r ∧
            IsNear X.frame B'
              (gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j)) ∧
            ∀ q ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (toForm (B' -
              gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j))) q
                (frameVolume X.frame) ≤ r)
    (hsep : ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ), T₀ ≤ T →
      L.IsUnion R X i k T → L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → ∀ δ ≤ δ₀, ∀ j j', j ≠ j' →
        (∀ u ∈ gaugeGroup (𝓡 4) pairTwist, (2 * δ : ℝ≥0) < eLpNorm (toForm
          (gaugeTransform X.frame u
            (gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j)) -
          gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j') (a j') (y j') (b j'))) 2
            (frameVolume X.frame)) ∨ ∀ v v', ‖v‖ ≤ δ → ‖v'‖ ≤ δ →
              gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) v ≠
                gluedPoints i k L.toPiece.frame R.toPiece.frame (p j') (p' j') v') :
    ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin n.length ⊕ Fin n'.length) κ ℂ), T₀ ≤ T →
      L.IsUnion R X i k T → L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → X.IsConnected →
      ∀ A₀, IsTrivialFarOut X A₀ →
        charge X.isLocalFrameOn A₀ = w → insertionCount P C A₀ X.isTwist X.isComplexField =
          ∑ j with HasTrivialEnds L.toPiece.frame pairTwist L.time (a j) ∧
              HasTrivialEnds R.toPiece.frame pairTwist R.time (b j), insertionSign P C
            (gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j))
            (gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) 0) X.isTwist
              X.isComplexField := by
  obtain ⟨K₀, K, c₀, δ₁, hδ₁, happ⟩ := hL.exists_forall_isApproximateInsertion hR ha hb hxy
  obtain ⟨δ₀, hδ₀, T₁, hsep⟩ := hsep
  set δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  have hr := insertionRadius_pos (K₀ := K₀) (K := K) (c := c₀) hδ
  obtain ⟨T₂, happ⟩ := happ _ hr
  obtain ⟨T₃, hclose⟩ := hclose _ hr
  refine ⟨max (max T₁ T₂) (max T₃ 4), fun X i k σ T P C hT hU h hX A₀ hA₀ hAw => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨hT₁, hT₂⟩, hT₃, hT₄⟩ := hT
  obtain ⟨hK₀, hPK, l, hl⟩ := happ X i k σ T P C hT₂ h
  have hl' := fun j => (hl j).mono le_rfl le_rfl le_rfl (min_le_left δ₁ δ₀)
  set B : α → Fin 4 → X → ℍ[ℝ] := fun j =>
    gluedForm i k L.neckTime R.neckTime σ (T / 4) (x j) (a j) (y j) (b j)
  have hr₀ : 0 < T / 4 := by linarith
  have hcls : ∀ j, InClass X.frame pairTwist A₀ (B j) ↔
      HasTrivialEnds L.toPiece.frame pairTwist L.time (a j) ∧
        HasTrivialEnds R.toPiece.frame pairTwist R.time (b j) := fun j => by
    rw [h.inClass_gluedForm_iff (ha j) (hb j) (hx0 j) (hy0 j) (hxy j) hr₀ (by linarith) hA₀ hX,
      hw j, hAw]
    simp
  have hD : ∀ j, ∃ D, IsLinearization X.isLocalFrameOn P (B j) D ∧
      IsAlmostComplex (leftJets X.isTwist X.isComplexField) (leftLp pairTwist X.isComplexField) D :=
    fun j => by
      obtain ⟨N, hN⟩ := X.exists_structureFunction_le
      obtain ⟨K₁, h1⟩ := (ha j).exists_norm_truncate_le hr₀
      obtain ⟨K₂, h2⟩ := (hb j).exists_norm_truncate_le hr₀
      have hB := (hl' j).isConnection
      have hm := memLp_top_deformationPotential (he := X.isLocalFrameOn)
        (fun m => (hB m).1.continuous) hN (norm_gluedForm_le (fun m z => (h1 m z).trans
          (le_max_left K₁ K₂)) fun m z => (h2 m z).trans (le_max_right K₁ K₂))
      exact ⟨_, isLinearization_sliceDeriv X.isTwist hB hm hK₀ X.denseRange_smoothJet,
        isAlmostComplex_sliceDeriv hB X.isTwist hK₀ X.denseRange_smoothJet h.hasCompactDomain
          X.isExhaustion X.isComplexField hm 0⟩
  choose D hD hDc using hD
  refine (h.insertionCount_eq_sum hL hR hr₀ (by linarith)
    (α := {j // HasTrivialEnds L.toPiece.frame pairTwist L.time (a j) ∧
      HasTrivialEnds R.toPiece.frame pairTwist R.time (b j)})
    (fun j => ha j.1) (fun j => hb j.1) (fun j => hxy j.1) (B := fun j => B j.1) (fun _ => rfl) hδ
    (fun j => hl' j.1) hK₀ hPK le_rfl hA₀.exists_norm_le (fun j => (hcls j.1).2 j.2)
    (fun z hz => ?_) (fun j j' hj => hsep X i k σ T P C hT₁ hU h δ (min_le_right _ _) j.1 j'.1
      fun h => hj (Subtype.ext h)) fun j => hD j.1).trans ?_
  · have h1 : charge X.isLocalFrameOn z.1 = w := by
      rw [← hAw]
      exact hz.1.2.charge_eq X.isExhaustion hz.1.1.isConnection hA₀.isConnection hz.1.1.integrable
        hA₀.integrable_energyDensity
    obtain ⟨j, B', v, h2, h3, h4, h5, h6⟩ :=
      hclose X i k σ T P C hT₃ h z.1 hz.1.1 h1 z.2 hz.2.1 hz.2.2
    exact ⟨⟨j, (hcls j).1 ((InClass.of_isNear h5.symm).trans
      ((InClass.of_isNear hz.1.2).of_isGaugeEquivalent h2))⟩, B', v, h2, h3, h4, h6 2 (by simp),
        h6 4 (by simp)⟩
  · rw [Finset.sum_subtype (p := fun j => HasTrivialEnds L.toPiece.frame pairTwist L.time (a j) ∧
      HasTrivialEnds R.toPiece.frame pairTwist R.time (b j)) _ fun j => by simp]
    exact Finset.sum_congr rfl fun j _ => ((hl' j.1).insertionSign_eq h.isAdmissible X.isTwist
      X.isComplexField hK₀ X.denseRange_smoothJet (hD j.1) (hDc j.1)).symm

end FurtherProofs.PropertyP

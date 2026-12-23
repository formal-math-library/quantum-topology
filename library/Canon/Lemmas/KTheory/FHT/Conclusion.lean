/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveCells
import Canon.Lemmas.KTheory.FHT.Assembly
import Canon.Lemmas.KTheory.FHT.Multiplication.Level
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.KTheory.FHT.PontryaginRelation
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.Trivialisation.Exists
import Canon.Lemmas.KTheory.FHT.Twisting.Exists
import Canon.Lemmas.KTheory.FHT.WeightTrace

/-!
# The conclusion of the theorem from the values of the push-forwards

For normalised factors the theorem of Freed, Hopkins and Teleman follows from an isomorphism with
the cokernel of the complex of the alcove that gives the value of each push-forward from the
identity, the product of two push-forwards, and uniqueness of Pontryagin products.  The factors
may be normalised, and a multiplicative twisting of every shifted level exists.

## Main results

* `KTheory.ConjugationTwisting.exists_twisting_multiplication`: the existence clause.
* `KTheory.ConjugationTwisting.exists_ringEquiv_of_values`: the conclusion from the values.
* `KTheory.ConjugationTwisting.conclusion_of_isMultiple`: invariance under normalisation.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup Verlinde.AlcoveComplex
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {r : ℕ}
  {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))} {e : (Σ j, Fin (N j)) ≃ ↥b.support}
  {k : Fin r → ℕ}

/-- **A multiplicative twisting of every shifted level exists.** -/
theorem exists_twisting_multiplication (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : Fin r → ℕ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber) ∧
        Nonempty (MultiplicationIso τ) := by
  obtain ⟨K, i₁, i₂, i₃, i₄, P, i₅, i₆, τ, hsep, hK, hτ⟩ :=
    exists_twisting_hasLevel h hG fun j => (k j : ℤ) + (C j).dualCoxeterNumber
  exact hτ.exists_multiplication h hG hK

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] {P : Type} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **The conclusion from the values of the push-forwards**, for normalised factors. -/
theorem exists_ringEquiv_of_values {d : ℕ} (hC : ∀ j, (C j).IsSimple)
    (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hτ : HasLevel φ H C e τ (fun j => (k j : ℤ) + (C j).dualCoxeterNumber))
    {μ : MultiplicationIso τ} {S : SpinOrientation G d} {a : ((Σ j, Fin (N j)) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (Θ : (((∀ j, Fin (N j) → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+
      τ.TwistedKDegree d)
    {ε : ℤ} (hε : ε * ε = 1)
    (value : ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (f : AddMonoidAlgebra ℤ (∀ j, Fin (N j) → ℤ)), Continuous V → IsInvariant C f →
      (∀ y, (V (a y)).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) →
      ∀ w, IsPushforwardOfSplitClass τ S V w → w = ε • Θ (Submodule.Quotient.mk (rhoShift C f)))
    (product_tensor : ∀ (m m' : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (W : G →* Matrix (Fin m') (Fin m') ℂ) (U : G →* Matrix (Fin (m * m')) (Fin (m * m')) ℂ),
      Continuous V → Continuous W →
      (∀ g, U g = (Matrix.kroneckerMap (· * ·) (V g) (W g)).reindex finProdFinEquiv
        finProdFinEquiv) →
      ∀ u v w, IsPushforwardOfSplitClass τ S V u → IsPushforwardOfSplitClass τ S W v →
        IsPushforwardOfSplitClass τ S U w → IsTubeProduct τ μ S u v w)
    (unique : ∀ {u v w w'}, IsTubeProduct τ μ S u v w →
      IsTubeProduct τ μ S u v w' → w = w') :
    (∀ u v : τ.TwistedKDegree d, ∃! w, IsTubeProduct τ μ S u v w) ∧
      ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree d,
        (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
        ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
          (V : G →* Matrix (Fin m) (Fin m) ℂ)
          (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
          (lam : Dual ℂ H),
          (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
          (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
            (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
          IsHighestWeightRepresentation H b φ V' lam →
          ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have hne : ∀ j, (k j : ℤ) + (C j).dualCoxeterNumber ≠ 0 := fun j => by
    simp only [CartanDatum.dualCoxeterNumber]
    omega
  obtain ⟨ρ, p, π, s, hρ, hπ, hinj, hs⟩ :=
    MultiplicationIso.exists_isFrameSection hG h hne hτ μ
  have hweights : ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) j i,
      0 ≤ (x j).1 i := fun x j i => by
    have hx := (mem_levelWeights_iff_forall_wallValue_pos hC j _).1 (x j).2 (some i)
    simp only [wallValue, Pi.add_apply, CartanDatum.rho] at hx
    omega
  refine exists_ringEquiv_of_pushforward hC Θ hε (fun m V f hV hf htr w => ?_) product_tensor
    (fun v => isTubeProduct_zero_left v) (fun u => isTubeProduct_zero_right u)
    (fun h₁ h₂ => h₁.add_left h₂) (fun h₁ h₂ => h₁.add_right h₂)
    (fun h₁ => h₁.neg_left) (fun h₁ => h₁.neg_right) unique (fun x => ?_)
    fun x m V V' lam hlam hVV hV' y =>
      h.trace_eq_lift_tupleCharacter (hweights x) hlam (fun g g' hgg => hVV g g' hgg) hV' (ha y)
  · refine ⟨fun hw => value m V f hV hf htr w hw, fun hw => ?_⟩
    obtain ⟨-, -, -, -, -, -, w', -, -, -, -, -, hw'⟩ :=
      hs.exists_isPushforwardOfSplitClass hρ (fun _ hχ => monoidHom_circle_eq_one hχ) hπ hinj hρ
        le_rfl S V hV
    rwa [hw, ← value m V f hV hf htr w' hw']
  · obtain ⟨m, V, hV, htr⟩ := h.exists_trace_eq_lift_tupleCharacter hG (hweights x)
    exact ⟨m, V, hV, fun y => htr (a y) y (ha y)⟩

/-- **The conclusion does not see the factor of a symmetrizer.** -/
theorem conclusion_of_isMultiple {C' : ∀ j, CartanDatum (Fin (N j))} {m : Fin r → ℕ}
    (hm : ∀ j, (C j).IsMultiple (C' j) (m j)) {d : ℕ} {μ : MultiplicationIso τ}
    {S : SpinOrientation G d}
    (hconc : (∀ u v : τ.TwistedKDegree d, ∃! w, IsTubeProduct τ μ S u v w) ∧
      ∃ Φ : Verlinde.productRing C' k ≃+ τ.TwistedKDegree d,
        (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
        ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C' j) (k j)}) (m : ℕ)
          (V : G →* Matrix (Fin m) (Fin m) ℂ)
          (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
          (lam : Dual ℂ H),
          (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
          (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
            (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
          IsHighestWeightRepresentation H b φ V' lam →
          ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C' k x)) :
    (∀ u v : τ.TwistedKDegree d, ∃! w, IsTubeProduct τ μ S u v w) ∧
      ∃ Φ : Verlinde.productRing C k ≃+ τ.TwistedKDegree d,
        (∀ u v, IsTubeProduct τ μ S (Φ u) (Φ v) (Φ (u * v))) ∧
        ∀ (x : ∀ j, {x // x ∈ Verlinde.levelWeights (C j) (k j)}) (m : ℕ)
          (V : G →* Matrix (Fin m) (Fin m) ℂ)
          (V' : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype →* Matrix (Fin m) (Fin m) ℂ)
          (lam : Dual ℂ H),
          (∀ j i, lam ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) = ((x j).1 i : ℂ)) →
          (∀ (g : G) (h : G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype),
            (h : Matrix n n ℂ) = ((g : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) → V' h = V g) →
          IsHighestWeightRepresentation H b φ V' lam →
          ∀ y, IsPushforwardOfSplitClass τ S V y ↔ y = Φ (Verlinde.levelClass C k x) := by
  obtain ⟨huniq, Φ, hmul, hclass⟩ := hconc
  obtain ⟨Ψ, hΨ⟩ := Verlinde.exists_ringEquiv_of_isMultiple hm k
  refine ⟨huniq, Ψ.toAddEquiv.trans Φ, fun u v => ?_,
    fun x m V V' lam hlam hVV hV' y => ?_⟩
  · have h := hmul (Ψ u) (Ψ v)
    rwa [← map_mul] at h
  · let x' : ∀ j, {x // x ∈ Verlinde.levelWeights (C' j) (k j)} :=
      fun j => ⟨(x j).1, by rw [(hm j).levelWeights_eq]; exact (x j).2⟩
    rw [hclass x' m V V' lam hlam hVV hV' y, ← hΨ x x' fun _ => rfl]
    rfl

end KTheory.ConjugationTwisting

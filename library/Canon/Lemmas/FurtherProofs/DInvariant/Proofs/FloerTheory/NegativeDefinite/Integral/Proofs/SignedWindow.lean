import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.PlusBound

/-!
# Signed onto maps from a window of turns

The systems of orientations must be given before the paths, while the member and the system that
serve may depend on them.  Let each turn of a window have finitely many pairs of systems, given
with its diagrams, such that at paths with any generic properties some member above a fixed
degree gives at every turn signed onto maps for one of its pairs.  Then every structure has signed
onto maps: a wide window reaches it, and one turn and one pair serve at all paths.  Modulo two
these are the onto maps of the window of turns.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.HasSignedTurnWindow`: a signed window of
  turns.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasSignedOntoMaps_of_windows`: signed onto
  maps for every structure.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasSignedHatBijectiveMaps_of_systems`: one
  of finitely many pairs of systems serves at all paths.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerTheory.CorrectionTerm FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- There are diagrams at the turns `-K, …, K` with finitely many pairs of systems each, such that
at paths with any generic properties some `k₀` with `C ≤ R k₀` and a direction `ε` give at every
turn `i`, for one of its pairs, signed onto maps from `t` to `T (k₀ + ε i)` of degree
`R (k₀ + ε i)`. -/
def HasSignedTurnWindow (deg : DegreeFamily) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier) (R : ℤ → ℚ) (C : ℚ) (K : ℕ) : Prop :=
  ∃ (D : Finset.Icc (-(K : ℤ)) K → AnalyticDiagram M.orientation)
    (D' : Finset.Icc (-(K : ℤ)) K → AnalyticDiagram N.orientation) (n : ℕ)
    (or : ∀ i, Fin n → (D i).Orientations) (or' : ∀ i, Fin n → (D' i).Orientations),
    (∀ i, 0 < (D i).genus ∧ 0 < (D' i).genus) ∧
    ∀ (P : ∀ i, (D i).StructurePath → Prop) (P' : ∀ i, (D' i).StructurePath → Prop),
      (∀ i, (D i).HoldsForGenericPath (P i)) → (∀ i, (D' i).HoldsForGenericPath (P' i)) →
        ∃ (k₀ : ℤ) (ε : ℤˣ), C ≤ R k₀ ∧ ∀ i, ∃ σ J J', P i J ∧ P' i J' ∧
          HasSignedOntoMapAt deg (D i) (D' i) t (T (k₀ + ε * i.1)) (R (k₀ + ε * i.1)) (or i σ)
            (or' i σ) J J'

/-- **Signed onto maps for every structure.**  The degree above which members occur may depend on
the absolute grading, not on the window. -/
theorem hasSignedOntoMaps_of_windows (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {T : ℤ → Manifold.VectorFieldClass (𝓡 3) N.carrier} {R : ℤ → ℚ}
    (hR : ∀ C : ℚ, {k | C ≤ R k}.Finite)
    (h : ∀ deg, IsAbsoluteGrading deg → ∃ C, ∀ K, HasSignedTurnWindow deg t T R C K) (k : ℤ) :
    HasSignedOntoMaps M N t (T k) (R k) := by
  intro deg hdeg
  obtain ⟨C, hC⟩ := h deg hdeg
  obtain ⟨b, hb⟩ := ((hR C).image Int.natAbs).bddAbove
  obtain ⟨D, D', n, or, or', hg, hwin⟩ := hC (k.natAbs + b)
  by_contra hno
  push Not at hno
  have hbad : ∀ i (σ : Fin n), ∃ (P : (D i).StructurePath → Prop)
      (P' : (D' i).StructurePath → Prop), (D i).HoldsForGenericPath P ∧
        (D' i).HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
          ¬ HasSignedOntoMapAt deg (D i) (D' i) t (T k) (R k) (or i σ) (or' i σ) J J' := fun i σ =>
    hno (D i) (D' i) (hg i).1 (SpinClass.spinGenerators_nonempty (D i) hM (hg i).1 t) (hg i).2
      (SpinClass.spinGenerators_nonempty (D' i) hN (hg i).2 (T k)) (or i σ) (or' i σ)
  choose P P' hP hP' hbad using hbad
  have hall : ∀ {X : BordismB.ClosedOrientedManifold 3} (E : AnalyticDiagram X.orientation),
      Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier → 0 < E.genus →
      ∀ t₀, ∀ {Q : Fin n → E.StructurePath → Prop}, (∀ σ, E.HoldsForGenericPath (Q σ)) →
        E.HoldsForGenericPath fun J => ∀ σ, Q σ J := fun E hX hE t₀ Q hQ =>
    holdsForGenericPath_imp E (holdsForGenericPath_finset E
      (holdsForGenericPath_signedLevels hX hE t₀) hQ Finset.univ) fun J hJ σ =>
        hJ.2 σ (Finset.mem_univ σ)
  obtain ⟨k₀, ε, hk₀, hmaps⟩ := hwin (fun i J => ∀ σ, P i σ J) (fun i J => ∀ σ, P' i σ J)
    (fun i => hall (D i) hM (hg i).1 t (hP i)) fun i => hall (D' i) hN (hg i).2 (T k) (hP' i)
  have hk₀' : k₀.natAbs ≤ b := hb ⟨k₀, hk₀, rfl⟩
  have hmem : ε * (k - k₀) ∈ Finset.Icc (-((k.natAbs + b : ℕ) : ℤ)) (k.natAbs + b : ℕ) := by
    rw [Finset.mem_Icc]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Nat.cast_add] <;> omega
  obtain ⟨σ, J, J', hJ, hJ', honto⟩ := hmaps ⟨_, hmem⟩
  rw [show k₀ + (ε : ℤ) * (ε * (k - k₀)) = k by
    rw [← mul_assoc, Int.units_coe_mul_self, one_mul]; ring] at honto
  exact hbad _ σ J J' (hJ σ) (hJ' σ) honto

/-- **Signed bijective maps from finitely many systems.**  If for each absolute grading some
diagrams have finitely many pairs of systems one of which serves at paths with any generic
properties, then one pair serves for all. -/
theorem hasSignedHatBijectiveMaps_of_systems
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier} {r : ℚ}
    (h : ∀ deg, IsAbsoluteGrading deg →
      ∃ (D : AnalyticDiagram M.orientation) (D' : AnalyticDiagram N.orientation) (n : ℕ)
        (or : Fin n → D.Orientations) (or' : Fin n → D'.Orientations),
        0 < D.genus ∧ 0 < D'.genus ∧ ∀ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
          D.HoldsForGenericPath P → D'.HoldsForGenericPath P' → ∃ σ J J', P J ∧ P' J' ∧
            HasSignedHatBijectiveMapAt deg D D' t t' r (or σ) (or' σ) J J') :
    HasSignedHatBijectiveMaps M N t t' r := by
  intro deg hdeg
  obtain ⟨D, D', n, or, or', hg, hg', hmaps⟩ := h deg hdeg
  by_contra hno
  push Not at hno
  have hbad : ∀ σ : Fin n, ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
        ¬ HasSignedHatBijectiveMapAt deg D D' t t' r (or σ) (or' σ) J J' := fun σ =>
    hno D D' hg (SpinClass.spinGenerators_nonempty D hM hg t) hg'
      (SpinClass.spinGenerators_nonempty D' hN hg' t') (or σ) (or' σ)
  choose P P' hP hP' hbad using hbad
  obtain ⟨σ, J, J', ⟨-, hJ⟩, ⟨-, hJ'⟩, hbij⟩ := hmaps _ _
    (holdsForGenericPath_finset D (holdsForGenericPath_signedLevels hM hg t) hP Finset.univ)
    (holdsForGenericPath_finset D' (holdsForGenericPath_signedLevels hN hg' t') hP' Finset.univ)
  exact hbad σ J J' (hJ σ (Finset.mem_univ σ)) (hJ' σ (Finset.mem_univ σ)) hbij

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end

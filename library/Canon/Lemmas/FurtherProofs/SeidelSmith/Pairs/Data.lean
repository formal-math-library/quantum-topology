import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.FloerData
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Signs

/-!
# Floer data for pairs connected by the steps

## Main results

* `SeidelSmith.MarkedPair.IsSame.nonempty_cohomologyOver_equiv`
-/

open Set Function Module EmbeddedKahler HeegaardFloer FurtherTheory.SymplecticKhovanov
open SymplecticKhovanov
open scoped ContDiff Manifold

namespace SeidelSmith

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {d d' n n' : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {η' : F → F [⋀^Fin d']→ₗ[ℂ] ℂ} {Y A B : Set E} {a b : E → ℝ}
  {Y' A' B' : Set F} {a' b' : F → ℝ}

/-- The cohomology of data with signs, for the degrees of the generators. -/
theorem nonempty_cohomologyOver_equiv_of_hasDegree (D : FloerData Y η A a B b) (R : Type)
    [CommRing R] (o : CoherentOrientation {D.J} D.firstSet D.secondSet) {deg : D.M → ℤ}
    (h : ∀ (x : D.Generator) (i : ℤ), D.HasDegree x i ↔ deg x.1 = i) (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] SignedCohomology R o D.J deg k) :=
  KhovanovStudies.SymplecticKhovanov.gradedCohomology_congr (D.differentialOver R o)
    (C := fun i => Finsupp.supported _ _ {x | D.HasDegree x i})
    (C' := fun i => Finsupp.supported _ _ {x : D.Generator | deg x.1 = i})
    (fun i => congrArg _ (Set.ext fun x => h x i)) k

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] {V W : Type} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : E → V} {G' : F → W} {T : Type} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {S : Set T} {P Q : MarkedPair T} {c : ℤ}

/-- **Data for pairs that are connected** have the same cohomology with signs. -/
theorem MarkedPair.IsSame.sameSigned_floerData (h : P.IsSame S Q c) (hY : IsRegularFibre G Y)
    {v : E → T} (hv : ContDiff ℝ ∞ v) (hS : MapsTo v Y S) (hP : IsPairOf n η Y A a B b v P)
    (hY' : IsRegularFibre G' Y') {v' : F → T} (hv' : ContDiff ℝ ∞ v') (hS' : MapsTo v' Y' S)
    (hQ : IsPairOf n' η' Y' A' a' B' b' v' Q) (D : FloerData Y η A a B b)
    (D' : FloerData Y' η' A' a' B' b') (R : Type) [CommRing R] :
    (Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) ∧ ∀ o, D.differentialOver R o ∘ₗ
      D.differentialOver R o = 0) ∧
      ∀ (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
        (o' : CoherentOrientation {D'.J} D'.firstSet D'.secondSet) (k : ℤ),
        Nonempty (D.cohomologyOver R o (k + c) ≃ₗ[R] D'.cohomologyOver R o' k) := by
  obtain ⟨deg, hdeg, h₁⟩ := hP.isSame_floerData hY D hv hS
  obtain ⟨deg', hdeg', h₂⟩ := hQ.isSame_floerData hY' D' hv' hS'
  have h₃ := (h₁.trans h).trans h₂.symm
  rw [neg_zero, zero_add, add_zero] at h₃
  replace h₃ := h₃.sameSignedCohomology R
  refine ⟨⟨h₃.nonempty_fst, h₃.comp_self_fst⟩, fun o o' k => ?_⟩
  exact (nonempty_cohomologyOver_equiv_of_hasDegree D R o hdeg (k + c)).map2
    (fun e₁ e₂ => e₁.trans ((h₃.nonempty_equiv o o' k).some.trans e₂.symm))
    (nonempty_cohomologyOver_equiv_of_hasDegree D' R o' hdeg' k)

end SeidelSmith

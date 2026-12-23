/-
The differential with one variable for each basepoint has square zero when the hat homology is not
zero.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.LINK.SquareVanishing
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.SquareScalar

/-!
# The square vanishes when the hat homology does not

On an admissible diagram with a grading and at least two basepoints the square of the differential
with one variable for each basepoint is one combination of the variables times the identity, the
same for all data.  A cycle of the hat complex of one good path that is no boundary makes it zero.

## Main results

* `FurtherProofs.TautFoliation.hatDifferential_apply`: the hat differential as constant
  coefficients.
* `FurtherProofs.TautFoliation.differential_comp_self`: the square vanishes.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.TautFoliation

variable {k : ℕ} {P : LinkPointed k} {M : P.D.Generator → ℤ}

/-- A grading changes by `μ - 2 ∑ n_w` also for the basepoints in another order. -/
theorem sub_eq_maslovDifference (hM : IsMaslovRule P.D M) (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin k → ℤ) (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (hn : ∀ i, IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.w i) φ (nw i)) :
    M x - M y = maslovDifference μ nw := by
  obtain ⟨σ, hσ⟩ :=
    Transport.exists_equiv_of_range_eq P.w_injective P.D.w_injective P.range_w
  rw [hM x y φ μ (nw ∘ σ) hμ fun i => (hσ i).symm ▸ hn (σ i), maslovDifference, maslovDifference,
    ← σ.sum_comp nw]
  rfl

/-- An entry of the hat differential is the constant coefficient of that of the differential with
variables. -/
theorem hatDifferential_apply (hM : IsMaslovRule P.D M) (J : P.Path) (x y : P.D.Generator) :
    P.D.hatDifferential J (Finsupp.single x 1) y =
      MvPolynomial.constantCoeff (P.differential J (Finsupp.single x 1) y) := by
  have := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  rw [PointedDiagram.hatDifferential, ← hatFloerDifferential_congr_range P.range_w]
  exact (HatDifferential.single_apply _ _).trans
    (constantCoeff_minusDifferential_apply (J := J) (sub_eq_maslovDifference hM) x y).symm

/-- **The square vanishes** at every good path of an admissible diagram with a grading and at least
two basepoints when at one of them a cycle of the hat complex is no boundary. -/
theorem differential_comp_self (hadm : P.D.IsAdmissible) (hM : IsMaslovRule P.D M) (hk : 2 ≤ k)
    {A₁ : AnalyticData P.D} {J₁ : P.Path} (h₁ : LinkPointed.IsGood P A₁ J₁)
    {v : P.D.Generator →₀ ZMod 2} (hv : P.D.hatDifferential J₁ v = 0)
    (hne : v ∉ LinearMap.range (P.D.hatDifferential J₁)) {A : AnalyticData P.D} {J : P.Path}
    (hJ : LinkPointed.IsGood P A J) : P.differential J ∘ₗ P.differential J = 0 := by
  classical
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  obtain ⟨u, hu⟩ := exists_sq_eq hadm hM hk h₁
  have hS := squareFacts hadm hM h₁
  have happ : ∀ (b : P.D.Generator →₀ ZMod 2) y, P.D.hatDifferential J₁ b y =
      ∑ x, b x * MvPolynomial.constantCoeff (P.differential J₁ (Finsupp.single x 1) y) := by
    intro b y
    rw [MinusDual.apply_eq_sum]
    simp only [hatDifferential_apply hM]
  have hscalar : ∀ x, squareScalar P.D J₁ P.w x = u := fun x => by
    rw [squareScalar, hu x, Finsupp.single_eq_same]
  have hu0 : u = 0 := by
    refine scalar_eq_zero_of_cycle (P.differential J₁) hu (fun e he => ?_) v
      (fun y => by rw [← happ, hv]; rfl) fun b => ?_
    · obtain ⟨x⟩ : Nonempty P.D.Generator := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hne ⟨0, by rw [map_zero]; exact Finsupp.ext fun x => h.elim x⟩
      obtain ⟨φ, hμ, hφ⟩ := hS.exists_class P.w_mem_offCurves x (e := e) (by rw [hscalar]; exact he)
      have h := sub_eq_maslovDifference hM x x φ 2 (fun i => (e i : ℤ)) hμ hφ
      simp only [maslovDifference, sub_self] at h
      have hsum : ∑ i, e i = 1 := by
        rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
        push_cast
        linarith
      exact (Finsupp.sum_eq_one_iff e).1 (by rw [Finsupp.sum_fintype _ _ fun _ => rfl, hsum])
    · by_contra! h
      refine hne ⟨Finsupp.equivFunOnFinite.symm b, Finsupp.ext fun y => ?_⟩
      rw [happ]
      simpa using h y
  refine MinusDual.ext_entries fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply,
    (squareFacts hadm hM hJ).sq_single P.w_mem_offCurves x,
    squareScalar_eq_of_isGood hadm hM hJ h₁ P.w_mem_offCurves (fun m => ?_) x, hscalar, hu0,
    Finsupp.single_zero, Finsupp.zero_apply]
  exact (show P.D.w m ∈ range P.w from P.range_w ▸ mem_range_self m)

end FurtherProofs.TautFoliation

end

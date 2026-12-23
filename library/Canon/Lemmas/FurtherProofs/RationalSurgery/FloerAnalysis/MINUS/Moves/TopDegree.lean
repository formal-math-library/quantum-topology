/-
The generator of a quadruple with periodic classes and of top degree is a minus cycle.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TopCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.LoopIndex

/-!
# Generators of top degree

Let a generator of the pair `(1, 2)` of a quadruple have periodic classes with all jumps, and let
a class free of the basepoint and of index at least zero lead from it to every other generator.
The loops at it then have index twice their multiplicity at the basepoint, so the negated indices
of these classes are a Maslov grading in which it is of top degree: a cycle of the hat complex
there is a cycle of the minus complex.

## Main definitions

* `FloerAnalysis.MinusMoves.IsTopOfDegree`: classes of index at least zero from a generator.

## Main results

* `FloerAnalysis.MinusMoves.minusDifferential_eq_zero_of_isTopOfDegree`: the cycle.
* `FloerAnalysis.MinusMoves.levelCount_eq_zero_of_isTopOfDegree`: the cycle of each multiplicity.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {Q : MultiDiagram 4}

/-- Classes free of the basepoints and of index at least zero lead from `θ` to every generator of
its pair. -/
def IsTopOfDegree (Q : MultiDiagram 4) (θ : Q.Generator 1 2) : Prop :=
  ∀ y : Q.Generator 1 2, ∃ (φ : WhitneyClass (torus (range ∘ Q.curve 1))
      (torus (range ∘ Q.curve 2)) θ.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ μ ∧
      IsWFree (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w φ ∧ 0 ≤ μ

/-- **The grading of top degree.**  With periodic classes of all jumps at `θ` of top degree its
pair has a relative Maslov grading in which `θ` is of greatest degree. -/
theorem exists_grading_of_isTopOfDegree (hk : Q.k = 1) (m : Fin Q.k)
    {θ : Q.Generator 1 2} (hθ : HS.HasPrescribedJumps Q θ) (htop : IsTopOfDegree Q θ) :
    ∃ M : Q.Generator 1 2 → ℤ,
      (∀ (x y : Q.Generator 1 2) (φ : WhitneyClass (torus (range ∘ Q.curve 1))
          (torus (range ∘ Q.curve 2)) x.1 y.1) (μ : ℤ) (nw : Fin 1 → ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ Q.curve 1) (range ∘ Q.curve 2) φ μ →
        (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ Q.curve 1)
          (range ∘ Q.curve 2) ((fun _ : Fin 1 => Q.w m) i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) ∧ ∀ y, M y ≤ M θ := by
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  set D := Q.pair 1 2 (by decide) with hD
  have hw := D.w_notMem m
  choose ψ ν hν hfree hnonneg using htop
  refine ⟨fun y => -ν y, fun x y φ μ nw hμ hn => ?_, fun y => ?_⟩
  · obtain ⟨χ, -, -, hdom, hχ⟩ :=
      exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses θ.2 y.2 (ψ y)
    obtain ⟨f, hf⟩ := exists_isDomain (ψ y)
    have hf0 : (-f) (Q.w m) = 0 := by
      rw [Pi.neg_apply, ← (hf _ hw 0).1 ((hfree y m _).2 rfl), neg_zero]
    have hχw := (hdom f hf _ hw 0).2 hf0.symm
    have h := D.maslovIndex_loop_of_jumps hθ.1 m
      ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses θ.2 y.2 θ.2
        ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          θ.2 x.2 y.2 (hν x) hμ _).2 rfl) (hχ _ (hν y)) _).2 rfl)
      (isClassMultiplicity_juxtapose hw θ.2 y.2 θ.2
        (isClassMultiplicity_juxtapose hw θ.2 x.2 y.2 ((hfree x m _).2 rfl) (hn 0)) hχw)
    simp only [maslovDifference, Fin.sum_univ_one]
    linarith
  · have h := D.maslovIndex_loop_of_jumps hθ.1 m (hν θ) ((hfree θ m _).2 rfl)
    have := hnonneg y
    show -ν y ≤ -ν θ
    omega

/-- **A minus cycle.**  With periodic classes of all jumps at `θ` of top degree, `θ` is a cycle of
the minus complex of its pair when it is one of the hat complex. -/
theorem minusDifferential_eq_zero_of_isTopOfDegree (hk : Q.k = 1) (m : Fin Q.k)
    {θ : Q.Generator 1 2} (hθ : HS.HasPrescribedJumps Q θ) (htop : IsTopOfDegree Q θ)
    {J : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hhat : (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0) :
    minusDifferential (range ∘ Q.curve 1) (range ∘ Q.curve 2) (fun _ : Fin 1 => Q.w m) J
      (Finsupp.single θ 1) = 0 := by
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  have : Finite ↥(torus (range ∘ Q.curve 1) ∩ torus (range ∘ Q.curve 2)) :=
    (Q.pair 1 2 (by decide)).finite_generator
  obtain ⟨M, hM, hMθ⟩ := exists_grading_of_isTopOfDegree hk m hθ htop
  refine MinusTriangle.minusDifferential_eq_zero_of_top hM hMθ ?_
  rwa [← Grid.hatDifferential_eq_one (D := Q.pair 1 2 (by decide)) m]

/-- **A cycle of every multiplicity.**  With periodic classes of all jumps at `θ` of top degree,
the discs of index one of each multiplicity at the basepoint that leave `θ` are evenly many when
`θ` is a cycle of the hat complex. -/
theorem levelCount_eq_zero_of_isTopOfDegree (hk : Q.k = 1) (m : Fin Q.k)
    {θ : Q.Generator 1 2} (hθ : HS.HasPrescribedJumps Q θ) (htop : IsTopOfDegree Q θ)
    {J : ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
      TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x}
    (hhat : (Q.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
    (y : Q.Generator 1 2) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ Q.curve 1) (range ∘ Q.curve 2) (Q.w m) J
      θ.1 y.1 n = 0 := by
  have : Subsingleton (Fin Q.k) := hk ▸ inferInstance
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ Q.curve 1) ∩
      torus.model SymmetricProductSpace.mk (range ∘ Q.curve 2)) :=
    (Q.pair 1 2 (by decide)).finite_generator
  obtain ⟨M, hM, hMθ⟩ := exists_grading_of_isTopOfDegree hk m hθ htop
  rw [levelCount]
  split_ifs with hn
  · rfl
  by_contra hne
  obtain ⟨φ, hμ, ⟨-, hw⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  have h := hM θ y φ 1 (fun _ => n) hμ fun _ => (hw n).2 rfl
  simp only [maslovDifference, Fin.sum_univ_one] at h
  have := hMθ y
  obtain rfl : n = 0 := by omega
  refine hne ?_
  exact ((HatDifferential.diskCount_congr fun _ _ => and_congr_right fun _ =>
    ⟨fun h i => Subsingleton.elim m i ▸ h, fun h => h m⟩).trans
      (HatDifferential.single_apply θ y).symm).trans (DFunLike.congr_fun hhat y)

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

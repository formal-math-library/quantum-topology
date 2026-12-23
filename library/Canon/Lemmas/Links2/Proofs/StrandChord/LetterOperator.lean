import Canon.Lemmas.Links2.Proofs.StrandChord.KZAssociator
import Canon.Lemmas.Links2.Proofs.StrandChord.NestedCups
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterValue

/-!
# Letters of braids closed by nested cups in a Banach algebra

The proofs on the Kontsevich integral of a braid closed by nested cups work in a Banach algebra.
They take one element `S u v` of the algebra for each pair of strands, and
`Canon.Kontsevich.ClosedBraid.letterOperator S i b` is the value of a letter at this family.  The
official value of a letter is a series of chord diagrams, the integral of a diagram with the
brackets of nested cups for the Knizhnik–Zamolodchikov associator.  Every algebra map to a Banach
algebra for which only finitely many terms of a series count carries the official value to the one
of the proofs.

## Main results

* `Published2.Links.NestedCups.letterOperator_eq`: the value of a letter.
-/

noncomputable section

open StrandChord GradedCompletion
open Canon.FiniteType (ChordSeries)
open Canon.FiniteType.CupTree (letterValue)
open Canon.Kontsevich.ClosedBraid (letterOperator realizes_letterOperator)
open CompletedChordAlgebra (ofDiagram component_ofDiagram pull)
open Published2.Links.BracketedBraid (IsBraid strandSeries up)
open Published2.Links.StrandWords
open StandardForms.AssociatorIndependence (TangleDiagram)

namespace Published2.Links.NestedCups

/-- The values of the series without constant term form a nilpotent space. -/
theorem isNilpotentSpace_map {A 𝔸 : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}
    [SetLike.GradedMonoid 𝒜] [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {N : ℕ}
    {F : GradedCompletion 𝒜 →ₐ[ℂ] 𝔸} (hF : ∀ x ∈ degreeGE 𝒜 N, F x = 0) :
    Canon.NilpotentODE.IsNilpotentSpace ((degreeGE 𝒜 1).map F.toLinearMap) N where
  mul_le := Submodule.mul_le.2 (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, degreeGE_antitone 𝒜 (by omega) (mul_mem_degreeGE hx hy), map_mul F x y⟩)
  pow_eq_bot := by
    have h (k : ℕ) : (degreeGE 𝒜 1).map F.toLinearMap ^ k ≤ (degreeGE 𝒜 k).map F.toLinearMap := by
      induction k with
      | zero =>
        rw [pow_zero, Submodule.one_le]
        exact ⟨1, by simp, map_one F⟩
      | succ k ih =>
        rw [pow_succ]
        refine (mul_le_mul_left ih _).trans (Submodule.mul_le.2 ?_)
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_mem_degreeGE hx hy, map_mul F x y⟩
    refine eq_bot_iff.2 ((h N).trans ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hF x hx

variable {m N : ℕ}

/-- The chords between the strands of nested cups. -/
theorem pull_singleChord {u v : Fin ((m + 1) + (m + 1))} (h : u ≠ v) :
    pull ℂ (fun c => some (strandEquiv m c)) (chordSeriesEquiv ℂ _ (ChordSeries.singleChord u v)) =
      ofDiagram ℂ (Diagram.chord ((strandEquiv m).symm u) ((strandEquiv m).symm v)) := by
  have hf (x : Fin ((m + 1) + (m + 1))) :
      Finset.univ.filter (fun c => some (strandEquiv m c) = some x) = {(strandEquiv m).symm x} := by
    ext c
    simp [Equiv.eq_symm_apply]
  rw [chordSeriesEquiv_singleChord]
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.component_pull, component_ofDiagram, component_ofDiagram,
    Diagram.degree_chord, Diagram.degree_chord]
  split_ifs
  · rw [ChordAlgebra.pull_of_chord ℂ _ h, hf, hf, Finset.sum_singleton, Finset.sum_singleton]
  · exact map_zero _

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {F : CompletedChordAlgebra ℂ (Fin (nest m).length) →ₐ[ℂ] 𝔸}
  {S : Fin ((m + 1) + (m + 1)) → Fin ((m + 1) + (m + 1)) → 𝔸}

/-- **The value of a letter.**  Let `F` be an algebra map from the official algebra of series of
chord diagrams to a Banach algebra that vanishes on the series that begin in some degree `N`, and
let `2πi (S u v)` be the value of the chord between the strands `u` and `v` of `m + 1` nested cups.
Then the value of a letter at the family `S` is the value of the official integral of every diagram
of this letter with the brackets of the cups above and below. -/
theorem letterOperator_eq (hF : ∀ x ∈ degreeGE _ N, F x = 0)
    (hS : ∀ u v, F (ofDiagram ℂ (Diagram.chord ((strandEquiv m).symm u) ((strandEquiv m).symm v))) =
      (2 * Real.pi * Complex.I : ℂ) • S u v) (a : Fin (m + 1 - 1) × Bool)
    {T : TangleDiagram (up (nest m)) (up (nest m)) (nest m).length 0}
    (hT : IsBraid T [letter m a]) :
    letterOperator S a.1 a.2 = F ((strandSeries ℂ _).symm (T.integral kzAssociator)) := by
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hF' : ∀ x ∈ degreeGE (ChordAlgebra.degreePart ℂ (Fin (nest m).length)) (N + 1), F x = 0 :=
    fun x hx => hF x (degreeGE_antitone _ N.le_succ hx)
  have hΦ : IsAssociator ℂ (chordSeriesEquiv ℂ 3 Canon.FiniteType.kzAssociator) :=
    chordSeriesEquiv_kzAssociator ▸ kzAssociator_isAssociator
  -- a combination of words in the chords that agrees with the series of the letter up to degree `N`
  obtain ⟨h, hh, hy⟩ := realizes_letterOperator (isNilpotentSpace_map hF')
    (R := fun u v => (2 * Real.pi * Complex.I : ℂ) • S u v) (fun u v => by
      rw [← hS]
      exact ⟨_, mem_degreeGE.2 fun d hd => by
        rw [component_ofDiagram, Diagram.degree_chord, if_neg (by omega)], rfl⟩) a.1 a.2
  let G : ChordSeries ℂ ((m + 1) + (m + 1)) →ₐ[ℂ] 𝔸 :=
    (F.comp (pull ℂ fun c => some (strandEquiv m c))).comp
      (chordSeriesEquiv ℂ ((m + 1) + (m + 1)) :
        _ →ₐ[ℂ] CompletedChordAlgebra ℂ (Fin ((m + 1) + (m + 1))))
  have hG : G (letterValue Canon.FiniteType.kzAssociator a.1 a.2) =
      G (ChordSeries.chordLift h) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hF' _ (CompletedChordAlgebra.pull_mem_degreeGE ℂ _ (mem_degreeGE.2 fun d hd => ?_))
    refine (Completion.component_equiv (hφ := chordSumEquiv_mem_degreePart ℂ) d _).trans ?_
    rw [hy d hd, map_zero]
  have hG' : G (ChordSeries.chordLift h) =
      ChordSeries.familyLift (fun u v => (2 * Real.pi * Complex.I : ℂ) • S u v) h := by
    refine AlgHom.congr_fun (φ₁ := G.comp ChordSeries.chordLift)
      (FreeAlgebra.hom_ext (funext fun p => ?_)) h
    refine (congrArg G (FreeAlgebra.lift_ι_apply _ p)).trans
      (Eq.trans ?_ (FreeAlgebra.lift_ι_apply _ p).symm)
    exact (congrArg F (pull_singleChord p.2)).trans (hS _ _)
  rw [← chordSeriesEquiv_kzAssociator, integral_eq_letterValue hΦ a hT,
    LinearEquiv.symm_apply_apply]
  refine Eq.trans ?_ (hG.trans (hG'.trans hh)).symm
  simp only [inv_smul_smul₀ hc]

end Published2.Links.NestedCups

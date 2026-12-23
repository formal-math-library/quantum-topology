/-
Lemmas only: the character of the line of a torsion part from its plus homology.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.GradedLine
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Continuation
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Square

/-!
# The character of a torsion part from its plus homology

Let the signed discs of a torsion part have one line over the Laurent polynomials in one variable.
The variable acts trivially on the line, unless the `HF⁺` of the signed counts has no towers and is
not finitely generated.

## Main results

* `FloerTheory.TwistedInfinity.exists_degree_part`: the degree of a torsion part.
* `FloerTheory.TwistedInfinity.map_laurentUnit_eq_one_of_plus`: the variable acts trivially.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FloerAnalysis.FlavourLevels (IsPlusRegular PlusPath)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {P : PointedDiagram} (hk : P.k = 1) {x : P.Generator} (hx : IsTorsionAt P x) (i : Fin P.k)
  {J : PlusPath P}

include hk hx

/-- A torsion part has a degree that every disc lowers by one. -/
theorem exists_degree_part :
    ∃ M : part P x → ℤ, ∀ (a b : part P x) (t : Disc P.lower P.upper J a.1 b.1) (n : ℤ),
      IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w i) t.1.1 n →
        M a - M b + 2 * n = 1 := by
  choose m hm using fun a : part P x => a.2
  have : Subsingleton (Fin P.k) := by rw [hk]; infer_instance
  have : Unique (Fin P.k) := uniqueOfSubsingleton i
  refine ⟨fun a => -m a, fun a b t n hn => ?_⟩
  have h : P.HasDegreeDifference a.1 b.1 (maslovDifference 1 fun _ : Fin P.k => n) :=
    ⟨t.1.1, 1, _, t.1.2, fun j => Subsingleton.elim i j ▸ hn, rfl⟩
  have := (isGradedSet_part hx x ⟨0, P.hasDegreeDifference_self x⟩ b.1 b.2).unique (hm b)
    ((hm a).trans h)
  simp only [maslovDifference, Finset.univ_unique, Finset.sum_singleton] at this ⊢
  omega

/-- **The variable acts trivially on the line** of a torsion part, if `HF⁺` of its signed counts is
finitely generated or has towers. -/
theorem map_laurentUnit_eq_one_of_plus (hadm : P.IsAdmissible) {A : AnalyticData P}
    (hJ : IsPlusRegular A J) (os : TamedSystem P) {q : Fin (1 + 1) → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) [Fintype (part P x)]
    {χ : Laurent 1 →+* ℤ}
    (h : HasOneLine χ (signedTwistedMatrix os J q (laurentTurns 1) (part P x)))
    (hplus : ¬ Module.Finite ℤ (levelHomology (tamedCount os i J (part P x)) Flavour.plus.levels) →
      ¬ HasNoTowers (levelHomology (tamedCount os i J (part P x)) Flavour.plus.levels)) :
    χ (laurentUnit 0 : (Laurent 1)ˣ) = 1 := by
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨M, hM⟩ := exists_degree_part (J := J) hk hx i
  obtain ⟨H, hc⟩ := isGradedBy_tamedCount os i hJ.1 hM
  let θ : Laurent 1 →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (Fin 1 → ℤ) 1).toRingHom
  have hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1 := by simp [θ, laurentUnit]
  refine h.map_laurentUnit_eq_one (signedTwistedMatrix_mul_self A hk hadm hJ.1 hJ.2 os hx hq _) hθ H
    (fun b a => (Eq.trans ?_ (hc a b).symm)) hplus
  have := A.finite_disc_of_strong (by norm_num) ENNReal.ofNat_ne_top hk
    (hasStrongDomainAntichain_of_isGradedSet hk hadm (isGradedSet_part hx)) hJ.1 hJ.2 a.2 b.2
  refine (θ.toAddMonoidHom.map_finsum (Set.toFinite _)).trans (finsum_congr fun t => ?_)
  simp [FloerAnalysis.Weighted.weight, map_laurentTurns (Fin.forall_fin_one.2 hθ)]

end FloerTheory.TwistedInfinity

/-
Families over the strip between two paths as joinings of the paths.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# Families over the strip and joinings of paths

A joining of two paths by paths of the data is a family over the strip between them.  A family over
the strip `[0, 1] × ℝ` may take any values at other arguments, and after a change of these values it
is a joining of its ends by paths of the data.  The moduli spaces do not see the change.

## Main results

* `FurtherTheory.FloerNaturality.isStripFamily_of_isPathJoining`: joinings are families.
* `FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily`: families are joinings.
* `FurtherTheory.FloerNaturality.continuationModuli_congr`: only the family over the strip matters.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

section Moduli

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {K K' : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X} {x y : X}

/-- The moduli spaces of two families that agree over the strip are equal. -/
theorem continuationModuli_congr (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = K' s t)
    (φ : WhitneyClass Tα Tβ x y) :
    continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ =
      continuationModuli 𝓘(ℝ, Fin d → ℂ) K' Tα Tβ x y φ := by
  have hfam : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K ↔
      IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K' :=
    and_congr (forall₂_congr fun s hs => by simp only [h s hs])
      (contMDiffOn_congr fun a ha => by simp only [h _ ha.1.1])
  ext u
  refine and_congr hfam (exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
    (forall₂_congr fun z hz => ?_)))
  rw [h _ (MultiplicityPositive.stripCoordinate_mem_Icc hz)]

end Moduli

open FloerAnalysis.Continuation (IsPathJoining)

variable {D : PointedDiagram} (A : AnalyticData D)
  {J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}

/-- A joining of two paths by paths of the data is a family over the strip between them. -/
theorem isStripFamily_of_isPathJoining
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : IsPathJoining K J J' T) (hK : ∀ t, A.IsPath (K t)) :
    IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric univ J J' T
      fun s t => K t s :=
  ⟨h.isAlmostComplexFamily, fun s hs t =>
    ⟨⟨⟨A.isData, isNearlySymmetricPathFor_const (hK t) hs⟩, mem_univ _⟩,
      fun ht => congrFun (h.eq_bot t ht.le) s, fun ht => congrFun (h.eq_top t ht.le) s⟩⟩

variable {U : Set (EndomorphismField 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {K : StripFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **A family over the strip joins its ends by paths of the data**, after a change of its values
off the strip, from time `-(|T| + 1)` to time `|T| + 1`. -/
theorem exists_isPathJoining_abs_of_isStripFamily
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric U J J' T
      K) :
    ∃ N : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      IsPathJoining N J J' (|T| + 1) ∧ (∀ t, A.IsPath (N t)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N t s = K s t := by
  classical
  obtain ⟨⟨hsq, hsm⟩, hK⟩ := h
  let N : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) := fun t s =>
    if s ∈ Icc (0 : ℝ) 1 then K s t else if t ≤ 0 then J s else J' s
  have hN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N t s = K s t := fun s hs t => if_pos hs
  have hpath : ∀ t, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (N t) := fun t =>
    ⟨fun s hs x v => by rw [hN s hs]; exact hsq s hs t x v,
      (hsm.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk contMDiff_snd).contMDiffOn
        fun a ha => ⟨⟨ha.1, mem_univ t⟩, mem_univ _⟩).congr fun a ha => by rw [hN _ ha.1]; rfl⟩
  refine ⟨N, ⟨hpath, fun t ht => funext fun s => ?_, fun t ht => funext fun s => ?_,
    fun x₀ => ?_⟩, fun t => ⟨hpath t, fun s hs x hx v => ?_, fun s hs q hq v w hv he => ?_⟩, hN⟩
  · have hT := neg_le_abs T
    have hT' := le_abs_self T
    have h0 := abs_nonneg T
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [hN s hs, ((hK s hs t).2.1 (by linarith))]
    · simp only [N, if_neg hs, if_pos (show t ≤ 0 by linarith)]
  · have hT := le_abs_self T
    have h0 := abs_nonneg T
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [hN s hs, ((hK s hs t).2.2 (by linarith))]
    · simp only [N, if_neg hs, if_neg (show ¬ t ≤ 0 by linarith)]
  · refine ((contDiffOn_coefficients_family (J := fun a : ℝ × ℝ => K a.1 a.2) hsm x₀).comp
      (f := fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => ((a.2.1, a.1), a.2.2))
      (by fun_prop) fun a ha => ⟨⟨ha.2.1, mem_univ _⟩, ha.2.2⟩).congr fun a ha => ?_
    simp only [PathCoefficients.coefficients, hN _ ha.2.1]
    rfl
  · rw [hN s hs]
    exact (hK s hs t).1.1.2.2.1 0 ⟨le_rfl, zero_le_one⟩ x hx v
  · rw [hN s hs] at he
    exact (hK s hs t).1.1.2.2.2 0 ⟨le_rfl, zero_le_one⟩ q hq v w hv he

/-- A family over the strip joins its ends by paths of the data, after a change of its values off
the strip. -/
theorem exists_isPathJoining_of_isStripFamily
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric U J J' T
      K) :
    ∃ (N : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (R : ℝ),
      IsPathJoining N J J' R ∧ (∀ t, A.IsPath (N t)) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N t s = K s t :=
  have ⟨N, hN⟩ := exists_isPathJoining_abs_of_isStripFamily A h
  ⟨N, _, hN⟩

end FurtherTheory.FloerNaturality

end

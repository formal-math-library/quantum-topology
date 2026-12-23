/-
Homotopies of paths of almost complex structures: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Published2.AlmostComplexPath.Basic

/-!
# Homotopies of paths of almost complex structures

A continuation map is defined by a family of almost complex structures that joins two paths.  The
proofs take a path for every time, with smooth coefficients in every chart; officially the family is
smooth on the tangent bundle.  A path is a function of every real number `s`, but only `0 ≤ s ≤ 1`
matters.  The proofs ask the family to agree with the two paths at the ends for every `s`, the
official notion for `0 ≤ s ≤ 1`.  This is the only difference.

## Main statements

* `Published2.Links.AlmostComplexPath.isPathJoining_iff`: the two notions.
* `Published2.Links.AlmostComplexPath.isHomotopy_iff_exists_isPathJoining`: up to the values for `s`
  outside the interval every official homotopy is one of the proofs.
-/

open FloerAnalysis.Continuation HeegaardFloer HeegaardFloer.PathCoefficients Set
open scoped Manifold ContDiff

namespace Published2.Links.AlmostComplexPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

/-- **Homotopies of paths.**  A family of paths joins `J₀` to `J₁` in the sense of the proofs
exactly when it is an official homotopy from `J₀` to `J₁` and agrees with the two paths at the ends
also for `s` outside the interval from zero to one. -/
theorem isPathJoining_iff {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X} :
    IsPathJoining K J₀ J₁ T ↔
      AlmostComplexPath.IsHomotopy T J₀ J₁ (fun s t => K t s) ∧
        ∀ s ∉ Icc (0 : ℝ) 1, ∀ t, (t ≤ -T → K t s = J₀ s) ∧ (T ≤ t → K t s = J₁ s) := by
  constructor
  · intro h
    have hs : ∀ s t, (t ≤ -T → K t s = J₀ s) ∧ (T ≤ t → K t s = J₁ s) := fun s t =>
      ⟨fun ht => congrFun (h.eq_bot t ht) s, fun ht => congrFun (h.eq_top t ht) s⟩
    exact ⟨⟨h.isAlmostComplexFamily, fun s _ => hs s⟩, fun s _ => hs s⟩
  · rintro ⟨⟨⟨hsq, hsm⟩, hin⟩, hout⟩
    have hs : ∀ s t, (t ≤ -T → K t s = J₀ s) ∧ (T ≤ t → K t s = J₁ s) := fun s =>
      if h : s ∈ Icc (0 : ℝ) 1 then hin s h else hout s h
    have hc : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => coefficients (K a.1) x₀ a.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) := fun x₀ =>
      (FloerAnalysis.contDiffOn_coefficients_family (J := fun z : ℝ × ℝ => K z.2 z.1) hsm x₀).comp
        (f := fun a : ℝ × (ℝ × E) => ((a.2.1, a.1), a.2.2)) (by fun_prop)
        fun a ha => ⟨⟨ha.2.1, mem_univ _⟩, ha.2.2⟩
    refine ⟨fun t => ?_, fun t ht => funext fun s => (hs s t).1 ht,
      fun t ht => funext fun s => (hs s t).2 ht, hc⟩
    exact FloerAnalysis.isAlmostComplexPath_of_contDiffOn_coefficients (fun s hs => hsq s hs t)
      fun x₀ => (hc x₀).comp (f := fun a => (t, a)) (by fun_prop) fun a ha => ⟨mem_univ _, ha⟩

omit [FiniteDimensional ℝ E] in
/-- An official homotopy may be changed for `s` outside the interval from zero to one. -/
theorem isHomotopy_congr
    {K K' : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : AlmostComplexPath.IsHomotopy T J₀ J₁ K) (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K' s t = K s t) :
    AlmostComplexPath.IsHomotopy T J₀ J₁ K' := by
  obtain ⟨⟨hsq, hsm⟩, hend⟩ := h
  refine ⟨⟨fun s hs t => hK s hs t ▸ hsq s hs t, hsm.congr fun a ha => ?_⟩,
    fun s hs t => hK s hs t ▸ hend s hs t⟩
  rw [hK a.1.1 ha.1.1]

/-- **Every official homotopy comes from the proofs.**  For a positive time `T`, a family is an
official homotopy from `J₀` to `J₁` exactly when it agrees, for `s` between zero and one, with a
family that joins the two paths in the sense of the proofs. -/
theorem isHomotopy_iff_exists_isPathJoining (hT : 0 < T)
    {K : ℝ → ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    AlmostComplexPath.IsHomotopy T J₀ J₁ K ↔ ∃ K' : ℝ → EndomorphismPath 𝓘(ℝ, E) X,
      IsPathJoining K' J₀ J₁ T ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K' t s = K s t := by
  classical
  constructor
  · intro h
    refine ⟨fun t s => if s ∈ Icc (0 : ℝ) 1 then K s t else if t ≤ -T then J₀ s else J₁ s,
      isPathJoining_iff.2 ⟨isHomotopy_congr h fun s hs t => if_pos hs, fun s hs t => ⟨fun ht => ?_,
        fun ht => ?_⟩⟩, fun s hs t => if_pos hs⟩
    · rw [if_neg hs, if_pos ht]
    · rw [if_neg hs, if_neg (by linarith)]
  · rintro ⟨K', h, hK⟩
    exact isHomotopy_congr (isPathJoining_iff.1 h).1 fun s hs t => (hK s hs t).symm

end Published2.Links.AlmostComplexPath

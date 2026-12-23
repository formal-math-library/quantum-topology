/-
The degrees of the crossings of the circles of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelDegrees
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDiagram

/-!
# The degrees of the crossings of a thin triple

The lower and the thin circle of the torus cross twice, and the crossing at `-π / 2` has degree one
over that at `π / 2`.  Two other circles cross once.

## Main results

* `FurtherProofs.NeckTriangles.isCrossingDegree_thinCircles`: the degrees.
* `FurtherProofs.NeckTriangles.injOn_thinDegree`: the two crossings.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus

variable {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)

open Classical in
/-- The degree of a crossing of two circles of a thin triple. -/
def thinDegree (i j : Fin 3) (p : AngleTorus) : ℤ :=
  if i = 0 ∧ j = 1 ∧ p = proj (π / 2 : ℝ) then -1 else 0

/-- **The degrees of the crossings** of the circles of a thin triple. -/
theorem isCrossingDegree_thinCircles {i j : Fin 3} (hij : i < j) :
    (thinCircles h0 h1 hq).IsCrossingDegree i j (thinDegree i j) := by
  have hh : |h| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun p r => ?_, fun p hp r hr => ?_⟩
  · simp only [thinCircles, thinDegree]
    by_cases hi : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hi
      generalize proj ((π / 2 : ℝ) : ℂ) = a
      by_cases hp : p = a <;> by_cases hr : r = a <;> simp [hp, hr]
    · rw [if_neg hi, if_neg fun h => hi ⟨h.1, h.2.1⟩, if_neg fun h => hi ⟨h.1, h.2.1⟩, sub_self]
  let E := (thinDiagram h0 h1 hq).pair i j hij.ne
  let C := (thinCircles h0 h1 hq).circle
  have hmem : ∀ p ∈ range (C i) ∩ range (C j),
      (SymmetricProductSpace.mk fun _ => p) ∈ torus (range ∘ E.lower) ∩ torus (range ∘ E.upper) :=
    fun p hp => ⟨⟨fun _ => p, fun _ => hp.1, rfl⟩, ⟨fun _ => p, fun _ => hp.2, rfl⟩⟩
  suffices hd : ∃ d, E.HasDegreeDifference ⟨_, hmem p hp⟩ ⟨_, hmem r hr⟩ d from
    hd.elim fun d h => ⟨h.choose⟩
  by_cases hpr : p = r
  · subst hpr
    exact ⟨0, PointedDiagram.hasDegreeDifference_self _⟩
  obtain ⟨c01, c12, c02⟩ := thinTriple_crossings h0.ne' hh (p := p)
  obtain ⟨d01, d12, d02⟩ := thinTriple_crossings h0.ne' hh (p := r)
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
    by_contra hne
    have : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 2 := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hpr ((c12 hp.1 hp.2).trans (d12 hr.1 hr.2).symm),
      hpr ((c02 hp.1 hp.2).trans (d02 hr.1 hr.2).symm)]
  -- the two crossings of the lower and the thin circle are joined by a disc
  obtain ⟨e₀, he₀, -⟩ := exists_thinDiscs h0 (by linarith : h ≤ 1)
  obtain ⟨w0, w1, t0, t1⟩ := (he₀ 0).1
  have key : ∀ a b (ha) (hb), a = proj (-(π / 2 : ℝ)) → b = proj (π / 2 : ℝ) →
      ∃ d, E.HasDegreeDifference ⟨SymmetricProductSpace.mk fun _ => a, ha⟩
        ⟨SymmetricProductSpace.mk fun _ => b, hb⟩ d := by
    rintro _ _ ha hb rfl rfl
    let φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
        (SymmetricProductSpace.mk fun _ => proj (-(π / 2 : ℝ)))
        (SymmetricProductSpace.mk fun _ => proj (π / 2 : ℝ)) :=
      Quot.mk _ ⟨⟨fun z => SymmetricProductSpace.mk fun _ => e₀ 0 z,
        SymmetricProductSpace.mk.continuous.comp (continuous_pi fun _ => (e₀ 0).continuous)⟩,
        fun z hz => congrArg (fun a => SymmetricProductSpace.mk fun _ => a) (w0 z hz),
        fun z hz => congrArg (fun a => SymmetricProductSpace.mk fun _ => a) (w1 z hz),
        fun z hz h => ⟨fun _ => e₀ 0 z, fun _ => t0 z hz h, rfl⟩,
        fun z hz h => ⟨fun _ => e₀ 0 z, fun _ => t1 z hz h, rfl⟩⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex E.isCurveFamily_lower
      E.isCurveFamily_upper E.crosses φ
    exact ⟨_, FloerTheory.AbsoluteGrading.hasDegreeDifference_of_class (D := E) rfl (0 : Fin 1)
      (x := ⟨_, ha⟩) (y := ⟨_, hb⟩) φ hμ ((hf _ (E.w_notMem (0 : Fin 1)) _).2 rfl)⟩
  rcases c01 hp.1 hp.2 with hp' | hp' <;> rcases d01 hr.1 hr.2 with hr' | hr'
  · exact absurd (hp'.trans hr'.symm) hpr
  · exact key _ _ _ _ hp' hr'
  · exact (key _ _ _ _ hr' hp').imp' Neg.neg fun d h => h.symm
  · exact absurd (hp'.trans hr'.symm) hpr

include h0 h1 in
/-- The crossings of the lower and the thin circle have different degrees. -/
theorem injOn_thinDegree :
    InjOn (thinDegree 0 1) (range (thinTriple h 0) ∩ range (thinTriple h 1)) := by
  intro p hp r hr hpr
  have hp' := (thinTriple_crossings h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)).1 hp.1 hp.2
  have hr' := (thinTriple_crossings h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)).1 hr.1 hr.2
  simp only [thinDegree] at hpr
  generalize proj ((π / 2 : ℝ) : ℂ) = a at hpr hp' hr'
  by_cases hpa : p = a <;> by_cases hra : r = a <;> simp [hpa, hra] at hpr
  exacts [hpa.trans hra.symm, (hp'.resolve_right hpa).trans (hr'.resolve_right hra).symm]

end FurtherProofs.NeckTriangles

end

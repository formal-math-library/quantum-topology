/-
A functional of the jumps of the periodic domains of a winding read at one point.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Admissibility

/-!
# A functional of jumps as a value at a point

Let all circles of a winding frame be wound `n` times.  The value of a periodic domain at a point of
a wound band is a multiple, of at most `n`, of its exponent in that direction.  So a functional of
the jumps across the lower circles that is small and vanishes on all directions but one is the value
at a point.

## Main results

* `FloerTheory.TwistedInfinity.dotProduct_eq_sum_exponent`: functionals of jumps.
* `FloerTheory.TwistedInfinity.exists_point_of_vector`: the point.
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The jumps of a periodic domain of a winding** pair with a vector as the sum of those of the
frame, by the exponents. -/
theorem dotProduct_eq_sum_exponent (hw : F.IsWinding n h) {A : Finset (Fin k)} {v : Fin d → ℤ}
    {c : Fin k → ℤ} (hv : ∀ b ∈ A, ∀ x,
      (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
        HasJump (F.periodic b) (F.lower i) θ (x i)) → x ⬝ᵥ v = c b) {f : X → ℤ} {x : Fin d → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    (hx : ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet (F.family A n h) →
      HasJump f (F.lower i) θ (x i)) : x ⬝ᵥ v = ∑ b ∈ A, F.exponent f b * c b := by
  have := F.isOfType.compactSpace
  have hα := F.isCurveFamily_lower
  have hβ := hw.isSmallTranslate.isCurveFamily A
  obtain ⟨P, x', y, -, -, hspan, hPj, hy⟩ := hw.exists_periodicBasis A
  have hxx : x = ∑ b ∈ A, F.exponent f b • x' b := funext fun i => by
    have hc := hw.isSmallTranslate.crosses_lower_family A
    obtain ⟨u, hu⟩ := GradingAgreement.exists_not_mem_union hα hβ hβ hc hc i
    rw [union_self] at hu
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    refine (hx i θ hu).unique ?_
    filter_upwards [(Filter.eventually_all_finset A).2 fun b hb => (hPj b hb i θ).1 hu,
      Stab.eventually_sidePoint_mem_offCurves hα hβ fun l h => hu (mem_iUnion.2 ⟨l, h⟩)]
      with ε hε hoff
    rw [Finset.sum_apply, hspan f hf _ hoff.1, hspan f hf _ hoff.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b hb => by rw [← mul_sub, hε b hb]; rfl
  rw [hxx, sum_dotProduct]
  exact Finset.sum_congr rfl fun b hb => by
    rw [smul_dotProduct, smul_eq_mul, hv b hb (x' b) fun i θ => ((hy b).2 i θ).1]

/-- **A functional of the jumps is the opposite of the value at a point**, if it takes on the
periodic domains of the frame at most one value other than zero, and that is less than the number of
turns.  The winding is admissible there. -/
theorem exists_point_of_vector (hw : F.IsWinding n h) (hd : 0 < d) (hn : n ≠ 0)
    {A : Finset (Fin k)} (hA : A = Finset.univ) {v : Fin d → ℤ} {c : Fin k → ℤ}
    (hc : ∀ i j, c i ≠ 0 → c j ≠ 0 → i = j) (hcn : ∀ i, |c i| < |n|)
    (hv : ∀ b x, (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic b) (F.lower i) θ (x i)) → x ⬝ᵥ v = c b) :
    ∃ (w : X) (hwo : w ∉ circleSet F.lower ∪ circleSet (F.family A n h)),
      (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) w hwo).IsAdmissible ∧
      ∀ (f : X → ℤ) (x : Fin d → ℤ),
        IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f →
        (∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet (F.family A n h) →
          HasJump f (F.lower i) θ (x i)) → f w = -(x ⬝ᵥ v) := by
  classical
  subst hA
  have hdot {f : X → ℤ} {x : Fin d → ℤ} := dotProduct_eq_sum_exponent (f := f) (x := x) hw
    (A := Finset.univ) fun b _ => hv b
  by_cases h0 : ∃ i, c i ≠ 0
  · obtain ⟨i, hi⟩ := h0
    refine ⟨F.tipPoint n (c i) i, hw.tipPoint_notMem _ i _ (hcn i).le
      (Or.inl (Finset.mem_univ i)), hw.isAdmissible_tipPoint hd _ (Finset.mem_univ i) (hcn i),
      fun f x' hf hx' => ?_⟩
    rw [hw.apply_tipPoint hf (Finset.mem_univ i) (hcn i).le, hdot hf hx',
      Finset.sum_eq_single i (fun b _ hb => by
        rw [not_ne_iff.1 fun h' => hb (hc b i h' hi), mul_zero])
        fun h => absurd (Finset.mem_univ i) h, mul_comm]
  · push Not at h0
    refine ⟨F.z, hw.z_notMem _, hw.isAdmissible hd hn _, fun f x' hf hx' => ?_⟩
    rw [hdot hf hx', hf.2.1 F.z (mem_singleton _)]
    simp [h0]

end FloerTheory.TwistedInfinity

end

/-
Bubbling of continuation discs changes the domain of a chain by a positive constant.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.BubbledContinuation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.DomainIdentity

/-!
# The domain of a bubbled chain of continuation discs

On a diagram with one basepoint whose circles have dual maps to the circle let `K` join the paths
`J₀` and `J₁`.  Continuation discs of one domain with unbounded gradient leave a chain of discs
of `J₀`, of `J₁` and of the continuation equation whose domains sum, off the curves, to that
domain less a positive constant.  No grading is used.

## Main result

* `FloerAnalysis.Continuation.exists_bubbled_chain_domain`: the chain and the constant.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Continuation

open _root_.FloerAnalysis _root_.FloerAnalysis.Continuation
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  [Subsingleton (Fin D.k)] {N : ℕ}
  {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}

/-- **The domain of a bubbled chain of continuation discs.**  Continuation discs between `x` and
`y` of one domain, with bounded Dirichlet integral and gradient tending to infinity, give a chain
from `x` to `y` of non-constant discs of the two paths and of continuation discs whose
multiplicities off the curves sum to theirs less one positive constant. -/
theorem exists_bubbled_chain_domain (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (k : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, (v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
              (∃ z z', v i z ≠ v i z') ∨
          v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
              (∃ z z', v i z ≠ v i z') ∨
          v i ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (p i.castSucc).1
            (p i.succ).1 (ψ i))) ∧ 1 ≤ k ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ n : Fin l → ℤ,
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (n i)) ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, n i + k) := by
  obtain ⟨C₁, hC₁, htame⟩ := exists_taming A h hK
  obtain ⟨l, p, v, idx, ψ, k, hp0, hp1, hv, hk⟩ := A.exists_bubbled_family_domain Tg
    (isStructureFamily_translates A h hK)
    (fun r z hz => by
      obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
      rw [hτ]
      exact (hK τ).2.1 z.1 hz.1)
    hC₁
    (fun r z hz => by
      obtain ⟨τ, -, hτ⟩ := h.exists_translates_eq r z
      rw [hτ]
      exact fun q hq a b hab => (htame τ z.1 (Ioo_subset_Icc_self hz.1) q hq a b hab).2)
    (fun r τ => ⟨r + (τ : EReal), by
      rw [← translates_shift]
      funext z
      congr 1
      exact Prod.ext (add_zero _) rfl⟩)
    (fun r => by
      obtain ⟨a, -, χ, hχ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (r n)
      exact ⟨χ, a, hχ, fun q z hz z' hz' => h.tendsto_translates hlim q hz hz'⟩)
    i₀ hU hV (fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩) (r := fun _ => ((0 : ℝ) : EReal))
    (fun n => translates_zero (K := K) (J₀ := J₀) (J₁ := J₁) ▸
      Continuation.isStripSolution_stripForm A h hK (hu n))
    hdom hB hP hbig
  choose w hw using fun i =>
    exists_member_of_translates A h hK (hv i).1 (hv i).2.1 (hv i).2.2
  exact ⟨l, p, w, ψ, k, hp0, hp1, hw, hk⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Continuation

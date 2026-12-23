/-
Bubbling of discs changes the domain of a chain by a positive constant.
-/
import Canon.FloerAnalysis.DiskRegularity.Proofs
import Canon.Lemmas.FloerAnalysis.CPT.DiagramStrips
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.DomainIdentity

/-!
# The domain of a bubbled chain of discs

On a diagram with one basepoint whose circles have dual maps to the circle let holomorphic discs
between two generators have one domain and bounded Dirichlet integral, and let their gradients be
unbounded.  Then a chain of non-constant discs joins the generators whose domains sum, off the
curves, to that domain less a positive constant.  No grading is used.

## Main result

* `FloerAnalysis.AnalyticData.exists_bubbled_chain_domain`: the chain and the constant.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- **The domain of a bubbled chain of discs.**  Discs between `x` and `y` of one domain, with
bounded Dirichlet integral and gradient tending to infinity, give a chain of non-constant discs
from `x` to `y` whose multiplicities off the curves sum to theirs less one positive constant. -/
theorem exists_bubbled_chain_domain [Subsingleton (Fin D.k)] (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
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
      (K : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧ 1 ≤ K ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ n : Fin l → ℤ,
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (n i)) ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, n i + K) := by
  obtain ⟨F, ⟨-, -, hN, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hN hdiag hg hJ
  obtain ⟨l, p, v, idx, ψ, K, hp0, hp1, hv, hK⟩ := A.exists_bubbled_family_domain T
    (A.isStructureFamily_const hJ Unit) (fun _ z hz => hJ.2.1 z.1 hz.1) hC₁
    (fun _ z hz p hp a b h => (htame z.1 (Ioo_subset_Icc_self hz.1) p hp a b h).2)
    (fun _ τ => ⟨(), funext fun z => by simp⟩)
    (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz'⟩)
    i₀ hU hV (fun n => ⟨(hu n).2.1, (hu n).2.2.1⟩) (r := fun _ => ())
    (fun n => isStripSolution_stripForm (A.sq_apply_of_isPath hJ) (hu n).2.1 (hu n).2.2.2
      (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y (φ n) (u n) (hu n)).1)
    hdom hB hP hbig
  refine ⟨l, p, v, ψ, K, hp0, hp1, fun i => ?_, hK⟩
  obtain ⟨⟨hw, hcls⟩, hsol, hne⟩ := hv i
  exact ⟨⟨hJ.1, hw, hcls, isHolomorphicDisk_of_strip (A.sq_apply_of_isPath hJ)
    (fun _ _ => rfl) (hsol.contMDiffOn.mono fun z hz =>
      ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
    fun z hz => hsol.equation z ⟨mem_univ _, hz⟩⟩, hne⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

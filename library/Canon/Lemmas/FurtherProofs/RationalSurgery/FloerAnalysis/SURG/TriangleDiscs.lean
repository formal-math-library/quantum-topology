/-
Discs of graphs in bands and velocities along coordinate lines.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles

/-!
# Discs of graphs and velocities along coordinate lines

A graph in a band bounds a disc where the core of the band does, and a circle that runs along a
line of coordinates is transverse to another exactly when the area of the velocity of that other
one with the image of the direction of the line does not vanish.

## Main results

* `FloerAnalysis.Surgery.exists_disc_graphCircle`.
* `FloerAnalysis.Surgery.signedArea_ne_zero_of_line`.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Metric HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A graph bounds a disc where the core does.** -/
theorem exists_disc_graphCircle {M : Type*} [TopologicalSpace M] {A : Set M} {ι : S → M}
    (hι : Continuous ι) (hA : ∀ x, ι x ∈ A) {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ}
    (hh : Continuous h) (hper : Periodic h (2 * π))
    (hdisc : ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = ι (graphCircle G 0 u)) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ A ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = ι (graphCircle G h u) := by
  set H : ℝ × Circle → M := fun x => ι (graphCircle G (fun s => x.1 * h s) x.2) with hH
  have hq : IsOpenQuotientMap Circle.exp :=
    ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  have hHc : Continuous H := by
    refine (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.1 ?_
    refine (hι.comp (hG.contMDiff.continuous.comp (continuous_snd.prodMk
      (continuous_fst.mul (hh.comp continuous_snd))))).congr fun x => ?_
    exact congrArg ι (Manifold.circleDescent_exp
      (hG.periodic_graph (h := fun s => x.1 * h s) fun s => by simp only [hper s]) x.2).symm
  obtain ⟨D, hD, hDu⟩ := hdisc
  obtain ⟨D', hD', hD'u⟩ := MOV.exists_disc_of_homotopy hHc (fun τ _ u => hA _) ⟨D, hD,
    fun z u hz => (hDu z u hz).trans (by simp [hH, graphCircle])⟩
  exact ⟨D', hD', fun z u hz => (hD'u z u hz).trans (by simp [hH])⟩

/-- The velocity of a line of coordinates. -/
theorem curveVelocity_line {G : ℝ × ℝ → S} {x w : ℝ × ℝ} {s : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (x + s • w)) :
    curveVelocity (fun u => G (x + u • w)) s =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (x + s • w) w := by
  have hl : HasFDerivAt (fun u : ℝ => x + u • w) (ContinuousLinearMap.toSpanSingleton ℝ w) s :=
    ((hasDerivAt_id s).smul_const w).const_add x |>.hasFDerivAt.congr_fderiv (by simp)
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (f := fun u : ℝ => x + u • w) (g := G) s hG
    hl.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  rw [hl.hasMFDerivAt.mfderiv] at h
  exact h.trans (congrArg _ (show (1 : ℝ) • w = w from one_smul ℝ w))

/-- **Transversality to a line of coordinates.** -/
theorem signedArea_ne_zero_of_line [RiemannSurface S] {a c : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (htr : ∀ u v, a u = c v → (conj (velocity a u) * velocity c v).im ≠ 0)
    {G : ℝ × ℝ → S} {x w : ℝ × ℝ} (heq : ∀ s : ℝ, c (Circle.exp s) = G (x + s • w))
    {θ s : ℝ} (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (x + s • w))
    (hθ : a (Circle.exp θ) = G (x + s • w)) :
    signedArea (curveVelocity (fun φ => a (Circle.exp φ)) θ)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (x + s • w) w) ≠ 0 := by
  have h := htr (Circle.exp θ) (Circle.exp s) (hθ.trans (heq s).symm)
  rw [← curveVelocity_line hG, RegionIndex.curveVelocity_comp_exp ha, ← funext heq,
    RegionIndex.curveVelocity_comp_exp hc]
  intro h0
  refine h ?_
  simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h0 ⊢
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end

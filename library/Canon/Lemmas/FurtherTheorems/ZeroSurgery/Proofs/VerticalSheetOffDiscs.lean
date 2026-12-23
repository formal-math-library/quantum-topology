/-
Vertical sheets off two discs.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ProductCopy
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SheetOffDiscs
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalClass
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalConnected
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalEuler
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalMap

/-!
# Vertical sheets off two discs

A taut piece with onto germs is a product.  A map to the circle with connected level one in `R₊`
gives a sheet along the fibres, and this is moved off a disc in each part of the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_verticalSheet`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {Q : Piece M}

/-- A part of the edge without its sutures is connected if the part is. -/
private theorem isPreconnected_openPart {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : IsPreconnected {x | Q.height x = 0 ∧ 0 ≤ s * Q.sign x}) :
    IsPreconnected {x | Q.height x = 0 ∧ 0 < s * Q.sign x} := by
  obtain ⟨Φ, V, h0, -, hΦ, -, hBV, hlin⟩ := Q.exists_bandFlow
  let T : ℝ → M → M := fun ε x => Φ (s * max 0 (ε - s * Q.sign x)) x
  have hT {ε x} (h : ε ≤ s * Q.sign x) : T ε x = x := by
    show Φ (s * max 0 (ε - s * Q.sign x)) x = x
    rw [max_eq_left (by linarith), mul_zero, h0]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  set ε := min (min (s * Q.sign x) (s * Q.sign y)) 1
  have hε : 0 < ε := lt_min (lt_min hx.2 hy.2) one_pos
  refine ⟨T ε '' {x | Q.height x = 0 ∧ 0 ≤ s * Q.sign x}, ?_,
    ⟨x, ⟨hx.1, hx.2.le⟩, hT ((min_le_left _ _).trans (min_le_left _ _))⟩,
    ⟨y, ⟨hy.1, hy.2.le⟩, hT ((min_le_left _ _).trans (min_le_right _ _))⟩,
    h.image _ (hΦ.continuous.comp ((continuous_const.mul (continuous_const.max
      (continuous_const.sub (continuous_const.mul Q.continuous_sign)))).prodMk
        continuous_id)).continuousOn⟩
  rintro _ ⟨z, hz, rfl⟩
  rcases le_total ε (s * Q.sign z) with h | h
  · rw [hT h]
    exact ⟨hz.1, hε.trans_le h⟩
  · have key : ∀ t, (∀ r ∈ uIcc 0 t, |Q.sign z + r| ≤ 1) →
        Q.height (Φ t z) = Q.height z ∧ Q.sign (Φ t z) = Q.sign z + t := fun t ht =>
      hlin z _ _ left_mem_uIcc (fun r hr h1 => hBV ⟨h1.1.trans hz.1, h1.2 ▸ ht r hr⟩) t
        right_mem_uIcc
    have hε1 : ε ≤ 1 := min_le_right _ _
    have h2 := hz.2
    have h1 := key (s * (ε - s * Q.sign z)) fun r hr => by
      rcases hs with rfl | rfl
      · rw [uIcc_of_le (by linarith)] at hr
        exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · rw [uIcc_of_ge (by linarith)] at hr
        exact abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    show Q.height (Φ (s * max 0 (ε - s * Q.sign z)) z) = 0 ∧
      0 < s * Q.sign (Φ (s * max 0 (ε - s * Q.sign z)) z)
    rw [max_eq_right (sub_nonneg.2 h), h1.1, h1.2]
    refine ⟨hz.1, ?_⟩
    rcases hs with rfl | rfl <;> linarith

variable [CompactSpace M] {g : M → ℂ} {fp fm : ℂ → M} {p : ℝ → M}

/-- **Vertical sheets.**  A map with connected level one in `R₊` gives a sheet with one curve in
each part of the edge, off a disc in each, whose angle along a given path between the discs does not
change. -/
theorem exists_verticalSheet (o₀ : Manifold.Orientation (𝓡 3) M) (hQ : Q.IsTaut)
    (hG : IsGermOnto Q.height Q.sign) (hf : Q.filled = ∅)
    (hl : ∃ β : M → Circle, ContinuousOn β Q.rPlus ∧ ¬ HasLiftOn β Q.rPlus)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x ∈ Q.rPlus, ‖g x‖ = 1)
    (hgt : ∀ x ∈ Q.rPlus, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (Q.height y, (g y).im)) x))
    (hgs : ∀ x ∈ Q.sutures, g x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (Q.height y, Q.sign y, (g y).im)) x))
    (hgc : IsConnected {x ∈ Q.rPlus | g x = 1})
    (hgl : ¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = g x)
    (hfpc : ContinuousOn fp (closedBall 0 2)) (hfpi : InjOn fp (closedBall 0 2))
    (hfp : ∀ w ∈ closedBall (0 : ℂ) 2, Q.height (fp w) = 0 ∧ 0 < Q.sign (fp w))
    (hfmc : ContinuousOn fm (closedBall 0 2)) (hfmi : InjOn fm (closedBall 0 2))
    (hfm : ∀ w ∈ closedBall (0 : ℂ) 2, Q.height (fm w) = 0 ∧ Q.sign (fm w) < 0)
    (hp : ContinuousOn p (Icc 0 1)) (hps : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ Q.side)
    (hp0 : p 0 ∈ fm '' closedBall 0 1) (hp1 : p 1 ∈ fp '' closedBall 0 1) :
    ∃ (α : M → ℂ) (δ : ℝ), Q.IsSheet α ∧ Q.IsStraight α δ ∧ EqOn α g Q.sutures ∧
      (∀ᶠ x in 𝓝ˢ (fp '' closedBall 0 1 ∪ fm '' closedBall 0 1), α x = -1) ∧
      (¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rPlus ∧ ∀ x ∈ Q.rPlus, (Circle.exp (θ x) : ℂ) = α x) ∧
      (¬ ∃ θ : M → ℝ, ContinuousOn θ Q.rMinus ∧ ∀ x ∈ Q.rMinus, (Circle.exp (θ x) : ℂ) = α x) ∧
      IsConnected (Q.sheet α) ∧ IsConnected (Q.rim α ∩ Q.rPlus) ∧
      IsConnected (Q.rim α ∩ Q.rMinus) ∧
      (∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (Circle.exp (θ t) : ℂ) = α (p t)) ∧ θ 0 = θ 1) ∧
      2 * eulerCharacteristic ↥(Q.sheet α) = (Q.rim α ∩ Q.sutures).ncard := by
  obtain ⟨Y, _, _, _, _, _, o, γ, e, hc, hγ⟩ := exists_productCopy o₀ hQ hf hG hl
  obtain ⟨E, ψ, c, O, -, -, hE, -⟩ := hγ.exists_isSmoothProduct
  obtain ⟨α₀, δ₀, hα₀, hs₀, hα₀g, hα₀e⟩ := exists_isSheet_vertical hc hE hf hg hg1 hgt hgs
  obtain ⟨hlp, hlm⟩ := not_exists_lift_vertical hc hE hg.continuous hg1 hgl hα₀e
  obtain ⟨hsc, hrp, hrm⟩ := isConnected_vertical hc hE hg.continuous hgc hα₀e
  have hχ := two_mul_eulerCharacteristic_vertical hc hE hg hg1 hgt hgs hα₀e
  obtain ⟨hRm, hRp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  have hside := isPathConnected_side Q
  obtain ⟨Φ, α, δ, hα, hs, hαα, hα1, hlp', hlm', hS, hP, hM, θ, hθ, hθα, hθe⟩ :=
    exists_sheet_offDiscs hα₀ hs₀ hrp hlp hlm
      (by simpa using isPreconnected_openPart (Q := Q) (s := 1) (.inl rfl) (by
        simp only [one_mul]
        exact (hRp.isPathConnected hside).isConnected.isPreconnected))
      (by simpa using isPreconnected_openPart (Q := Q) (s := -1) (.inr rfl) (by
        simp only [neg_one_mul, neg_nonneg]
        exact (hRm.isPathConnected hside).isConnected.isPreconnected))
      hfpc hfpi hfp hfmc hfmi hfm hp hps hp0 hp1
  refine ⟨α, δ, hα, hs, hαα.trans hα₀g, hα1, hlp', hlm', ?_, ?_, ?_,
    ⟨fun t => 2 * π * θ t, continuousOn_const.mul hθ, fun t ht => (hθα t ht).symm,
      congrArg _ hθe⟩, ?_⟩
  · rw [← hS]
    exact hsc.image Φ Φ.continuous.continuousOn
  · rw [← hP]
    exact hrp.image Φ Φ.continuous.continuousOn
  · rw [← hM]
    exact hrm.image Φ Φ.continuous.continuousOn
  · rw [← hS, ← eulerCharacteristic_eq_of_homotopyEquiv (Φ.image (Q.sheet α₀)).toHomotopyEquiv,
      ← AlgebraicTopology.eulerCharacteristic_eq_other, hχ]
    congr 2
    ext x
    refine and_congr_left fun hx => and_congr_right fun _ => ?_
    rw [hαα hx]

end FurtherTheorems.ZeroSurgery

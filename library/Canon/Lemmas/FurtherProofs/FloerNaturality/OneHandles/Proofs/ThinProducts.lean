/-
Products of top generators near a neck with thin circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TopImages
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TurnedBounds

/-!
# Products of top generators near a neck with thin circles

Of three families of circles let two be related, and let one of these have a top generator with the
third one.  Sew the surface to a torus, with two thin translates of a circle and a dual one, the
latter for one of the related families.  On a long neck the product of the two top generators is a
top generator.

## Main results

* `FurtherProofs.FloerNaturality.exists_hasTopProduct`: the change to the dual circle comes last.
* `FurtherProofs.FloerNaturality.exists_hasTopProduct_turned`: it comes first.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs.FloerNaturality

open NeckTriangles

/-- Two families with a top generator cross. -/
theorem nonempty_generator_of_isTopGenerator {N : ℕ} {D : MultiDiagram N} {m : Fin D.k}
    {a b : Fin N} (hab : a ≠ b) {P : D.PathOn} {θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) P θ) :
    Nonempty (D.Generator a b) := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  obtain ⟨_, _, _, _, htop⟩ := exists_isTopCycle_torsionPart hab hθ
  exact htop.notMem_range ⟨0, Finsupp.ext fun p => isEmptyElim p.1.1⟩

variable {D : MultiDiagram 3} {m : Fin D.k}

section First

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  (H : IsSideSetting D m .minus {0} {1, 2} (torsionGenerators D m)) (hD : D.IsAdmissible)
  (h : HasOneTorsionClass D m 0 2) {A : MultiAnalyticData D} {P : D.PathOn}
  (hP : A.IsRegularPath 3 0 1 (by decide) P)
  (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) P θ)
include H hD h hP hθ

/-- **A change of circles, then one with a dual circle.** -/
theorem exists_hasTopProduct :
    ∃ (η R : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z R)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
      (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)),
      HasTopProduct Δ m (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion H.one m H.upper.isBlock hD
  obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
  obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
  obtain ⟨T, J, K, S, B, C, O, hT, -, -, -, hev⟩ := exists_thinNecks Δ₀ H.one hN hN' hP₀ hR₀
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, hneck, hd, hs⟩ := hev.exists
  obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT.exists_eq
  have r₀ := S.regular_path 0 1 (by decide)
  have r₁ := S.regular_path 1 2 (by decide)
  have r₂ := S.regular_path 0 2 (by decide)
  obtain ⟨u, hu⟩ := H.upper.exists_isTopGenerator H.one h12 (by simp) (by simp) r₁
  obtain ⟨x⟩ := nonempty_generator_of_isTopGenerator h12 hu
  obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common H.one
    (H.product_upper Δ₀ rfl (.inl rfl) (.inr rfl) h12).fst hP r₀ hθ
  have H' := isProductSetting_thinCircles H.one m hD (H.upper.isBlock 2 (by simp) 1 (by simp)) x h0
    h1 hz Δ .minus .minus .minus
  exact ⟨η, R, z, h0, h1, hz, c, hc, hdis, Δ, hneck.hasTopProduct hs hd hT H.one hρ hN hN' hθ H'.fst
    (fun x hx y hy v hψ => (H.mem_upper 0 rfl 1 (by simp) 2 (by simp) h12 y hy x v hψ).1 hx) hu
    (isTopGenerator_product_right H.upper H.one h01 h12 h02 S.regular_family h hθ hu (by simp)
      (by simp) r₁ fun φ hφ => H.hasInverseAt_upper rfl (by simp) (by simp) r₀ r₂ hφ)⟩

end First

section Last

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  (H : IsSideSetting D m .minus {0, 2} {1} (torsionGenerators D m)) (hD : D.IsAdmissible)
  (h : HasOneTorsionClass D m 2 1) {A : MultiAnalyticData D} {P : D.PathOn}
  (hP : A.IsRegularPath 3 0 1 (by decide) P)
  (hθ : ∃ θ, IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) P θ)
include H hD h hP hθ

/-- **A change with a dual circle, then one of circles.** -/
theorem exists_hasTopProduct_turned :
    ∃ (η R : ℝ) (z : Fin 3 → ℂ) (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z R)
      (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
      (Δ : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)),
      HasTopProduct Δ m (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨Δ₀⟩ := D.nonempty_multiAnalyticData
  obtain ⟨N, hN, hN'⟩ := exists_lowBounds_torsion_of_last H.one m H.lower.isBlock hD
  obtain ⟨P₀, hP₀⟩ := exists_regularPath Δ₀ h12
  obtain ⟨R₀, hR₀⟩ := exists_regularPath Δ₀ h02
  obtain ⟨T, J, K, S, B, C, O, hT, -, -, -, hev⟩ := exists_thinNecks Δ₀ H.one hN hN' hP₀ hR₀
  obtain ⟨ρ, hev⟩ := hev.exists
  obtain ⟨t, hρ, χ, c, hc, hdis, β, Δ, J', K', Θ, hneck, hd, hs⟩ := hev.exists
  obtain ⟨η, R, z, h0, h1, hz, rfl⟩ := hT.exists_eq
  have r₀ := S.regular_path 0 1 (by decide)
  have r₁ := isRegularPath_reverse (S.regular_path 1 2 (by decide))
  have r₂ := isRegularPath_reverse (S.regular_path 0 2 (by decide))
  obtain ⟨u, hu⟩ := H.lower.exists_isTopGenerator H.one h02.symm (by simp) (by simp) r₂
  obtain ⟨x⟩ := nonempty_generator_of_isTopGenerator h02.symm hu
  have H₁ := H.product_lower Δ₀ (i := 2) (j := 0) (by simp) (by simp) rfl h02.symm
  obtain ⟨θ, hθ⟩ := exists_isTopGenerator_common H.one H₁.snd hP r₀ hθ
  have H' := isProductSetting_thinCircles_first H.one m hD
    (H.lower.isBlock 2 (by simp) 0 (by simp)) x h0 h1 hz Δ .minus .minus .minus
  refine ⟨η, R, z, h0, h1, hz, c, hc, hdis, Δ, hneck.hasTopProduct_turned hs hd hT H.one hρ hN hN'
    hθ H₁ H' (fun x hx y hy v hψ => (H.mem_lower 2 (by simp) 0 (by simp) 1 rfl h02.symm x hx y v
      hψ).1 hy) hu fun L hL => ?_⟩
  have e₁ := trianglePaths_fst (i := 2) (l := 1) (fun s => J 0 2 (1 - s)) (J 0 1)
    (fun s => J 1 2 (1 - s)) h01
  have e₂ := trianglePaths_snd (i := 2) (l := 1) (fun s => J 0 2 (1 - s)) (J 0 1)
    (fun s => J 1 2 (1 - s)) h02.symm
  have e₃ := trianglePaths_top (i := 2) (l := 1) (fun s => J 0 2 (1 - s)) (J 0 1)
    (fun s => J 1 2 (1 - s))
  have := isTopGenerator_product_left H.lower H.one h02.symm h01 h12.symm hL h (e₁.symm ▸ hu)
    (e₂.symm ▸ hθ) (by simp) (by simp) (e₁.symm ▸ r₂) fun φ hφ => by
      rw [e₂, e₃] at hφ ⊢
      exact H.hasInverseAt_lower (by simp) (by simp) rfl r₀ r₁ hφ
  rwa [e₃] at this

end Last

end FurtherProofs.FloerNaturality

end

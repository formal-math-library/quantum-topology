/-
A gauge in which a solution with a Nahm pole is polyhomogeneous at the whole boundary.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeEquivalence
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugePole
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeStep

/-!
# Regular gauges at a Nahm pole

On a compact manifold finitely many steps, each a gauge transformation supported near a boundary
point, make a solution with a Nahm pole polyhomogeneous at every boundary point.

## Main results

* `FurtherNotions.NahmPole.exists_regular_gauge`: the gauge transformation.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

/-- **Regular gauges at a Nahm pole.**  A solution with a Nahm pole on a compact manifold is gauge
equivalent to one that is polyhomogeneous near every boundary point. -/
theorem exists_regular_gauge [CompactSpace W] [T2Space W] (hG : IsCompactSimpleUnitaryGroup G)
    (ht : IsPrincipalTriple G t) (hsol : IsSolution g o F) (hpole : IsNahmPole g o t F) :
    ∃ F' : Fields P, IsGaugeEquivalent F F' ∧ IsNahmPole g o t F' ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, IsRegularAt F' x := by
  obtain ⟨ε, -, hwin⟩ := exists_isPoleWindow hG hsol hpole
  obtain ⟨𝒰⟩ := nonempty_atlas P o
  choose N hN hxN hstep using fun x : (𝓡∂ 4).boundary W =>
    HasPoleWindow.exists_regular_step (⟨ε, hwin x x.2⟩ : HasPoleWindow g o t F (x : W)) 𝒰 hG ht
  choose V hV hxV hVN hVc using fun x : (𝓡∂ 4).boundary W =>
    exists_open_between_and_isCompact_closure isCompact_singleton (hN x)
      (singleton_subset_iff.2 (hxN x))
  have key : ∀ s : Finset ((𝓡∂ 4).boundary W), ∃ (F' : Fields P) (ε' : ℝ), 0 < ε' ∧
      IsGaugeEquivalent F F' ∧ IsClose ε' F F' ∧
        ∀ x ∈ s, ∀ y ∈ (𝓡∂ 4).boundary W, y ∈ V x → IsRegularAt F' y := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨F, 1, one_pos, .refl F, .refl 1 F, by simp⟩
    | insert x s _ ih =>
      obtain ⟨F₁, ε₁, hε₁, hF₁, hc₁, hr₁⟩ := ih
      obtain ⟨h, F₂, _, ε₂, hF₂, hc₂, hε₂, ⟨-, -, hh⟩, hr₂, hk₂⟩ := hstep x F₁ ε₁
        (hF₁.isSolution hsol) hc₁ hε₁ _ (hVc x) (hVN x) univ isOpen_univ (subset_univ _) 1 one_pos
      refine ⟨F₂, min ε₁ ε₂, lt_min hε₁ hε₂, hF₁.trans (hF₂.isGaugeEquivalent hh.isTrivialAt),
        (hc₁.mono (min_le_left _ _)).trans (hc₂.mono (min_le_right _ _)), fun z hz y hy hyV => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hr₂ y hy (subset_closure hyV)
      · exact hk₂ y hy (hr₁ z hz y hy hyV)
  have hbd : IsCompact ((𝓡∂ 4).boundary W) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨s, hs⟩ := hbd.elim_finite_subcover V hV fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩ rfl⟩
  obtain ⟨F', ε', hε', hF', hc, hr⟩ := key s
  refine ⟨F', hF', isNahmPole_of_isClose hG ht hpole hc hε', fun x hx => ?_⟩
  obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 (hs hx)
  exact hr y hys x hx hy

end FurtherNotions.NahmPole

end

/-
Winding families with a given winding curve.
-/
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.Links2.SmallTranslate.SineGraph
import Canon.Lemmas.Links2.WindingTriple.Turns

/-!
# Winding families with a given winding curve

When the circles `b` of a diagram are disjoint, every curve that winds around the meridian is the
first circle of a winding family.  The other circles are moved to sine graphs in bands around them.

## Main results

* `Published2.WindingTriple.WindingRegion.exists_isWindingFamily`: the family.
-/

open Set FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open FloerAnalysis.Surgery (graphCircle range_graphCircle)
open Published2.Links
open scoped Manifold ContDiff

namespace Published2.WindingTriple.WindingRegion

attribute [local instance] SmoothEmbedding.isManifold_real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [SigmaCompactSpace S] {d : ℕ} {a b : Fin d → Circle → S} {R : WindingRegion a b}

/-- Every winding curve is in a winding family, when the circles `b` are disjoint. -/
theorem exists_isWindingFamily (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) {avoid : Set S}
    (ha : IsClosed avoid) (hab : ∀ j ≠ R.meridian, Disjoint (range (b j)) avoid) {n : ℤ}
    {c : Circle → S} (hc : R.IsWindingCurve n c) :
    ∃ c', c' R.meridian = c ∧ R.IsWindingFamily avoid n c' := by
  classical
  set μ := R.meridian
  set K := avoid ∪ (range (b μ) ∪ range c)
  have hbK (j : {j // j ≠ μ}) : Disjoint (range (b j)) K :=
    disjoint_union_right.2 ⟨hab j j.2, disjoint_union_right.2 ⟨hd j.2, (hc.disjoint j.2).symm⟩⟩
  have hK : IsClosed K := ha.union ((isCompact_range (hb μ).isEmbedding.continuous).isClosed.union
    (isCompact_range hc.1.isEmbedding.continuous).isClosed)
  have hs := isCircleSystem_comp_exp (c := fun j : {j // j ≠ μ} => b j) (fun j => hb j)
    (fun i j hij => hd (Subtype.coe_ne_coe.2 hij)) hbK
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := exists_isBand hs.contMDiff hs.periodic hs.velocity_ne_zero
    hs.injective hs.disjoint hK fun j => (hbK j).mono_left (range_comp_subset_range _ _)
  have hcore (j : {j // j ≠ μ}) : b j = graphCircle (G j) 0 := funext fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact (hG0 j θ).symm.trans (Manifold.circleDescent_exp
      ((hG j).periodic_graph (h := 0) fun _ => rfl) θ).symm
  let γ : Fin d → Circle → S := fun j =>
    if h : j = μ then c else graphCircle (G ⟨j, h⟩) fun t => 1 / 2 * Real.sin t
  have hγμ : γ μ = c := dif_pos rfl
  have hγ (j : {j // j ≠ μ}) : γ j = graphCircle (G j) fun t => 1 / 2 * Real.sin t := dif_neg j.2
  refine ⟨γ, hγμ, hγμ.symm ▸ hc, fun j hj => ?_⟩
  have key : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G ⟨j, hj⟩ p ∉ avoid ∪ ⋃ i ≠ j, (range (b i) ∪ range (γ i)) := fun p hp hx => by
    rcases hx with hx | hx
    · exact hGK _ p hp (Or.inl hx)
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
    by_cases h : i = μ
    · subst h
      exact hGK _ p hp (Or.inr (hγμ ▸ hx))
    · have hsin : ∀ s, |1 / 2 * Real.sin s| < 1 := fun s => by
        rw [abs_mul, abs_of_pos (by norm_num)]
        linarith [Real.abs_sin_le_one s]
      rw [show b i = _ from hcore ⟨i, h⟩, show γ i = _ from hγ ⟨i, h⟩,
        range_graphCircle ((hG _).periodic_graph (h := 0) fun _ => rfl),
        range_graphCircle ((hG _).periodic_graph fun s => by simp [Real.sin_add_two_pi])] at hx
      rcases hx with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hi (congrArg Subtype.val (hGd ⟨i, h⟩ _ _ p (by simp) hp hs))
      · exact hi (congrArg Subtype.val (hGd ⟨i, h⟩ _ _ p (hsin s) hp hs))
  rw [show b j = _ from hcore ⟨j, hj⟩, show γ j = _ from hγ ⟨j, hj⟩]
  exact ⟨SmallTranslate.isSmallTranslate_mul_sine (hG _) (by norm_num) (by norm_num) key,
    SmallTranslate.isHamiltonianTranslate_mul_sine (hG _) (by norm_num) (by norm_num) key⟩

end Published2.WindingTriple.WindingRegion

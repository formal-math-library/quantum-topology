/-
Relative framed links depend on the intervals in which they end only.
-/
import Canon.Lemmas.Manifold.ArcReparam
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.Skein.Relative.Reparam

/-!
# Framed points are intervals

A framed point on the boundary of a manifold is an interval in the boundary, and the library gives
it by a parametrisation.  Two parametrisations of one interval differ by a change of parameter,
increasing or decreasing, so the relative framed links which end in given intervals do not depend
on the parametrisations.

## Main results

* `Skein.IsFramedPoints.exists_reparam`: two families of framed points with the same intervals
  differ by turns and increasing changes of parameter.
* `Skein.isRelLink_iff_of_image_eq`: they have the same relative framed links.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ ξ' : Fin k → ℝ → W}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [ChartedSpace H W] in
/-- Two injective curves with the same image start in the same point or in opposite ends. -/
private theorem start_eq_or {γ γ' : ℝ → W} (hγ : ContinuousOn γ (Icc (-1) 1))
    (hi : InjOn γ (Icc (-1) 1)) (hγ' : ContinuousOn γ' (Icc (-1) 1)) (hi' : InjOn γ' (Icc (-1) 1))
    (him : γ '' Icc (-1) 1 = γ' '' Icc (-1) 1) : γ' (-1) = γ (-1) ∨ γ' (-1) = γ 1 := by
  set J := Icc (-1 : ℝ) 1 with hJ
  have hlt : (-1 : ℝ) ≤ 1 := by norm_num
  have hm : (-1 : ℝ) ∈ J := left_mem_Icc.2 hlt
  have hp : (1 : ℝ) ∈ J := right_mem_Icc.2 hlt
  set g := Function.invFunOn γ J ∘ γ' with hg
  have hmem : MapsTo g J J := fun t ht =>
    Function.invFunOn_mem (him.symm.subset (mem_image_of_mem γ' ht))
  have heq : ∀ t ∈ J, γ (g t) = γ' t := fun t ht =>
    Function.invFunOn_eq (him.symm.subset (mem_image_of_mem γ' ht))
  have hcont : ContinuousOn g J := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨J ∩ γ' ⁻¹' (γ '' (J ∩ C)), ?_, ?_⟩
    · exact hγ'.preimage_isClosed_of_isClosed isClosed_Icc
        ((isCompact_Icc.inter_right hC).image_of_continuousOn (hγ.mono inter_subset_left)).isClosed
    · ext t
      refine ⟨fun ⟨htC, ht⟩ => ⟨⟨ht, g t, ⟨hmem ht, htC⟩, heq t ht⟩, ht⟩, ?_⟩
      rintro ⟨⟨-, r, ⟨hrJ, hrC⟩, hrt⟩, ht⟩
      refine ⟨?_, ht⟩
      show g t ∈ C
      rwa [hi (hmem ht) hrJ ((heq t ht).trans hrt.symm)]
  have hsurj : ∀ r ∈ J, ∃ t ∈ J, g t = r := fun r hr => by
    obtain ⟨t, ht, htr⟩ := him.subset (mem_image_of_mem γ hr)
    exact ⟨t, ht, hi (hmem ht) hr ((heq t ht).trans htr)⟩
  have hinj : InjOn g J := fun t ht s hs h =>
    hi' ht hs ((heq t ht).symm.trans ((congrArg γ h).trans (heq s hs)))
  rcases hcont.strictMonoOn_of_injOn_Icc' hlt hinj with h | h
  · obtain ⟨t, ht, h1⟩ := hsurj (-1) hm
    have h2 : g (-1) = -1 :=
      le_antisymm ((h.monotoneOn hm ht ht.1).trans h1.le) (hmem hm).1
    exact Or.inl ((heq _ hm).symm.trans (congrArg γ h2))
  · obtain ⟨t, ht, h1⟩ := hsurj 1 hp
    have h2 : g (-1) = 1 :=
      le_antisymm (hmem hm).2 (h1.symm.le.trans (h.antitoneOn hm ht ht.1))
    exact Or.inr ((heq _ hm).symm.trans (congrArg γ h2))

omit [TopologicalSpace W] [T2Space W] in
/-- The interval of a framed point does not change when it is turned. -/
private theorem image_turn (ξ : Fin k → ℝ → W) {δ : Fin k → ℝ} (hδ : ∀ i, |δ i| = 1) (i : Fin k) :
    (fun t => ξ i (δ i * t)) '' Icc (-1) 1 = ξ i '' Icc (-1) 1 := by
  have hmem : ∀ t ∈ Icc (-1 : ℝ) 1, δ i * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    abs_le.1 (by rw [abs_mul, hδ, one_mul]; exact abs_le.2 ht)
  refine subset_antisymm (image_subset_iff.2 fun t ht => ⟨_, hmem t ht, rfl⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨δ i * t, hmem t ht, ?_⟩
  show ξ i (δ i * (δ i * t)) = ξ i t
  rw [← mul_assoc, ← abs_mul_abs_self, hδ i, one_mul, one_mul]

/-- Two families of framed points with the same intervals differ by changes of parameter of the
intervals: some are turned, and then all are run through by increasing changes of parameter. -/
theorem IsFramedPoints.exists_reparam (hξ : IsFramedPoints I N ξ) (hξ' : IsFramedPoints I N ξ')
    (h : ∀ i, ξ i '' Icc (-1) 1 = ξ' i '' Icc (-1) 1) :
    ∃ (δ : Fin k → ℝ) (τ : Fin k → ℝ → ℝ), (∀ i, |δ i| = 1) ∧ (∀ i, KRel.IsEndReparam (τ i)) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t = ξ i (δ i * τ i t) := by
  have inj : ∀ {ζ : Fin k → ℝ → W}, IsFramedPoints I N ζ → ∀ i, InjOn (ζ i) (Icc (-1) 1) :=
    fun hζ i t ht s hs e => (hζ.2.2.1 i i t ht s hs e).2
  have key : ∀ i, ∃ δ : ℝ, |δ| = 1 ∧ ξ' i (-1) = ξ i (δ * -1) := fun i => by
    rcases start_eq_or (hξ.1 i).continuousOn (inj hξ i) (hξ'.1 i).continuousOn (inj hξ' i) (h i)
      with e | e
    · exact ⟨1, by norm_num, by simpa using e⟩
    · exact ⟨-1, by norm_num, by simpa using e⟩
  choose δ hδ hs using key
  have ht := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ
  have him : ∀ i, ξ' i '' Icc (-1) 1 = (fun t => ξ i (δ i * t)) '' Icc (-1) 1 := fun i =>
    (h i).symm.trans (image_turn ξ hδ i).symm
  choose τ hτ hτ' h0 h1 hτe using fun i => Manifold.exists_reparam_of_image_eq (hξ'.1 i)
    (hξ'.2.1 i) (inj hξ' i) (ht.1 i) (ht.2.1 i) (inj ht i) (him i) (hs i)
  refine ⟨δ, τ, hδ, fun i => ⟨(hτ i).contDiffOn, fun t ht => ?_, h0 i, h1 i⟩, hτe⟩
  rw [((hτ i).differentiable (by simp)).differentiableAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num) t ht)]
  exact hτ' i t ht

/-- Half of `Skein.isRelLink_iff_of_image_eq`. -/
private theorem IsRelLink.of_image_eq (hξ : IsFramedPoints I N ξ) (hξ' : IsFramedPoints I N ξ')
    (h : ∀ i, ξ i '' Icc (-1) 1 = ξ' i '' Icc (-1) 1) {L : Set W} (hL : IsRelLink I N ξ L) :
    IsRelLink I N ξ' L := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, hT⟩, rfl⟩ := hL
  have hξδ := FurtherNotions.TransverseEnds.isFramedPoints_turn hξ hδ
  obtain ⟨ε, τ, hε, hτ, hξτ⟩ := hξδ.exists_reparam hξ' fun i => (image_turn ξ hδ i).trans (h i)
  have hτ' : ∀ i, KRel.IsEndReparam fun t => ε i * τ i (ε i * t) := fun i => by
    rcases eq_or_eq_neg_of_abs_eq (hε i) with e | e
    · simpa [e] using hτ i
    · simpa [e] using (hτ i).flip
  choose i₀ i₁ hi using hp.2.2.2.2.2.2.2.1
  have hp' := hp.reparam (ξ' := fun i t => ξ' i (ε i * t)) hξδ hτ'
    (fun i t ht => hξτ i _ (abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)))
    one_half_pos le_rfl hi
  have ha := arcSet_endBlend a hτ' one_half_pos le_rfl i₀ i₁
  exact ⟨n, m, b, _, ⟨⟨ε, hε, hp'⟩, hT.of_union_eq hp hp' (by rw [ha])⟩, by rw [ha]⟩

/-- **Framed points are intervals.**  Two families of framed points with the same intervals have the
same relative framed links. -/
theorem isRelLink_iff_of_image_eq (hξ : IsFramedPoints I N ξ) (hξ' : IsFramedPoints I N ξ')
    (h : ∀ i, ξ i '' Icc (-1) 1 = ξ' i '' Icc (-1) 1) {L : Set W} :
    IsRelLink I N ξ L ↔ IsRelLink I N ξ' L :=
  ⟨IsRelLink.of_image_eq hξ hξ' h, IsRelLink.of_image_eq hξ' hξ fun i => (h i).symm⟩

end Skein

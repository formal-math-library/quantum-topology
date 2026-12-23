/-
The basepoints of a sweep across the first slot: the first two quadruples are admissible there.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepAdmissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepQuadruples

/-!
# The basepoints across the first slot

In the band of the push, at the parameter of the height a quarter in the window zero, the points
beside the curve are off every family of the first two steps, as the ones found in the row of `z`
are: the translates meet that line only on the curve.  So on the positive side each of them is an
admissible basepoint for both quadruples.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_sweepAvoided`: a closed set off the curve that a
  push avoids so that admissibility applies.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isAdmissible_sweep_points`: admissibility there.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m : ℕ} {ε b c η φ κ ν ρ ρ' : ℝ} {γ δ : Circle → S} {i : ℤ}
  {d : ℕ} {cs : Fin d → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ} {Z : Set S} {Λ : ℝ → ℝ}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

omit [RiemannSurface S] [Nonempty S] in
/-- **What a push of a sweep avoids**: a closed set off the curve holding the second basepoint, the
places that admissibility wants fixed and the compact sets of the far picture. -/
theorem IsTwistedSystem.exists_sweepAvoided
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m 0 ε b c η φ γ δ)
    (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) (Pic : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
    (Gap : IsFarGap T φT ι F σ (K ∪ C) R η) :
    ∃ Z₁ : Set S, IsClosed Z₁ ∧ F.zPoint ∈ Z₁ ∧
      F.band F.μ '' sweepPlaces F (b + ε * q) R ⊆ Z₁ ∧ K ∪ C ⊆ Z₁ ∧ ∀ u, δ u ∉ Z₁ := by
  have := F.isOfType.t2Space
  have hεq : (0 : ℝ) ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
  refine ⟨F.band F.μ '' sweepPlaces F (b + ε * q) R ∪ (K ∪ C),
    ((isCompact_sweepPlaces F _ Pic.finite_radii).image
      (F.isBand F.μ).contMDiff.continuous).isClosed.union
      (Pic.far.isCompact.union Pic.isCompact).isClosed,
    Or.inl ⟨(F.s₀, 1 / 4), Or.inl (Or.inl (Or.inl (Or.inr
      ⟨⟨le_rfl, by linarith [D.radius_lt, D.neg]⟩, mem_singleton _⟩))), rfl⟩,
    subset_union_left, subset_union_right, fun u hu => ?_⟩
  rcases hu with ⟨x, hx, he⟩ | hu
  · exact D.notMem_range_sweepPlaces hb8 Pic Gap hx ⟨u, he.symm⟩
  · exact Set.disjoint_left.1 (D.disjoint_compact Pic Gap (i := 2) (by decide))
      (mem_iUnion.2 ⟨F.μ, u, congrFun (fractionalFamily_self δ) u⟩) hu

/-- **The first two quadruples of a sweep are admissible at every point beside the first slot**
on the positive side, near enough for the conclusions of the row. -/
theorem IsTwistedSystem.isAdmissible_sweep_points
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m 0 ε b c η φ γ δ)
    (hb8 : b + ε * q ≤ F.s₀ + 1 / 8) (hι : Topology.IsEmbedding ι)
    (hsmall : |b + c - F.s₀| + ε * q ≤ η / 2) (hN : 2 ≤ n + q * m)
    (Pic : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
    (Gap : IsFarGap T φT ι F σ (K ∪ C) R η)
    (hfree : ∀ j, ∀ y ∈ Icc F.s₀ (F.s₀ + π), y ∉ F.level F.μ j)
    (hquad : ∀ᶠ s in 𝓝[>] F.s₀, F.band F.μ (s, -(15 / 16)) ∈
      connectedComponentIn (univ \ (circleSet F.lower ∪ circleSet cs)) p)
    (hG : IsCurveBand T ι q Λ ρ' G) (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8)
    (hZ : F.band F.μ '' sweepPlaces F (b + ε * q) R ⊆ Z) (hKC : K ∪ C ⊆ Z)
    (W₁ : IsWaveQuadruple F ![(1 / 4, 0), 0, dipWave]
      ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)])
    (W₂ : IsWaveQuadruple F ![(1 / 4, 0), dipWave, lowWave]
      ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
        ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)])
    (hρ : ρ < 1)
    (hoff : ∀ v : ℝ, |v| ≤ ρ →
      G (windowParam a₀ δ₀ q 0 (1 / 4), v) ∉ circleSet F.lower ∪ circleSet F.core ∪
        circleSet (dipFamily F κ) ∪ circleSet (pushedFamily F κ ν e))
    {v : ℝ} (hv : v ∈ Ioc 0 ρ) :
    (∃ hx, (W₁.diagram (G (windowParam a₀ δ₀ q 0 (1 / 4), v)) hx).IsAdmissible) ∧
      ∃ hx, (W₂.diagram (G (windowParam a₀ δ₀ q 0 (1 / 4), v)) hx).IsAdmissible := by
  set y := windowParam a₀ δ₀ q 0 (1 / 4) with hy
  have hmem : ∀ u ∈ Ioc 0 v, G (y, u) ∉ circleSet F.lower ∧ G (y, u) ∉ circleSet F.core ∧
      G (y, u) ∉ circleSet (dipFamily F κ) ∧ G (y, u) ∉ circleSet (pushedFamily F κ ν e) ∧
      G (y, u) ∉ circleSet (fractionalFamily F δ) := fun u hu => by
    have hu' : |u| ≤ ρ := by rw [abs_of_pos hu.1]; exact hu.2.trans hv.2
    have h := hoff u hu'
    simp only [mem_union, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2,
      fun hm => hu.1.ne' ((P.mem_translates_iff (p := (y, u)) (hu'.trans_lt hρ)).1 hm)⟩
  have h₁ : ∀ u ∈ Ioc 0 v, ∀ j, G (y, u) ∉ circleSet (waveFamilies F ![(1 / 4, 0), 0, dipWave]
      ![δ, F.core F.μ, graphCircle (F.band F.μ) (dipHeight κ F.s₀)] j) := fun u hu j => by
    obtain ⟨hl, hc, hd, -, hf⟩ := hmem u hu
    rw [waveFamilies_first]
    fin_cases j
    exacts [hl, hf, hc, hd]
  have h₂ : ∀ u ∈ Ioc 0 v, ∀ j, G (y, u) ∉ circleSet (waveFamilies F ![(1 / 4, 0), dipWave, lowWave]
      ![δ, graphCircle (F.band F.μ) (dipHeight κ F.s₀),
        ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)] j) := fun u hu j => by
    obtain ⟨hl, -, hd, hp, hf⟩ := hmem u hu
    rw [waveFamilies_second]
    fin_cases j
    exacts [hl, hf, hd, hp]
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt hρ⟩
  refine ⟨⟨h₁ v (right_mem_Ioc.2 hv.1), ?_⟩, ⟨h₂ v (right_mem_Ioc.2 hv.1), ?_⟩⟩
  · exact D.isAdmissible_sweep_first hb8 hι hsmall hN Pic Gap hfree hquad hG P.apply_zero hκ hv'
      (by linarith) W₁ fun u hu hm => (mem_iUnion.1 hm).elim fun j hj => h₁ u hu j hj
  · exact D.isAdmissible_sweep_second hb8 hι hsmall hN Pic Gap hfree hquad hG hκ hv' hν hκν P hZ
      hKC W₂ fun u hu hm => (mem_iUnion.1 hm).elim fun j hj => h₂ u hu j hj

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

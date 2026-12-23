/-
Surgery along two families of solid tori, one after the other.
-/
import Canon.Lemmas.Clasper.ExchangeCompose
import Canon.Lemmas.Clasper.SurgeryHausdorff
import Canon.Lemmas.FurtherTheory.NullMove.Comparison

/-!
# Surgery along two families of solid tori, one after the other

Let `f₁ : M → N` present `N` as the result of the surgery on `M` along framed solid tori `κ₁`, and
let `κ₂` be further solid tori of `M`, disjoint from those.  Then `f₁ ∘ κ₂` are solid tori of `N`,
and if `f₂ : N → P` presents `P` as the result of the surgery along them, `f₂ ∘ f₁` presents `P` as
the result of the surgery on `M` along both families.

## Main results

* `FurtherTheory.NullMove.isFramedSurgery_sumElim`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι₁ ι₂ : Type*} {o : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {oP : Manifold.Orientation (𝓡 3) P}
  {κ₁ : ι₁ → ℝ × ℂ → M} {κ₂ : ι₂ → ℝ × ℂ → M} {f₁ : M → N} {ν₁ : ι₁ → ℝ × ℂ → N} {f₂ : N → P}
  {ν₂ : ι₂ → ℝ × ℂ → P}

/-- **Two surgeries, one after the other**, along disjoint families of solid tori. -/
theorem isFramedSurgery_sumElim [T2Space M] (hF₂ : IsFramedTubes o κ₂)
    (hdisj : ∀ x y (q q' : ℝ × ℂ), ‖q.2‖ ≤ 1 → ‖q'.2‖ ≤ 1 → κ₁ x q ≠ κ₂ y q')
    (h₁ : IsFramedSurgery o κ₁ oN f₁ ν₁) (h₂ : IsFramedSurgery oN (fun y => f₁ ∘ κ₂ y) oP f₂ ν₂) :
    IsFramedSurgery o (Sum.elim κ₁ κ₂) oP (f₂ ∘ f₁) (Sum.elim (fun x => f₂ ∘ ν₁ x) ν₂) := by
  have : T2Space N := h₁.t2Space
  set C₁ := GraphClasper.tubeCores κ₁ with hC₁
  set C₂ := GraphClasper.tubeCores fun y => f₁ ∘ κ₂ y with hC₂
  have hc₁ : IsClosed C₁ := h₁.1.isCompact_tubeCores.isClosed
  have hc₂ : IsClosed C₂ := h₂.1.isCompact_tubeCores.isClosed
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hκ₂ : ∀ y (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → κ₂ y q ∈ C₁ᶜ := fun y q hq hm => by
    obtain ⟨x, t, ht⟩ := mem_iUnion.1 hm
    exact hdisj x y (t, 0) q (by simp) hq ht
  -- the new solid tori of the first surgery do not meet the image of the second family
  have hν₁ : ∀ x y (q q' : ℝ × ℂ), ‖q.2‖ < 1 → ‖q'.2‖ ≤ 1 → ν₁ x q ≠ f₁ (κ₂ y q') := by
    rintro x y ⟨s, w⟩ q' hw hq' e
    rcases eq_or_ne w 0 with rfl | hw0
    · exact h₁.2.2.2.2.2.2.2.1 x s ⟨_, hκ₂ y q' hq', e.symm⟩
    · obtain ⟨hn, hm, hf⟩ := apply_tube_of_isFramedSurgery h₁ x s hw0 hw
      exact hdisj x y _ q' (hn.trans_lt hw).le hq' (h₁.2.2.1 hm (hκ₂ y q' hq') (hf.trans e))
  have hν₁C : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν₁ x q ∈ C₂ᶜ := by
    intro x q hq hm
    obtain ⟨y, t, ht⟩ := mem_iUnion.1 hm
    exact hν₁ x y q (t, 0) (by simpa using hq.2) (by simp) ht.symm
  have hmaps : ∀ p ∈ (GraphClasper.tubeCores (Sum.elim κ₁ κ₂))ᶜ, p ∈ C₁ᶜ ∧ f₁ p ∈ C₂ᶜ := by
    rw [tubeCores_sumElim]
    refine fun p hp => ⟨fun h => hp (Or.inl h), fun h => ?_⟩
    obtain ⟨y, t, ht⟩ := mem_iUnion.1 h
    exact hp (Or.inr (mem_iUnion.2 ⟨y, t, h₁.2.2.1 (hκ₂ y (t, 0) (by simp))
      (fun h => hp (Or.inl h)) ht⟩))
  obtain ⟨hsm₁, hinj₁, hor₁, hνs₁, hνo₁, hνinj₁, hcore₁, hcov₁, hglue₁⟩ := h₁.2
  obtain ⟨hsm₂, hinj₂, hor₂, hνs₂, hνo₂, hνinj₂, hcore₂, hcov₂, hglue₂⟩ := h₂.2
  have hd₂ : ∀ z ∈ C₂ᶜ, MDifferentiableAt (𝓡 3) (𝓡 3) f₂ z := fun z hz =>
    (hsm₂.contMDiffAt (hc₂.isOpen_compl.mem_nhds hz)).mdifferentiableAt (by simp)
  -- a new solid torus of the second surgery meets no image of one of the first
  have hν : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, f₂ (ν₁ x q) ≠ ν₂ y q' := by
    rintro x y q hq ⟨s, w⟩ hw e
    have hw1 : ‖w‖ < 1 := by simpa using hw.2
    rcases eq_or_ne w 0 with rfl | hw0
    · exact hcore₂ y s ⟨_, hν₁C x q hq, e⟩
    · obtain ⟨hn, hm, hf⟩ := apply_tube_of_isFramedSurgery h₂ y s hw0 hw1
      exact hν₁ x y q _ (by simpa using hq.2) (hn.trans_lt hw1).le
        (hinj₂ (hν₁C x q hq) hm (e.trans hf.symm))
  have hF : IsFramedTubes o (Sum.elim κ₁ κ₂) := by
    have hb : ∀ q : ℝ × ℂ, q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 → ‖q.2‖ ≤ 1 :=
      fun q hq => by simpa using hq.2
    have := h₁.1.1
    have := hF₂.1
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · rintro (x | y)
      · exact h₁.1.2.1 x
      · exact hF₂.2.1 y
    · rintro (x | y)
      · exact h₁.1.2.2.1 x
      · exact hF₂.2.2.1 y
    · rintro (x | y) (x' | y') q hq q' hq'
      · rw [Sum.inl.injEq]
        exact h₁.1.2.2.2 x x' q hq q' hq'
      · exact iff_of_false (hdisj x y' q q' (hb q hq) (hb q' hq')) fun e => Sum.inl_ne_inr e.1
      · exact iff_of_false (fun e => hdisj x' y q' q (hb q' hq') (hb q hq) e.symm)
          fun e => Sum.inl_ne_inr e.1.symm
      · rw [Sum.inr.injEq]
        exact hF₂.2.2.2 y y' q hq q' hq'
  refine ⟨hF, hsm₂.comp (hsm₁.mono fun p hp => (hmaps p hp).1) fun p hp => (hmaps p hp).2,
    fun p hp p' hp' e => hinj₁ (hmaps p hp).1 (hmaps p' hp').1
      (hinj₂ (hmaps p hp).2 (hmaps p' hp').2 e), fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor₂ _ (hmaps p hp).2) (hor₁ p (hmaps p hp).1)
      (hd₂ _ (hmaps p hp).2)
      ((hsm₁.contMDiffAt (hc₁.isOpen_compl.mem_nhds (hmaps p hp).1)).mdifferentiableAt (by simp))
  · rintro (x | y)
    · exact hsm₂.comp (hνs₁ x) (hν₁C x)
    · exact hνs₂ y
  · rintro (x | y) q hq
    · exact Manifold.Orientation.PreservesAt.comp (f := ν₁ x) (hor₂ _ (hν₁C x q hq)) (hνo₁ x q hq)
        (hd₂ _ (hν₁C x q hq))
        (((hνs₁ x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
    · exact hνo₂ y q hq
  · rintro (x | y) (x' | y') q hq q' hq'
    · rw [Sum.inl.injEq, ← hνinj₁ x x' q hq q' hq']
      exact ⟨fun e => hinj₂ (hν₁C x q hq) (hν₁C x' q' hq') e, congrArg f₂⟩
    · exact iff_of_false (hν x y' q hq q' hq') fun e => Sum.inl_ne_inr e.1
    · exact iff_of_false (fun e => hν x' y q' hq' q hq e.symm) fun e => Sum.inl_ne_inr e.1.symm
    · rw [Sum.inr.injEq]
      exact hνinj₂ y y' q hq q' hq'
  · rintro (x | y) s ⟨p, hp, e⟩
    · exact hcore₁ x s ⟨p, (hmaps p hp).1, hinj₂ (hmaps p hp).2
        (hν₁C x (s, 0) ⟨mem_univ _, by simp⟩) e⟩
    · exact hcore₂ y s ⟨f₁ p, (hmaps p hp).2, e⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases mem_or_mem_of_isFramedSurgery h₂ z with ⟨u, hu, rfl⟩ | ⟨y, q, hq, rfl⟩
    · rcases mem_or_mem_of_isFramedSurgery h₁ u with ⟨p, hp, rfl⟩ | ⟨x, q, hq, rfl⟩
      · refine Or.inl ⟨p, ?_, rfl⟩
        rw [tubeCores_sumElim]
        rintro (h | h)
        · exact hp h
        · obtain ⟨y, t, rfl⟩ := mem_iUnion.1 h
          exact hu (mem_iUnion.2 ⟨y, t, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨Sum.inl x, q, hq, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨Sum.inr y, q, hq, rfl⟩)
  · rintro (x | y) t φ r hr
    · exact congrArg f₂ (hglue₁ x t φ r hr)
    · exact hglue₂ y t φ r hr

end FurtherTheory.NullMove

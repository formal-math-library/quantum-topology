/-
Strips across the closed page of an open book made straight at their ends.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Strips of a page made straight

Strips across the closed page are reparametrised so that they are straight in the tubes of the
binding at both ends.  The new middle lines are the images of the old ones under a homeomorphism
of the page that moves only points of the strips.

## Main results

* `FurtherProofs.ContactClass.IsCrossStrips.exists_isStripSystem`: the straight strips.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}
  {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M}

/-- **Strips across the page made straight.**  Strips across the closed page contain a system of
strips straight in the tubes of the binding.  A homeomorphism of the page carries the old middle
lines to the new ones; it moves only points of the strips and keeps the boundary. -/
theorem IsCrossStrips.exists_isStripSystem {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : IsEmbedding j) (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x))
    (hrange : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hbd : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i))
    (hlift : ∀ {g : ℝ × ℝ → P} {s : Set (ℝ × ℝ)},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g s)
    {k : ℕ} {S : Fin k → ℝ × ℝ → P} {G : Fin k → P → ℝ × ℝ} (hS : IsCrossStrips S G) :
    ∃ (F : Fin k → ℝ × ℝ → M) (δ : ℝ) (Φ : P ≃ₜ P), IsStripSystem π T δ F ∧
      (∀ l, F l '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ j '' (S l '' stripBox)) ∧
      (∀ l, F l '' (Icc 0 1 ×ˢ {0}) = j '' (Φ '' (S l '' (Icc 0 1 ×ˢ {0})))) ∧
      (∀ y, (∀ l, y ∉ S l '' (Icc 0 1 ×ˢ Icc (-1) 1)) → Φ y = y) ∧
      ∀ y, Φ y ∈ (𝓡∂ 2).boundary P ↔ y ∈ (𝓡∂ 2).boundary P := by
  choose A δ hδ hδ4 hAc hAi hAm hAmono hA0 hA1 hpage hsmooth himm hend₁ hend₀ using fun i =>
    exists_straightStrip hT hsm hπ hj hjs hjd hrange hbd (fun hg => hlift hg)
      (hS.contMDiffOn_strip i) (hS.isOpen_image i) (hS.contMDiffOn_inv i) (hS.inv_apply i)
      (hS.strip_mem_boundary_iff i)
  choose hsurj γ hγc hγ hγA using fun i =>
    exists_middleHeight (hAc i) (hAm i) (hAmono i) (hA0 i) (hA1 i)
  obtain ⟨K, hKc, hKb, hKS, hKoff⟩ := exists_stripMove
    (fun i => (hS.contMDiffOn_strip i).continuousOn) hS.isOpen_image
    (fun i => (hS.contMDiffOn_inv i).continuousOn) hS.inv_apply hS.disjoint_image hγc hγ
  let Φ : P ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective K hKb) hKc
  have hbox : Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ stripBox := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨δ', hδ', hδ'4, hδle⟩ := exists_pos_le_forall hδ (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨fun i p => j (S i (A i p)), δ', Φ, ⟨hδ', hδ'4, fun i => ?_, fun i => ?_,
    fun i k hik => ?_, hpage, hsmooth, himm, fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_,
    fun y hy => ?_, fun y => ?_⟩
  · exact hj.continuous.comp_continuousOn ((hS.contMDiffOn_strip i).continuousOn.comp (hAc i)
      fun p hp => hbox (hAm i hp))
  · exact fun p hp q hq h => hAi i hp hq (by
      rw [← hS.inv_apply i _ (hbox (hAm i hp)), ← hS.inv_apply i _ (hbox (hAm i hq)),
        hj.injective h])
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact disjoint_left.1 (hS.disjoint_image hik) ⟨_, hbox (hAm i hp), rfl⟩
      ⟨_, hbox (hAm k hq), hj.injective h⟩
  · obtain ⟨i', t, c, k, hc, hk, hk1, h⟩ := hend₁ i
    exact ⟨i', t, c, k, hc, hk, hk1, fun s hs u hu => h s ⟨by linarith [hs.1, hδle i], hs.2⟩ u hu⟩
  · obtain ⟨i', t, c, k, hc, hk, hk1, h⟩ := hend₀ i
    exact ⟨i', t, c, k, hc, hk, hk1, fun s hs u hu => h s ⟨hs.1, hs.2.trans (hδle i)⟩ u hu⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨_, hbox (hAm i hp), rfl⟩, rfl⟩
  · have hline : ∀ s ∈ Icc (0 : ℝ) 1, K (S i ((A i (s, 0)).1, 0)) = S i (A i (s, 0)) :=
      fun s hs => by
        have hA' := hAm i (show ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
          ⟨hs, by norm_num⟩)
        rw [hKS i ((A i (s, 0)).1, 0) ⟨hA'.1, by norm_num⟩]
        refine congrArg _ (Prod.ext rfl ?_)
        show 0 + γ i (A i (s, 0)).1 * max (1 - |0|) 0 = _
        rw [hγA i s hs]
        simp
    ext x
    constructor
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      obtain rfl : u = 0 := hu
      exact ⟨_, ⟨_, ⟨((A i (s, 0)).1, 0), ⟨(hAm i ⟨hs, by norm_num⟩).1, rfl⟩, rfl⟩, rfl⟩,
        congrArg j (hline s hs)⟩
    · rintro ⟨_, ⟨_, ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩, rfl⟩, rfl⟩
      obtain rfl : u = 0 := hu
      obtain ⟨s, hs, rfl⟩ := hsurj i x hx
      exact ⟨(s, 0), ⟨hs, rfl⟩, congrArg j (hline s hs).symm⟩
  · show K y = y
    by_cases h : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hKS i p hp, crossMove_of_one_le]
      by_contra! h
      exact hy i ⟨p, ⟨hp.1, abs_le.1 h.le⟩, rfl⟩
    · exact hKoff y fun i hi => h ⟨i, hi⟩
  · show K y ∈ _ ↔ _
    by_cases hy : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [hKS i p hp, hS.strip_mem_boundary_iff i p hp,
        hS.strip_mem_boundary_iff i _ ((image_crossMove (hγc i) (hγ i)).le ⟨p, hp, rfl⟩)]
      rfl
    · rw [hKoff y fun i hi => hy ⟨i, hi⟩]

end FurtherProofs.ContactClass

end

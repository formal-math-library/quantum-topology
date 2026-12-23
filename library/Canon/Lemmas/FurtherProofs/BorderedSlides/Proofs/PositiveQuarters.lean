/-
The quarters of two positive charts at one crossing.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer

/-!
# Quarters of positive charts

Two positive charts at a crossing of two sets in a Riemann surface, with the sets as axes, have the
same quarters near the crossing, up to a half turn.

## Main results

* `FurtherProofs.BorderedNice.exists_quarter_inter`.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer Manifold3 FloerAnalysis FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedNice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {A B : Set S}
  {p : S} {Ψ Ψ' : OpenPartialHomeomorph S ℂ}

/-- **Quarters of two positive charts**: a quarter of one meets the same or the opposite quarter of
the other. -/
theorem exists_quarter_inter (hΨ : IsStraightening 1 p Ψ) (hΨ' : IsStraightening 1 p Ψ')
    (hax : ∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0))
    (hax' : ∀ z ∈ Ψ'.source, (z ∈ A ↔ (Ψ' z).im = 0) ∧ (z ∈ B ↔ (Ψ' z).re = 0)) (j : ZMod 4) :
    ∃ i : ZMod 4, (i = j ∨ i = j + 2) ∧
      (cornerSet (CornerChart.onUniv Ψ) j ∩ cornerSet (CornerChart.onUniv Ψ') i).Nonempty := by
  classical
  -- the second chart within the first, all of the rest being added to the two sets
  set L := A ∪ Ψ.sourceᶜ
  set U := B ∪ Ψ.sourceᶜ
  have hL : ∀ z ∈ Ψ.source, (z ∈ L ↔ z ∈ A) := fun z hz => by simp [L, hz]
  have hU : ∀ z ∈ Ψ.source, (z ∈ U ↔ z ∈ B) := fun z hz => by simp [U, hz]
  obtain ⟨Ψ₁, hΨ₁, hax₁, hq⟩ := exists_straightening_image (OpenPartialHomeomorph.refl S)
    mdifferentiableOn_id mdifferentiableOn_id Ψ.open_source (subset_univ _) hL hU hΨ.mem_source hΨ'
    hax'
  have haxL : ∀ z ∈ Ψ.source, (z ∈ L ↔ (Ψ z).im = 0) ∧ (z ∈ U ↔ (Ψ z).re = 0) := fun z hz =>
    ⟨(hL z hz).trans (hax z hz).1, (hU z hz).trans (hax z hz).2⟩
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self haxL
  have hc₁ := CornerChart.isCrossingChart_onUniv hΨ₁.target_eq hΨ₁.mem_source hΨ₁.map_self hax₁
  have hright : ∀ {i u}, u ∈ sector i → Ψ (Ψ.symm u) = u := fun {i} _ hu =>
    Ψ.right_inv (hΨ.target_eq ▸ sector_subset_ball i hu)
  have hmem : ∀ {x}, x ∈ Ψ.source → ∀ i,
      (x ∈ cornerSet (CornerChart.onUniv Ψ) i ↔ Ψ x ∈ sector i) := by
    intro x hx i
    refine ⟨?_, fun h => ⟨_, h, Ψ.left_inv hx⟩⟩
    rintro ⟨u, hu, rfl⟩
    exact (hright hu).symm ▸ hu
  have key : ∀ x ∉ L ∪ U, x ∈ cornerSet (CornerChart.onUniv Ψ) j →
      connectedComponentIn (L ∪ U)ᶜ x ⊆ cornerSet (CornerChart.onUniv Ψ) j := by
    intro x hx hxj
    have hsub : connectedComponentIn (L ∪ U)ᶜ x ⊆ Ψ.source := fun y hy => by
      by_contra h
      exact connectedComponentIn_subset _ _ hy (.inl (.inr h))
    have hxK := mem_connectedComponentIn (show x ∈ (L ∪ U)ᶜ from hx)
    have h := subset_sector_of_isPreconnected (isPreconnected_connectedComponentIn.image Ψ
      (Ψ.continuousOn.mono hsub)) ?_ ?_ ?_ (mem_image_of_mem Ψ hxK) ((hmem (hsub hxK) j).1 hxj)
    · exact fun y hy => (hmem (hsub hy) j).2 (h (mem_image_of_mem Ψ hy))
    · rintro _ ⟨y, hy, rfl⟩
      exact hΨ.target_eq ▸ Ψ.map_source (hsub hy)
    · rintro _ ⟨y, hy, rfl⟩ h0
      exact connectedComponentIn_subset _ _ hy (.inr ((haxL y (hsub hy)).2.2 h0))
    · rintro _ ⟨y, hy, rfl⟩ h0
      exact connectedComponentIn_subset _ _ hy (.inl ((haxL y (hsub hy)).1.2 h0))
  set f : S → ℤ := (cornerSet (CornerChart.onUniv Ψ) j).indicator 1 with hfdef
  have hf : ∀ x ∉ L ∪ U, ∀ y ∈ connectedComponentIn (L ∪ U)ᶜ x, f y = f x := by
    intro x hx y hy
    have hiff : y ∈ cornerSet (CornerChart.onUniv Ψ) j ↔ x ∈ cornerSet (CornerChart.onUniv Ψ) j :=
      ⟨fun h => key y (connectedComponentIn_subset _ _ hy) h
        (connectedComponentIn_eq hy ▸ mem_connectedComponentIn (show x ∈ (L ∪ U)ᶜ from hx)),
        fun h => key x hx h hy⟩
    simp only [hfdef, indicator_apply, hiff]
    rfl
  have hsum := CornerChart.alternatingSum_eq_of_isStraightening hf one_ne_zero one_ne_zero hΨ hΨ₁
    haxL hax₁
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv Ψ) i) = if i = j then 1 else 0 := by
    intro i
    have hm := CornerChart.middle_mem_sector i
    rw [hfdef, indicator_apply]
    refine if_congr ⟨?_, fun h => h ▸ ⟨_, hm, rfl⟩⟩ rfl rfl
    rintro ⟨u, hu, he⟩
    have : u = (1 + Complex.I) / 2 * Complex.I ^ i.val :=
      (hright hu).symm.trans ((congrArg Ψ he).trans (hright hm))
    exact sector_eq_of_mem hm (this ▸ hu)
  have hpos : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  obtain ⟨i, hi, hfi⟩ : ∃ i, (i = j ∨ i = j + 2) ∧
      f (quadrantPoint (CornerChart.onUniv Ψ₁) i) ≠ 0 := by
    by_contra! hno
    have h0 := hno j (.inl rfl)
    have h2 := hno (j + 2) (.inr rfl)
    simp only [CornerChart.alternatingSum, hval] at hsum
    have q := fun i => hpos (quadrantPoint (CornerChart.onUniv Ψ₁) i)
    rcases quarter_cases j with rfl | rfl | rfl | rfl
    · have hs : (1 - 0 + 0 - 0 : ℤ) = _ := hsum
      linarith [q 1, q 3, show f (quadrantPoint (CornerChart.onUniv Ψ₁) 2) = 0 from h2]
    · have hs : (0 - 1 + 0 - 0 : ℤ) = _ := hsum
      linarith [q 0, q 2, show f (quadrantPoint (CornerChart.onUniv Ψ₁) 3) = 0 from h2]
    · have hs : (0 - 0 + 1 - 0 : ℤ) = _ := hsum
      linarith [q 1, q 3, show f (quadrantPoint (CornerChart.onUniv Ψ₁) 0) = 0 from h2]
    · have hs : (0 - 0 + 0 - 1 : ℤ) = _ := hsum
      linarith [q 0, q 2, show f (quadrantPoint (CornerChart.onUniv Ψ₁) 1) = 0 from h2]
  obtain ⟨x, ⟨hx, -⟩, hx₁⟩ := hq i
  refine ⟨i, hi, x, ?_, hx⟩
  rw [← apply_eq_of_mem_cornerSet hf hc₁ hx₁] at hfi
  exact mem_of_indicator_ne_zero hfi

end FurtherProofs.BorderedNice

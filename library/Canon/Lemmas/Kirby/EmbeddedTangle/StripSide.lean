/-
Flat strips between Kirby tangles.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Beside
import Canon.Lemmas.Kirby.EmbeddedTangle.Strip

/-!
# Flat strips between Kirby tangles

A flat strip stands alone in a column between two Kirby tangles.

## Main results

* `Kirby.CubeTangle.exists_isStripOf_between`: such a strip belongs to the juxtaposed diagrams.
-/

open Set Function Filter Topology TangleB

noncomputable section

namespace Kirby.CubeTangle

variable {l r l' r' : ℕ} {A B A' B' : Finset ℝ} {f : KirbyDiagram l l'} {g : KirbyDiagram r r'}
  {D : ∀ n, KirbyDiagram n n} {q : ℝ × ℝ → ℝ × ℝ × ℝ} {η : ℝ}

/-- **A flat strip between two Kirby tangles.** -/
theorem exists_isStripOf_between (hq : IsFlatStrip q (1 / 2) η)
    (hD : ∀ U : Finset ℝ, (∀ u ∈ U, |u - 1 / 2| < η) → ∃ K : CubeTangle U U,
      K.undotted = q '' ((U : Set ℝ) ×ˢ Icc 0 1) ∧ K.disks = ∅ ∧ HasClass (D U.card) K)
    (h : AreEnds l r A B) (h' : AreEnds l' r' A' B') : ∃ S 𝒟,
      IsStripOf (fun n => (f.tensor (D n)).tensor g) A B A' B' (placeStrip (1 / 4) (1 / 4) q)
        (1 / 4 * η) S 𝒟 := by
  -- the tangles on the two sides
  have hi : Injective fun x : ℝ => 4 * x := mul_right_injective₀ four_ne_zero
  have hi' : Injective fun x : ℝ => 2 * x - 1 := fun x y e => by simpa using e
  have hi'' : Injective fun x : ℝ => 4 * x - 1 := fun x y e => by simpa using e
  have hi₂ : Injective fun x : ℝ => 2 * x := mul_right_injective₀ two_ne_zero
  obtain ⟨K₁, hK₁⟩ := exists_hasClass f (X := A.image fun x => 4 * x) (Y := A'.image fun x => 4 * x)
    (by rw [Finset.card_image_of_injective _ hi, h.card_left])
    (by rw [Finset.card_image_of_injective _ hi, h'.card_left]) (by
      simp only [Finset.mem_union, Finset.mem_image]
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨by linarith [(h.left x hx).1], by linarith [(h.left x hx).2]⟩
      · exact ⟨by linarith [(h'.left x hx).1], by linarith [(h'.left x hx).2]⟩)
  obtain ⟨K₂, hK₂⟩ := exists_hasClass g (X := B.image fun x => 2 * x - 1)
    (Y := B'.image fun x => 2 * x - 1)
    (by rw [Finset.card_image_of_injective _ hi', h.card_right])
    (by rw [Finset.card_image_of_injective _ hi', h'.card_right]) (by
      simp only [Finset.mem_union, Finset.mem_image]
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨by linarith [(h.right x hx).1], by linarith [(h.right x hx).2]⟩
      · exact ⟨by linarith [(h'.right x hx).1], by linarith [(h'.right x hx).2]⟩)
  have hs : IsFlatStrip (placeStrip (1 / 4) (1 / 4) q) (3 / 8) (1 / 4 * η) := by
    have := hq.place (m := 1 / 4) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 / 4 : ℝ) * (1 / 2) + 1 / 4 = 3 / 8 by norm_num] at this
  -- the strip lies in the second quarter of the cube
  have hsx : ∀ v ∈ placeStrip (1 / 4) (1 / 4) q '' stripAt (3 / 8) (1 / 4 * η),
      1 / 4 < v.1 ∧ v.1 < 1 / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    have := (hq.mem ((p.1 - 1 / 4) / (1 / 4), p.2)
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).1
    simp only [placeStrip]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  let L : Set (ℝ × ℝ × ℝ) → Set (ℝ × ℝ × ℝ) := fun S => (fun v => (v.1 / 2, v.2)) ''
    ((fun v => (v.1 / 2, v.2)) '' S)
  let R : Set (ℝ × ℝ × ℝ) → Set (ℝ × ℝ × ℝ) := fun S => (fun v => ((v.1 + 1) / 2, v.2)) '' S
  have hL : ∀ {S : Set (ℝ × ℝ × ℝ)}, (∀ v ∈ S, v.1 ∈ Ioo (0 : ℝ) 1) → ∀ v ∈ L S, v.1 < 1 / 4 := by
    rintro S hS _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    simp only
    linarith [(hS v hv).2]
  have hR : ∀ {S : Set (ℝ × ℝ × ℝ)}, (∀ v ∈ S, v.1 ∈ Ioo (0 : ℝ) 1) → ∀ v ∈ R S, 1 / 2 < v.1 := by
    rintro S hS _ ⟨v, hv, rfl⟩
    simp only
    linarith [(hS v hv).1]
  have hd : ∀ Δ ∈ L '' K₁.disks ∪ R '' K₂.disks,
      Disjoint Δ (placeStrip (1 / 4) (1 / 4) q '' stripAt (3 / 8) (1 / 4 * η)) := by
    have h1 : ∀ {X Y : Finset ℝ} {K : CubeTangle X Y}, ∀ Δ ∈ K.disks, ∀ v ∈ Δ,
        v.1 ∈ Ioo (0 : ℝ) 1 := fun Δ hΔ v hv => by
        have := subset_openBox_of_mem_disks hΔ hv
        exact ⟨this.1, this.2.1⟩
    rintro _ (⟨Δ, hΔ, rfl⟩ | ⟨Δ, hΔ, rfl⟩) <;> rw [Set.disjoint_left] <;> intro v hv hv'
    · exact ((hL (h1 Δ hΔ) v hv).trans (hsx v hv').1).false
    · exact ((hR (h1 Δ hΔ) v hv).trans (hsx v hv').2).false
  refine ⟨L K₁.undotted ∪ R K₂.undotted, L '' K₁.disks ∪ R '' K₂.disks, hs, ?_,
    fun Δ hΔ p hp hv => ((hd Δ hΔ).notMem_of_mem_left hv (mem_image_of_mem _ hp)).elim,
    fun U hU => ?_⟩
  · rw [disjoint_union_left, Set.disjoint_left, Set.disjoint_left]
    exact ⟨fun v hv hv' => ((hL (fun v => K₁.fst_mem_Ioo) v hv).trans (hsx v hv').1).false,
      fun v hv hv' => ((hR (fun v => K₂.fst_mem_Ioo) v hv).trans (hsx v hv').2).false⟩
  · obtain ⟨K₀, h1, h2, h3⟩ := hD (U.image fun x => 4 * x - 1) (by
      refine Finset.forall_mem_image.2 fun u hu => ?_
      have := abs_lt.1 (hU u hu)
      exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩)
    rw [Finset.card_image_of_injective _ hi''] at h3
    have e : ∀ {A : Finset ℝ} (x : ℝ), x ∈ (A ∪ U).image (fun x => 2 * x) ↔
        2 * x ∈ A.image (fun x => 4 * x) ∨ 2 * x - 1 ∈ U.image fun x => 4 * x - 1 := fun {A} x => by
      have e1 : x ∈ (A ∪ U).image (fun x => 2 * x) ↔ x / 2 ∈ A ∪ U := by
        have h := hi₂.mem_finset_image (s := A ∪ U) (a := x / 2)
        rwa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] at h
      rw [e1, Finset.mem_union, ← hi.mem_finset_image, ← hi''.mem_finset_image (s := U)]
      rw [show 4 * (x / 2) = 2 * x by ring]
    have e' : ∀ {A B : Finset ℝ} (x : ℝ), x ∈ A ∪ U ∪ B ↔
        2 * x ∈ (A ∪ U).image (fun x => 2 * x) ∨ 2 * x - 1 ∈ B.image fun x => 2 * x - 1 :=
      fun {A B} x => by
        rw [hi₂.mem_finset_image, hi'.mem_finset_image, Finset.mem_union]
    obtain ⟨K₃, hK₃⟩ := exists_isHalves K₁ K₀ (X := (A ∪ U).image fun x => 2 * x)
      (Y := (A' ∪ U).image fun x => 2 * x) e e
    obtain ⟨K, hK⟩ := exists_isHalves K₃ K₂ (X := A ∪ U ∪ B) (Y := A' ∪ U ∪ B') e' e'
    have hKd : K.disks = L '' K₁.disks ∪ R '' K₂.disks := by
      rw [hK.2, hK₃.2, h2, image_empty, union_empty, image_image]
    refine ⟨K, ?_, hKd, ?_, (hK₁.halves h3 hK₃).halves hK₂ hK⟩
    · rw [hK.1, hK₃.1, h1, image_union, union_right_comm]
      congr 1
      simp only [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨_, z⟩, ⟨h, hz⟩, rfl⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
        refine ⟨(u, z), ⟨hu, hz⟩, ?_⟩
        simp only [placeStrip, show (u - 1 / 4) / (1 / 4) = 4 * u - 1 by ring]
        exact Prod.ext (by ring) rfl
      · rintro _ ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
        refine ⟨(4 * u - 1, z), ⟨Finset.mem_image_of_mem _ hu, hz⟩, ?_⟩
        simp only [placeStrip, show (u - 1 / 4) / (1 / 4) = 4 * u - 1 by ring]
        exact Prod.ext (by ring) rfl
    · rw [Set.disjoint_left]
      intro v hv hv'
      obtain ⟨Δ, hΔ, hv⟩ := K.dotted_subset hv
      exact (hd Δ (hKd ▸ hΔ)).notMem_of_mem_left hv hv'

end Kirby.CubeTangle

end

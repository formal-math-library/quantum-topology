/-
Parallels in flat strips beside Kirby tangles.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatStrip
import Canon.Lemmas.Kirby.EmbeddedTangle.HasClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.Kirby.EmbeddedTangle.PartRims
import Canon.Lemmas.Kirby.EmbeddedTangle.Stack

/-!
# Flat strips beside Kirby tangles

A diagram in which one strand may be erased or replaced by parallels is realised by a Kirby tangle
with a flat strip beside it: the parallels are lines along the strip.

## Main definitions

* `Kirby.CubeTangle.IsStripOf`: the strip of a family of diagrams.

## Main results

* `Kirby.CubeTangle.IsStripOf.comp`: the strips of diagrams on top of each other.
-/

open Set Function Filter Topology TangleB Manifold
open scoped ContDiff

noncomputable section

namespace Kirby

variable {q q' : ℝ × ℝ → ℝ × ℝ × ℝ} {c η η' : ℝ}

/-- The lines along a strip on top of another one. -/
theorem image_stackStrip (h : IsFlatStrip q c η) (h' : IsFlatStrip q' c η) (U : Set ℝ) :
    stackStrip q q' '' (U ×ˢ Icc 0 1) =
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) '' (q '' (U ×ˢ Icc 0 1)) ∪
        (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (p.2.2 + 1) / 2)) '' (q' '' (U ×ˢ Icc 0 1)) := by
  obtain ⟨ζ, hζ, hlo⟩ := exists_stackStrip_eq_lower (q := q) h'
  obtain ⟨ζ', hζ', hup⟩ := exists_stackStrip_eq_upper (q' := q') h
  rw [image_image, image_image]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    obtain hz | hz := le_or_gt p.2 (1 / 2)
    · exact Or.inl ⟨(p.1, 2 * p.2), ⟨hp.1, by linarith [hp.2.1], by linarith⟩,
        (hlo p (by linarith)).symm⟩
    · exact Or.inr ⟨(p.1, 2 * p.2 - 1), ⟨hp.1, by linarith, by linarith [hp.2.2]⟩,
        (hup p (by linarith)).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, p.2 / 2), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_⟩
    rw [hlo _ (by linarith [hp.2.2]), mul_div_cancel₀ _ two_ne_zero]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, (p.2 + 1) / 2), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_⟩
    rw [hup _ (by linarith [hp.2.1]), mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right]

namespace CubeTangle

variable {l r l' r' l'' r'' : ℕ} {A B A' B' A'' B'' : Finset ℝ}
  {D : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')}
  {E : ∀ n, KirbyDiagram (l' + n + r') (l'' + n + r'')}
  {S S' : Set (ℝ × ℝ × ℝ)} {𝒟 𝒟' : Set (Set (ℝ × ℝ × ℝ))}

/-- The sets `A` and `B` are places for `l` strands on the left and `r` strands on the right of a
strip round `3 / 8`. -/
structure AreEnds (l r : ℕ) (A B : Finset ℝ) : Prop where
  card_left : A.card = l
  card_right : B.card = r
  left : ∀ x ∈ A, x ∈ Ioo (0 : ℝ) (1 / 4)
  right : ∀ x ∈ B, x ∈ Ioo (1 / 2 : ℝ) 1

/-- **The strip of a family of diagrams.**  The lines along the flat strip `q` over `n` places form,
with the strands `S` and the disks `𝒟` beside the strip, a Kirby tangle in the class of the diagram
`D n`.  Disks that the strip crosses are horizontal, and it is vertical there. -/
structure IsStripOf (D : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')) (A B A' B' : Finset ℝ)
    (q : ℝ × ℝ → ℝ × ℝ × ℝ) (η : ℝ) (S : Set (ℝ × ℝ × ℝ)) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) : Prop where
  isFlatStrip : IsFlatStrip q (3 / 8) η
  disjoint : Disjoint S (q '' stripAt (3 / 8) η)
  crosses : ∀ Δ ∈ 𝒟, ∀ p ∈ stripAt (3 / 8) η, q p ∈ Δ →
    (∀ᶠ p' in 𝓝 p, q p' = (p'.1, 0, p'.2)) ∧ (∀ v ∈ Δ, v.2.2 = p.2) ∧
      ∀ x ∈ Icc (3 / 8 - η) (3 / 8 + η), q (x, p.2) ∈ Δ
  exists_hasClass : ∀ U : Finset ℝ, (∀ u ∈ U, |u - 3 / 8| < η) →
    ∃ K : CubeTangle (A ∪ U ∪ B) (A' ∪ U ∪ B'), K.undotted = S ∪ q '' ((U : Set ℝ) ×ˢ Icc 0 1) ∧
      K.disks = 𝒟 ∧ Disjoint K.dotted (q '' stripAt (3 / 8) η) ∧ HasClass (D U.card) K

namespace IsStripOf

/-- A narrower strip. -/
theorem mono (h : IsStripOf D A B A' B' q η S 𝒟) (hη' : 0 < η') (hη : η' ≤ η) :
    IsStripOf D A B A' B' q η' S 𝒟 := by
  have hs := image_mono (f := q) (stripAt_mono (c := 3 / 8) hη)
  refine ⟨h.isFlatStrip.mono hη' hη, h.disjoint.mono_right hs, fun Δ hΔ p hp hq => ?_,
    fun U hU => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.crosses Δ hΔ p (stripAt_mono hη hp) hq
    exact ⟨h1, h2, fun x hx => h3 x ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · obtain ⟨K, h1, h2, h3, h4⟩ := h.exists_hasClass U fun u hu => (hU u hu).trans_le hη
    exact ⟨K, h1, h2, h3.mono_right hs, h4⟩

/-- Diagrams with larger classes have the same strip. -/
theorem congr (h : IsStripOf D A B A' B' q η S 𝒟) {D' : ∀ n, KirbyDiagram (l + n + r) (l' + n + r')}
    (hD : ∀ n (X Y : Finset ℝ) (K : CubeTangle X Y), HasClass (D n) K → HasClass (D' n) K) :
    IsStripOf D' A B A' B' q η S 𝒟 :=
  ⟨h.isFlatStrip, h.disjoint, h.crosses, fun U hU => by
    obtain ⟨K, h1, h2, h3, h4⟩ := h.exists_hasClass U hU
    exact ⟨K, h1, h2, h3, hD _ _ _ K h4⟩⟩

/-- The other strands lie between the bottom and the top of the cube, and the disks lie between
them. -/
theorem snd_snd_mem (h : IsStripOf D A B A' B' q η S 𝒟) : (∀ p ∈ S, p.2.2 ∈ Icc (0 : ℝ) 1) ∧
    ∀ Δ ∈ 𝒟, ∀ p ∈ Δ, p.2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨K, h1, h2, -⟩ := h.exists_hasClass ∅ (by simp)
  exact ⟨fun p hp => mem_Icc_of_mem_undotted (K := K) (h1.symm.subset (Or.inl hp)), fun Δ hΔ p hp =>
    (subset_openBox_of_mem_disks (K := K) (h2.symm.subset hΔ) hp).2.2.2.2⟩

/-- **The strips of diagrams on top of each other.** -/
theorem comp (h : IsStripOf D A B A' B' q η S 𝒟) (h' : IsStripOf E A' B' A'' B'' q' η S' 𝒟') :
    IsStripOf (fun n => (D n).comp (E n)) A B A'' B'' (stackStrip q q') η
      ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) '' S ∪
        (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (p.2.2 + 1) / 2)) '' S')
      (((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) '' ·) '' 𝒟 ∪
        ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (p.2.2 + 1) / 2)) '' ·) '' 𝒟') := by
  have hq := h.isFlatStrip
  have hq' := h'.isFlatStrip
  obtain ⟨ζ, hζ, hlo⟩ := exists_stackStrip_eq_lower (q := q) hq'
  obtain ⟨ζ', hζ', hup⟩ := exists_stackStrip_eq_upper (q' := q') hq
  obtain ⟨hS, h𝒟⟩ := h.snd_snd_mem
  obtain ⟨hS', h𝒟'⟩ := h'.snd_snd_mem
  have hinj : ∀ {v v' : ℝ × ℝ × ℝ}, (v.1, v.2.1, v.2.2 / 2) = (v'.1, v'.2.1, v'.2.2 / 2) → v = v' :=
    fun e => by
      simp only [Prod.mk.injEq, div_left_inj' (two_ne_zero (α := ℝ))] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  have hinj' : ∀ {v v' : ℝ × ℝ × ℝ},
      (v.1, v.2.1, (v.2.2 + 1) / 2) = (v'.1, v'.2.1, (v'.2.2 + 1) / 2) → v = v' := fun e => by
    simp only [Prod.mk.injEq, div_left_inj' (two_ne_zero (α := ℝ)), add_left_inj] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  -- points of the lower strip and of the upper part, and the other way round
  have hx : ∀ {v v' : ℝ × ℝ × ℝ}, v.2.2 ≤ 1 → 0 ≤ v'.2.2 →
      (v.1, v.2.1, v.2.2 / 2) = (v'.1, v'.2.1, (v'.2.2 + 1) / 2) → v.2.2 = 1 ∧ v'.2.2 = 0 ∧
        v.1 = v'.1 ∧ v.2.1 = v'.2.1 := fun h h' e => by
    simp only [Prod.mk.injEq] at e
    exact ⟨by linarith [e.2.2], by linarith [e.2.2], e.1, e.2.1⟩
  refine ⟨hq.stack hq', ?_, ?_, fun U hU => ?_⟩
  · rw [stripAt, image_stackStrip hq hq', disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;>
      rintro _ ⟨v, hv, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
    · exact h.disjoint.notMem_of_mem_left hv ⟨p, hp, hinj e⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hx (hS v hv).2 (hq'.mem p hp).2.2.1.1 e.symm
      obtain ⟨x, z⟩ := p
      obtain rfl : z = 0 := (hq'.snd_snd_eq hp).1 h2
      rw [hq'.apply_zero] at h3 h4
      refine h.disjoint.notMem_of_mem_left hv ⟨(x, 1), ⟨hp.1, zero_le_one, le_rfl⟩, ?_⟩
      rw [hq.apply_one]
      exact Prod.ext h3.symm (Prod.ext h4.symm h1.symm)
    · obtain ⟨h1, h2, h3, h4⟩ := hx (hq.mem p hp).2.2.1.2 (hS' v hv).1 e
      obtain ⟨x, z⟩ := p
      obtain rfl : z = 1 := (hq.snd_snd_eq hp).2 h1
      rw [hq.apply_one] at h3 h4
      refine h'.disjoint.notMem_of_mem_left hv ⟨(x, 0), ⟨hp.1, le_rfl, zero_le_one⟩, ?_⟩
      rw [hq'.apply_zero]
      exact Prod.ext h3 (Prod.ext h4 h2.symm)
    · exact h'.disjoint.notMem_of_mem_left hv ⟨p, hp, hinj' e⟩
  · rintro _ (⟨Δ, hΔ, rfl⟩ | ⟨Δ, hΔ, rfl⟩) p hp ⟨v, hv, e⟩
    · have hz : p.2 < 1 / 2 := by
        by_contra hz
        rw [hup p (by linarith)] at e
        have h1 := (hq'.mem (p.1, 2 * p.2 - 1) ⟨hp.1, by linarith, by linarith [hp.2.2]⟩).2.2.1.1
        have h2 := (h𝒟 Δ hΔ v hv).2
        simp only [Prod.mk.injEq] at e
        linarith [e.2.2]
      rw [hlo p (by linarith)] at e
      have hp' : (p.1, 2 * p.2) ∈ stripAt (3 / 8) η := ⟨hp.1, by linarith [hp.2.1], by linarith⟩
      obtain ⟨h1, h2, h3⟩ := h.crosses Δ hΔ (p.1, 2 * p.2) hp' (hinj e ▸ hv)
      refine ⟨?_, ?_, fun x hx => ⟨_, h3 x hx, (hlo (x, p.2) (by linarith)).symm⟩⟩
      · have hc : Tendsto (fun p : ℝ × ℝ => (p.1, 2 * p.2)) (𝓝 p) (𝓝 (p.1, 2 * p.2)) :=
          (continuous_fst.prodMk (continuous_const.mul continuous_snd)).tendsto p
        filter_upwards [hc.eventually h1, continuous_snd.continuousAt.eventually_lt_const
          (show p.2 < ζ by linarith)] with p' h4 h5
        rw [hlo p' h5, h4]
        simp
      · rintro _ ⟨w, hw, rfl⟩
        have := h2 w hw
        simp only at this ⊢
        linarith
    · have hz : 1 / 2 < p.2 := by
        by_contra hz
        rw [hlo p (by linarith)] at e
        have h1 := (hq.mem (p.1, 2 * p.2) ⟨hp.1, by linarith [hp.2.1], by linarith⟩).2.2.1.2
        have h2 := (h𝒟' Δ hΔ v hv).1
        simp only [Prod.mk.injEq] at e
        linarith [e.2.2]
      rw [hup p (by linarith)] at e
      have hp' : (p.1, 2 * p.2 - 1) ∈ stripAt (3 / 8) η :=
        ⟨hp.1, by linarith, by linarith [hp.2.2]⟩
      obtain ⟨h1, h2, h3⟩ := h'.crosses Δ hΔ (p.1, 2 * p.2 - 1) hp' (hinj' e ▸ hv)
      refine ⟨?_, ?_, fun x hx => ⟨_, h3 x hx, (hup (x, p.2) (by linarith)).symm⟩⟩
      · have hc : Tendsto (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)) (𝓝 p) (𝓝 (p.1, 2 * p.2 - 1)) :=
          (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub
            continuous_const)).tendsto p
        filter_upwards [hc.eventually h1, continuous_snd.continuousAt.eventually_const_lt
          (show ζ' < p.2 by linarith)] with p' h4 h5
        rw [hup p' h5, h4]
        simp
      · rintro _ ⟨w, hw, rfl⟩
        have := h2 w hw
        simp only at this ⊢
        linarith
  · obtain ⟨K₁, h1, h2, h3, h4⟩ := h.exists_hasClass U hU
    obtain ⟨K₂, h1', h2', h3', h4'⟩ := h'.exists_hasClass U hU
    obtain ⟨K, hK⟩ := exists_isStack K₁ K₂
    refine ⟨K, ?_, ?_, ?_, h4.stack h4' hK⟩
    · rw [hK.1, h1, h1', image_union, image_union, image_stackStrip hq hq']
      exact union_union_union_comm _ _ _ _
    · rw [hK.2, h2, h2']
    · have hd : ∀ v ∈ K₁.dotted, v.2.2 < 1 := fun v hv => by
        obtain ⟨Δ, hΔ, hv⟩ := K₁.dotted_subset hv
        exact (h𝒟 Δ (h2.subset hΔ) v hv).2
      have hd' : ∀ v ∈ K₂.dotted, 0 < v.2.2 := fun v hv => by
        obtain ⟨Δ, hΔ, hv⟩ := K₂.dotted_subset hv
        exact (h𝒟' Δ (h2'.subset hΔ) v hv).1
      rw [hK.dotted_eq, stripAt, image_stackStrip hq hq', disjoint_union_left,
        disjoint_union_right, disjoint_union_right]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;>
        rintro _ ⟨v, hv, rfl⟩ ⟨_, ⟨p, hp, rfl⟩, e⟩
      · exact h3.notMem_of_mem_left hv ⟨p, hp, hinj e⟩
      · exact (hd v hv).ne (hx (hd v hv).le (hq'.mem p hp).2.2.1.1 e.symm).1
      · exact (hd' v hv).ne' (hx (hq.mem p hp).2.2.1.2 (hd' v hv).le e).2.1
      · exact h3'.notMem_of_mem_left hv ⟨p, hp, hinj' e⟩

end IsStripOf

end CubeTangle

end Kirby

end

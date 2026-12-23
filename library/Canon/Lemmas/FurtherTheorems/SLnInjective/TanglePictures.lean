/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionRays
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.Tangle.GraphBraid.Product

/-!
# Pictures of products of framed tangles

The oriented framed points of framed tangles side by side, and on top of each other, are those of
the single tangles, moved to their places.  Those of a braid of graphs with the blackboard framing
are rays.

## Main definitions

* `FurtherTheorems.SLnInjective.shiftPair`: an oriented framed point moved by a vector.

## Main results

* `FurtherTheorems.SLnInjective.tanglePicture_of_isTensor`
* `FurtherTheorems.SLnInjective.tanglePicture_of_isProduct`
* `FurtherTheorems.SLnInjective.tanglePicture_graphBraid`
-/

open scoped Manifold ContDiff
open Set Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The oriented framed point `x` moved by the vector `s`. -/
def shiftPair (s : Space) (x : TangentPair (𝓡 3) Space) : TangentPair (𝓡 3) Space :=
  ⟨x.1 + s, x.2⟩

/-- Moved rays. -/
theorem shiftPair_image_upRay (s p d : Space) : shiftPair s '' upRay p d = upRay (p + s) d := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, b, c, ha, hb, rfl⟩, rfl⟩
    exact ⟨a, b, c, ha, hb, rfl⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    exact ⟨_, ⟨a, b, c, ha, hb, rfl⟩, rfl⟩

/-- The oriented framed points in the coordinate space, from the oriented points and the framing. -/
def pairPicture (C F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : Set (TangentPair (𝓡 3) Space) :=
  {x | ∃ p v f : ℝ × ℝ × ℝ, (p, v) ∈ C ∧ (p, f) ∈ F ∧ ∃ b r : ℝ, 0 < b ∧
    x = ⟨boxCoord p, boxCoord v, b • boxCoord f + r • boxCoord v⟩}

/-- The points of a union, if mixed points belong to one of the parts. -/
theorem pairPicture_union {C F C' F' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    (h : ∀ p v f, (p, v) ∈ C → (p, f) ∈ F' → (p, f) ∈ F)
    (h' : ∀ p v f, (p, v) ∈ C' → (p, f) ∈ F → (p, f) ∈ F') :
    pairPicture (C ∪ C') (F ∪ F') = pairPicture C F ∪ pairPicture C' F' := by
  ext x
  constructor
  · rintro ⟨p, v, f, hv | hv, hf | hf, hx⟩
    · exact Or.inl ⟨p, v, f, hv, hf, hx⟩
    · exact Or.inl ⟨p, v, f, hv, h p v f hv hf, hx⟩
    · exact Or.inr ⟨p, v, f, hv, h' p v f hv hf, hx⟩
    · exact Or.inr ⟨p, v, f, hv, hf, hx⟩
  · rintro (⟨p, v, f, hv, hf, hx⟩ | ⟨p, v, f, hv, hf, hx⟩)
    · exact ⟨p, v, f, Or.inl hv, Or.inl hf, hx⟩
    · exact ⟨p, v, f, Or.inr hv, Or.inr hf, hx⟩

/-- The points of a moved tangle. -/
theorem pairPicture_image_add (u : ℝ × ℝ × ℝ) (C F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :
    pairPicture ((fun q => (q.1 + u, q.2)) '' C) ((fun q => (q.1 + u, q.2)) '' F) =
      shiftPair (boxCoord u) '' pairPicture C F := by
  ext x
  constructor
  · rintro ⟨_, v, f, ⟨⟨p, v'⟩, hv, e⟩, ⟨⟨p', f'⟩, hf, e'⟩, b, r, hb, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨h1, rfl⟩ := Prod.mk.inj e'
    obtain rfl : p' = p := add_right_cancel h1
    refine ⟨_, ⟨p', v', f', hv, hf, b, r, hb, rfl⟩, ?_⟩
    show (⟨boxCoord p' + boxCoord u, _⟩ : TangentPair (𝓡 3) Space) = _
    rw [← map_add]
    rfl
  · rintro ⟨_, ⟨p, v, f, hv, hf, b, r, hb, rfl⟩, rfl⟩
    refine ⟨p + u, v, f, ⟨_, hv, rfl⟩, ⟨_, hf, rfl⟩, b, r, hb, ?_⟩
    rw [map_add]
    rfl

variable {a c a₁ c₁ a₂ c₂ : ℕ}

theorem tanglePicture_eq (T : FramedTangleB a c) :
    tanglePicture T = pairPicture T.orientedCarrier T.framing := rfl

theorem mem_carrier_of_mem_orientedCarrier {T : TangleB a c} {p v : ℝ × ℝ × ℝ}
    (h : (p, v) ∈ T.orientedCarrier) : p ∈ T.carrier :=
  T.image_fst_orientedCarrier ▸ mem_image_of_mem _ h

/-- **Framed tangles side by side.** -/
theorem tanglePicture_of_isTensor {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h : T₁.IsTensor T₂ T) :
    tanglePicture T = tanglePicture T₁ ∪ shiftPair (boxCoord (T₁.width, 0, 0)) ''
      tanglePicture T₂ := by
  have hlt : ∀ p ∈ T₁.carrier, p.1 < T₁.width := fun p hp => by
    rw [← T₁.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (T₁.fst_mem_Ioo_of_mem_orientedCarrier hq).2
  have hgt : ∀ p ∈ T₂.carrier, 0 < p.1 := fun p hp => by
    rw [← T₂.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (T₂.fst_mem_Ioo_of_mem_orientedCarrier hq).1
  have key : ∀ p q : ℝ × ℝ × ℝ, p ∈ T₁.carrier → q ∈ T₂.carrier → q + (T₁.width, 0, 0) ≠ p := by
    rintro p q hp hq rfl
    have h1 := hlt _ hp
    have h2 := hgt _ hq
    simp only [Prod.fst_add] at h1
    linarith
  rw [tanglePicture_eq, h.1.2.2.2, h.2, pairPicture_union, pairPicture_image_add]
  · rfl
  · rintro p v f hv ⟨⟨q, f'⟩, hq, e⟩
    exact absurd (Prod.mk.inj e).1 (key p q (mem_carrier_of_mem_orientedCarrier hv)
      (T₂.fst_mem_carrier_of_mem_framing hq))
  · rintro p v f ⟨⟨q, v'⟩, hq, e⟩ hf
    exact absurd (Prod.mk.inj e).1 (key p q (T₁.fst_mem_carrier_of_mem_framing hf)
      (mem_carrier_of_mem_orientedCarrier hq))

/-- The framing of a framed tangle with plain ends is the blackboard framing at the ends. -/
theorem IsPlain.framing_of_mem {T : FramedTangleB a c} (hT : IsPlain T) {q f : ℝ × ℝ × ℝ}
    (hz : q.2.2 = 0 ∨ q.2.2 = T.height) (h : (q, f) ∈ T.framing) : f = (0, -1, 0) := by
  rcases h with ⟨i, t, ht, e⟩ | ⟨j, t, e⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨ε, hε, h1⟩ := hT.blackboard i
    refine h1 t ?_
    by_contra h2
    have h0 : 0 < t := lt_of_not_ge fun h => h2 (Or.inl ⟨ht.1, h.trans hε.le⟩)
    have h1' : t < 1 := lt_of_not_ge fun h => h2 (Or.inr ⟨by linarith, ht.2⟩)
    obtain ⟨-, -, -, -, h5, h6⟩ := T.arc_mem_openBox i t ⟨h0, h1'⟩
    rcases hz with hz | hz
    · exact h5.ne' hz
    · exact h6.ne hz
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox j t
    rcases hz with hz | hz
    · exact absurd hz h5.ne'
    · exact absurd hz h6.ne

/-- Every point of a framed tangle has a framing vector. -/
theorem exists_mem_framing {T : FramedTangleB a c} {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ f, (p, f) ∈ T.framing := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩⟩
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, Or.inr ⟨j, t, rfl⟩⟩

/-- **Framed tangles on top of each other.** -/
theorem tanglePicture_of_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h₁ : IsPlain T₁) (h₂ : IsPlain T₂) (h : T₁.IsProduct T₂ T) :
    tanglePicture T = tanglePicture T₂ ∪ shiftPair (boxCoord (0, 0, T₂.height)) ''
      tanglePicture T₁ := by
  have hz₁ : ∀ p ∈ T₁.carrier, 0 ≤ p.2.2 := fun p hp => by
    rw [← T₁.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (T₁.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1
  have hz₂ : ∀ p ∈ T₂.carrier, p.2.2 ≤ T₂.height := fun p hp => by
    rw [← T₂.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (T₂.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2
  -- common points are on the common face
  have key : ∀ q : ℝ × ℝ × ℝ, q ∈ T₁.carrier → q + (0, 0, T₂.height) ∈ T₂.carrier →
      q.2.2 = 0 ∧ (q + (0, 0, T₂.height)).2.2 = T₂.height := fun q hq hq' => by
    have h3 := hz₁ q hq
    have h4 := hz₂ _ hq'
    simp only [Prod.snd_add] at h4 ⊢
    exact ⟨by linarith, by linarith⟩
  rw [tanglePicture_eq, h.1.orientedCarrier_eq_union, h.2, pairPicture_union, pairPicture_image_add]
  · rfl
  · rintro p v f hv ⟨⟨q, f'⟩, hq, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hp := mem_carrier_of_mem_orientedCarrier hv
    obtain ⟨h3, h4⟩ := key q (T₁.fst_mem_carrier_of_mem_framing hq) hp
    obtain ⟨g, hg⟩ := exists_mem_framing hp
    rwa [h₁.framing_of_mem (Or.inl h3) hq, ← h₂.framing_of_mem (Or.inr h4) hg]
  · rintro p v f ⟨⟨q, v'⟩, hq, e⟩ hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hq' := mem_carrier_of_mem_orientedCarrier hq
    obtain ⟨h3, h4⟩ := key q hq' (T₂.fst_mem_carrier_of_mem_framing hf)
    obtain ⟨g, hg⟩ := exists_mem_framing hq'
    rw [h₂.framing_of_mem (Or.inr h4) hf, ← h₁.framing_of_mem (Or.inl h3) hg]
    exact ⟨_, hg, rfl⟩

/-- **Braids of graphs** with the blackboard framing consist of rays. -/
theorem tanglePicture_graphBraid {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}
    (h : IsGraphBraid W H P) (d : Fin n → Bool) :
    tanglePicture (FramedTangleB.graphBraid h (isGraphFraming_zero H) d) =
      ⋃ i, ⋃ z : Icc (0 : ℝ) H, upRay (boxCoord ((P i z).1, (P i z).2, z))
        (dirSign (!d i) • boxCoord ((deriv (P i) z).1, (deriv (P i) z).2, 1)) := by
  have ho : (FramedTangleB.graphBraid h (isGraphFraming_zero H) d).orientedCarrier = _ :=
    h.orientedCarrier_tangle d
  have hup : boxCoord (Real.sin 0, -Real.cos 0, 0) = upVector := by
    ext i
    fin_cases i <;> simp [boxCoord_apply]
  rw [tanglePicture_eq, ho, FramedTangleB.framing_graphBraid]
  ext x
  constructor
  · rintro ⟨p, v, f, hv, hf, b, r, hb, rfl⟩
    obtain ⟨i, z, hz, k, hk, e⟩ := mem_iUnion.1 hv
    obtain ⟨j, z', hz', e'⟩ := mem_iUnion.1 hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨⟨z, hz⟩, k, b, r * k, hk, hb, ?_⟩⟩
    have hs : boxCoord ((if d i = true then -k else k) •
        ((deriv (P i) z).1, (deriv (P i) z).2, (1 : ℝ))) =
          k • dirSign (!d i) • boxCoord ((deriv (P i) z).1, (deriv (P i) z).2, 1) := by
      rw [map_smul, smul_smul]
      cases d i <;> simp [dirSign]
    rw [hs, hup, smul_smul r k]
  · intro hx
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    obtain ⟨⟨z, hz⟩, k, b, r, hk, hb, rfl⟩ := mem_iUnion.1 hx
    refine ⟨_, _, _, mem_iUnion.2 ⟨i, z, hz, k, hk, rfl⟩, mem_iUnion.2 ⟨i, z, hz, rfl⟩, b, r / k,
      hb, ?_⟩
    have hs : boxCoord ((if d i = true then -k else k) •
        ((deriv (P i) z).1, (deriv (P i) z).2, (1 : ℝ))) =
          k • dirSign (!d i) • boxCoord ((deriv (P i) z).1, (deriv (P i) z).2, 1) := by
      rw [map_smul, smul_smul]
      cases d i <;> simp [dirSign]
    rw [hs, hup, smul_smul (r / k) k, div_mul_cancel₀ r hk.ne']

end FurtherTheorems.SLnInjective

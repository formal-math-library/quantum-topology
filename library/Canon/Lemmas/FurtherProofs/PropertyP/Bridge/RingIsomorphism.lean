/-
Coverings of the ring which are the same near the boundary.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RefilledRing

/-!
# Isomorphisms over the ring

Two coverings of the ring are related by a map which is the identity near the boundary, also for the
frames.  Such maps are composed and inverted, and they do not matter for refilled rings.

## Main definitions

* `FurtherProofs.PropertyP.IsRingIsomorphism`

## Main results

* `FurtherProofs.PropertyP.IsRingMap.comp`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace SpinTurn

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}

theorem IsReflAt.comp {S : SpinTurn Y} {T : SpinTurn X} {f : X → Y} {x : X} (hS : S.IsReflAt (f x))
    (hT : T.IsReflAt x) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hfG : ∀ (g : G) x, f (g • x) = g • f x) :
    (S.comp hf hfG T).IsReflAt x :=
  ⟨by simp [SpinTurn.comp, hT.1, hS.1], by simp [SpinTurn.comp, hT.2.1, hS.2.1], fun t => by
    simp [SpinTurn.comp, hT.1, hT.2.1, hT.2.2, hS.2.2]⟩

theorem IsReflAt.symm {T : SpinTurn X} {g : Y → X} {y : Y} (hT : T.IsReflAt (g y))
    (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g) (hgG : ∀ (a : G) y, g (a • y) = a • g y) :
    (T.symm hg hgG).IsReflAt y :=
  ⟨by simp [SpinTurn.symm, hT.1], by simp [SpinTurn.symm, hT.2.1], fun t => by
    simp [SpinTurn.symm, hT.1, hT.2.1, hT.2.2]⟩

end SpinTurn

variable {P P' P'' P₀ P₀' W : Piece (Fin 2 → ℤˣ) pairTwist} {b : P → ℂ × ℂ} {b' : P' → ℂ × ℂ}
  {b'' : P'' → ℂ × ℂ} {b₀ : P₀ → ℂ × ℂ} {b₀' : P₀' → ℂ × ℂ}

/-- The coverings `P` and `P'` of the ring are the same, by a map which does not change the angle
along the ring, commutes with the rotations along the ring and is the identity near the boundary. -/
structure IsRingIsomorphism (b : P → ℂ × ℂ) (b' : P' → ℂ × ℂ) (α : P → P') : Prop where
  isPart : Piece.IsPart α
  surjective : Function.Surjective α
  angle_eq (x : P) : (b' (α x)).1 / ‖(b' (α x)).1‖ = (b x).1 / ‖(b x).1‖
  rotation_iff (x y : P) (u : Circle) :
    b' (α y) = (u * (b' (α x)).1, (b' (α x)).2) ↔ b y = (u * (b x).1, (b x).2)
  exists_turn : ∃ T : SpinTurn P, T.IsTurn α ∧
    (∀ x, unitI = star (T.left x) * unitI * T.left x) ∧
      ∀ x, 4 < ringHeight (b x) → T.IsReflAt x
  apply_eq (x : P) : 4 ≤ ringHeight (b x) → b' (α x) = b x
  ringHeight_lt (x : P) : ringHeight (b x) < 4 → ringHeight (b' (α x)) < 4

namespace IsRingIsomorphism

variable {α : P → P'} {β : P' → P''}

theorem le_iff (h : IsRingIsomorphism b b' α) (x : P) :
    4 ≤ ringHeight (b' (α x)) ↔ 4 ≤ ringHeight (b x) :=
  ⟨fun hx => not_lt.1 fun h' => (h.ringHeight_lt x h').not_ge hx, fun hx => by
    rwa [h.apply_eq x hx]⟩

theorem lt_iff (h : IsRingIsomorphism b b' α) (x : P) :
    4 < ringHeight (b' (α x)) ↔ 4 < ringHeight (b x) :=
  ⟨fun hx => by rwa [← h.apply_eq x ((h.le_iff x).1 hx.le)], fun hx => by
    rwa [h.apply_eq x hx.le]⟩

theorem comp (h' : IsRingIsomorphism b' b'' β) (h : IsRingIsomorphism b b' α) :
    IsRingIsomorphism b b'' (β ∘ α) where
  isPart := h'.isPart.comp h.isPart
  surjective := h'.surjective.comp h.surjective
  angle_eq x := (h'.angle_eq (α x)).trans (h.angle_eq x)
  rotation_iff x y u := (h'.rotation_iff (α x) (α y) u).trans (h.rotation_iff x y u)
  exists_turn := by
    obtain ⟨T, hT, hTu, hTr⟩ := h.exists_turn
    obtain ⟨S, hS, hSu, hSr⟩ := h'.exists_turn
    refine ⟨_, hS.comp hT h'.isPart.contMDiff h.isPart.contMDiff h.isPart.map_smul, fun x => ?_,
      fun x hx => (hSr _ ((h.lt_iff x).2 hx)).comp (hTr x hx) h.isPart.contMDiff h.isPart.map_smul⟩
    have h1 := hSu (α x)
    nth_rw 2 [hTu x] at h1
    simpa only [SpinTurn.comp, star_mul, mul_assoc] using h1
  apply_eq x hx := (h'.apply_eq _ ((h.le_iff x).2 hx)).trans (h.apply_eq x hx)
  ringHeight_lt x hx := h'.ringHeight_lt _ (h.ringHeight_lt x hx)

theorem exists_symm (h : IsRingIsomorphism b b' α) :
    ∃ β : P' → P, IsRingIsomorphism b' b β ∧ (∀ x, β (α x) = x) ∧ ∀ y, α (β y) = y := by
  obtain ⟨β, hβ, hβα⟩ : ∃ β : P' → P, Piece.IsPart β ∧ ∀ x, β (α x) = x := by
    rcases isEmpty_or_nonempty P with h0 | h0
    · have : IsEmpty P' := ⟨fun y => h0.elim (h.surjective y).choose⟩
      exact ⟨isEmptyElim, ⟨fun y => isEmptyElim y, fun y => isEmptyElim y, fun _ y => isEmptyElim y,
        fun y => isEmptyElim y⟩, fun x => isEmptyElim x⟩
    · obtain ⟨β, hβ, hβα⟩ := (Piece.isPartOn_univ.2 h.isPart).exists_inverse
      rw [image_univ, h.surjective.range_eq] at hβ
      exact ⟨β, Piece.isPartOn_univ.1 hβ, fun x => hβα x trivial⟩
  have hαβ : ∀ y, α (β y) = y := fun y => by
    obtain ⟨x, rfl⟩ := h.surjective y
    rw [hβα]
  obtain ⟨T, hT, hTu, hTr⟩ := h.exists_turn
  have h1 : ∀ y, 4 ≤ ringHeight (b' y) ↔ 4 ≤ ringHeight (b (β y)) := fun y => by
    rw [← h.le_iff, hαβ]
  refine ⟨β, ⟨hβ, fun x => ⟨_, hβα x⟩, fun y => ?_, fun x y u => ?_, ⟨_, hT.symm hβ.contMDiff
    hβ.map_smul h.isPart.contMDiff hβα hαβ, fun y => ?_, fun y hy => (hTr _ ?_).symm hβ.contMDiff
      hβ.map_smul⟩, fun y hy => ?_, fun y hy => not_le.1 fun h2 => ((h1 y).2 h2).not_gt hy⟩, hβα,
        hαβ⟩
  · rw [← h.angle_eq, hαβ]
  · rw [← h.rotation_iff, hαβ, hαβ]
  · have h2 := self_mul_star_of_norm_eq_one (T.norm_left (β y))
    have h3 := hTu (β y)
    simp only [SpinTurn.symm, star_star]
    nth_rw 2 [h3]
    rw [← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]
  · rwa [← h.lt_iff, hαβ]
  · exact (h.apply_eq _ ((h1 y).1 hy)).symm.trans (congrArg b' (hαβ y))

end IsRingIsomorphism

/-- **Refilled rings** do not change with isomorphisms. -/
theorem IsRingMap.comp {w : W → ℍ[ℝ]} {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O}
    {μ : W → P₀} {l : P → W} {α : P₀ → P₀'} {β : P' → P} (h : IsRingMap b₀ b w O hO μ l)
    (hα : IsRingIsomorphism b₀ b₀' α) (hβ : IsRingIsomorphism b' b β) :
    IsRingMap b₀' b' w O hO (α ∘ μ) (l ∘ β) where
  isPartOn := (Piece.isPartOn_univ.2 hα.isPart).comp h.isPartOn (mapsTo_univ _ _)
  isPart := h.isPart.comp hβ.isPart
  exists_turn_old := by
    obtain ⟨T, hT, hTu, hTr⟩ := h.exists_turn_old
    obtain ⟨S, hS, hSu, hSr⟩ := hα.exists_turn
    have h1 := h.isPartOn.isPart_restrict
    refine ⟨_, hS.comp hT hα.isPart.contMDiff h1.contMDiff h1.map_smul, fun x => ?_,
      fun x hx => ?_⟩
    · have h2 := hSu (μ x)
      nth_rw 2 [hTu x] at h2
      simpa only [SpinTurn.comp, star_mul, mul_assoc] using h2
    · have h2 := (hα.lt_iff (μ x)).1 hx
      exact SpinTurn.IsReflAt.comp (X := W.restrict O hO) (f := fun x : O => μ x) (hSr _ h2)
        (hTr x h2) h1.contMDiff h1.map_smul
  exists_turn_new := by
    obtain ⟨T, hT, hTu, hTr⟩ := hβ.exists_turn
    obtain ⟨S, hS, hSu, hSr⟩ := h.exists_turn_new
    refine ⟨_, hS.comp hT h.isPart.contMDiff hβ.isPart.contMDiff hβ.isPart.map_smul, fun x => ?_,
      fun x hx => (hSr _ ((hβ.lt_iff x).2 hx)).comp (hTr x hx) hβ.isPart.contMDiff
        hβ.isPart.map_smul⟩
    have h1 := hSu (β x)
    nth_rw 1 [hTu x] at h1
    simpa only [SpinTurn.comp, Function.comp_apply, star_mul, mul_assoc] using h1
  mem x hx := h.mem _ ((hβ.lt_iff x).2 hx)
  apply_eq x hx := by
    have h1 := (hβ.lt_iff x).2 hx
    have h2 := h.apply_eq _ h1
    exact (hα.apply_eq _ (h2 ▸ h1.le)).trans (h2.trans (hβ.apply_eq x hx.le))

end FurtherProofs.PropertyP

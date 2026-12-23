/-
The zigzags of the family of turns alone are units.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloCircle

/-!
# Zigzags of turns alone

The circle value of a turn alone is that of the dot of its parallels between a birth and a death.
If the births of two turns at neighbouring places agree up to a unit once each has one end moved
to the place of the other, then both zigzags are units, with the product of the two circle
values.

## Main results

* `FoamCat.TangleMarking.SoloMoves.exists_circleValue`: the circle value.
* `FoamCat.TangleMarking.soloFamily_zigzags`: the zigzags.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k] {i : Fin r} {a : ℕ} {m m' : Fin r → ℕ}

/-- **The circle value**: the dot of a turn between the two halves is a unit. -/
theorem SoloMoves.exists_circleValue {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)
    {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ') :
    ∃ θ : kˣ, ∀ f : M.fullObj k ha τ ⟶ M.fullObj k ha τ',
      M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a f →
      S.run.cupPart τ ≫ f ≫ S.run.capPart S.isRun τ' =
        (θ : k) • eqToHom (by rw [h.add_single]) := by
  have h₂ : IsDotStep i (τ + Pi.single i 2) τ := ⟨by simp, fun j hj => by simp [hj]⟩
  obtain ⟨g, hg, -⟩ := M.exists_fullDot_pair (k := k) ha h
  obtain ⟨d, hd, -⟩ := M.exists_fullDot_pair (k := k) ha h₂
  obtain ⟨θ, θ', hsp⟩ := M.exists_isSplitting_solo k S h₂ h hd hg
  refine ⟨θ, fun f hf => ?_⟩
  obtain rfl : f = g := IsPointDot.eq hf hg
  have e := congrArg (fun φ => φ ≫ eqToHom (show _ = M.turnObj k
    (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 (τ' + Pi.single i 1) by
      rw [h.add_single])) hsp.birth_dot
  simpa [Linear.smul_comp, eqToHom_trans, eqToHom_refl] using e

/-- **The zigzags are units**, with the product of the two circles, if the births of the two
turns agree up to a unit in the turn with an end at each place. -/
theorem soloFamily_zigzags (hb : a + 1 ≤ m i) (hs : IsTurnStep i m m') {t : Fin r → ℤ}
    (hι : ∀ (G : M.fullObj k (Nat.le_of_succ_le hb) (t + Pi.single i 1) ⟶ M.mixedObj k hb t)
      (H : M.fullObj k hb (t + Pi.single i 1) ⟶ M.mixedObj k hb t),
      IsTopMove (2 * (M.point i).1) G → IsTopMove (2 * (M.point i).1) H →
      EqUpToUnit k
          (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
            (M.soloChoice k m i a (Nat.le_of_succ_le hb)).run.cupPart (t + Pi.single i 1) ≫ G :
            M.colourArrow k t m ⟶ _)
          (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
            (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H) ∧
        IsIso (eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫
          (M.soloChoice k m i (a + 1) hb).run.cupPart (t + Pi.single i 1) ≫ H :
          M.colourArrow k t m ⟶ _)) :
    ∃ u u' z z' : kˣ, z * z' = u * u' ∧
      (M.soloFamily k).cup t (Nat.le_of_succ_le hb) hs ≫
          (M.soloFamily k).cap t (Nat.le_of_succ_le hb) hs = (2 * u : k) • 𝟙 _ ∧
      (M.soloFamily k).cup t hb hs ≫ (M.soloFamily k).cap t hb hs = (2 * u' : k) • 𝟙 _ ∧
      (M.soloFamily k).cup t (Nat.le_of_succ_le hb) hs ≫ (M.soloFamily k).cap t hb hs =
        (z : k) • 𝟙 _ ∧
      (M.soloFamily k).cup t hb hs ≫ (M.soloFamily k).cap t (Nat.le_of_succ_le hb) hs =
        (z' : k) • 𝟙 _ := by
  obtain rfl := hs.eq_addTwo
  have ha := Nat.le_of_succ_le hb
  set S := M.soloChoice k m i a ha
  set S' := M.soloChoice k m i (a + 1) hb
  set τ := t + Pi.single i 1 with hτ
  set τ₂ := t - Pi.single i 1 with hτ₂
  have e₁ : t = τ - Pi.single i 1 := by simp [τ]
  have e₂ : τ₂ + Pi.single i 1 = τ - Pi.single i 1 := by simp [τ, τ₂]
  have e₃ : τ₂ + Pi.single i 1 = t := sub_add_cancel _ _
  have h : IsDotStep i τ τ₂ := ⟨by simp [τ, τ₂], fun j hj => by simp [τ, τ₂, hj]⟩
  obtain ⟨θ, hθ⟩ := S.exists_circleValue M k h
  obtain ⟨θ', hθ'⟩ := S'.exists_circleValue M k h
  obtain ⟨⟨G, hG⟩, -⟩ := exists_mixedMoves (M := M) (k := k) hb ha (Or.inl rfl) e₁
  obtain ⟨⟨H₁, hH₁⟩, -⟩ := exists_mixedMoves (M := M) (k := k) hb hb (Or.inr rfl) e₁
  obtain ⟨-, H, hH⟩ := exists_mixedMoves (M := M) (k := k) hb hb (Or.inr rfl) hτ₂
  obtain ⟨-, G₁, hG₁⟩ := exists_mixedMoves (M := M) (k := k) hb ha (Or.inl rfl) hτ₂
  obtain ⟨mid, mid'⟩ := up_down_eq_mixed S S' e₁ e₂ hG hH hH₁ hG₁
  obtain ⟨rg, rh⟩ := cupPart_roundTrip_capPart S S' e₁ hτ₂ (S.cupPart_comp_capPart M k)
    (S'.cupPart_comp_capPart M k) hθ hθ' hG hH hH₁ hG₁
  obtain ⟨hι₁, hiso⟩ := hι G H₁ hG hH₁
  let β₀ : M.colourArrow k t m ⟶ M.fullObj k ha τ :=
    eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫ S.run.cupPart τ
  let β₁ : M.colourArrow k t m ⟶ M.fullObj k hb τ :=
    eqToHom (by rw [add_sub_cancel_right, M.turnObj_soloPairs_zero (by omega)]) ≫ S'.run.cupPart τ
  let δ₀ : M.fullObj k ha τ₂ ⟶ M.colourArrow k t m :=
    S.run.capPart S.isRun τ₂ ≫ eqToHom (by rw [sub_add_cancel, M.turnObj_soloPairs_zero (by omega)])
  let δ₁ : M.fullObj k hb τ₂ ⟶ M.colourArrow k t m :=
    S'.run.capPart S'.isRun τ₂ ≫
      eqToHom (by rw [sub_add_cancel, M.turnObj_soloPairs_zero (by omega)])
  have : IsIso (β₁ ≫ H₁) := by simpa only [β₁, Category.assoc] using hiso
  obtain ⟨z, z', hz, hzz, hzz'⟩ := exists_zigzag_units (βa := β₀) (G := G) (H := H) (δb := δ₁)
    (βb := β₁) (G' := S'.up τ ≫ eqToHom (by rw [e₂])) (H' := S.down τ₂) (δa := δ₀)
    (H₁ := H₁) (G₁ := G₁) (μ := θ) (ν := θ') (by rw [Category.assoc, mid'])
    (by simp only [β₀, δ₀, Category.assoc, reassoc_of% rg, Linear.smul_comp, Linear.comp_smul,
      eqToHom_trans, eqToHom_refl])
    (by simp only [β₁, δ₁, Category.assoc, reassoc_of% rh, Linear.smul_comp, Linear.comp_smul,
      eqToHom_trans, eqToHom_refl])
    (by simpa only [β₀, β₁, Category.assoc] using hι₁)
  refine ⟨θ, θ', z, z', hz, ?_⟩
  simp only [M.soloFamily_cup k, M.soloFamily_cap k,
    M.soloCup_of_eq k ha (τ := τ) e₁.symm, M.soloCap_of_eq k ha (τ := τ₂) e₃,
    M.soloCup_of_eq k hb (τ := τ) e₁.symm, M.soloCap_of_eq k hb (τ := τ₂) e₃,
    Category.assoc, eqToHom_trans_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% S.circle_eq e₂ hθ]
    simp only [Linear.smul_comp, Linear.comp_smul, eqToHom_trans, eqToHom_refl]
  · rw [reassoc_of% S'.circle_eq e₂ hθ']
    simp only [Linear.smul_comp, Linear.comp_smul, eqToHom_trans, eqToHom_refl]
  · simp only [SoloMoves.cupMap, SoloMoves.capMap, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
    rw [reassoc_of% mid]
    simpa only [β₀, δ₁, Category.assoc] using hzz
  · simp only [SoloMoves.cupMap, SoloMoves.capMap, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
    simpa only [β₁, δ₀, Category.assoc] using hzz'

end TangleMarking

end FoamCat

end

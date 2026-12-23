/-
The circle and the neck of the family of turns alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloZigzags
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunSplitting

/-!
# Circles and necks of turns alone

A turn that has gone all around has one dot at the new parallel of its mark, seen from below,
from above and from its first segment.  So the saddle to the parallels and back is twice that dot,
and a cup followed by the cap is twice the circle value of the run.  The splitting of the turn all
around, between the two saddles, is the neck relation.

## Main results

* `FoamCat.TangleMarking.SoloMoves.cupPart_comp_capPart`: a birth and the death vanish.
* `FoamCat.TangleMarking.soloFamily_circle`: a cup and the cap are twice a unit.
* `FoamCat.TangleMarking.soloFamily_neck`: the neck relation, with two weights.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) (k : Type)
  [Field k] {i : Fin r} {a : ℕ} {m m' : Fin r → ℕ} {τ τ' t t' : Fin r → ℤ}

/-- A cup of the family at a shift written otherwise. -/
theorem soloCup_of_eq (ha : a ≤ m i) (e : τ - Pi.single i 1 = t) :
    M.soloCup k t ha (isTurnStep_addTwo m i) = eqToHom (by rw [e]) ≫
      (M.soloChoice k m i a ha).cupMap τ ≫ eqToHom (by rw [e]) := by
  obtain rfl : τ = t + Pi.single i 1 := sub_eq_iff_eq_add.1 e
  rfl

/-- A cap of the family at a shift written otherwise. -/
theorem soloCap_of_eq (ha : a ≤ m i) (e : τ + Pi.single i 1 = t) :
    M.soloCap k t ha (isTurnStep_addTwo m i) = eqToHom (by rw [e]) ≫
      (M.soloChoice k m i a ha).capMap τ ≫ eqToHom (by rw [e]) := by
  obtain rfl : τ = t - Pi.single i 1 := eq_sub_of_add_eq e
  rfl

/-- The turn all around is split by the cup and cap halves and the dot at the mark. -/
theorem exists_isSplitting_solo {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)
    {τ₂ τ τ₁ : Fin r → ℤ} (h₂ : IsDotStep i τ₂ τ)
    (h₁ : IsDotStep i τ τ₁) {d : M.fullObj k ha τ₂ ⟶ M.fullObj k ha τ}
    {d' : M.fullObj k ha τ ⟶ M.fullObj k ha τ₁}
    (hd : M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a d)
    (hd' : M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a d') :
    ∃ θ θ' : kˣ, IsSplitting (θ : k) (S.run.cupPart τ) (S.run.cupPart τ₂ ≫ d)
      (d' ≫ S.run.capPart S.isRun τ₁ ≫ eqToHom (by rw [h₁.add_single]))
      (((θ : k) / θ') • (S.run.capPart S.isRun τ ≫ eqToHom (by rw [h₂.add_single]))) := by
  obtain ⟨θ, θ', h, -⟩ := S.isRun.exists_isSplitting_left (ha := ha) (β := absentTurn i m)
    (hβ := M.isTurnOn_absentTurn i m)
    (fun _ => ⟨ha, ha⟩) (Or.inl rfl) h₂ h₁ hd hd'
  exact ⟨θ, θ', h⟩

/-- **The two halves alone vanish**, as a birth and a death do. -/
theorem SoloMoves.cupPart_comp_capPart {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)
    (σ : Fin r → ℤ) : S.run.cupPart σ ≫ S.run.capPart S.isRun σ = 0 := by
  have h₂ : IsDotStep i (σ + Pi.single i 2) σ := ⟨by simp, fun j hj => by simp [hj]⟩
  have h₁ : IsDotStep i σ (σ - Pi.single i 2) := ⟨by simp, fun j hj => by simp [hj]⟩
  obtain ⟨d, hd, -⟩ := M.exists_fullDot_pair (k := k) ha h₂
  obtain ⟨d', hd', -⟩ := M.exists_fullDot_pair (k := k) ha h₁
  obtain ⟨θ, θ', hsp⟩ := M.exists_isSplitting_solo k S h₂ h₁ hd hd'
  have e := hsp.birth_death
  rw [Linear.comp_smul, smul_eq_zero, or_iff_right (div_ne_zero θ.ne_zero θ'.ne_zero),
    ← Category.assoc] at e
  exact (cancel_mono (eqToHom _)).1 (e.trans Limits.zero_comp.symm)

/-- **A circle is twice a unit.** -/
theorem soloFamily_circle (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    ∃ θ : kˣ, (M.soloFamily k).cup t ha hs ≫ (M.soloFamily k).cap t ha hs =
      (2 * θ : k) • 𝟙 _ := by
  obtain rfl := hs.eq_addTwo
  set τ := t + Pi.single i 1
  set τ₁ := t - Pi.single i 1
  set S := M.soloChoice k m i a ha
  have h₁ : IsDotStep i τ τ₁ := ⟨by simp [τ, τ₁], fun j hj => by simp [τ, τ₁, hj]⟩
  have h₂ : IsDotStep i (τ + Pi.single i 2) τ := ⟨by simp, fun j hj => by simp [hj]⟩
  obtain ⟨f, hf, -⟩ := M.exists_fullDot_pair (k := k) ha h₁
  obtain ⟨d, hd, -⟩ := M.exists_fullDot_pair (k := k) ha h₂
  obtain ⟨θ, θ', hsp⟩ := M.exists_isSplitting_solo k S h₂ h₁ hd hf
  refine ⟨θ, ?_⟩
  rw [M.soloFamily_cup k ha, M.soloFamily_cap k ha, M.soloCup_of_eq k ha (τ := τ) (by simp [τ]),
    M.soloCap_of_eq k ha (τ := τ₁) (by simp [τ₁])]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have e := S.circle_eq h₁.add_single (θ := θ) fun g hg => by
    obtain rfl : g = f := IsPointDot.eq hg hf
    have hb := congrArg (fun φ => φ ≫ eqToHom (show _ = M.turnObj k
      (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 (τ₁ + Pi.single i 1) by
        rw [h₁.add_single])) hsp.birth_dot
    simpa [Linear.smul_comp, eqToHom_trans, eqToHom_refl] using hb
  rw [reassoc_of% e]
  simp only [Linear.smul_comp, Linear.comp_smul, eqToHom_trans, eqToHom_refl]

/-- **The neck relation**, with two weights. -/
theorem soloFamily_neck (ha : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₀ : a < m' i) (h₁ : a + 1 < m' i) :
    ∃ α β : k, (M.soloFamily k).dot m' h₀ hd + (M.soloFamily k).dot m' h₁ hd =
      α • ((M.soloFamily k).dot m' h₀ hd ≫ (M.soloFamily k).cap t' ha hs ≫
          (M.soloFamily k).cup t' ha hs) +
        β • ((M.soloFamily k).cap t ha hs ≫ (M.soloFamily k).cup t ha hs ≫
          (M.soloFamily k).dot m' h₀ hd) := by
  obtain rfl := hs.eq_addTwo
  set τ₂ := t + Pi.single i 1 with hτ₂
  set τ := t - Pi.single i 1 with hτ
  set τ₁ := t' - Pi.single i 1 with hτ₁
  have s₂ : IsDotStep i τ₂ τ := ⟨by simp [τ, τ₂], fun j hj => by simp [τ, τ₂, hj]⟩
  have s₁ : IsDotStep i τ τ₁ := by
    simpa [τ, τ₁, sub_eq_add_neg] using hd.translate (-Pi.single i 1)
  have et : τ + Pi.single i 1 = t := by simp [τ]
  have et' : τ - Pi.single i 1 = t' := by rw [← s₁.add_single]; simp [τ₁]
  obtain ⟨d', hd', hb'⟩ := M.exists_fullDot_pair (k := k) ha s₁
  obtain ⟨d, hd₂, hb⟩ := M.exists_fullDot_pair (k := k) ha s₂
  obtain ⟨θ, θ', hsp⟩ := M.exists_isSplitting_solo k (M.soloChoice k m i a ha) s₂ s₁ hd₂ hd'
  set S := M.soloChoice k m i a ha
  have sd : IsDotStep i (τ + Pi.single i 1) (τ - Pi.single i 1) := by rwa [et, et']
  have e := S.down_up τ h₁ sd
  obtain ⟨D₁, hD₁⟩ := M.exists_isPointDot_colour k h₀ (s₁.translate (Pi.single i 1))
  have u₁ := (S.isTopMove_down τ).comm_dot (S.isTopMove_down τ₁) hD₁
    (hb' a (Or.inl rfl) false)
  have s₂' : IsDotStep i (τ₂ - Pi.single i 1) (τ - Pi.single i 1) := by
    simpa [sub_eq_add_neg] using s₂.translate (-Pi.single i 1)
  obtain ⟨D₂, hD₂⟩ := M.exists_isPointDot_colour k h₀ s₂'
  have u₂ := (S.isTopMove_up τ₂).comm_dot (S.isTopMove_up τ) (hb a (Or.inl rfl) false) hD₂
  have key : (θ : k) • (S.down τ ≫ S.up τ) =
      S.down τ ≫ ((θ : k) • 𝟙 _) ≫ S.up τ := by simp
  rw [hsp.split, e] at key
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.smul_comp,
    Linear.comp_smul, ← reassoc_of% u₁, u₂] at key
  refine ⟨(θ : k)⁻¹, (θ : k)⁻¹ * ((θ : k) / θ'), ?_⟩
  refine (IsUnit.smul_left_cancel (Ne.isUnit θ.ne_zero)).1 ?_
  have conv := congrArg (fun g =>
    eqToHom (show M.colourArrow k t (addTwo m i) = _ by rw [et]) ≫ g ≫
      eqToHom (show _ = M.colourArrow k t' (addTwo m i) by rw [et'])) key
  have hA := M.isPointDot_soloFamily_dot k h₀ hd
  have c₀ := (M.isPointDot_soloFamily_dot k h₀ sd).comp_eqToHom hA (by rw [et]) (by rw [et'])
    (show M.colourArrow k (τ + Pi.single i 1) (addTwo m i) = M.colourArrow k t _ by rw [et])
    (by rw [et'])
  have c₁ := (M.isPointDot_soloFamily_dot k h₁ sd).comp_eqToHom
    (M.isPointDot_soloFamily_dot k h₁ hd) (by rw [et]) (by rw [et'])
    (show M.colourArrow k (τ + Pi.single i 1) (addTwo m i) = M.colourArrow k t _ by rw [et])
    (by rw [et'])
  have e₁ := hA.comp_eqToHom hD₁ (by rw [et]) (by simp [τ₁])
    (show M.colourArrow k t _ = M.colourArrow k (τ + Pi.single i 1) (addTwo m i) by rw [et])
    (show M.colourArrow k t' _ = M.colourArrow k (τ₁ + Pi.single i 1) (addTwo m i) by simp [τ₁])
  have e₂ := hD₂.comp_eqToHom hA (by simp [τ₂]) (by rw [et'])
    (show M.colourArrow k (τ₂ - Pi.single i 1) (addTwo m i) = M.colourArrow k t _ by simp [τ₂])
    (show M.colourArrow k (τ - Pi.single i 1) (addTwo m i) = M.colourArrow k t' _ by rw [et'])
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.smul_comp,
    Linear.comp_smul, smul_add, c₀, c₁, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    at conv
  rw [M.soloFamily_cup k ha, M.soloFamily_cap k ha, M.soloFamily_cap k ha, M.soloFamily_cup k ha,
    M.soloCap_of_eq k ha et, M.soloCap_of_eq k ha (τ := τ₁) (by simp [τ₁]),
    M.soloCup_of_eq k ha et',
    M.soloCup_of_eq k ha (τ := τ₂) (by simp [τ₂]), smul_add, smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ θ.ne_zero, one_smul, ← mul_assoc, mul_inv_cancel₀ θ.ne_zero, one_mul, conv]
  simp only [SoloMoves.cupMap, SoloMoves.capMap, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  rw [reassoc_of% e₁, ← e₂]

end TangleMarking

end FoamCat

end

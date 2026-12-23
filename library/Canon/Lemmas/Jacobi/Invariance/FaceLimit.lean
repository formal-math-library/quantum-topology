/-
Points of a face with the same blow-up coordinates.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceSmooth

/-!
# The points of a face in blow-up coordinates

The blow-up coordinates of a point of a face at the scale zero determine it up to scaling the
screen and shifting parameters of legs by periods, and do not change under these.

## Main results

* `Jacobi.Invariance.Face.point_zero_eq_iff`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config)
open Compactification (Ambient direction)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The velocity of a curve of the family is periodic. -/
theorem deriv_curve_add_periods (k : ℤ) (x : ℝ) :
    deriv (Γ.curve u₀) (x + k * (2 * Real.pi)) = deriv (Γ.curve u₀) x := by
  have h := deriv_comp_add_const (f := Γ.curve u₀) (a := k * (2 * Real.pi)) (x := x)
  rw [show (fun x => Γ.curve u₀ (x + k * (2 * Real.pi))) = Γ.curve u₀ from
    funext ((Γ.periodic u₀).int_mul k)] at h
  exact h.symm

theorem knotPosition_add_periods (k : Fin s → ℤ) (c : Config t s) (v : Fin t ⊕ Fin s) :
    Diagram.knotPosition (Γ.curve u₀) (c + ((fun l => k l * (2 * Real.pi)), 0)) v =
      Diagram.knotPosition (Γ.curve u₀) c v := by
  rcases v with i | l
  · simp [Diagram.knotPosition]
  · exact (Γ.periodic u₀).int_mul (k l) (c.1 l)

namespace Face

variable (F : Face t s)

theorem collapsed_of_not_moving (γ : ℝ → Space) {v : Fin t ⊕ Fin s} (hv : v ∉ F.moving)
    (c : Config t s) : F.collapsed γ c v = Diagram.knotPosition γ c v := by
  by_cases h : v ∈ F.A
  · obtain rfl : v = F.a := by_contra fun hne => hv (F.mem_moving.2 ⟨h, hne⟩)
    rw [collapsed, if_pos h]
    rfl
  · rw [collapsed, if_neg h]

/-- Points with the same places and screens have the same blow-up coordinates. -/
theorem point_zero_congr {c c' : Config t s}
    (hc : ∀ v, F.collapsed (Γ.curve u₀) c' v = F.collapsed (Γ.curve u₀) c v)
    (hs : ∀ v, F.screen (Γ.curve u₀) c' v = F.screen (Γ.curve u₀) c v) :
    F.point Γ u₀ (0, c') = F.point Γ u₀ (0, c) := by
  have hb : F.basePoint (Γ.curve u₀) c' = F.basePoint (Γ.curve u₀) c := by
    simpa [collapsed, F.a_mem] using hc F.a
  have hp : spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) 0 c') =
      spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) 0 c) := funext fun o => by
    rcases o with _ | v
    · rfl
    · simp only [spherePosition, F.position_config_zero Γ u₀, hc]
  refine Prod.ext hp (funext fun C => ?_)
  simp only [point, hp]
  split
  · rename_i hC
    refine Compactification.direction_congr fun a ha => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hC ha)
    rw [F.sphereQuotient_zero Γ u₀ _ hv, F.sphereQuotient_zero Γ u₀ _ hv, hb, hs]
  · rfl

section periods

variable {k : Fin s → ℤ} (hk : ∀ l, Sum.inr l ∈ F.moving → k l = 0)

theorem collapsed_add_periods (c : Config t s) (v : Fin t ⊕ Fin s) :
    F.collapsed (Γ.curve u₀) (c + ((fun l => k l * (2 * Real.pi)), 0)) v =
      F.collapsed (Γ.curve u₀) c v := by
  simp only [collapsed, basePoint, knotPosition_add_periods]

include hk in
theorem screen_add_periods (c : Config t s) (v : Fin t ⊕ Fin s) :
    F.screen (Γ.curve u₀) (c + ((fun l => k l * (2 * Real.pi)), 0)) v =
      F.screen (Γ.curve u₀) c v := by
  by_cases h : v ∈ F.moving
  · rcases v with i | l
    · simp [screen]
    · obtain ⟨l', hl'⟩ := F.anchor_leg l (F.mem_moving.1 h).1
      simp only [screen, if_pos h, Sum.elim_inr, baseParam, hl', Prod.fst_add, Pi.add_apply,
        deriv_curve_add_periods, hk l h, Int.cast_zero, zero_mul, add_zero]
  · simp [screen, h]

include hk in
theorem add_periods_mem_domain {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) :
    c + ((fun l => k l * (2 * Real.pi)), 0) ∈ F.domain (Γ.curve u₀) := by
  refine ⟨fun v hv w hw h => hc.1 hv hw ?_, fun v w h => hc.2 v w ?_⟩
  · simpa only [F.screen_add_periods hk] using h
  · simpa only [collapsed_add_periods] using h

include hk in
/-- A point of a face does not depend on the periods of its parameters. -/
theorem point_zero_add_periods (c : Config t s) :
    F.point Γ u₀ (0, c + ((fun l => k l * (2 * Real.pi)), 0)) = F.point Γ u₀ (0, c) :=
  F.point_zero_congr (F.collapsed_add_periods c) (F.screen_add_periods hk c)

end periods

/-- **Two points of a face with the same blow-up coordinates.** -/
theorem point_zero_eq_iff {c c' : Config t s} (hc : c ∈ F.domain (Γ.curve u₀))
    (hc' : c' ∈ F.domain (Γ.curve u₀)) :
    F.point Γ u₀ (0, c) = F.point Γ u₀ (0, c') ↔ ∃ μ : ℝ, 0 < μ ∧ ∃ k : Fin s → ℤ,
      (∀ l, Sum.inr l ∈ F.moving → k l = 0) ∧
        c' = F.scale μ c + ((fun l => k l * (2 * Real.pi)), 0) := by
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨μ, hμ, k, hk, rfl⟩
    rw [F.point_zero_add_periods hk, F.point_scale Γ u₀ hμ]
  have hplace : ∀ v, F.collapsed (Γ.curve u₀) c' v = F.collapsed (Γ.curve u₀) c v := fun v => by
    have := congrFun (congrArg Prod.fst h) (some v)
    simp only [point, spherePosition, F.position_config_zero Γ u₀] at this
    exact (Knot.stereoInv_injective (Subtype.ext this)).symm
  have hbase : F.basePoint (Γ.curve u₀) c' = F.basePoint (Γ.curve u₀) c := by
    simpa [collapsed, F.a_mem] using hplace F.a
  have hleg : ∀ l, ∃ m : ℤ, (Sum.inr l ∈ F.moving → m = 0) ∧
      (Sum.inr l ∉ F.moving → c'.1 l = c.1 l + m * (2 * Real.pi)) := by
    intro l
    by_cases hl : Sum.inr l ∈ F.moving
    · exact ⟨0, fun _ => rfl, fun h => absurd hl h⟩
    · have hp := hplace (Sum.inr l)
      rw [F.collapsed_of_not_moving _ hl, F.collapsed_of_not_moving _ hl] at hp
      obtain ⟨m, hm⟩ := Γ.embedded u₀ _ _ hp
      exact ⟨m, fun h => absurd h hl, fun _ => by linarith⟩
  choose k hk hk' using hleg
  -- the screens agree up to a positive factor
  set A' := F.A.image some
  set x := F.sphereQuotient Γ u₀ (0, c)
  set y := F.sphereQuotient Γ u₀ (0, c')
  have hdir : direction A' x = direction A' y := by
    simpa [point, A', x, y] using congrFun (congrArg Prod.snd h) A'
  obtain ⟨v₁, hv₁⟩ : F.moving.Nonempty := Finset.card_pos.1
    (show 0 < (F.A.erase F.a).card by
      have := Finset.card_erase_of_mem F.a_mem
      have := F.two_le
      omega)
  obtain ⟨hv₁A, hv₁a⟩ := F.mem_moving.1 hv₁
  have haA : some F.a ∈ A' := Finset.mem_image_of_mem _ F.a_mem
  have hnd : ∀ {d : Config t s}, d ∈ F.domain (Γ.curve u₀) →
      0 < Compactification.spread A' (F.sphereQuotient Γ u₀ (0, d)) := fun hd =>
    Compactification.spread_pos ⟨_, Finset.mem_image_of_mem _ hv₁A, _, haA,
      (F.mem_regular Γ u₀ hd).2 v₁ hv₁A F.a (Finset.mem_erase.2 ⟨Ne.symm hv₁a, F.a_mem⟩)⟩
  set μ : ℝ := Compactification.spread A' y / Compactification.spread A' x
  have hμ : 0 < μ := div_pos (hnd hc') (hnd hc)
  have hscreen : ∀ v ∈ F.A,
      F.screen (Γ.curve u₀) c' v = μ • F.screen (Γ.curve u₀) c v := by
    intro v hv
    have hvA : some v ∈ A' := Finset.mem_image_of_mem _ hv
    have e1 := Compactification.direction_sub (x := x) hvA haA
    rw [hdir, Compactification.direction_sub hvA haA] at e1
    have hxa : ∀ d, F.sphereQuotient Γ u₀ (0, d) (some F.a) = 0 := fun d => by
      simp [F.sphereQuotient_zero Γ u₀ d F.a_mem, screen, F.anchor_not_moving]
    simp only [x, y, hxa, sub_zero, F.sphereQuotient_zero Γ u₀ _ hv, hbase, ← map_smul] at e1
    have := congrArg (Compactification.spread A' y • ·) (injective_sphereIncr_self _ e1)
    simp only [smul_smul, y] at this
    rw [mul_inv_cancel₀ (hnd hc').ne', one_smul] at this
    exact this.trans (by rw [← div_eq_mul_inv])
  refine ⟨μ, hμ, k, hk, Prod.ext (funext fun l => ?_) (funext fun i => ?_)⟩
  · by_cases hl : Sum.inr l ∈ F.moving
    · obtain ⟨l', hl'⟩ := F.anchor_leg l (F.mem_moving.1 hl).1
      have := hscreen _ (F.mem_moving.1 hl).1
      simp only [screen, if_pos hl, Sum.elim_inr, baseParam, hl', smul_smul,
        hk' l' (fun h => F.anchor_not_moving (hl' ▸ h)), deriv_curve_add_periods] at this
      simp [scale, hl, hk l hl, smul_left_injective ℝ (Γ.immersion u₀ _) this]
    · simp [scale, hl, hk' l hl]
  · by_cases hi : Sum.inl i ∈ F.moving
    · simpa [scale, screen, hi] using hscreen _ (F.mem_moving.1 hi).1
    · have := hplace (Sum.inl i)
      simp only [F.collapsed_of_not_moving _ hi, Diagram.knotPosition, Sum.elim_inl] at this
      simp [scale, hi, this]

end Face

end Jacobi.Invariance

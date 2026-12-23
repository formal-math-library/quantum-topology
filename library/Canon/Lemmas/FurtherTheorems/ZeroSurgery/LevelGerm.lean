/-
The germ just above a level from a germ next to the zeros.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.Slide

/-!
# Germs just above a level

Let a function be moved from level to level by flows that keep a set `S`, down to every positive
level.  If a part of `S` next to the zeros is onto in the set where the function is positive, then
the part of `S` just above the level `ε` is onto in the set above that level: the paths of `S`
below are pushed up.

## Main definitions

* `FurtherTheorems.ZeroSurgery.HasLevelFlow`

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_isGroupoidOnto_levelGerm`
-/

noncomputable section

open Set Filter Topology unitInterval FarFloer.FibredDetection

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] {G : N → ℝ} {S C : Set N} {ε a : ℝ}

/-- One family of maps moves the points from level to level, between the level `a` and one above
`ε`, and keeps the set `S`. -/
def HasLevelFlow (G : N → ℝ) (S : Set N) (ε a : ℝ) : Prop :=
  ∃ η > (0 : ℝ), ∃ Φ : ℝ → N → N, Continuous (fun p : ℝ × N => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
    ∀ x r, G x ∈ Icc a (ε + η) → G x + r ∈ Icc a (ε + η) →
      G (Φ r x) = G x + r ∧ (Φ r x ∈ S ↔ x ∈ S)

/-- The points between two levels are pushed up to a level just above `ε`. -/
private theorem HasLevelFlow.exists_push (h : HasLevelFlow G S ε a) (hG : Continuous G) {b : ℝ}
    (hb : ε < b) :
    ∃ c ∈ Ioc ε b, ∃ F : ℝ × N → N, Continuous F ∧ (∀ x, F (0, x) = x) ∧
      (∀ u x, c ≤ G x → F (u, x) = x) ∧ ∀ x, a ≤ G x → ∀ u ∈ Icc (0 : ℝ) 1,
        G x ≤ G (F (u, x)) ∧ G (F (u, x)) ≤ max c (G x) ∧ (F (u, x) ∈ S ↔ x ∈ S) ∧
          (u = 1 → c ≤ G (F (u, x))) := by
  obtain ⟨η, hη, Φ, hΦ, h0, hΦG⟩ := h
  refine ⟨min b (ε + η), ⟨lt_min hb (by linarith), min_le_left _ _⟩,
    fun p => Φ (p.1 * max 0 (min b (ε + η) - G p.2)) p.2, by fun_prop, fun x => by simp [h0],
    fun u x hx => by simp [max_eq_left (sub_nonpos.2 hx), h0], fun x hx u hu => ?_⟩
  set c := min b (ε + η)
  have hc : c ≤ ε + η := min_le_right _ _
  rcases le_or_gt c (G x) with hx' | hx'
  · simp only [max_eq_left (sub_nonpos.2 hx'), mul_zero, h0]
    exact ⟨le_rfl, le_max_right _ _, trivial, fun _ => hx'⟩
  simp only [max_eq_right (sub_nonneg.2 hx'.le)]
  have h1 : u * (c - G x) ≤ c - G x := mul_le_of_le_one_left (sub_nonneg.2 hx'.le) hu.2
  have h2 : 0 ≤ u * (c - G x) := mul_nonneg hu.1 (sub_nonneg.2 hx'.le)
  obtain ⟨e1, e2⟩ := hΦG x (u * (c - G x)) ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩
  refine ⟨by linarith, le_max_of_le_left (by linarith), e2, ?_⟩
  rintro rfl
  linarith

/-- **Germs just above a level.**  If a part `C` of `S` below the level `ε` is onto where `G` is
positive and holds the points of `S` at low levels, then the part of `S` just above the level `ε`
is onto above this level. -/
theorem eventually_isGroupoidOnto_levelGerm (hG : Continuous G)
    (hflow : ∀ a > 0, HasLevelFlow G S ε a) (hε : IsGroupoidEquiv {x | ε < G x} {x | 0 < G x})
    (hC : IsGroupoidOnto C {x | 0 < G x}) (hCS : ∀ x ∈ C, G x ≤ ε ∧ x ∈ S) (ha : 0 < a)
    (haC : ∀ x ∈ S, 0 < G x → G x ≤ a → x ∈ C) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsGroupoidOnto {x | G x ∈ Ioo ε (ε + η) ∧ x ∈ S} {x | ε < G x} := by
  obtain ⟨η₀, hη₀, Φ, hΦ, h0, hΦG⟩ := hflow a ha
  filter_upwards [Ioo_mem_nhdsGT hη₀] with η hη
  -- the part of `S` below the upper level is onto
  have hD : IsGroupoidOnto {x | 0 < G x ∧ G x < ε + η ∧ x ∈ S} {x | 0 < G x} := by
    refine hC.of_between (fun x hx => ⟨hC.subset hx, ?_, (hCS x hx).2⟩) (fun x hx => hx.1)
      fun b hb => ?_
    · linarith [(hCS x hx).1, hη.1]
    rcases le_or_gt (G b) a with hba | hba
    · exact ⟨b, haC b hb.2.2 hb.1 hba, Path.refl b, fun _ => hb⟩
    have key : ∀ u : I, G (Φ (u * (a - G b)) b) = G b + u * (a - G b) ∧
        (Φ (u * (a - G b)) b ∈ S ↔ b ∈ S) := fun u => by
      have h1 : 0 ≤ (1 - (u : ℝ)) * (G b - a) :=
        mul_nonneg (sub_nonneg.2 u.2.2) (sub_nonneg.2 hba.le)
      have h2 : 0 ≤ (u : ℝ) * (G b - a) := mul_nonneg u.2.1 (sub_nonneg.2 hba.le)
      exact hΦG b _ ⟨hba.le, by linarith [hb.2.1, hη.2]⟩
        ⟨by linarith, by linarith [hb.2.1, hη.2]⟩
    have hmem : ∀ u : I, a ≤ G (Φ (u * (a - G b)) b) ∧ G (Φ (u * (a - G b)) b) ≤ G b := fun u => by
      rw [(key u).1]
      constructor <;> nlinarith [u.2.1, u.2.2]
    refine ⟨Φ (1 * (a - G b)) b, haC _ ?_ ?_ ?_,
      { toFun := fun u : I => Φ (u * (a - G b)) b
        continuous_toFun := by fun_prop
        source' := by simp [h0]
        target' := by simp }, fun u => ⟨ha.trans_le (hmem u).1, (hmem u).2.trans_lt hb.2.1,
          (key u).2.2 hb.2.2⟩⟩
    · simpa using (key 1).2.2 hb.2.2
    · simpa using ha.trans_le (hmem 1).1
    · simpa using ((key 1).1.trans (by simp)).le
  refine ⟨fun x hx => hx.1.1, fun b hb => ?_, fun {x y} hx hy p hp => ?_⟩
  · -- joined: the end of a path is pushed up
    obtain ⟨d, hd, ξ, hξ⟩ := hD.joined b (hε.subset hb)
    obtain ⟨c, hc, F, hF, hF0, -, hFG⟩ :=
      (hflow (G d) hd.1).exists_push hG (b := ε + η / 2) (by linarith [hη.1])
    have hd' : ε < G (F (1, d)) ∧ G (F (1, d)) < ε + η ∧ F (1, d) ∈ S := by
      obtain ⟨-, h2, h3, h4⟩ := hFG d le_rfl 1 (right_mem_Icc.2 zero_le_one)
      exact ⟨hc.1.trans_le (h4 rfl), h2.trans_lt (max_lt (by linarith [hc.2, hη.1]) hd.2.1),
        h3.2 hd.2.2⟩
    let τ : Path d (F (1, d)) :=
      { toFun := fun u : I => F (u, d)
        continuous_toFun := by fun_prop
        source' := hF0 d
        target' := rfl }
    obtain ⟨q, hq, -⟩ := hε.onto hb hd'.1 (ξ.trans τ) (Path.trans_mem hξ fun u =>
      hd.1.trans_le (hFG d le_rfl u u.2).1)
    exact ⟨_, ⟨⟨hd'.1, hd'.2.1⟩, hd'.2.2⟩, q, hq⟩
  · -- onto: a path of `S` is pushed up
    have hx0 : 0 < G x := hε.subset hx.1.1
    have hy0 : 0 < G y := hε.subset hy.1.1
    obtain ⟨q, hq, hpq⟩ := hD.onto ⟨hx0, hx.1.2, hx.2⟩ ⟨hy0, hy.1.2, hy.2⟩ p
      fun t => hε.subset (hp t)
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hG.comp q.continuous).continuousOn
    have hmin : ∀ t, G (q t₀) ≤ G (q t) := fun t => ht₀ (mem_univ t)
    obtain ⟨c, hc, F, hF, hF0, hFc, hFG⟩ := (hflow (G (q t₀)) (hq t₀).1).exists_push hG
      (b := min (ε + η / 2) (min (G x) (G y)))
      (lt_min (by linarith [hη.1]) (lt_min hx.1.1 hy.1.1))
    have hcx : c ≤ G x := hc.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hcy : c ≤ G y := hc.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hcη : c < ε + η := hc.2.trans_lt ((min_le_left _ _).trans_lt (by linarith [hη.1]))
    let q' : Path x y :=
      { toFun := fun t => F (1, q t)
        continuous_toFun := by fun_prop
        source' := by simp [hFc 1 x hcx]
        target' := by simp [hFc 1 y hcy] }
    have hq' : ∀ t, q' t ∈ {z | G z ∈ Ioo ε (ε + η) ∧ z ∈ S} := fun t => by
      obtain ⟨-, h2, h3, h4⟩ := hFG (q t) (hmin t) 1 (right_mem_Icc.2 zero_le_one)
      exact ⟨⟨hc.1.trans_le (h4 rfl), h2.trans_lt (max_lt hcη (hq t).2.1)⟩, h3.2 (hq t).2.2⟩
    refine ⟨q', hq', hε.homotopicIn hp (fun t => (hq' t).1.1) (hpq.trans ?_)⟩
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun z : I × I => F (z.1, q z.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => hF0 _
        map_one_left := fun t => rfl
        prop' := fun u t ht => ?_ } fun z =>
          (hq z.2).1.trans_le (hFG (q z.2) (hmin z.2) z.1 z.1.2).1
    rcases ht with rfl | rfl
    · show F (u, q 0) = q 0
      rw [q.source]
      exact hFc u x hcx
    · show F (u, q 1) = q 1
      rw [q.target]
      exact hFc u y hcy

end FurtherTheorems.ZeroSurgery

end

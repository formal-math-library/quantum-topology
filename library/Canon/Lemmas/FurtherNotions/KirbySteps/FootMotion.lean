/-
Standing 1-handles that move along the floor and change places.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.BoxMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.LevelMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.TurnStep

/-!
# Motions of the standing 1-handles

A family of diffeomorphisms of the plane carries the feet of the standing 1-handles along by
translations, both feet of a handle by the same one, and permutes the handles.

## Main definitions

* `FurtherNotions.KirbySteps.IsFootMotion`: such a motion.

## Main results

* `FurtherNotions.KirbySteps.IsFootMotion.mem_lowerLegs_iff`: the legs on the feet are carried along.
* `FurtherNotions.KirbySteps.IsFootMotion.isCarriedTo`: so are the 1-handles.
-/

open Set Function Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

open RelativeHandlebody RelativeHandlebody.Handlebody

/-- The maps `Θ u` of the plane carry the feet of the standing handle `j` along by the translations
by `d j u`, and at the end the handle `j` stands in the place `π j`.  The `m` standing handles stand
to the right of `s` handles on the floor. -/
structure IsFootMotion (s m : ℕ) (π : Equiv.Perm ℕ) (Θ : ℝ → ℝ × ℝ → ℝ × ℝ)
    (d : ℕ → ℝ → ℝ × ℝ) : Prop where
  exists_support : ∃ O : Set (ℝ × ℝ), IsSupportedFamily O Θ ∧
    ∀ x ∈ O, 2 * s < x.1 ∧ x.1 < 2 * (s + m) ∧ |x.2| < 1
  apply_eq : ∀ j < m, ∀ (b : Bool) (x : ℝ × ℝ),
    |x.1 - ((2 * (s + j) + b.toNat : ℕ) + 1 / 2)| ≤ 1 / 4 → |x.2| ≤ 1 / 4 → ∀ u, Θ u x = x + d j u
  apply_one : ∀ j < m, d j 1 = (2 * (π j : ℝ) - 2 * (j : ℝ), 0)
  lt_iff : ∀ j, π j < m ↔ j < m

namespace IsFootMotion

variable {s t m : ℕ} {π : Equiv.Perm ℕ} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℕ → ℝ → ℝ × ℝ}
  {k : ℕ → ℕ} {ζ : ℝ}

/-- The motion rests over the handles on the floor and to the right of the standing ones. -/
theorem apply_eq_self (h : IsFootMotion s m π Θ d) {x : ℝ × ℝ}
    (hx : x.1 ≤ 2 * s ∨ 2 * (s + m) ≤ x.1) (u : ℝ) : Θ u x = x := by
  obtain ⟨O, hO, hmem⟩ := h.exists_support
  refine hO.eq_of_notMem u fun hxO => ?_
  obtain ⟨h1, h2, -⟩ := hmem x hxO
  obtain hx | hx := hx <;> linarith

/-- Over the middle part of each foot the plane is moved by a translation, which ends in the plane
`y = 0`. -/
theorem exists_translation (h : IsFootMotion s m π Θ d) {x : ℝ} {N : ℕ}
    (hx : |x - (N + 1 / 2)| ≤ 1 / 4) :
    ∃ e : ℝ → ℝ × ℝ, (e 1).2 = 0 ∧ ∀ y, |y| ≤ 1 / 4 → ∀ u, Θ u (x, y) = (x, y) + e u := by
  have hx' := abs_le.1 hx
  by_cases h1 : N < 2 * s
  · have h1' : (N : ℝ) + 1 ≤ 2 * s := by exact_mod_cast h1
    exact ⟨0, rfl, fun y _ u => (h.apply_eq_self (Or.inl (by simp only; linarith)) u).trans
      (add_zero _).symm⟩
  by_cases h2 : 2 * (s + m) ≤ N
  · have h2' : 2 * ((s : ℝ) + m) ≤ N := by exact_mod_cast h2
    exact ⟨0, rfl, fun y _ u => (h.apply_eq_self (Or.inr (by simp only; linarith)) u).trans
      (add_zero _).symm⟩
  · obtain ⟨j, b, hj, rfl⟩ : ∃ (j : ℕ) (b : Bool), j < m ∧ N = 2 * (s + j) + b.toNat := by
      obtain h3 | h3 := Nat.even_or_odd' N |>.choose_spec
      · exact ⟨N / 2 - s, false, by omega, by simp; omega⟩
      · exact ⟨N / 2 - s, true, by omega, by simp; omega⟩
    exact ⟨d j, by rw [h.apply_one j hj], fun y hy u => h.apply_eq j hj b (x, y) hx hy u⟩

/-- A leg on another handle. -/
theorem mem_legs_of_eq {i i' n : ℕ} {ε : ℝ} {p p' : Space} (hp : p ∈ legs i n ε)
    (h0 : p' 0 - 2 * i' = p 0 - 2 * i) (h1 : p' 1 = p 1) (h2 : p' 2 = p 2) : p' ∈ legs i' n ε := by
  obtain ⟨h3, h4, j, hj, h5⟩ := hp
  refine ⟨by rwa [h2], by rwa [h1, h2], j, hj, ?_⟩
  rw [h2]
  exact h5.imp (fun h => by linarith) fun h => by linarith

/-- The legs on the standing feet are carried along by the motion. -/
theorem mem_lowerLegs_iff (h : IsFootMotion s m π Θ d) {ε : ℝ} {p' : Space} (hy : |p' 1| ≤ 1 / 4) :
    p' ∈ lowerLegs s m (k ∘ π.symm) ε ↔ ∃ p ∈ lowerLegs s m k ε, p 1 = p' 1 ∧ p 2 = p' 2 ∧
      Θ 1 (p 0, p 1) = (p' 0, p' 1) := by
  have hlegs : ∀ {i n : ℕ} {p : Space}, p ∈ legs i n ε →
      ∃ b : Bool, |p 0 - ((2 * i + b.toNat : ℕ) + 1 / 2)| ≤ 1 / 4 := fun {i n p} hp => by
    have h1 : p ∈ legs i n |ε| := ⟨hp.1, hp.2.1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (spread_pos hp.1).le), hp.2.2⟩
    obtain ⟨-, -, b, hb⟩ := exists_of_mem_legs (abs_nonneg ε) h1
    exact ⟨b, hb.trans (by norm_num)⟩
  have hfloor : ∀ {i : ℕ} {p : Space}, i < s → p ∈ legs i 1 ε → Θ 1 (p 0, p 1) = (p 0, p 1) :=
    fun {i p} hi hp => by
    obtain ⟨b, hb⟩ := hlegs hp
    refine h.apply_eq_self (Or.inl ?_) 1
    have h1 : ((2 * i + b.toNat : ℕ) : ℝ) + 1 ≤ 2 * s := by
      have : 2 * i + b.toNat + 1 ≤ 2 * s := by cases b <;> simp <;> omega
      exact_mod_cast this
    have h2 := (abs_le.1 hb).2
    simp only
    linarith
  have hstand : ∀ {j : ℕ} {p : Space}, j < m → |p 1| ≤ 1 / 4 →
      raise (-1 / 2) p ∈ legs (s + j) (k j) ε →
      Θ 1 (p 0, p 1) = (p 0 + (2 * π j - 2 * j), p 1) := fun {j p} hj hy hp => by
    obtain ⟨b, hb⟩ := hlegs hp
    have h0 : raise (-1 / 2) p 0 = p 0 := by simp [raise]
    rw [h0] at hb
    rw [h.apply_eq j hj b (p 0, p 1) hb hy 1, h.apply_one j hj, Prod.mk_add_mk, add_zero]
  constructor
  · rintro ⟨h2, ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩⟩
    · exact ⟨p', ⟨h2, Or.inl ⟨i, hi, hp⟩⟩, rfl, rfl, hfloor hi hp⟩
    · obtain ⟨j, rfl⟩ := π.surjective i
      have hj := (h.lt_iff j).1 hi
      rw [comp_apply, Equiv.symm_apply_apply] at hp
      have hp' : raise (-1 / 2) !₂[p' 0 - (2 * π j - 2 * j), p' 1, p' 2] ∈ legs (s + j) (k j) ε :=
        mem_legs_of_eq hp (by simp [raise]; ring) (by simp [raise]) (by simp [raise])
      refine ⟨!₂[p' 0 - (2 * π j - 2 * j), p' 1, p' 2], ⟨h2, Or.inr ⟨j, hj, hp'⟩⟩, rfl, rfl, ?_⟩
      rw [hstand (p := !₂[p' 0 - (2 * π j - 2 * j), p' 1, p' 2]) hj hy hp']
      simp
  · rintro ⟨p, ⟨h2, ⟨i, hi, hp⟩ | ⟨j, hj, hp⟩⟩, e1, e2, e⟩
    · rw [hfloor hi hp, Prod.mk.injEq] at e
      exact ⟨e2 ▸ h2, Or.inl ⟨i, hi, mem_legs_of_eq hp (by rw [e.1]) e1.symm e2.symm⟩⟩
    · rw [hstand hj (e1 ▸ hy) hp, Prod.mk.injEq] at e
      refine ⟨e2 ▸ h2, Or.inr ⟨π j, (h.lt_iff j).2 hj, ?_⟩⟩
      rw [comp_apply, Equiv.symm_apply_apply]
      refine mem_legs_of_eq hp ?_ ?_ ?_
      · simp [raise, ← e.1]
        ring
      · simp [raise, e1]
      · simp [raise, e2]

/-- The isotopy of the front face that moves the levels from `1 / 4` up to a little above the height
`1` by the whole motion. -/
theorem isFaceIsotopy (h : IsFootMotion s m π Θ d) (hζ : 0 < ζ) {H : ℝ} (hH : ζ + 2 < H) :
    IsFaceIsotopy s t H H (levelMotion Θ (turnHeight 1 ζ)) := by
  obtain ⟨O, hO, hmem⟩ := h.exists_support
  exact isFaceIsotopy_levelMotion hO (contDiff_turnHeight 1 ζ)
    (fun z hz => turnHeight_of_le 1 ζ (by linarith))
    (fun z hz => turnHeight_of_ge 1 hζ (by linarith)) fun x hx => (hmem x hx).1.le

/-- The whole motion at the heights of the standing feet and of the legs above them. -/
theorem levelMotion_eq (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (hζ : 0 < ζ) {p : Space} (h1 : 1 / 4 ≤ p 2)
    (h2 : p 2 ≤ 1 + ζ / 3) : levelMotion Θ (turnHeight 1 ζ) 1 p =
      !₂[(Θ 1 (p 0, p 1)).1, (Θ 1 (p 0, p 1)).2, p 2] := by
  rw [levelMotion, turnHeight_of_mem 1 hζ h1 h2, Int.cast_one, one_mul]

/-- The standing handle `j` is carried to the standing handle in the place `π j`. -/
theorem levelMotion_standardFoot (h : IsFootMotion s m π Θ d) (hζ : 0 < ζ) {j : ℕ} (hj : j < m)
    (b : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2) :
    levelMotion Θ (turnHeight 1 ζ) 1 (standardFoot (s + j) (1 / 2) b v) =
      standardFoot (s + π j) (1 / 2) b v := by
  obtain ⟨h0, h2⟩ := abs_standardFoot_sub_le (s + j) (1 / 2) b hv
  have h1 : |standardFoot (s + j) (1 / 2) b v 1| ≤ 1 / 4 := by
    have := abs_apply_le hv 1
    cases b <;> simp [standardFoot, abs_div] <;> linarith
  rw [abs_le] at h2
  rw [levelMotion_eq Θ hζ (by linarith) (by linarith), h.apply_eq j hj b _ h0 h1 1,
    h.apply_one j hj]
  ext i
  cases b <;> fin_cases i <;> simp [standardFoot] <;> ring

/-- The motion carries the 1-handles to themselves. -/
theorem isCarriedTo (h : IsFootMotion s m π Θ d) (hζ : 0 < ζ) {V : OneHandlebody s t}
    (hV : V.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}) :
    V.IsCarriedTo V (levelMotion Θ (turnHeight 1 ζ) 1) := by
  rw [OneHandlebody.IsCarriedTo, hV]
  constructor
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, ⟨π j, (h.lt_iff j).2 hj, rfl⟩, fun b v hv =>
      (h.levelMotion_standardFoot hζ hj b hv).symm⟩
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := π.surjective i
    have hj := (h.lt_iff j).1 hi
    exact ⟨_, ⟨j, hj, rfl⟩, fun b v hv => (h.levelMotion_standardFoot hζ hj b hv).symm⟩

end IsFootMotion

end FurtherNotions.KirbySteps

end

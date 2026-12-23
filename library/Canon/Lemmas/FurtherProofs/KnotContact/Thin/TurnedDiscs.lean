/-
What the discs of the quadric over a thin knot do.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowTops
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails

/-!
# Turns of discs and buildings

A disc of the quadric over a thin knot stays next to the slice of its top, or it makes half a turn
round the axis.  So do the buildings that are made of such discs.

## Main definitions

* `KnotContact.Thin.IsTurnedDisc`: what a disc does.
* `KnotContact.Thin.IsTurned`: what a building does.

## Main results

* `KnotContact.Thin.IsTurnedDisc.isTurned`: a disc with buildings at its punctures.
* `KnotContact.Thin.IsTame.eventually_isTurnedDisc`: the discs of the quadric over a thin knot.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

section Places

variable {X : Type} (long narrow : X → Prop) (ψ : X → ℝ) (u : ℝ)

/-- What a building with the top `c` does.  Its letters `l` stand at their places: the changes of
the angle round the axis and of the angle of the covector on the way there; `g` is the whole
change.  Either there is no turn, and the letters are at most `u` away from the top, at a narrow
slice the top alone; then a long top has a long letter, and the covector turns by twice the
difference of their slopes `ψ`.  Or a long top has only short letters, and both angles make half a
turn. -/
def IsTurned (c : X) (l : List ((ℝ × ℝ) × X)) (g : ℝ × ℝ) : Prop :=
  (long c ∧ (∃ q ∈ l, long q.2 ∧ g.2 = 2 * ψ q.2 - 2 * ψ c) ∨
      ¬long c ∧ (∀ q ∈ l, ¬long q.2) ∧ g.2 = 0) ∧
    g.1 = 0 ∧ (∀ q ∈ l, |q.1.1| ≤ u) ∧ (narrow c → ∃ t, l = [((0, t), c)]) ∨
  long c ∧ (∀ q ∈ l, ¬long q.2) ∧ ∃ σ δ : ℤˣ, g = (σ * Real.pi, δ * Real.pi - 2 * ψ c) ∧
    ∀ q ∈ l, σ * q.1.1 ∈ Icc (-(3 * u)) (Real.pi + 3 * u) ∧
      (narrow c → σ * q.1.1 ∈ Icc (-(2 * u)) (Real.pi + 2 * u))

/-- What a disc with the top `c` and the ends `e i` at the places `P i` does.  Here an end away from
the top is at a narrow slice if the top is at a wide one, and conversely. -/
def IsTurnedDisc (c : X) {k : ℕ} (e : Fin k → X) (P : Fin k → ℝ × ℝ) (g : ℝ × ℝ) : Prop :=
  (long c ∧ (∃ i, long (e i) ∧ (∀ j, j ≠ i → ¬long (e j)) ∧ g.2 = 2 * ψ (e i) - 2 * ψ c) ∨
      ¬long c ∧ (∀ i, ¬long (e i)) ∧ g.2 = 0) ∧
    g.1 = 0 ∧ (∀ i, |(P i).1| ≤ u ∧ ((P i).1 = 0 ∨ (narrow (e i) ↔ ¬narrow c))) ∧
      (narrow c → k = 1 ∧ ∀ i, e i = c) ∨
  long c ∧ (∀ i, ¬long (e i)) ∧ ∃ σ δ : ℤˣ, g = (σ * Real.pi, δ * Real.pi - 2 * ψ c) ∧
    ∀ i, σ * (P i).1 ∈ Icc (-u) (Real.pi + u)

variable {long narrow ψ u} {c : X} {l : List ((ℝ × ℝ) × X)} {g : ℝ × ℝ}

/-- A building over a short chord. -/
theorem IsTurned.of_not_long (h : IsTurned long narrow ψ u c l g) (hc : ¬long c) :
    (∀ q ∈ l, ¬long q.2) ∧ g = 0 ∧ (∀ q ∈ l, |q.1.1| ≤ u) ∧
      (narrow c → ∃ t, l = [((0, t), c)]) := by
  obtain ⟨⟨h1, -⟩ | ⟨-, h1, h2⟩, h3, h4, h5⟩ | ⟨h1, -⟩ := h
  exacts [absurd h1 hc, ⟨h1, Prod.ext h3 h2, h4, h5⟩, absurd h1 hc]

/-- A disc with buildings at its punctures. -/
theorem IsTurnedDisc.isTurned (hu : 0 ≤ u) {k : ℕ} {e : Fin k → X} {P : Fin k → ℝ × ℝ} {T : ℝ × ℝ}
    (h : IsTurnedDisc long narrow ψ u c e P T) {l : Fin k → List ((ℝ × ℝ) × X)}
    {g : Fin k → ℝ × ℝ} (hl : ∀ i, IsTurned long narrow ψ u (e i) (l i) (g i)) :
    IsTurned long narrow ψ u c (List.ofFn fun i => (l i).map
      (Prod.map (P i + ∑ j ∈ Finset.Iio i, g j + ·) id)).flatten (T + ∑ i, g i) := by
  set L := (List.ofFn fun i => (l i).map
    (Prod.map (P i + ∑ j ∈ Finset.Iio i, g j + ·) id)).flatten with hL
  have hall {C : (ℝ × ℝ) × X → Prop} (hC : ∀ i, ∀ q ∈ l i,
      C (P i + ∑ j ∈ Finset.Iio i, g j + q.1, q.2)) : ∀ q ∈ L, C q := fun q hq => by
    obtain ⟨_, h1, h2⟩ := List.mem_flatten.1 hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h1
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h2
    exact hC i q' hq'
  have hin (i : Fin k) (q) (hq : q ∈ l i) : (P i + ∑ j ∈ Finset.Iio i, g j + q.1, q.2) ∈ L :=
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map.2 ⟨q, hq, rfl⟩⟩
  have hsum : (∀ i, (g i).1 = 0) → ∀ s : Finset (Fin k), (∑ j ∈ s, g j).1 = 0 := fun hg s => by
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun j _ => hg j
  obtain ⟨hc, hT, hP, hn⟩ | ⟨hc, he, σ, δ, rfl, hP⟩ := h
  · have hnear (hg : ∀ i, (g i).1 = 0) (h1 : ∀ i, (∀ q ∈ l i, |q.1.1| ≤ u) ∧
        (narrow (e i) → ∃ t, l i = [((0, t), e i)])) :
        (∀ q ∈ L, |q.1.1| ≤ u) ∧ (narrow c → ∃ t, L = [((0, t), c)]) := by
      refine ⟨hall fun i q hq => ?_, fun h2 => ?_⟩
      · have h2 := hP i
        simp only [Prod.fst_add, hsum hg, add_zero]
        by_cases h3 : narrow (e i)
        · obtain ⟨t, ht⟩ := (h1 i).2 h3
          rw [ht, List.mem_singleton] at hq
          subst hq
          simpa using h2.1
        · obtain h4 | h4 := h2.2
          · rw [h4, zero_add]
            exact (h1 i).1 q hq
          · have h5 : narrow c := not_not.1 fun h5 => h3 (h4.2 h5)
            exact absurd (by rwa [(hn h5).2 i]) h3
      · obtain ⟨rfl, h3⟩ := hn h2
        obtain ⟨t, ht⟩ := (h1 0).2 (by rwa [h3])
        have h4 : (P 0).1 = 0 := (hP 0).2.resolve_right (by simp [h3, h2])
        have h5 : P 0 + ∑ j ∈ Finset.Iio 0, g j + (0, t) =
          (0, (P 0 + ∑ j ∈ Finset.Iio 0, g j).2 + t) := Prod.ext (by simp [h4, hsum hg]) rfl
        exact ⟨(P 0 + ∑ j ∈ Finset.Iio 0, g j).2 + t, by simp [hL, ht, h3, h5]⟩
    obtain ⟨hc, i₀, hi₀, he, hT'⟩ | ⟨hc, he, hT'⟩ := hc
    · have h1 (i : Fin k) (hi : i ≠ i₀) := (hl i).of_not_long (he i hi)
      have h2 : ∑ i, g i = g i₀ := Fintype.sum_eq_single i₀ fun i hi => (h1 i hi).2.1
      rw [h2]
      obtain ⟨h3, h4, h5⟩ | ⟨-, h3, σ, δ, h4, h5⟩ := hl i₀
      · obtain ⟨-, q, hq, h6, h7⟩ := h3.resolve_right fun h => h.1 hi₀
        refine .inl ⟨.inl ⟨hc, _, hin i₀ q hq, h6, ?_⟩, ?_, hnear (fun i => ?_) fun i => ?_⟩
        · simp only [Prod.snd_add, hT', h7]
          ring
        · rw [Prod.fst_add, hT, h4, add_zero]
        · by_cases hi : i = i₀
          · rwa [hi]
          · rw [(h1 i hi).2.1, Prod.fst_zero]
        · by_cases hi : i = i₀
          · rwa [hi]
          · exact (h1 i hi).2.2
      · refine .inr ⟨hc, hall fun i q hq => ?_, σ, δ, ?_, hall fun i q hq => ?_⟩
        · by_cases hi : i = i₀
          · exact h3 q (hi ▸ hq)
          · exact (h1 i hi).1 q hq
        · rw [h4]
          exact Prod.ext (by simp [hT]) (by simp [hT'])
        · have h6 := hP i
          by_cases hi : i = i₀
          · subst hi
            have h7 := h5 q hq
            rw [Finset.sum_eq_zero fun j hj => (h1 j (Finset.mem_Iio.1 hj).ne).2.1, add_zero,
              Prod.fst_add, mul_add]
            obtain h8 | h8 := h6.2
            · rw [h8, mul_zero, zero_add]
              exact ⟨h7.1, fun h => h7.2 (by rwa [(hn h).2])⟩
            · have h9 : ¬narrow c := fun h => by simp [(hn h).2, h] at h8
              have h10 := h7.2 (h8.2 h9)
              have h11 := abs_le.1 h6.1
              refine ⟨?_, fun h => absurd h h9⟩
              rcases Int.units_eq_one_or σ with rfl | rfl
              all_goals
                norm_num at h10 ⊢
                exact ⟨by linarith, by linarith⟩
          · have h7 : ¬narrow c := fun h => by
              obtain ⟨rfl, -⟩ := hn h
              exact hi (Subsingleton.elim _ _)
            refine ⟨?_, fun h => absurd h h7⟩
            have h8 := abs_le.1 h6.1
            have h9 := abs_le.1 ((h1 i hi).2.2.1 q hq)
            have h10 : ∑ j ∈ Finset.Iio i, g j = 0 ∨ ∑ j ∈ Finset.Iio i, g j = g i₀ := by
              by_cases h : i₀ ∈ Finset.Iio i
              · exact .inr (Finset.sum_eq_single_of_mem i₀ h fun j _ hj => (h1 j hj).2.1)
              · exact .inl (Finset.sum_eq_zero fun j hj => (h1 j fun h' => h (h' ▸ hj)).2.1)
            rw [h4] at h10
            have := Real.pi_pos
            rcases h10 with h10 | h10 <;> rcases Int.units_eq_one_or σ with rfl | rfl
            all_goals
              simp only [h10]
              norm_num
              exact ⟨by linarith, by linarith⟩
    · have h1 (i : Fin k) := (hl i).of_not_long (he i)
      exact .inl ⟨.inr ⟨hc, hall fun i => (h1 i).1, by simp [(h1 _).2.1, hT']⟩,
        by simp [(h1 _).2.1, hT], hnear (fun i => by rw [(h1 i).2.1]; rfl) fun i => (h1 i).2.2⟩
  · have h1 (i : Fin k) := (hl i).of_not_long (he i)
    refine .inr ⟨hc, hall fun i => (h1 i).1, σ, δ, by simp [(h1 _).2.1], hall fun i q hq => ?_⟩
    have h2 := hP i
    have h3 := (h1 i).2.2.1 q hq
    simp only [(h1 _).2.1, Finset.sum_const_zero, add_zero, Prod.fst_add]
    rw [abs_le] at h3
    rw [mem_Icc] at h2
    rcases Int.units_eq_one_or σ with rfl | rfl
    all_goals
      norm_num at h2 ⊢
      exact ⟨⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

end Places

variable {n m : ℕ}

/-- Periods of the place on the knot and the angle of the covector. -/
theorem exists_periods_prod {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    {Θ : (Fin 3 → ℝ) → ℝ} (hΘ : Continuous Θ)
    (h : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K N (v 0) (v 1)).2) :
    ∃ φ : ℤ × ℤ →+ ℝ × ℝ, (∀ (v : Fin 3 → ℝ) (a : Fin 3 → ℤ),
      ((n * (v + turns a) 0, Θ (v + turns a)) : ℝ × ℝ) = (n * v 0, Θ v) + φ (a 0, a 1)) ∧
      ∀ x, (φ x).1 = n * x.1 * (2 * Real.pi) ∧ ∃ q : ℤ, (φ x).2 = q * (2 * Real.pi) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods hN hΘ h
  refine ⟨(AddMonoidHom.mk' (fun x : ℤ × ℤ => (n * x.1 * (2 * Real.pi) : ℝ)) fun x y => ?_).prod φ,
    fun v a => Prod.ext ?_ (hφ v a), fun x => ⟨rfl, hφ' x⟩⟩
  · push_cast [Prod.fst_add]
    ring
  · simp [turns]
    ring

/-- What the discs of the quadric over a thin knot do, for all sliced strands with one bound. -/
theorem IsTame.eventually_isTurnedDisc (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∃ ψ : Chord (conormalCone K) → ℝ, (∀ c, |ψ c| ≤ 1 / 8) ∧
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F c k e A →
      ∀ g : Fin (k + 1) → ℝ × ℝ,
      g = arcChange (fun v => (n * v 0, Θ v)) (fun c => (F c).left) (fun c => (F c).right) c e A →
      IsTurnedDisc (fun c => 1 ≤ c.length) (fun c => Real.cos (2 * m * (n * (F c).left 0)) < 0) ψ
        (Real.pi / (2 * m)) c e (fun i => ∑ j ∈ Finset.Iic i.castSucc, g j) (∑ j, g j) := by
  filter_upwards [IsSteep.eventually_turns hm C hk hk₀ h1, IsTame.eventually_eq_top hm C hk hk₀ h1,
    IsSteep.eventually_ends hm C (show (0 : ℝ) < 1 / 8 by norm_num),
    IsTame.eventually_exists_chords hm C] with ε hturns htop hends hnd ρ r z h K p i₀ hK S Θ hΘc hΘ
      F hF
  replace hturns := hturns h.toIsSteep
  replace htop := htop h
  replace hends := hends h.toIsSteep
  replace hnd : HasMorseChords K :=
    (hnd h (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) K ⟨i₀, hK⟩).1
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set u := Real.pi / (2 * m) with hu
  have hu2 : 2 * Real.pi = 4 * m * u := by
    rw [hu]
    field_simp
    ring
  -- the ends of chords
  have hpos (c : Chord (conormalCone K)) : ∃ a b : ℤ, n * (F c).left 0 = a * u ∧
      n * (F c).right 0 = (a - 2 * b) * u := by
    obtain ⟨k, ⟨q, hq⟩, ⟨-, ⟨q', hq'⟩, -⟩ | ⟨-, ⟨q', hq'⟩, -⟩⟩ :=
      hends K p i₀ hK S Θ hΘ c (F c) (hF c)
    · refine ⟨k + 4 * m * q', 2 * m * (q' - q), ?_, ?_⟩
      · push_cast
        linear_combination hq' + q' * hu2
      · push_cast
        linear_combination hq + q * hu2
    · refine ⟨k + 2 * m + 4 * m * q', m + 2 * m * (q' - q), ?_, ?_⟩
      · push_cast
        linear_combination hq' + (q' + 1 / 2) * hu2
      · push_cast
        linear_combination hq + q * hu2
  have hang (c : Chord (conormalCone K)) : ∃ ψ : ℝ, |ψ| ≤ 1 / 8 ∧ ∃ q : ℤ, Θ (F c).left -
      Θ (F c).right = (if 1 ≤ c.length then 2 * ψ - Real.pi else 0) + q * (2 * Real.pi) := by
    obtain ⟨k, -, ⟨h2, -, q, hq⟩ | ⟨h2, -, ψ, hψ, ⟨q, hq⟩, q', hq'⟩⟩ :=
      hends K p i₀ hK S Θ hΘ c (F c) (hF c)
    · exact ⟨0, by norm_num, q, by rw [if_neg h2.not_ge, zero_add, hq]⟩
    · refine ⟨ψ, hψ, q - q', ?_⟩
      rw [if_pos (one_le_two.trans h2.1)]
      push_cast
      linear_combination hq - hq'
  have hlong (c : Chord (conormalCone K)) (hc : 1 ≤ c.length) : c.length ∈ Ico (2 : ℝ) 3 := by
    obtain ⟨k, -, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hends K p i₀ hK S Θ hΘ c (F c) (hF c)
    exacts [absurd hc h2.not_ge, h2]
  choose a b ha hb using hpos
  choose ψ hψ q hq using hang
  have hu0 : 0 < u := by positivity
  have hnarrow (c : Chord (conormalCone K)) :
      Real.cos (2 * m * (n * (F c).left 0)) < 0 ↔ Odd (a c) := by
    rw [ha, show 2 * m * (a c * u) = a c * Real.pi by linear_combination (-a c / 2 : ℝ) * hu2,
      Real.cos_int_mul_pi]
    obtain h2 | h2 := Int.even_or_odd (a c)
    · simp [h2.neg_one_zpow, Int.not_odd_iff_even.2 h2]
    · simp [h2.neg_one_zpow, h2]
  refine ⟨ψ, hψ, fun c k e A ⟨x, v, hv, hA⟩ g hg => ?_⟩
  have hlen := hv.sum_length_le hnd hk hk₀
  obtain ⟨hnear, hfar⟩ := hturns K p i₀ hK S Θ hΘc hΘ F hF c k e x v A hv hA _ _ rfl rfl
  have htop' := htop K p i₀ hK S Θ hΘc hΘ F hF c k e x v A hv hA
  obtain ⟨φ, hf, hφ⟩ := exists_periods_prod S.isSeifertNormal hΘc hΘ
  choose w hw using fun x => (hφ x).2
  have hpar (i : Fin k) : ∃ w : ℤ, (∑ j ∈ Finset.Iic i.castSucc, g j).1 =
      (a (e i) - a c + 2 * w : ℤ) * u := by
    refine ⟨2 * m * n * A 0 0 + ∑ j ∈ Finset.Iio i, (b (e j) + 2 * m * n * A j.succ 0), ?_⟩
    have h2 (j : Fin k) : a (e j) * u - (a (e j) - 2 * b (e j)) * u + n * A j.succ 0 * (4 * m * u) =
        (b (e j) + 2 * m * n * A j.succ 0) * (2 * u) := by ring
    rw [hg, sum_Iic_arcChange i hf]
    simp [Prod.fst_sum, (hφ _).1, ha, hb, hu2, h2, ← Finset.sum_mul]
    ring
  have htot : ∃ w : ℤ, (∑ j, g j).2 =
      ∑ j, (if 1 ≤ (e j).length then 2 * ψ (e j) - Real.pi else 0) -
        (if 1 ≤ c.length then 2 * ψ c - Real.pi else 0) + w * (2 * Real.pi) := by
    refine ⟨w (A 0 0, A 0 1) + ∑ j, (q (e j) + w (A j.succ 0, A j.succ 1)) - q c, ?_⟩
    rw [hg, sum_arcChange hf]
    simp [Prod.snd_sum, hq, hw, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hx (s : Finset (Fin (k + 1))) : ∑ j ∈ s, n * (((Fin.snoc (fun i => (F (e i)).left)
      (F c).right : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)) 0 -
        (Fin.cons (F c).left (fun i => (F (e i)).right) : Fin (k + 1) → Fin 3 → ℝ) j 0) =
      (∑ j ∈ s, g j).1 := by
    rw [Prod.fst_sum, hg]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  have hy : ∑ j, (Θ ((Fin.snoc (fun i => (F (e i)).left)
      (F c).right : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)) -
        Θ ((Fin.cons (F c).left (fun i => (F (e i)).right) : Fin (k + 1) → Fin 3 → ℝ) j)) =
      (∑ j, g j).2 := by
    rw [Prod.snd_sum, hg]
    rfl
  simp only [hx, hy] at hnear hfar
  have hint {x y : ℝ} {w : ℤ} (h2 : x - y = w * (2 * Real.pi)) (h3 : |x - y| < 2) : x = y := by
    have h4 : w = 0 := by
      by_contra h5
      have h6 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs h5
      rw [h2, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [Real.pi_gt_three]
    simpa [h4, sub_eq_zero] using h2
  obtain ⟨w, hw⟩ := htot
  have hψ' := _root_.abs_le.1 (hψ c)
  have hpi := Real.pi_gt_three
  by_cases hc : c.length < 1 ∨ ∃ i, 1 ≤ (e i).length
  · obtain ⟨h2, h3, h4, -⟩ := hnear hc
    refine .inl ⟨?_, h3, fun i => ⟨h4 _, ?_⟩, fun h => htop' h hc⟩
    · rcases lt_or_ge c.length 1 with hc1 | hc1
      · have h5 (i : Fin k) : ¬1 ≤ (e i).length := fun h => by
          have := Finset.single_le_sum (fun i _ => (e i).length_pos.le) (Finset.mem_univ i)
          linarith
        refine .inr ⟨hc1.not_ge, h5, hint (w := w) ?_ ?_⟩
        · simp [hw, h5, hc1.not_ge]
        · rw [sub_zero]
          linarith
      · obtain ⟨i, hi⟩ := hc.resolve_left hc1.not_gt
        have h5 (j : Fin k) (hj : j ≠ i) : ¬1 ≤ (e j).length := fun h => by
          have h6 := (Finset.sum_pair hj).symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ => (e i).length_pos.le)
          have := (hlong _ hi).1
          have := (hlong _ h).1
          have := (hlong c hc1).2
          linarith
        refine .inl ⟨hc1, i, hi, h5, hint (w := w) ?_ ?_⟩
        · rw [hw, Fintype.sum_eq_single i fun j hj => if_neg (h5 j hj), if_pos hi, if_pos hc1]
          ring
        · have := _root_.abs_le.1 (hψ (e i))
          rw [abs_lt] at h2 ⊢
          constructor <;> linarith
    · obtain ⟨w, hw⟩ := hpar i
      have h5 := h4 i.castSucc
      rw [hw, abs_mul, abs_of_pos hu0, mul_le_iff_le_one_left hu0, ← Int.cast_abs] at h5
      have h6 : |a (e i) - a c + 2 * w| ≤ 1 := by exact_mod_cast h5
      simp only [hw, hnarrow, Int.odd_iff]
      rw [_root_.abs_le] at h6
      obtain h7 | h7 := eq_or_ne (a (e i) - a c + 2 * w) 0
      · exact .inl (by rw [h7, Int.cast_zero, zero_mul])
      · exact .inr (by omega)
  · push Not at hc
    obtain ⟨σ, δ, h2, h3, h4, -⟩ := hfar hc.1 hc.2
    refine .inr ⟨hc.1, fun i => (hc.2 i).not_ge, σ, δ, Prod.ext h3 ?_, fun i => h4 _⟩
    have h5 (i : Fin k) := (hc.2 i).not_ge
    simp only [h5, if_false, Finset.sum_const_zero, hc.1, if_true] at hw
    have h6 : |(∑ j, g j).2 - (δ * Real.pi - 2 * ψ c)| < 2 := by
      rw [abs_lt] at h2 ⊢
      constructor <;> linarith
    rcases Int.units_eq_one_or δ with rfl | rfl
    · exact hint (w := w) (by rw [hw]; push_cast; ring) h6
    · exact hint (w := w + 1) (by rw [hw]; push_cast; ring) h6

end KnotContact.Thin

end

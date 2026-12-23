/-
Buildings over strands at rest.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ArcTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingChanges
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowTops
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WideTops

/-!
# Buildings over strands at rest

Discs between two slices over strands at rest have one end, as two arcs with a short chord between
them would bend.  So a building that makes half a turn has as many ends as its disc that does.

## Main result

* `KnotContact.Thin.exists_margin_of_rest_building`
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- **Buildings over strands at rest have at most one letter.**  In one half of the circle, and
three slices beyond, the strands rest at the points `y i`, up to small common waves, and of any
three strands the middle one is outside of the line through the two others.  A building that joins a
long chord to short ones over this half has at most one short end, which goes up or down as the
covector turns, and the covector does not turn back on any arc. -/
theorem exists_margin_of_rest_building {n : ℕ} {g D : ℝ} (hg : 0 < g) {y : Fin n → ℂ}
    (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsTame m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      {θ₀ : ℝ} {B s₀ : ℝ → ℝ}
      (_ : ∀ θ ∈ Icc (θ₀ - 3 * Real.pi / (2 * m)) (θ₀ + Real.pi + 3 * Real.pi / (2 * m)),
        |B θ| ≤ η ∧ |s₀ θ - 1| ≤ η ∧ ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B θ + s₀ θ * y i)
      (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      1 ≤ c.length → (∀ i, (e i).length < 1) → ∀ σ δ : ℤˣ,
      |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 → ∑ j, n * (t j 0 - s j 0) = σ * Real.pi →
      (∃ q : ℤ, n * s 0 0 = θ₀ + (1 - σ) / 2 * Real.pi + 2 * Real.pi * q) →
        k ≤ 1 ∧ (∀ i, 0 < δ * (e i).start.2 2) ∧ ∀ j, 0 < δ * (Θ (t j) - Θ (s j)) := by
  obtain ⟨κ, ⟨hκ, hκ1⟩, hκy⟩ := exists_angle_bound hy hout (show (0 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨η₁, hη₁, H₁⟩ := exists_margin_of_slow n (D := D) hg hκ
  obtain ⟨η₂, hη₂, H₂⟩ := exists_margin_of_rest hy hout
  refine ⟨min (min η₁ η₂) (1 / 2), by positivity, fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  filter_upwards [H₁ hm C hk hk₀ h1, H₂ hm C hk hk₀ h1, IsSteep.eventually_turns hm C hk hk₀ h1,
    IsTame.eventually_eq_top hm C hk hk₀ h1, IsSteep.eventually_ends hm C hκ,
    IsSteep.eventually_sin_left C, IsSteep.eventually_sum_length_le hm C hk hk₀,
    self_mem_nhdsWithin] with ε hslow hhalf hturn htop hends hsin hsum (hε : 0 < ε) ρ r z h hD hs
      hη' θ₀ B s₀ hrest K p i₀ hK S Θ hΘ hΘ' F hF c k e A hw s t hs' ht' hc he σ δ hδ hσ hpos
  subst hs' ht'
  have hu : (0 : ℝ) < Real.pi / (2 * m) := by positivity
  set u := Real.pi / (2 * m) with hu'
  replace hslow := hslow h.toIsSteep hD hs (fun i θ θ' h => ⟨(hη' i θ θ' h).1.trans (by simp),
    (hη' i θ θ' h).2.trans (by simp)⟩) K p i₀ hK S Θ hΘ hΘ' F hF
  replace hhalf (τ : ℝ) (hτ : |τ| ≤ u) := hhalf h.toIsSteep (θ₀ := θ₀ + τ) (B := B) (s₀ := s₀)
    (fun θ hθ => by
      rw [abs_le] at hτ
      obtain ⟨h2, h3, h4⟩ := hrest θ (by
        rw [mul_div_assoc, ← hu']
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      exact ⟨h2.trans (by simp), h3.trans (by simp), h4⟩) K p i₀ hK S Θ hΘ hΘ' F hF
  replace hturn := hturn h.toIsSteep K p i₀ hK S Θ hΘ hΘ' F hF
  replace htop := htop h K p i₀ hK S Θ hΘ hΘ' F hF
  replace hends c := hends h.toIsSteep K p i₀ hK S Θ hΘ' c (F c) (hF c)
  replace hsin c := hsin h.toIsSteep K p i₀ hK S c (F c) (hF c)
  replace hsum := hsum h.toIsSteep K ⟨i₀, hK⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  let f (v : Fin 3 → ℝ) : ℝ × ℝ := (n * v 0, Θ v)
  have hf : ∃ ψ : ℤ × ℤ →+ ℝ × ℝ, ∀ v a, f (v + turns a) = f v + ψ (a 0, a 1) := by
    refine ⟨AddMonoidHom.mk' (fun a => (n * (2 * Real.pi * a.1), φ a)) fun a b => ?_, fun v a => ?_⟩
    · simp [mul_add]
    · simp [f, hφ, turns, mul_add]
  obtain ⟨ψ, hψ⟩ := hf
  have hle {k : ℕ} {e : Fin k → Chord (conormalCone K)} {l : ℝ} (h : ∑ i, (e i).length ≤ l) (i) :
      (e i).length ≤ l :=
    (Finset.single_le_sum (f := fun i => (e i).length) (fun i _ => (e i).length_pos.le)
      (Finset.mem_univ i)).trans h
  have hsinT (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) : Real.sin (Θ (v + turns a)) = Real.sin (Θ v) := by
    obtain ⟨q, hq⟩ := hφ' (a 0, a 1)
    rw [hφ, hq, Real.sin_add_int_mul_two_pi]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i₀.pos.ne'
  have hturns (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) : (v + turns a) 0 = v 0 + a 0 * (2 * Real.pi) := by
    simp [turns, mul_comm]
  let B' (x : Chord (conormalCone K)) : ℝ :=
    if Real.cos (2 * m * (n * (F x).left 0)) < 0 then 0 else 2 * κ
  let rest (σ : ℤˣ) (x : Chord (conormalCone K)) : Prop :=
    ∃ θ : ℝ, ∃ q : ℤ, n * (F x).left 0 = θ + q * (2 * Real.pi) ∧
      if x.length < 1 then θ ∈ Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u) ∧
        (¬ Real.cos (2 * m * (n * (F x).left 0)) < 0 → θ ∈ Icc (θ₀ - 2 * u) (θ₀ + Real.pi + 2 * u))
      else ∃ τ, (τ = -u ∨ τ = 0 ∨ τ = u) ∧ θ = θ₀ + τ + (1 - σ) / 2 * Real.pi ∧
        (¬ Real.cos (2 * m * (n * (F x).left 0)) < 0 → τ = 0)
  have hfst {c k} {e : Fin k → Chord (conormalCone K)} {A} (s : Finset (Fin (k + 1))) :
      (∑ j ∈ s, arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A j).1 =
        ∑ j ∈ s, n * (((Fin.snoc (fun i => (F (e i)).left) (F c).right :
          Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)) 0 -
            (Fin.cons (F c).left fun i => (F (e i)).right : Fin (k + 1) → Fin 3 → ℝ) j 0) := by
    rw [Prod.fst_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_sub _ _ _).symm
  have hzero {k : ℕ} (g : Fin (k + 1) → ℝ) : ∑ j ∈ Finset.Iic 0, g j = g 0 := by
    rw [show Finset.Iic (0 : Fin (k + 1)) = {0} from Finset.Iic_bot, Finset.sum_singleton]
  have hfirst {x x' : Chord (conormalCone K)} {θ : ℝ} {q : ℤ}
      (hq : n * (F x).left 0 = θ + q * (2 * Real.pi)) (a : Fin 3 → ℤ) : n * (F x').left 0 =
        θ + n * (((F x').left + turns a) 0 - (F x).left 0) +
          (q - n * a 0 : ℤ) * (2 * Real.pi) := by
    rw [hturns]
    push_cast
    linear_combination hq
  have hI {θ : ℝ} (hθ : θ ∈ Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u)) :
      0 < s₀ θ ∧ ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B θ + s₀ θ * y i := by
    obtain ⟨-, h2, h3⟩ := hrest θ (by rwa [mul_div_assoc])
    have h4 := (abs_le.1 (h2.trans (min_le_right _ _))).1
    exact ⟨by linarith, h3⟩
  have hlab {v θ : ℝ} {q : ℤ} (hv : n * v = θ + q * (2 * Real.pi)) :
      K 0 v = point r z ε ((ρ ^ q) i₀) θ := by
    rw [hK, hv, point_add h.toIsConfLoop]
  have hshort {x : Chord (conormalCone K)} (hx : x.length < 1) :
      (∃ q : ℤ, n * (F x).right 0 = n * (F x).left 0 + q * (2 * Real.pi)) ∧
        ∃ q : ℤ, Θ (F x).right = Θ (F x).left + q * (2 * Real.pi) := by
    obtain ⟨k, ⟨q, hq⟩, ⟨-, ⟨q', hq'⟩, q'', hq''⟩ | ⟨hx', -⟩⟩ := hends x
    · exact ⟨⟨q - q', by push_cast; linear_combination hq - hq'⟩,
        -q'', by push_cast; linear_combination -hq''⟩
    · linarith [hx'.1]
  have hlong {x : Chord (conormalCone K)} (hx : 1 ≤ x.length) :
      (∃ q : ℤ, n * (F x).right 0 = n * (F x).left 0 + Real.pi + q * (2 * Real.pi)) ∧
        ∃ ψ : ℝ, |ψ| ≤ κ ∧ (∃ q : ℤ, Θ (F x).left = ψ + q * (2 * Real.pi)) ∧
          ∃ q : ℤ, Θ (F x).right = Real.pi - ψ + q * (2 * Real.pi) := by
    obtain ⟨k, ⟨q, hq⟩, ⟨hx', -⟩ | ⟨-, ⟨q', hq'⟩, ψ, hψ, ⟨q₁, h2⟩, q₂, h3⟩⟩ := hends x
    · linarith
    · exact ⟨⟨q - q' - 1, by push_cast; linear_combination hq - hq'⟩, ψ, hψ,
        ⟨q₁, by linear_combination h2⟩, q₂, by linear_combination h3⟩
  have hdir {x : Chord (conormalCone K)} (hx : x.length < 1) {θ : ℝ}
      (hθ : θ ∈ Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u)) {q : ℤ}
      (hq : n * (F x).left 0 = θ + q * (2 * Real.pi)) :
      10 * κ ≤ |Real.sin (Θ (F x).left)| ∧ ∃ s > 0, x.start.2 2 = s * Real.sin (Θ (F x).left) := by
    obtain ⟨⟨q', hq'⟩, -⟩ := hshort hx
    obtain ⟨h2, ⟨s, hs, h3⟩, h4⟩ := exists_direction h.toIsConfLoop hε hK hΘ' (hF x)
      (hI hθ).1 (hI hθ).2 (hlab hq) (hlab (q := q + q') (by push_cast; linear_combination hq' + hq))
    exact ⟨(hκy _ _ h2 s hs _ h3).1, h4⟩
  have hne {σ : ℤˣ} {x : Chord (conormalCone K)} (hr : rest σ x) (hx : ¬ 1 ≤ x.length) :
      x.start.2 2 ≠ 0 := fun h4 => by
    obtain ⟨θ, q, h2, h3⟩ := hr
    rw [if_pos (not_le.1 hx)] at h3
    obtain ⟨h5, s, hs, h6⟩ := hdir (not_le.1 hx) h3.1 h2
    rw [h6, mul_eq_zero, or_iff_right hs.ne'] at h4
    rw [h4, abs_zero] at h5
    linarith
  have hclose {a b : ℝ} {q : ℤ} (h : |a + q * (2 * Real.pi) - b| < κ) :
      |Real.sin a| < |Real.sin b| + κ := by
    have h2 := (Real.abs_sin_sub_sin_le (a + q * (2 * Real.pi)) b).trans_lt h
    rw [Real.sin_add_int_mul_two_pi] at h2
    linarith [abs_sub_abs_le_abs_sub (Real.sin a) (Real.sin b)]
  have hexp (x : ℝ) (q : ℤ) : Complex.exp ((x + q * (2 * Real.pi) : ℝ) * Complex.I) =
      Complex.exp (x * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨q, by push_cast; ring⟩
  have hbend {x x' : Chord (conormalCone K)} (hx : x.length < 1) (hx' : x'.length < 1) {θ θ' : ℝ}
      (hθ : θ ∈ Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u))
      (hθ' : θ' ∈ Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u)) {q : ℤ}
      (hq : n * (F x).right 0 = θ + q * (2 * Real.pi)) {a : Fin 3 → ℤ}
      (hq' : n * ((F x').left + turns a) 0 = θ' + q * (2 * Real.pi)) :
      κ ≤ |Θ ((F x').left + turns a) - Θ (F x).right| := by
    obtain ⟨⟨q₁, hq₁⟩, q₂, hq₂⟩ := hshort hx
    obtain ⟨⟨q₃, hq₃⟩, -⟩ := hshort hx'
    obtain ⟨q₄, hq₄⟩ := hφ' (a 0, a 1)
    have ha := hturns (F x').left a
    obtain ⟨h2, ⟨s, hs, h3⟩, -⟩ := exists_direction h.toIsConfLoop hε hK hΘ' (hF x) (hI hθ).1
      (hI hθ).2 (hlab (q := q - q₁) (by push_cast; linear_combination hq - hq₁)) (hlab hq)
    obtain ⟨h4, ⟨s', hs', h5⟩, -⟩ := exists_direction h.toIsConfLoop hε hK hΘ' (hF x') (hI hθ').1
      (hI hθ').2 ((((K.periodic 0).int_mul (a 0) _).symm.trans (congrArg (K 0) ha.symm)).trans
        (hlab hq')) (hlab (q := q - n * a 0 + q₃) (by
          rw [ha] at hq'
          push_cast
          linear_combination hq' + hq₃))
    refine (hκy _ _ h2 s hs (Θ (F x).right) ?_).2 _ h4 s' hs' _ ?_
    · rw [h3, hq₂, hexp]
    · rw [h5, hφ, hq₄, hexp]
  have key := letters_of_rest (left := fun x => (F x).left) (right := fun x => (F x).right)
    (long := fun x => 1 ≤ x.length) (rest := rest) (height := fun x => x.start.2 2) (B := B')
    (b := 2 * κ) hψ ?_ ?_ ?_ ?_ ?_ ?_ hw hc (fun i => (he i).not_ge) (σ := σ) ?_ ((hfst _).trans hσ)
  · obtain ⟨h2, δ', h3, h4⟩ := key
    suffices δ' = δ by
      subst this
      exact ⟨h2, h3, fun j => (mul_pos two_pos hκ).trans (h4 j)⟩
    have h5 : 0 < δ' * ∑ j, (Θ ((Fin.snoc (fun i => (F (e i)).left) (F c).right :
        Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)) -
          Θ ((Fin.cons (F c).left fun i => (F (e i)).right : Fin (k + 1) → Fin 3 → ℝ) j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_pos (fun j _ => (mul_pos two_pos hκ).trans (h4 j)) ⟨0, Finset.mem_univ _⟩
    rw [abs_lt] at hδ
    have h6 := Real.pi_gt_three
    obtain rfl | rfl := Int.units_eq_one_or δ <;> obtain rfl | rfl := Int.units_eq_one_or δ' <;>
      simp at h5 hδ ⊢ <;> linarith
  · intro c
    simp only [B']
    split_ifs <;> constructor <;> linarith
  · exact fun σ x => hne
  · rintro c k e A ⟨x, w, hw, hA⟩ hc
    rw [hfst]
    exact ((hturn c k e x w A hw hA _ _ rfl rfl).1 (by
      simpa only [← not_le, ← imp_iff_not_or] using hc)).2.1
  · exact fun c k e A ⟨x, u, hu, _⟩ hc i h => hc (h.trans (hle (hsum c k e x u hu).1 i))
  · rintro c k e A ⟨x, w, hw, hA⟩ hc σ ⟨θ, q, hq, hθ⟩
    have hc' : c.length < 1 ∨ ∃ i, 1 ≤ (e i).length := by
      simpa only [← not_le, ← imp_iff_not_or] using hc
    obtain ⟨-, hT0, hT1, -⟩ := (hturn c k e x w A hw hA _ _ rfl rfl).1 hc'
    have hS := hslow c k e x w A hw hA _ _ rfl rfl hc'
    have htop' := fun h => htop c k e x w A hw hA h hc'
    obtain ⟨hsum1, hsum2⟩ := hsum c k e x w hw
    have hcyl (h2 : k = 1) (h3 : ∀ i, e i = c) : k = 1 ∧ ∀ i, rest σ (e i) ∧
        ∑ j, |(arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A j).2| + B' (e i) ≤
          B' c ∧ (¬ 1 ≤ c.length → 0 < c.start.2 2 * (e i).start.2 2) := by
      subst h2
      have h4 (j) : (arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A j).2 = 0 := by
        have h5 : arcChange Θ (fun x => (F x).left) (fun x => (F x).right) c e A j = 0 :=
          arcChange_eq_zero hφ hφ' h3 ((hS j).trans (by linarith))
        exact h5
      refine ⟨rfl, fun i => ?_⟩
      rw [h3 i]
      exact ⟨⟨θ, q, hq, hθ⟩, by simp [h4], fun h5 => mul_self_pos.2 (hne ⟨θ, q, hq, hθ⟩ h5)⟩
    by_cases hwide : Real.cos (2 * m * (n * (F c).left 0)) < 0
    · exact hcyl (htop' hwide).1 (htop' hwide).2
    have hone : k = 1 := by
      by_cases hcs : c.length < 1
      · rw [if_pos hcs] at hθ
        replace hθ := hθ.2 hwide
        have hes (i) : (e i).length < 1 := (hle hsum1 i).trans_lt hcs
        obtain rfl | rfl | ⟨k', rfl⟩ : k = 0 ∨ k = 1 ∨ ∃ k', k = k' + 2 := by
          obtain h2 | h2 := lt_or_ge k 2
          · omega
          · exact .inr (.inr ⟨k - 2, by omega⟩)
        · rw [Fin.sum_univ_one] at hT0
          exact absurd (sub_eq_zero.1 ((mul_eq_zero.1 hT0).resolve_left hn0))
            (left_ne_right (hF c) (A 0))
        · rfl
        · have h2 : |n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0)| ≤ u := by
            have h2 := hT1 0
            rwa [hzero] at h2
          have h3 : |n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0) +
              n * (((F (e 1)).left + turns (A 1)) 0 - (F (e 0)).right 0)| ≤ u := by
            have h3 := hT1 1
            rwa [show Finset.Iic (1 : Fin (k' + 2 + 1)) = {0, 1} by
              ext i
              rw [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, Fin.le_iff_val_le_val,
                Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_one]
              omega, Finset.sum_pair (by simp)] at h3
          have h4 : |Θ ((F (e 1)).left + turns (A 1)) - Θ (F (e 0)).right| < κ := hS 1
          obtain ⟨⟨q₁, hq₁⟩, -⟩ := hshort (hes 0)
          refine absurd h4 (not_lt.2 (hbend (hes 0) (hes 1)
            (θ := θ + n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0))
            (θ' := θ + (n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0) +
              n * (((F (e 1)).left + turns (A 1)) 0 - (F (e 0)).right 0)))
            ?_ ?_ (q := q - n * A 0 0 + q₁) ?_ ?_))
          · rw [abs_le] at h2
            constructor <;> linarith [hθ.1, hθ.2]
          · rw [abs_le] at h3
            constructor <;> linarith [hθ.1, hθ.2]
          · rw [hturns]
            push_cast
            linear_combination hq₁ + hq
          · rw [hturns (F (e 0)).left]
            push_cast
            linear_combination hq₁ + hq
      · rw [if_neg hcs] at hθ
        obtain ⟨τ, -, hθ, hτ⟩ := hθ
        rw [hτ hwide] at hθ
        have hσθ : θ ∈ Icc θ₀ (θ₀ + Real.pi) := by
          obtain rfl | rfl := Int.units_eq_one_or σ <;> norm_num at hθ <;> rw [hθ] <;>
            constructor <;> linarith [Real.pi_pos]
        obtain ⟨i₁, hi₁⟩ := hc'.resolve_left hcs
        obtain ⟨⟨q₁, hq₁⟩, ψ, hψ, ⟨q₂, hq₂⟩, q₃, hq₃⟩ := hlong (not_lt.1 hcs)
        by_contra hk
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by have := i₁.pos; omega⟩
        by_cases he0 : (e 0).length < 1
        · have h2 : |n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0)| ≤ u := by
            have h2 := hT1 0
            rwa [hzero] at h2
          have h4 : |Θ ((F (e 0)).left + turns (A 0)) - Θ (F c).left| < κ := hS 0
          rw [abs_le] at h2
          obtain ⟨h5, -⟩ := hdir he0 ⟨by linarith [hσθ.1], by linarith [hσθ.2]⟩ (hfirst hq (A 0))
          obtain ⟨q₄, hq₄⟩ := hφ' (A 0 0, A 0 1)
          have h6 := hclose (a := Θ (F (e 0)).left) (b := ψ) (q := q₄ - q₂) (by
            convert h4 using 2
            rw [hφ, hq₄, hq₂]
            push_cast
            ring)
          linarith [Real.abs_sin_le_abs (x := ψ)]
        · have he1 : (e (Fin.last _)).length < 1 := by
            by_contra he1
            exact absurd (hsum2 _ _ (not_lt.1 he0) (not_lt.1 he1)) (Fin.last_pos.ne)
          have h2 := hT1 (Fin.last (k' + 1)).castSucc
          rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map, show Finset.Iic (Fin.last (k' + 1)) =
            Finset.univ from Finset.Iic_top] at h2
          rw [Fin.sum_univ_castSucc] at hT0
          have h4 := hS (Fin.last _)
          simp only [Fin.coe_castSuccEmb] at h2
          rw [eq_neg_of_add_eq_zero_left hT0, abs_neg] at h2
          rw [Fin.snoc_last, ← Fin.succ_last, Fin.cons_succ, Fin.succ_last] at h2 h4
          obtain ⟨⟨q₄, hq₄⟩, q₅, hq₅⟩ := hshort he1
          obtain ⟨q₆, hq₆⟩ := hφ' (A (Fin.last _) 0, A (Fin.last _) 1)
          obtain ⟨q₇, hq₇⟩ : ∃ q : ℤ, θ + Real.pi =
              θ₀ + (1 + σ) / 2 * Real.pi + q * (2 * Real.pi) := by
            obtain rfl | rfl := Int.units_eq_one_or σ
            · exact ⟨0, by rw [hθ]; norm_num⟩
            · exact ⟨1, by rw [hθ]; norm_num; ring⟩
          have h7 : θ₀ + (1 + σ) / 2 * Real.pi ∈ Icc θ₀ (θ₀ + Real.pi) := by
            obtain rfl | rfl := Int.units_eq_one_or σ <;> norm_num <;> exact Real.pi_pos.le
          obtain ⟨h5, -⟩ := hdir he1 (θ := θ₀ + (1 + σ) / 2 * Real.pi -
            n * (((F c).right + turns (A (Fin.last _))) 0 - (F (e (Fin.last _))).right 0))
            (by
              rw [abs_le] at h2
              constructor <;> linarith [h7.1, h7.2])
            (q := q + q₁ + q₇ + n * A (Fin.last _) 0 - q₄) (by
              rw [hturns]
              push_cast
              linear_combination hq - hq₄ + hq₁ + hq₇)
          have h6 := hclose (a := Θ (F (e (Fin.last _))).left) (b := Real.pi - ψ)
              (q := q₅ - q₃ - q₆) (by
            rw [abs_sub_comm]
            convert h4 using 2
            rw [hφ, hq₆, hq₃, hq₅]
            push_cast
            ring)
          rw [Real.sin_pi_sub] at h6
          linarith [Real.abs_sin_le_abs (x := ψ)]
    subst hone
    by_cases hwide' : Real.cos (2 * m * (n * (F (e 0)).left 0)) < 0
    · have h2 : |n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0)| ≤ u := by
        have h2 := hT1 0
        rwa [hzero] at h2
      have h4 : |Θ ((F (e 0)).left + turns (A 0)) - Θ (F c).left| < κ := hS 0
      have h5 := hfirst (x' := e 0) hq (A 0)
      refine ⟨rfl, fun i => ?_⟩
      rw [show i = 0 from Fin.fin_one_eq_zero i]
      refine ⟨⟨_, _, h5, ?_⟩, ?_, fun h6 => ?_⟩
      · split_ifs with h6
        · have hcs : c.length < 1 := hc'.resolve_right fun ⟨i, hi⟩ => by
            rw [show i = 0 from Fin.fin_one_eq_zero i] at hi
            linarith
          rw [if_pos hcs] at hθ
          have h7 := hθ.2 hwide
          rw [abs_le] at h2
          exact ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, fun h => absurd hwide' h⟩
        · have hcs : ¬ c.length < 1 := fun hcs => h6 ((hle hsum1 0).trans_lt hcs)
          rw [if_neg hcs] at hθ
          obtain ⟨τ, -, hθ, hτ⟩ := hθ
          rw [hτ hwide, add_zero] at hθ
          refine ⟨n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0), ?_, by rw [hθ]; ring,
            fun h => absurd hwide' h⟩
          rw [mul_sub] at h2 ⊢
          refine sub_mem_of_slices hm (hsin c) ?_ h2
          rw [← hsin (e 0), ← Real.sin_add_int_mul_two_pi (2 * m * (n * (F (e 0)).left 0))
            (2 * m * n * A 0 0), hturns]
          congr 1
          push_cast
          ring
      · rw [Fin.sum_univ_two]
        simp only [B', if_pos hwide', if_neg hwide]
        have h6 (j) : |(arcChange f (fun x => (F x).left) (fun x => (F x).right) c e A j).2| < κ :=
          hS j
        linarith [h6 0, h6 1]
      · rw [not_le] at h6
        rw [if_pos h6] at hθ
        have h7 := hθ.2 hwide
        have he0 : (e 0).length < 1 := (hle hsum1 0).trans_lt h6
        rw [abs_le] at h2
        obtain ⟨h8, a, ha, h9⟩ := hdir h6 hθ.1 hq
        obtain ⟨h10, b, hb, h11⟩ := hdir he0 ⟨by linarith [h7.1], by linarith [h7.2]⟩ h5
        obtain ⟨q₄, hq₄⟩ := hφ' (A 0 0, A 0 1)
        rw [hφ, hq₄] at h4
        have h12 := (Real.abs_sin_sub_sin_le _ _).trans_lt h4
        rw [Real.sin_add_int_mul_two_pi] at h12
        rw [h9, h11, mul_mul_mul_comm]
        refine mul_pos (mul_pos ha hb) ?_
        by_contra h13
        nlinarith [sq_abs (Real.sin (Θ (F c).left)), sq_abs (Real.sin (Θ (F (e 0)).left)),
          sq_abs (Real.sin (Θ (F (e 0)).left) - Real.sin (Θ (F c).left)),
          abs_nonneg (Real.sin (Θ (F (e 0)).left) - Real.sin (Θ (F c).left))]
    · refine hcyl rfl fun i => ?_
      rw [show i = 0 from Fin.fin_one_eq_zero i]
      exact eq_top_of_wide hm i₀.pos hF hsin rfl rfl hT0 hT1 hwide hwide'
  · rintro c k e A ⟨x, w, hw, hA⟩ hc he σ ⟨θ, q, hq, hθ⟩ hσ
    rw [hfst] at hσ
    simp only [not_le] at he
    obtain ⟨σ', δ, hδ, hσ', hT, -⟩ := (hturn c k e x w A hw hA _ _ rfl rfl).2 hc he
    obtain rfl : σ' = σ := by
      have h2 := mul_right_cancel₀ Real.pi_ne_zero (hσ'.symm.trans hσ)
      exact Units.ext (by exact_mod_cast h2)
    rw [if_neg hc.not_gt] at hθ
    obtain ⟨τ, hτ, hθ, -⟩ := hθ
    have hτ' : |τ| ≤ u := by
      obtain rfl | rfl | rfl := hτ <;> simp [abs_of_pos hu, hu.le]
    obtain ⟨hk, h2, h3⟩ := hhalf τ hτ' c k e x w A hw hA _ _ rfl rfl hc he σ' δ hδ hσ'
      ⟨q, by rw [Fin.cons_zero, hq, hθ]; ring⟩
    have hfar {a b : ℝ} (h : 9 * κ ≤ |Real.sin a - Real.sin b|) (hab : 0 < δ * (a - b)) :
        3 * (2 * κ) < δ * (a - b) := by
      have h4 := h.trans (Real.abs_sin_sub_sin_le a b)
      rw [← abs_of_pos hab, abs_mul, show |((δ : ℤ) : ℝ)| = 1 by
        obtain rfl | rfl := Int.units_eq_one_or δ <;> simp, one_mul]
      linarith
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · refine ⟨hk, δ, finZeroElim, fun j => ?_⟩
      rw [show j = 0 from Fin.fin_one_eq_zero j]
      rw [Fin.sum_univ_one, abs_lt] at hδ
      change 3 * (2 * κ) < δ * (Θ _ - Θ _)
      have h4 := Real.pi_gt_three
      obtain rfl | rfl := Int.units_eq_one_or δ <;> simp at hδ ⊢ <;> linarith
    · have h4 : ((σ' : ℤ) : ℝ) * (n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0)) ∈
          Icc (-u) (Real.pi + u) := by
        have h4 := hT 0
        rwa [hzero] at h4
      have h5 := hfirst (x' := e 0) hq (A 0)
      have h6 : θ + n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0) ∈
          Icc (θ₀ - 2 * u) (θ₀ + Real.pi + 2 * u) := by
        rw [abs_le] at hτ'
        rw [hθ]
        obtain rfl | rfl := Int.units_eq_one_or σ' <;> norm_num at h4 ⊢ <;> constructor <;>
          linarith [h4.1, h4.2, hτ'.1, hτ'.2]
      have h7 : θ + n * (((F (e 0)).left + turns (A 0)) 0 - (F c).left 0) ∈
          Icc (θ₀ - 3 * u) (θ₀ + Real.pi + 3 * u) := ⟨by linarith [h6.1], by linarith [h6.2]⟩
      obtain ⟨-, ψ, hψ, ⟨q₂, hq₂⟩, q₃, hq₃⟩ := hlong hc
      obtain ⟨-, q₅, hq₅⟩ := hshort (he 0)
      have h8 := (hdir (he 0) h7 h5).1
      refine ⟨hk, δ, fun i => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · refine ⟨?_, h2 i⟩
        rw [show i = 0 from Fin.fin_one_eq_zero i]
        exact ⟨_, _, h5, by rw [if_pos (he 0)]; exact ⟨h7, fun _ => h6⟩⟩
      · refine hfar (a := Θ ((F (e 0)).left + turns (A 0))) (b := Θ (F c).left) ?_ (h3 0)
        rw [hsinT, hq₂, Real.sin_add_int_mul_two_pi]
        linarith [abs_sub_abs_le_abs_sub (Real.sin (Θ (F (e 0)).left)) (Real.sin ψ),
          Real.abs_sin_le_abs (x := ψ)]
      · refine hfar (a := Θ ((F c).right + turns (A 1))) (b := Θ (F (e 0)).right) ?_ (h3 1)
        rw [hsinT, hq₃, hq₅, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
          Real.sin_pi_sub, abs_sub_comm]
        linarith [abs_sub_abs_le_abs_sub (Real.sin (Θ (F (e 0)).left)) (Real.sin ψ),
          Real.abs_sin_le_abs (x := ψ)]
  · obtain ⟨q, hq⟩ := hpos
    refine ⟨θ₀ + 0 + (1 - σ) / 2 * Real.pi, q, by rw [add_zero, mul_comm (q : ℝ)]; exact hq, ?_⟩
    rw [if_neg hc.not_gt]
    exact ⟨0, .inr (.inl rfl), rfl, fun _ => rfl⟩

end KnotContact.Thin

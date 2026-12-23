/-
Functions on strips that commute with a homeomorphism of the line.
-/
import Mathlib.Algebra.Order.Group.End
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Functions on strips that commute with a homeomorphism of the line

Let `g` be a homeomorphism of the line that moves a point upwards, and `σ` one that commutes with
`g`.  There are continuous functions on the plane that commute with `g`, do not depend on the first
coordinate off a strip, lead from a function `Λ` on the left of the strip to `σ ∘ Λ` on the right,
and are strictly increasing in a steep direction.

## Main definitions

* `IsStrip g σ Λ δ K G`: the functions on a strip.

## Main results

* `exists_isStrip`: they exist in all steep directions.
* `IsStrip.exists_join`: two strips, repeated with period one.
-/

open Set Function Topology

noncomputable section

namespace FurtherProofs.GraphManifold

/-- Translations by integers become powers. -/
theorem apply_add_int {φ : ℝ → ℝ} {k : ℝ ≃o ℝ} (h : ∀ r, φ (r + 1) = k (φ r)) (r : ℝ) (n : ℤ) :
    φ (r + n) = (k ^ n) (φ r) := by
  induction n using Int.induction_on generalizing r with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, RelIso.mul_apply, ← h, ← ih]
    congr 1
    push_cast
    ring
  | pred n ih =>
    have h1 : φ r = k (φ (r - 1)) := by rw [← h, sub_add_cancel]
    rw [zpow_sub_one, RelIso.mul_apply, h1, RelIso.inv_apply_self, ← ih]
    congr 1
    push_cast
    ring

/-- A function that commutes with translations by integers is strictly increasing if it is so on an
interval of length one. -/
theorem strictMono_of_add_one {φ : ℝ → ℝ} {k : ℝ ≃o ℝ} (h : ∀ r, φ (r + 1) = k (φ r)) {a : ℝ}
    (ha : StrictMonoOn φ (Icc a (a + 1))) : StrictMono φ := by
  have h1 : ∀ n : ℤ, StrictMonoOn φ (Icc (a + n) (a + n + 1)) := fun n x hx y hy hxy => by
    have h2 := (k ^ n).strictMono (ha (a := x - n) (b := y - n)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (by linarith))
    rwa [← apply_add_int h, ← apply_add_int h, sub_add_cancel, sub_add_cancel] at h2
  have h2 : StrictMono fun n : ℤ => φ (a + n) := strictMono_int_of_lt_succ fun n => by
    have := h1 n ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (lt_add_one (a + n))
    simpa [add_assoc] using this
  intro x y hxy
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊x - a⌋ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊y - a⌋ := ⟨_, rfl⟩
  have hmn : m ≤ n := hm ▸ hn ▸ Int.floor_mono (by linarith)
  obtain ⟨hx1, hx2⟩ := Int.floor_eq_iff.1 hm.symm
  obtain ⟨hy1, hy2⟩ := Int.floor_eq_iff.1 hn.symm
  rcases hmn.eq_or_lt with rfl | hmn
  · exact h1 m ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
  · calc φ x < φ (a + m + 1) := h1 m ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      _ = φ (a + (m + 1 : ℤ)) := by push_cast; rw [add_assoc]
      _ ≤ φ (a + n) := h2.monotone hmn
      _ ≤ φ y := (h1 n).monotoneOn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- A function on an interval of length one extends to the line if its values at the ends fit. -/
theorem exists_extension {A : Type*} [TopologicalSpace A] (k : ℝ ≃o ℝ) {F : A × ℝ → ℝ}
    (hF : Continuous F) (h : ∀ a, F (a, 1) = k (F (a, 0))) :
    ∃ E : A × ℝ → ℝ, Continuous E ∧ (∀ a t, E (a, t + 1) = k (E (a, t))) ∧
      ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, E (a, t) = F (a, t) := by
  have hk : ∀ n : ℤ, Continuous (k ^ n) := fun n => (k ^ n).continuous
  let E : A × ℝ → ℝ := fun p => (k ^ ⌊p.2⌋) (F (p.1, p.2 - ⌊p.2⌋))
  have hE : ∀ (n : ℤ) a, ∀ t ∈ Icc (n : ℝ) (n + 1), E (a, t) = (k ^ n) (F (a, t - n)) :=
    fun n a t ht => by
      rcases ht.2.eq_or_lt with rfl | h1
      · have h2 : ⌊(n : ℝ) + 1⌋ = n + 1 := by
          exact_mod_cast Int.floor_intCast (n + 1)
        simp only [E, h2]
        push_cast
        rw [sub_self, add_sub_cancel_left, h, zpow_add_one, RelIso.mul_apply]
      · simp only [E, Int.floor_eq_iff.2 ⟨ht.1, h1⟩]
  refine ⟨E, continuous_iff_continuousAt.2 fun ⟨a, t⟩ => ?_, fun a t => ?_, fun a t ht => ?_⟩
  · let n := round t
    have hn : |t - n| ≤ 1 / 2 := abs_sub_round t
    have hc : Continuous fun p : A × ℝ => if p.2 ≤ n then (k ^ (n - 1)) (F (p.1, p.2 - (n - 1 : ℤ)))
        else (k ^ n) (F (p.1, p.2 - n)) := by
      refine .if_le ((hk _).comp (by fun_prop)) ((hk _).comp (by fun_prop)) (by fun_prop)
        (by fun_prop) fun p hp => ?_
      rw [hp]
      push_cast
      rw [sub_self, show (n : ℝ) - (n - 1) = 1 by ring, h, zpow_sub_one, RelIso.mul_apply,
        RelIso.inv_apply_self]
    refine hc.continuousAt.congr ?_
    have h1 : ∀ᶠ p : A × ℝ in 𝓝 (a, t), p.2 ∈ Ioo ((n : ℝ) - 1) (n + 1) :=
      continuousAt_snd.eventually (Ioo_mem_nhds (by linarith [(abs_le.1 hn).1])
        (by linarith [(abs_le.1 hn).2]))
    filter_upwards [h1] with p hp
    split_ifs with h2
    · exact (hE (n - 1) p.1 p.2 ⟨by push_cast; exact hp.1.le, by push_cast; linarith⟩).symm
    · exact (hE n p.1 p.2 ⟨(not_le.1 h2).le, hp.2.le⟩).symm
  · rw [hE (⌊t⌋ + 1) a (t + 1) ⟨by push_cast; linarith [Int.floor_le t],
      by push_cast; linarith [Int.lt_floor_add_one t]⟩]
    push_cast
    rw [add_sub_add_right_eq_sub, add_comm ⌊t⌋, zpow_one_add, RelIso.mul_apply]
  · rw [hE 0 a t (by simpa using ht)]
    simp

/-- The continuous function `G` on the plane leads from `Λ` on the left of a strip to `σ ∘ Λ` on the
right, commutes with `g` and is strictly increasing in the direction `(δ, K)`. -/
structure IsStrip (g σ : ℝ ≃o ℝ) (Λ : ℝ → ℝ) (δ K : ℤ) (G : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous G
  map_add_one : ∀ s t, G (s, t + 1) = g (G (s, t))
  eq_left : ∀ s ≤ -1 / 8, ∀ t, G (s, t) = Λ t
  eq_right : ∀ s ≥ 1 / 8, ∀ t, G (s, t) = σ (Λ t)
  strictMono : ∀ s t, StrictMono fun r : ℝ => G (s + r * δ, t + r * K)

/-- Functions that commute with translations by integers are equal if they are so on an interval of
length one. -/
theorem eq_of_add_one {φ ψ : ℝ → ℝ} {k : ℝ ≃o ℝ} (hφ : ∀ r, φ (r + 1) = k (φ r))
    (hψ : ∀ r, ψ (r + 1) = k (ψ r)) (h : ∀ t ∈ Icc (0 : ℝ) 1, φ t = ψ t) (t : ℝ) : φ t = ψ t := by
  rw [← Int.fract_add_floor t, apply_add_int hφ, apply_add_int hψ,
    h _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]

/-- A continuous increasing function that commutes with `g`, through a given point. -/
theorem exists_strictMono_map_add_one {g : ℝ ≃o ℝ} {x : ℝ} (hx : x < g x) :
    ∃ Λ : ℝ → ℝ, Continuous Λ ∧ StrictMono Λ ∧ Λ 0 = x ∧ ∀ t, Λ (t + 1) = g (Λ t) := by
  obtain ⟨E, hE, h1, h2⟩ := exists_extension (A := Unit) g
    (F := fun p => x + p.2 * (g x - x)) (by fun_prop) fun _ => by simp
  refine ⟨fun t => E ((), t), by fun_prop, strictMono_of_add_one (h1 ()) (a := 0) ?_, ?_, h1 ()⟩
  · intro s hs t ht hst
    rw [zero_add] at hs ht
    simp only [h2 () s hs, h2 () t ht]
    nlinarith
  · simp [h2 () 0 ⟨le_rfl, zero_le_one⟩]

section Strip

variable {g σ : ℝ ≃o ℝ} {Λ : ℝ → ℝ}

/-- A path from `Λ` to `σ ∘ Λ`, moved by `n`, which is increasing at each time. -/
theorem exists_path (hΛ : Continuous Λ) (hmono : StrictMono Λ) (hg : ∀ t, Λ (t + 1) = g (Λ t))
    (hσ : Commute σ g) (h0 : Λ 0 ≤ σ (Λ 0)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : ℝ × ℝ → ℝ, Continuous E ∧ (∀ a t, E (a, t + 1) = g (E (a, t))) ∧
      (∀ t, StrictMono fun a => E (a, t)) ∧ (∀ t, E (0, t) = Λ t) ∧
        ∀ t, E (1, t) = σ (Λ (t + n)) := by
  have hσg (y : ℝ) : σ (g y) = g (σ y) := congrArg (fun h : ℝ ≃o ℝ => h y) hσ
  let q (t : ℝ) : ℝ := σ (Λ (t + n))
  have hq : Continuous q := σ.continuous.comp (by fun_prop)
  have hqg (t : ℝ) : q (t + 1) = g (q t) := by
    simp only [q]
    rw [add_right_comm, hg, hσg]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Λ t < q t := by
    have h1 : Λ 1 ≤ σ (Λ 1) := by
      rw [← zero_add (1 : ℝ), hg, hσg]
      exact g.monotone h0
    rcases ht.2.eq_or_lt with rfl | h
    · exact h1.trans_lt (σ.strictMono (hmono (by linarith)))
    · exact (hmono h).trans_le (h1.trans (σ.monotone (hmono.monotone (by linarith [ht.1]))))
  have h1 := sub_pos.2 (hpq 1 ⟨zero_le_one, le_rfl⟩)
  let U : ℝ × ℝ → ℝ := fun p => (1 - p.2) * ((1 - p.1) * Λ p.2 + p.1 * q p.2) + p.2 *
    (Λ p.2 + (q p.2 - Λ p.2) * ((g ((1 - p.1) * Λ 0 + p.1 * q 0) - Λ 1) / (q 1 - Λ 1)))
  have hgc : Continuous g := g.continuous
  obtain ⟨E, hE, hEg, hEU⟩ := exists_extension g (F := U) (by fun_prop) fun a => by
    simp only [U, sub_self, zero_mul, zero_add, sub_zero, one_mul, add_zero]
    rw [mul_div_cancel₀ _ h1.ne']
    ring
  have hU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono fun a => U (a, t) := fun a b hab => by
    have h2 := sub_pos.2 (hpq t ht)
    have h3 : g ((1 - a) * Λ 0 + a * q 0) < g ((1 - b) * Λ 0 + b * q 0) :=
      g.strictMono (by nlinarith [hpq 0 ⟨le_rfl, zero_le_one⟩])
    have h4 : (g ((1 - a) * Λ 0 + a * q 0) - Λ 1) / (q 1 - Λ 1) <
        (g ((1 - b) * Λ 0 + b * q 0) - Λ 1) / (q 1 - Λ 1) := by
      gcongr
    have h5 : 0 ≤ (1 - t) * ((b - a) * (q t - Λ t)) :=
      mul_nonneg (sub_nonneg.2 ht.2) (mul_nonneg (sub_nonneg.2 hab.le) h2.le)
    set v := (g ((1 - a) * Λ 0 + a * q 0) - Λ 1) / (q 1 - Λ 1)
    set w := (g ((1 - b) * Λ 0 + b * q 0) - Λ 1) / (q 1 - Λ 1)
    simp only [U]
    rw [← sub_pos]
    rcases ht.1.eq_or_lt with rfl | h0
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      nlinarith [mul_pos (sub_pos.2 hab) h2]
    · have h6 : 0 < t * ((w - v) * (q t - Λ t)) := mul_pos h0 (mul_pos (sub_pos.2 h4) h2)
      nlinarith
  refine ⟨E, hE, hEg, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [← Int.fract_add_floor t]
    have h2 := hU _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    intro a b hab
    have h3 (a : ℝ) : E (a, Int.fract t + ⌊t⌋) = (g ^ ⌊t⌋) (U (a, Int.fract t)) := by
      rw [apply_add_int (φ := fun t => E (a, t)) (hEg a),
        hEU a _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩]
    simp only [h3]
    exact (g ^ ⌊t⌋).strictMono (h2 hab)
  · refine eq_of_add_one (φ := fun t => E (0, t)) (hEg 0) hg (fun t ht => ?_) t
    rw [hEU _ _ ht]
    simp only [U]
    rw [sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, ← hg, zero_add,
      sub_self, zero_div, mul_zero, add_zero]
    ring
  · refine eq_of_add_one (φ := fun t => E (1, t)) (hEg 1) hqg (fun t ht => ?_) t
    rw [hEU _ _ ht]
    simp only [U]
    rw [sub_self, zero_mul, one_mul, zero_add, zero_mul, zero_add, one_mul, ← hqg, zero_add,
      div_self h1.ne']
    ring

/-- A strip for a homeomorphism that moves a point upwards. -/
theorem exists_isStrip_one (hΛ : Continuous Λ) (hmono : StrictMono Λ)
    (hg : ∀ t, Λ (t + 1) = g (Λ t)) (hσ : Commute σ g) (h0 : Λ 0 ≤ σ (Λ 0)) {n : ℕ} (hn : 1 ≤ n) :
    ∃ G, IsStrip g σ Λ 1 (4 * n) G := by
  obtain ⟨E, hE, hEg, hEm, hE0, hE1⟩ := exists_path hΛ hmono hg hσ h0 hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let c (s : ℝ) : ℝ := max 0 (min 1 (4 * s + 1 / 2))
  have hc : Continuous c := by fun_prop
  have hc0 (s : ℝ) (hs : s ≤ -1 / 8) : c s = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hc1 (s : ℝ) (hs : 1 / 8 ≤ s) : c s = 1 := by
    rw [← max_eq_right (zero_le_one' ℝ)]
    exact congrArg _ (min_eq_left (by linarith))
  have hcs (s : ℝ) (hs : -1 / 8 ≤ s) (hs' : s ≤ 1 / 8) : c s = 4 * s + 1 / 2 := by
    simp only [c]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hleft (s : ℝ) (hs : s ≤ -1 / 8) (t : ℝ) : E (c s, t - n * c s) = Λ t := by
    rw [hc0 s hs, hE0, mul_zero, sub_zero]
  have hright (s : ℝ) (hs : s ≥ 1 / 8) (t : ℝ) : E (c s, t - n * c s) = σ (Λ t) := by
    rw [hc1 s hs, hE1, mul_one, sub_add_cancel]
  refine ⟨fun p => E (c p.1, p.2 - n * c p.1), by fun_prop, fun s t => ?_, hleft, hright,
    fun s t => ?_⟩
  · rw [← hEg, add_sub_right_comm]
  · push_cast
    simp only [mul_one]
    have h1 : StrictMonoOn (fun r => E (c (s + r), t + r * (4 * n) - n * c (s + r)))
        (Iic (-1 / 8 - s)) := by
      refine StrictMonoOn.congr (f₁ := fun r => Λ (t + r * (4 * n)))
        (fun a _ b _ hab => hmono (by nlinarith)) fun r hr => ?_
      exact (hleft _ (by linarith [mem_Iic.1 hr]) _).symm
    have h2 : StrictMonoOn (fun r => E (c (s + r), t + r * (4 * n) - n * c (s + r)))
        (Icc (-1 / 8 - s) (1 / 8 - s)) := by
      refine StrictMonoOn.congr
        (f₁ := fun r => E (4 * (s + r) + 1 / 2, t - n * (4 * s + 1 / 2)))
        (fun a _ b _ hab => hEm _ (by linarith)) fun r hr => ?_
      simp only
      rw [hcs _ (by linarith [hr.1]) (by linarith [hr.2])]
      congr 2
      ring
    have h3 : StrictMonoOn (fun r => E (c (s + r), t + r * (4 * n) - n * c (s + r)))
        (Ici (1 / 8 - s)) := by
      refine StrictMonoOn.congr (f₁ := fun r => σ (Λ (t + r * (4 * n))))
        (fun a _ b _ hab => σ.strictMono (hmono (by nlinarith))) fun r hr => ?_
      exact (hright _ (by linarith [mem_Ici.1 hr]) _).symm
    have h12 := h1.union h2 isGreatest_Iic (isLeast_Icc (by linarith))
    rw [Iic_union_Icc_eq_Iic (by linarith)] at h12
    exact h12.Iic_union_Ici h3

/-- A strip from right to left. -/
theorem IsStrip.reflect {K : ℤ} {G : ℝ × ℝ → ℝ} (hG : IsStrip g σ⁻¹ Λ 1 K G) (hσ : Commute σ g) :
    IsStrip g σ Λ (-1) K fun p => σ (G (-p.1, p.2)) where
  continuous := σ.continuous.comp (hG.continuous.comp (by fun_prop))
  map_add_one s t := by
    rw [hG.map_add_one]
    exact congrArg (fun h : ℝ ≃o ℝ => h (G (-s, t))) hσ
  eq_left s hs t := by
    rw [hG.eq_right _ (by linarith)]
    exact RelIso.apply_inv_self σ _
  eq_right s hs t := by rw [hG.eq_left _ (by linarith)]
  strictMono s t a b hab := σ.strictMono <| by
    have e (r : ℝ) : -(s + r * ((-1 : ℤ) : ℝ)) = -s + r * ((1 : ℤ) : ℝ) := by
      push_cast
      ring
    simp only [e]
    exact hG.strictMono (-s) t hab

end Strip

/-- **Strips exist in all steep directions.** -/
theorem exists_isStrip {g : ℝ ≃o ℝ} {x : ℝ} (hx : x < g x) :
    ∃ Λ : ℝ → ℝ, Continuous Λ ∧ StrictMono Λ ∧ Λ 0 = x ∧ (∀ t, Λ (t + 1) = g (Λ t)) ∧
      ∀ σ : ℝ ≃o ℝ, Commute σ g → ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ G, IsStrip g σ Λ δ (4 * n) G := by
  obtain ⟨Λ, hΛ, hmono, h0, hg⟩ := exists_strictMono_map_add_one hx
  refine ⟨Λ, hΛ, hmono, h0, hg, fun σ hσ => ?_⟩
  rcases le_total (Λ 0) (σ (Λ 0)) with h | h
  · exact ⟨1, .inl rfl, 1, fun n hn => exists_isStrip_one hΛ hmono hg hσ h hn⟩
  · refine ⟨-1, .inr rfl, 1, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := exists_isStrip_one hΛ hmono hg (σ := σ⁻¹) hσ.inv_left (by
      simpa using (σ⁻¹).monotone h) hn
    exact ⟨_, hG.reflect hσ⟩

/-- **Two strips**, repeated with period one. -/
theorem IsStrip.exists_join {g σ σ' : ℝ ≃o ℝ} {Λ : ℝ → ℝ} {δ K : ℤ} {G G' : ℝ × ℝ → ℝ}
    (hσ : Commute σ g) (hσ' : Commute σ' g) (hG : IsStrip g σ Λ δ K G)
    (hG' : IsStrip g σ' Λ δ K G') (hδ : δ = 1 ∨ δ = -1) :
    ∃ F : ℝ × ℝ → ℝ, Continuous F ∧ (∀ s t, F (s, t + 1) = g (F (s, t))) ∧
      (∀ s t, F (s + 1, t) = σ (σ' (F (s, t)))) ∧
        (∀ s t, StrictMono fun r : ℝ => F (s + r * δ, t + r * K)) ∧
          (∀ s ∈ Icc (-3 / 8 : ℝ) (3 / 8), ∀ t, F (s, t) = G (s, t)) ∧
            ∀ s ∈ Icc (1 / 8 : ℝ) (7 / 8), ∀ t, F (s, t) = σ (G' (s - 1 / 2, t)) := by
  let H : ℝ × ℝ → ℝ := fun p =>
    if p.2 ≤ 1 / 2 then G (p.2 - 1 / 4, p.1) else σ (G' (p.2 - 3 / 4, p.1))
  have hH : Continuous H := by
    refine .if_le (hG.continuous.comp (by fun_prop)) (σ.continuous.comp
      (hG'.continuous.comp (by fun_prop))) (by fun_prop) (by fun_prop) fun p hp => ?_
    rw [hG.eq_right _ (by linarith), hG'.eq_left _ (by linarith)]
  obtain ⟨E, hE, hE1, hEH⟩ := exists_extension (σ * σ') hH fun t => by
    simp only [H]
    rw [if_neg (by norm_num), if_pos (by norm_num), hG'.eq_right _ (by norm_num),
      hG.eq_left _ (by norm_num), RelIso.mul_apply]
  have hmid (s : ℝ) (hs : s ∈ Icc (-1 / 4 : ℝ) (1 / 4)) (t : ℝ) : E (t, s + 1 / 4) = G (s, t) := by
    rw [hEH _ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    simp only [H]
    rw [if_pos (by linarith [hs.2]), add_sub_cancel_right]
  have hmid' (s : ℝ) (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) (t : ℝ) :
      E (t, s + 1 / 4) = σ (G' (s - 1 / 2, t)) := by
    rcases hs.1.eq_or_lt with rfl | h
    · rw [hmid _ (by norm_num), hG.eq_right _ (by norm_num), hG'.eq_left _ (by norm_num)]
    · rw [hEH _ _ ⟨by linarith, by linarith [hs.2]⟩]
      simp only [H]
      rw [if_neg (by linarith), show s + 1 / 4 - 3 / 4 = s - 1 / 2 by ring]
  have hE2 (s t : ℝ) : E (t + 1, s) = g (E (t, s)) := by
    have hf : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have h (t : ℝ) : E (t, s) = ((σ * σ') ^ ⌊s⌋) (H (t, Int.fract s)) := by
      rw [← hEH _ _ hf, ← apply_add_int (φ := fun s => E (t, s)) (hE1 t), Int.fract_add_floor]
    have hHg : H (t + 1, Int.fract s) = g (H (t, Int.fract s)) := by
      simp only [H]
      split_ifs
      · exact hG.map_add_one _ _
      · rw [hG'.map_add_one]
        exact congrArg (fun h : ℝ ≃o ℝ => h _) hσ
    rw [h, h, hHg]
    exact congrArg (fun h : ℝ ≃o ℝ => h _) ((hσ.mul_left hσ').zpow_left ⌊s⌋)
  refine ⟨fun p => E (p.2, p.1 + 1 / 4), by fun_prop, fun s t => hE2 _ _, fun s t => ?_,
    fun s t => ?_, fun s hs t => ?_, fun s hs t => ?_⟩
  · simp only
    rw [add_right_comm, hE1, RelIso.mul_apply]
  · have hG1 {u v : ℝ} (h : ∀ r ∈ Icc u v, s + r * δ ∈ Icc (-1 / 4 : ℝ) (1 / 4)) :
        StrictMonoOn (fun r => E (t + r * K, s + r * δ + 1 / 4)) (Icc u v) :=
      StrictMonoOn.congr ((hG.strictMono s t).strictMonoOn _) fun r hr => (hmid _ (h r hr) _).symm
    have hG2 {u v : ℝ} (h : ∀ r ∈ Icc u v, s + r * δ ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
        StrictMonoOn (fun r => E (t + r * K, s + r * δ + 1 / 4)) (Icc u v) := by
      refine StrictMonoOn.congr (f₁ := fun r => σ (G' (s - 1 / 2 + r * δ, t + r * K)))
        (fun a _ b _ hab => σ.strictMono (hG'.strictMono _ _ hab)) fun r hr => ?_
      rw [hmid' _ (h r hr)]
      exact congrArg (fun y => σ (G' (y, t + r * K))) (by ring)
    refine strictMono_of_add_one (k := (σ * σ') ^ δ * g ^ K) (fun r => ?_)
      (a := (1 / 4 - s) * δ - 1 / 2) ?_
    · rw [RelIso.mul_apply, ← apply_add_int (φ := fun t => E (t, s + r * δ + 1 / 4)) (hE2 _),
        ← apply_add_int (φ := fun s => E (t + r * K + K, s)) (hE1 _)]
      exact congrArg E (Prod.ext (by simp only; ring) (by simp only; ring))
    · rw [← Icc_union_Icc_eq_Icc (b := (1 / 4 - s) * δ) (by linarith) (by linarith)]
      rcases hδ with rfl | rfl
      · refine (hG1 fun r hr => ?_).union (hG2 fun r hr => ?_) (isGreatest_Icc (by linarith))
          (isLeast_Icc (by linarith)) <;>
        · push_cast at hr ⊢
          constructor <;> linarith [hr.1, hr.2]
      · refine (hG2 fun r hr => ?_).union (hG1 fun r hr => ?_) (isGreatest_Icc (by linarith))
          (isLeast_Icc (by linarith)) <;>
        · push_cast at hr ⊢
          constructor <;> linarith [hr.1, hr.2]
  · simp only
    rcases le_total s (1 / 4) with h | h
    · rcases le_total (-1 / 4) s with h' | h'
      · exact hmid s ⟨h', h⟩ t
      · have h1 := hE1 t (s + 1 / 4)
        rw [add_right_comm, hmid' (s + 1) ⟨by linarith [hs.1], by linarith⟩,
          hG'.eq_right _ (by linarith [hs.1]), RelIso.mul_apply] at h1
        rw [hG.eq_left _ (by linarith)]
        exact (σ'.injective (σ.injective h1)).symm
    · rw [hmid' s ⟨h, by linarith [hs.2]⟩, hG'.eq_left _ (by linarith [hs.2]),
        hG.eq_right _ (by linarith)]
  · simp only
    rcases le_total (1 / 4) s with h | h
    · rcases le_total s (3 / 4) with h' | h'
      · exact hmid' s ⟨h, h'⟩ t
      · have h1 := hE1 t (s - 1 + 1 / 4)
        rw [hmid (s - 1) ⟨by linarith, by linarith [hs.2]⟩, hG.eq_left _ (by linarith [hs.2]),
          RelIso.mul_apply, add_right_comm, sub_add_cancel] at h1
        rw [h1, hG'.eq_right _ (by linarith)]
    · rw [hmid s ⟨by linarith [hs.1], h⟩, hG.eq_right _ hs.1, hG'.eq_left _ (by linarith)]

end FurtherProofs.GraphManifold

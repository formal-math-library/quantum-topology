/-
The meetings of the drawn double with itself, seen from above.
-/
import Canon.Lemmas.Knot.TrefoilDouble.Curve
import Canon.Lemmas.Knot.TrefoilDouble.Passages
import Canon.Lemmas.Knot.TrefoilDouble.Trefoil
import Canon.Lemmas.Diagram.ParallelGrid

/-!
# The meetings of the drawn double

Drawn over a projection of the trefoil, with the arc of the two flat strands over all six passages
through crossings, the double meets itself only in the four self-meetings of the pattern and where
the strand `a` at a passage `j` meets the strand `b` at the passage `j + 3`.

## Main definitions and results

* `Knot.TrefoilDouble.exists_frame`: the arc of the flat strands can cover all six passages.
* `Knot.TrefoilDouble.IsMeetings`: what is used of the parameters of the meetings.
* `Knot.TrefoilDouble.exists_meetings`: there are such parameters.
* `Knot.TrefoilDouble.params`: all thirty-two parameters in their order.
-/

open scoped Manifold ContDiff
open Real Diagram Set
open Fin.NatCast

noncomputable section

namespace Knot.TrefoilDouble

variable {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {Dg : PlaneDiagram 1} {p : Fin 6 → ℝ} {z : ℝ → ℝ} {η δ ε m k : ℝ}

/-- The windows of radius `δ` around the passages are in order and lie over the flat strands. -/
structure IsFrame (p : Fin 6 → ℝ) (δ m k : ℝ) : Prop where
  /-- The change of the parameter is invertible. -/
  abs_lt_one : |k| < 1
  /-- The windows are in order. -/
  gap : ∀ j j', j < j' → p j + 2 * δ < p j'
  /-- They lie over the flat strands. -/
  window : ∀ j t, |t - p j| < δ → m + squeeze k (-(π / 2)) < t ∧ t < m + squeeze k (π / 2)

/-- The arc of the flat strands can cover all six passages. -/
theorem exists_frame (hT : IsDrawnTrefoil M Dg p) (hG : IsParallelGrid (Dg 0) z η δ) :
    ∃ m k, IsFrame p δ m k := by
  have hδ := hG.δ_pos
  have hgap : ∀ j j', j < j' → p j + 3 * δ ≤ p j' := fun j j' h => by
    have := hG.separated _ _ _ _ (hT.double j) (hT.double j') (hT.strictMono h).ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hT.strictMono h))] at this
    linarith
  have hwrap : p 5 + 3 * δ ≤ p 0 + 2 * π := by
    have h0 : IsDoubleParam (Dg 0) (p 0 + 2 * π) (p (0 + 3)) := by
      simpa using (hT.double 0).sub_zsmul (Dg.periodic 0) (-1) 0
    have := hG.separated _ _ _ _ (hT.double 5) h0 hT.lt_period.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hT.lt_period)] at this
    linarith
  have h05 := hgap 0 5 (by decide)
  obtain ⟨k, hk, hk1, hk2⟩ := exists_squeeze (H := (p 5 - p 0) / 2 + 5 * δ / 4)
    (by linarith) (by linarith)
  refine ⟨(p 0 + p 5) / 2, k, hk, fun j j' h => by linarith [hgap j j' h], fun j t ht => ?_⟩
  rw [hk1, hk2]
  have h0 : p 0 ≤ p j := hT.strictMono.monotone (Fin.zero_le j)
  have h5 : p j ≤ p 5 := hT.strictMono.monotone (Fin.le_last j)
  rw [abs_lt] at ht
  constructor <;> linarith

/-- Over a window lies a flat strand. -/
theorem IsFrame.exists_eq (h : IsFrame p δ m k) {j : Fin 6} {t : ℝ} (ht : |t - p j| < δ) :
    ∃ θ, |θ| < π / 2 ∧ m + squeeze k θ = t := by
  obtain ⟨h1, h2⟩ := h.window j t ht
  have hc : Continuous (squeeze k) :=
    continuous_iff_continuousAt.2 fun θ => (hasDerivAt_squeeze h.abs_lt_one θ).continuousAt
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Ioo (show -(π / 2) ≤ π / 2 by linarith [pi_pos])
    (hc.continuousOn) (show t - m ∈ Ioo (squeeze k (-(π / 2))) (squeeze k (π / 2)) from
      ⟨by linarith, by linarith⟩)
  exact ⟨θ, abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩, by linarith⟩

/-- Only the flat strands reach a window, and without a turn of the circle. -/
theorem IsFrame.of_window (h : IsFrame p δ m k) {j : Fin 6} {i : ℤ} {s : ℝ}
    (hs : |position m k s - (p j + i * (2 * π))| < δ) : i = 0 ∧ |swing s| < π / 2 := by
  have hwin := h.window j (position m k s - i * (2 * π))
    (by rwa [show position m k s - i * (2 * π) - p j =
      position m k s - (p j + i * (2 * π)) by ring])
  have he : position m k s - i * (2 * π) = m + squeeze k (swing s + (-i : ℤ) * (2 * π)) := by
    rw [squeeze_add_int_mul, position]
    push_cast
    ring
  rw [he, add_lt_add_iff_left, add_lt_add_iff_left,
    (strictMono_squeeze h.abs_lt_one).lt_iff_lt,
    (strictMono_squeeze h.abs_lt_one).lt_iff_lt] at hwin
  push_cast at hwin
  have hb := abs_le.1 (abs_swing_le s)
  have hi : i = 0 := by
    have h1 : (i : ℝ) < 1 := by nlinarith [pi_pos, hwin.1]
    have h2 : (-1 : ℝ) < i := by nlinarith [pi_pos, hwin.2]
    have h1' : i < 1 := by exact_mod_cast h1
    have h2' : -1 < i := by exact_mod_cast h2
    omega
  subst hi
  push_cast at hwin
  exact ⟨rfl, abs_lt.2 ⟨by linarith [hwin.1], by linarith [hwin.2]⟩⟩

/-- The place of a meeting along a strand over the trefoil, in the direction of the trefoil. -/
def rank (j : Fin 6) (b : Fin 2) : ℕ := 2 * j.val + (b.val + j.val) % 2

/-- `F j a b` is the parameter at which the strand `a` at the passage `j` meets the strand `b` at
the passage `j + 3`, and the double, drawn at the scale `ε` over the plane curve `γ`, has only
these meetings and those of the pattern. -/
structure IsMeetings (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (p : Fin 6 → ℝ) (ε δ m k : ℝ)
    (F : Fin 6 → Fin 2 → Fin 2 → ℝ) : Prop where
  /-- The parameters lie on the strands. -/
  on_arm : ∀ j a b, |swing (F j a b)| < π / 2 ∧ 1 / 2 < armSign a * cos (F j a b) ∧
    F j a b = armParam a (swing (F j a b))
  /-- They lie over the windows. -/
  mem_window : ∀ j a b, |position m k (F j a b) - p j| < δ
  /-- They are meetings. -/
  apply_eq : ∀ j a b, planeCurve γ ε m k (F j a b) = planeCurve γ ε m k (F (j + 3) b a)
  /-- There are no others. -/
  exists_eq : ∀ s t, planeCurve γ ε m k s = planeCurve γ ε m k t →
    (¬ ∃ i : ℤ, s - t = i * (2 * π)) →
    (∃ q ∈ overPairs, (∃ i : ℤ, s - q.1 = i * (2 * π)) ∧ (∃ i : ℤ, t - q.2 = i * (2 * π)) ∨
      (∃ i : ℤ, s - q.2 = i * (2 * π)) ∧ ∃ i : ℤ, t - q.1 = i * (2 * π)) ∨
    ∃ j a b, (∃ i : ℤ, s - F j a b = i * (2 * π)) ∧ ∃ i : ℤ, t - F (j + 3) b a = i * (2 * π)
  /-- Their order along the strands. -/
  lt : ∀ a j b j' b', rank j b < rank j' b' → swing (F j a b) < swing (F j' a b')

/-- **The meetings of the drawn double.** -/
theorem exists_meetings (hT : IsDrawnTrefoil M Dg p) (hG : IsParallelGrid (Dg 0) z η δ)
    (hF : IsFrame p δ m k) (hε : 0 < ε) (hεη : ε ≤ η) :
    ∃ F, IsMeetings (Dg 0) p ε δ m k F := by
  have hlev : ∀ a, |ε * armLevel a| ≤ η := fun a => by
    refine le_trans ?_ hεη
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (by fin_cases a <;> norm_num [armLevel, abs_of_pos])
  choose X hX hXu using fun j a b =>
    hG.existsUnique _ _ (hT.double j) _ _ (hlev a) (hlev b)
  choose θ hθ hθX using fun j a b => hF.exists_eq (hX j a b).1
  refine ⟨fun j a b => armParam a (θ j a b), ?_⟩
  have harm : ∀ j a b, swing (armParam a (θ j a b)) = θ j a b ∧
      level (armParam a (θ j a b)) = armLevel a ∧
        position m k (armParam a (θ j a b)) = (X j a b).1 := fun j a b => by
    obtain ⟨h1, h2⟩ := armParam_spec a (hθ j a b)
    refine ⟨h1, (values_arm a (by rw [h1]; exact hθ j a b) h2).1, ?_⟩
    rw [position, h1, hθX]
  have h33 : ∀ i : Fin 6, i + 3 + 3 = i := by decide
  have hodd : ∀ i : Fin 6, ¬ i.val % 2 = 0 → (i + 3).val % 2 = 0 := by decide
  have hswap : ∀ j a b, X (j + 3) b a = ((X j a b).2, (X j a b).1) := fun j a b => by
    refine (hXu (j + 3) b a _ ?_).symm
    rw [h33]
    exact ⟨(hX j a b).2.1, (hX j a b).1, (hX j a b).2.2.symm⟩
  have hcurve : ∀ j a b, planeCurve (Dg 0) ε m k (armParam a (θ j a b)) =
      parallel (Dg 0) (ε * armLevel a) (X j a b).1 := fun j a b => by
    rw [planeCurve, (harm j a b).2.1, (harm j a b).2.2]
  have hmono := strictMono_squeeze hF.abs_lt_one
  have hlt : ∀ j a b j' a' b', (X j a b).1 < (X j' a' b').1 → θ j a b < θ j' a' b' :=
    fun j a b j' a' b' h => by
      rw [← hθX, ← hθX, add_lt_add_iff_left] at h
      exact hmono.lt_iff_lt.1 h
  refine ⟨fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun s t he hne => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := armParam_spec a (hθ j a b)
    exact ⟨by rw [h1]; exact hθ j a b, h2, by rw [h1]⟩
  · rw [(harm j a b).2.2]
    exact (hX j a b).1
  · rw [hcurve, hcurve, hswap]
    exact (hX j a b).2.2
  · have hbound : ∀ x, |ε * level x| ≤ η := fun x => by
      rw [abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right hε.le (abs_level_le x)).trans hεη
    rcases hG.complete _ _ _ _ (hbound s) (hbound t) he with ⟨hl, n, hn⟩ | ⟨a, b, hab, hsa, htb⟩
    · refine Or.inl (exists_mem_overPairs (n := n) ?_ (mul_left_cancel₀ hε.ne' hl) hne)
      have : squeeze k (swing s) = squeeze k (swing t + n * (2 * π)) := by
        rw [squeeze_add_int_mul]
        simp only [position] at hn
        linarith
      linarith [hmono.injective this]
    · refine Or.inr ?_
      obtain ⟨j, ⟨-, i, hi⟩, -, i', hi'⟩ := hT.exists_eq a b hab
      rw [show a = p j + i * (2 * π) by linarith] at hsa
      rw [show b = p (j + 3) + i' * (2 * π) by linarith] at htb
      obtain ⟨rfl, hs⟩ := hF.of_window hsa
      obtain ⟨rfl, ht⟩ := hF.of_window htb
      simp only [Int.cast_zero, zero_mul, add_zero] at hsa htb
      have hlevel : ∀ x c (l : ℤ), |swing x| < π / 2 → x - armParam c (swing x) = l * (2 * π) →
          level x = armLevel c := fun x c l hx hl => by
        refine (values_arm c hx ?_).1
        rw [show x = armParam c (swing x) + l * (2 * π) by linarith, cos_add_int_mul_two_pi]
        exact (armParam_spec c hx).2
      obtain ⟨c, l, hl⟩ := exists_armParam hs
      obtain ⟨c', l', hl'⟩ := exists_armParam ht
      have hq := hXu j c c' (position m k s, position m k t)
        ⟨hsa, htb, by rw [← hlevel s c l hs hl, ← hlevel t c' l' ht hl']; exact he⟩
      have e1 : swing s = θ j c c' := hmono.injective (by
        have := (hθX j c c').trans (congrArg Prod.fst hq).symm
        simp only [position] at this
        linarith)
      have e2 : swing t = θ (j + 3) c' c := hmono.injective (by
        have := hθX (j + 3) c' c
        rw [hswap, ← hq] at this
        simp only [position] at this
        linarith)
      exact ⟨j, c, c', ⟨l, by simpa [e1] using hl⟩, l', by simpa [e2] using hl'⟩
  · intro a j b j' b' hr
    simp only [(harm _ a _).1]
    refine hlt _ _ _ _ _ _ ?_
    simp only [rank] at hr
    rcases lt_trichotomy j j' with h | rfl | h
    · have := hF.gap j j' h
      linarith [(abs_lt.1 (hX j a b).1).2, (abs_lt.1 (hX j' a b').1).1]
    · have hm := hG.monotone _ _ (hT.double j) (ε * armLevel a) (ε * armLevel 1) (ε * armLevel 0)
        (X j a 1).1 (X j a 1).2 (X j a 0).1 (X j a 0).2 (hlev a) (hlev 1) (hlev 0) (hX j a 1).1
        (hX j a 1).2.1 (hX j a 0).1 (hX j a 0).2.1 (hX j a 1).2.2 (hX j a 0).2.2
        (mul_lt_mul_of_pos_left (by norm_num [armLevel]) hε)
      by_cases hj : j.val % 2 = 0
      · obtain ⟨rfl, rfl⟩ : b = 0 ∧ b' = 1 := by omega
        have := hT.planeDet_pos j hj
        nlinarith
      · obtain ⟨rfl, rfl⟩ : b = 1 ∧ b' = 0 := by omega
        have h3 := hodd j hj
        have := hT.planeDet_pos (j + 3) h3
        rw [h33] at this
        have hflip : planeDet (deriv (Dg 0) (p j)) (deriv (Dg 0) (p (j + 3))) =
            -planeDet (deriv (Dg 0) (p (j + 3))) (deriv (Dg 0) (p j)) := by
          simp only [planeDet]; ring
        rw [hflip] at hm
        nlinarith
    · have : j'.val < j.val := h
      omega

/-! ### The parameters in their order -/

/-- The thirty-two parameters of passages in their order along the double. -/
def params (F : Fin 6 → Fin 2 → Fin 2 → ℝ) : Fin 32 → ℝ :=
  ![-claspArg, -twistArg, F 0 0 0, F 0 0 1, F 1 0 1, F 1 0 0, F 2 0 0, F 2 0 1, F 3 0 1, F 3 0 0,
    F 4 0 0, F 4 0 1, F 5 0 1, F 5 0 0, twistArg, claspArg, π - claspArg, π - twistArg, F 5 1 0,
    F 5 1 1, F 4 1 1, F 4 1 0, F 3 1 0, F 3 1 1, F 2 1 1, F 2 1 0, F 1 1 0, F 1 1 1, F 0 1 1,
    F 0 1 0, π + twistArg, π + claspArg]

/-- The parameter of a passage over the trefoil. -/
theorem params_passageIndex (F : Fin 6 → Fin 2 → Fin 2 → ℝ) (j : Fin 6) (a b : Fin 2) :
    params F (passageIndex j a b) = F j a b := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

/-- The parameters of the four self-meetings of the pattern are those of four passages and their
partners. -/
theorem overPairs_eq_map (F : Fin 6 → Fin 2 → Fin 2 → ℝ) :
    overPairs = ([1, 17, 0, 16] : List (Fin 32)).map
      fun i => (params F i, params F (partner i)) := by
  rfl

/-- **The parameters increase** and lie within one period. -/
theorem IsMeetings.strictMono_params {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {F : Fin 6 → Fin 2 → Fin 2 → ℝ} (hF : IsMeetings γ p ε δ m k F) :
    StrictMono (params F) ∧ ∀ i i', params F i - params F i' < 2 * π := by
  obtain ⟨-, -, -, -, -, hT0, hTA, hA⟩ := twistArg_claspArg
  obtain ⟨u, hu⟩ : ∃ u : Fin 6 → Fin 2 → Fin 2 → ℝ,
      ∀ j a b, u j a b = arcsin (swing (F j a b) / (101 * π / 100)) := ⟨_, fun _ _ _ => rfl⟩
  have hc : 0 < 101 * π / 100 := by positivity
  have hmem : ∀ j a b, |swing (F j a b) / (101 * π / 100)| < 65 / 101 := fun j a b => by
    rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    linarith [(hF.on_arm j a b).1, pi_pos]
  have hb : ∀ j a b, -twistArg < u j a b ∧ u j a b < twistArg := fun j a b => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hmem j a b)
    rw [hu, twistArg, ← arcsin_neg]
    exact ⟨arcsin_lt_arcsin (by norm_num) h1 (by linarith),
      arcsin_lt_arcsin (by linarith) h2 (by norm_num)⟩
  have h0 : ∀ j b, F j 0 b = u j 0 b := fun j b => by rw [hu]; exact (hF.on_arm j 0 b).2.2
  have h1 : ∀ j b, F j 1 b = π - u j 1 b := fun j b => by rw [hu]; exact (hF.on_arm j 1 b).2.2
  have hlt : ∀ a j b j' b', rank j b < rank j' b' → u j a b < u j' a b' :=
    fun a j b j' b' h => by
      obtain ⟨l1, l2⟩ := abs_lt.1 (hmem j a b)
      obtain ⟨r1, r2⟩ := abs_lt.1 (hmem j' a b')
      rw [hu, hu]
      exact arcsin_lt_arcsin (by linarith) (div_lt_div_of_pos_right (hF.lt a j b j' b' h) hc)
        (by linarith)
  have hmono : StrictMono (params F) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [params, h0, h1] <;>
      first
      | exact hlt _ _ _ _ _ (by decide)
      | linarith [pi_pos, hb 0 0 0, hb 5 0 0, hb 5 1 0, hb 0 1 0]
  refine ⟨hmono, fun i i' => ?_⟩
  have hi : params F i ≤ π + claspArg := hmono.monotone (Fin.le_last i)
  have hi' : -claspArg ≤ params F i' := hmono.monotone (Fin.zero_le i')
  linarith

end Knot.TrefoilDouble

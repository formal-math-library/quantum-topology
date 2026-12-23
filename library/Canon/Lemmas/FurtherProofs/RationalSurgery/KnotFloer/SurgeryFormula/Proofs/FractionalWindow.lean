/-
The window of classes of the twisted curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalLarge
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProfiles

/-!
# The window of classes of the second curve of the twisted triangle

The strands `[0, q m)` of the curve of slope `(n + q m) / q` take every level of a lower circle in
the period left of the longitude in the descent, and those within `|n|` of its end may take it
again where the turns of `n` are made.  So the strands at least `|n|` from both ends form a window
of classes, whatever the sign of `n`.

## Main results

* `KnotFloer.SurgeryFormula.IsSlotGap.level_ne_slot`: levels are off slots and their half turns.
* `KnotFloer.SurgeryFormula.isClassWindow_twistLevel`: the window.
-/

open Set Real Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open scoped Real Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {F : WindingFrame S (t + 1)} {σ : ℝ × ℝ → ℝ} {q : ℕ} {ε b η : ℝ}

variable (hgap : IsSlotGap T φ F σ η) (hq : 0 < q) (hε : 0 < ε) (hb : |b - F.s₀| + ε * q < η)

include hgap hq hε hb

/-- A level of a lower circle is no slot moved by half turns. -/
theorem IsSlotGap.level_ne_slot {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) (j k : ℤ) :
    x ≠ b + slotLevel q ε j + k * π := by
  intro e
  obtain ⟨h1, h2⟩ := slotLevel_mem hq hε j
  have := hgap.level i x hx (2 * (j / q) + k)
  rw [e, le_abs] at this
  push_cast at this
  have h3 := abs_le.1 (le_refl |b - F.s₀|)
  rcases this with h | h <;> linarith

/-- A slot is above a level of the period left of the longitude exactly from the index zero on. -/
theorem IsSlotGap.lt_slot_iff {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i)
    (hxI : x ∈ Ico (F.s₀ - 2 * π) F.s₀) (j : ℤ) : x < b + slotLevel q ε j ↔ 0 ≤ j := by
  obtain ⟨h1, h2⟩ := slotLevel_mem hq hε j
  have hb' := abs_le.1 (le_refl |b - F.s₀|)
  have h0 := hgap.level i x hx 0
  have h2' := hgap.level i x hx (-2)
  push_cast at h0 h2'
  rw [abs_of_nonpos (by linarith [hxI.2])] at h0
  rw [abs_of_nonneg (by linarith [hxI.1])] at h2'
  have hεq : 0 ≤ ε * q := mul_nonneg hε.le (Nat.cast_nonneg q)
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  rcases le_or_gt 0 j with h | h
  · have : (0 : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast Int.ediv_nonneg h hqz.le
    refine iff_of_true ?_ h
    nlinarith [Real.pi_pos]
  · have : ((j / q : ℤ) : ℝ) ≤ -1 := by
      exact_mod_cast Int.le_sub_one_of_lt (Int.ediv_neg_of_neg_of_pos h hqz)
    refine iff_of_false (fun hlt => ?_) (not_le.2 h)
    nlinarith [Real.pi_pos]

variable {n : ℤ} {m a : ℕ}

/-- **The window of classes of the second curve.** -/
theorem isClassWindow_twistLevel (ha : a < m) :
    IsClassWindow F (n + q * m) (twistLevel q n m a ε b) (max 0 (-n)) (q * m + min 0 n) := by
  have key : ∀ i x, x ∈ F.level F.μ i → x ∈ Ico (F.s₀ - 2 * π) F.s₀ → ∀ j : ℤ,
      (b + slotLevel q ε j - x ∈ Ioo 0 ((m : ℝ) * (2 * π)) ↔ 0 ≤ j ∧ j < q * m) := by
    intro i x hx hxI j
    have e1 := hgap.lt_slot_iff hq hε hb hx hxI j
    have e2 := hgap.lt_slot_iff hq hε hb hx hxI (j + (-(m : ℤ)) * q)
    have e3 := hgap.level_ne_slot hq hε hb hx (j + (-(m : ℤ)) * q) 0
    rw [slotLevel_add_mul hq] at e2 e3
    push_cast at e2 e3
    rw [mem_Ioo, sub_pos, e1]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! hge
      have : (0 : ℤ) ≤ j + (-(m : ℤ)) * q := by linarith
      linarith [e2.2 this]
    · by_contra! hge
      rcases hge.eq_or_lt with h' | h'
      · exact e3 (by linarith)
      · have := e2.1 (by linarith)
        linarith
  have hturn : ∀ i x, x ∈ F.level F.μ i → x ∈ Ico (F.s₀ - 2 * π) F.s₀ → ∀ (j : ℤ) (θ : ℝ),
      b + turnLevel q n ε (j - m * q) θ = x →
        (q * m ≤ j ∧ j < q * m + n) ∨ (q * m + n ≤ j ∧ j < q * m) := by
    intro i x hx hxI j θ he
    have hmem := turnLevel_mem_uIcc (q := q) (n := n) (ε := ε) (j := j - m * q) (θ := θ)
    rw [show turnLevel q n ε (j - m * q) θ = x - b by linarith, mem_uIcc] at hmem
    have hs : ∀ k : ℤ, x - b ≠ slotLevel q ε k := fun k h =>
      hgap.level_ne_slot hq hε hb hx k 0 (by push_cast; linarith)
    have hup : ∀ k : ℤ, x - b ≤ slotLevel q ε k → 0 ≤ k := fun k h =>
      (hgap.lt_slot_iff hq hε hb hx hxI k).1 (by linarith [h.lt_of_ne (hs k)])
    have hdown : ∀ k : ℤ, slotLevel q ε k ≤ x - b → k < 0 := fun k h => not_le.1 fun hk => by
      linarith [(hgap.lt_slot_iff hq hε hb hx hxI k).2 hk]
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hdown _ h1
      have := hup _ h2
      exact Or.inr ⟨by linarith, by linarith⟩
    · have := hdown _ h1
      have := hup _ h2
      exact Or.inl ⟨by linarith, by linarith⟩
  constructor
  · intro i x hx hxI j hj
    obtain ⟨hj1, hj2⟩ := hj
    have h0 : 0 ≤ j := (le_max_left _ _).trans hj1
    have h1 : j < q * m := hj2.trans_le (by linarith [min_le_left 0 n])
    obtain ⟨θ, ⟨hθ, he⟩, hu⟩ := existsUnique_twistDescent ha ((key i x hx hxI j).2 ⟨h0, h1⟩)
      (fun e => hgap.level_ne_slot hq hε hb hx j (-(2 * a + 1)) (by push_cast; linarith))
    have hiff := fun u => twistLevel_eq_iff (n := n) (m := m) (a := a) (j := j) (θ := u)
      (fun k l => hgap.level_ne_slot hq hε hb hx k l) hq
    refine ⟨θ, ⟨(abs_lt.2 hθ).trans (by norm_num), (hiff θ).2 (Or.inl ⟨hθ, he⟩)⟩,
      fun u hu' => ?_⟩
    rcases (hiff u).1 hu'.2 with h | ⟨-, h⟩
    · exact hu u h
    · exfalso
      rcases hturn i x hx hxI j u h with h' | h'
      · linarith
      · linarith [min_le_right 0 n]
  · intro i x hx hxI j θ _ he c hc hdvd
    obtain ⟨hc1, hc2⟩ := hc
    rw [max_le_iff] at hc1
    have hmin1 := min_le_left 0 n
    have hmin2 := min_le_right 0 n
    have hrange : (0 ≤ j ∧ j < q * m) ∨ (q * m ≤ j ∧ j < q * m + n) ∨
        (q * m + n ≤ j ∧ j < q * m) := by
      rcases (twistLevel_eq_iff (fun k l => hgap.level_ne_slot hq hε hb hx k l) hq).1 he with
        ⟨h1, h2⟩ | ⟨-, h2⟩
      · refine Or.inl ((key i x hx hxI j).1 ?_)
        have hmono := monotone_twistDescent (m := m) ha
        have e := twistDescent_of_le (m := m) (a := a) (le_refl (-(1 / 2) : ℝ))
        have e' := twistDescent_of_ge (m := m) (a := a) (le_refl (1 / 2 : ℝ))
        have l1 := hmono h1.1.le
        have l2 := hmono h1.2.le
        rw [e, h2] at l1
        rw [e', h2] at l2
        refine ⟨l1.lt_of_ne fun h => hgap.level_ne_slot hq hε hb hx j 0 (by push_cast; linarith),
          l2.lt_of_ne fun h => ?_⟩
        exact hgap.level_ne_slot hq hε hb hx j (-(2 * m)) (by push_cast; linarith)
      · exact Or.inr (hturn i x hx hxI j θ h2)
    have hlt : |j - c| < n + q * m := abs_lt.2 (by constructor <;> omega)
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hlt)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

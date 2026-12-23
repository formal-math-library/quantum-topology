/-
The value of a growing finger.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthPieces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.GrowthRest

/-!
# The value of a growing finger

A thin finger grows from disc to disc along the core of a component.  So the value of its growth,
from the round circle until its ends are close to each other, keeps what lies off the core.

## Main results

* `FoamCat.KirbyColour.exists_keeps_growth`.
-/

open scoped Manifold ContDiff Topology
open Canon (roundDisc)
open Diagram Set Filter
open FoamCat (planeProj)
open KhRTwo (IsKeptOver)
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}
  {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {T : Knot.Tube L} {ε : ℝ} (hT : T.IsRibbon ε)
  {i : Fin n}
include hD hT

/-- **A short piece of a narrow ribbon** lies over a small disc. -/
theorem exists_mem_roundDisc (i : Fin n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ θ₁ θ x : ℝ, |θ - θ₁| ≤ η → |Real.arctan x| ≤ η →
      planeProj (T i (θ, (x : ℂ))) ∈ roundDisc (planeProj (L i θ₁)) ρ := by
  let F (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := parallel (D i) (-(ε * p.1)) p.2
  have hF : Continuous F := (contDiff_parallel (D.contDiff i)).continuous.comp
    (f := fun p : ℝ × ℝ => (-(ε * p.1), p.2)) (by fun_prop)
  have hTF (θ x : ℝ) : vertProj (T i (θ, (x : ℂ))) = F (Real.arctan x, θ) :=
    hT.vertProj_apply hD i θ x
  have hLF (θ : ℝ) : vertProj (L i θ) = F (0, θ) := by simp [F, parallel, hD.1]
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ θ₁ ∈ Icc 0 (2 * Real.pi),
      (F (p.1, θ₁ + p.2) 0 - F (0, θ₁) 0) ^ 2 +
        (F (p.1, θ₁ + p.2) 1 - F (0, θ₁) 1) ^ 2 < ρ ^ 2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ₁ _ => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ => (F (z.1.1, z.2 + z.1.2) 0 - F (0, z.2) 0) ^ 2 +
        (F (z.1.1, z.2 + z.1.2) 1 - F (0, z.2) 1) ^ 2 := by fun_prop
    refine hc.continuousAt.eventually_lt_const ?_
    simpa using pow_pos hρ 2
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨η / 2, half_pos hη, fun θ₁ θ x hθ hx => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, θ₁ - k • (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) :=
    ⟨toIcoDiv Real.two_pi_pos 0 θ₁, by
      simpa using Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos 0 θ₁)⟩
  have h2 := hball (Real.arctan x, θ - θ₁) (by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨by linarith, by linarith⟩) _ hk
  have h3 : F (Real.arctan x, θ₁ - k • (2 * Real.pi) + (θ - θ₁)) = vertProj (T i (θ, (x : ℂ))) := by
    rw [show θ₁ - k • (2 * Real.pi) + (θ - θ₁) = θ - k • (2 * Real.pi) by ring, ← hTF,
      (show Function.Periodic (fun u => T i (u, (x : ℂ))) (2 * Real.pi) from
        fun u => T.periodic i u x).sub_zsmul_eq k]
  have h4 : F (0, θ₁ - k • (2 * Real.pi)) = vertProj (L i θ₁) := by
    rw [← hLF, (L.periodic i).sub_zsmul_eq k]
  simp only [h3, h4] at h2
  exact h2.le

variable {ε₀ δ₀ : ℝ} (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ₀) (hε : 2 * ε ≤ ε₀)
  {y : Parallel m → ℝ} (hy : ArePlaces y)
include hg hε

/-- **The growth from disc to disc.**  The angles `b` of the end of the finger are clear and close
to each other. -/
theorem IsThin.keeps_growth {r : ℝ} (h : IsThin ε r i y) {θ₀ κ η ρ : ℝ} {S : Set (ℝ × ℝ)}
    (hκ : r ≤ κ) (hκ' : 3 * (2 * ε * r) ≤ κ) (hρ : 0 < ρ)
    (hη : ∀ θ₁ θ x : ℝ, |θ - θ₁| ≤ η → |Real.arctan x| ≤ η →
      planeProj (T i (θ, (x : ℂ))) ∈ roundDisc (planeProj (L i θ₁)) (ρ / 2))
    (hS : ∀ θ, Disjoint (roundDisc (planeProj (L i θ)) ρ) S) (hr : r ≤ η)
    (h0 : IsClear T i y κ θ₀) {b : ℕ → ℝ} (hb₀ : 4 * (2 * ε * r) ≤ b 0)
    (hb₀' : b 0 + 2 * ε * r ≤ η) (hb : Monotone b) (hb' : ∀ k, b (k + 1) - b k + 2 * ε * r ≤ η)
    {k : ℕ} (hk : ∀ l < k, IsClear T i y κ (θ₀ + b l))
    (hbk : b k ≤ 2 * Real.pi - 2 * (2 * ε * r)) {t : ℝ} (ht : t ∈ Icc (2 / 3 : ℝ) 1)
    (hend : fingerEnd (2 * ε * r) t = b k) :
    h.Keeps hy T θ₀ S (1 / 3) t ∧ h.Keeps hy T θ₀ S t (1 / 3) := by
  have hδ := h.length_pos
  have ht₂ : t < 2 := by linarith [ht.2]
  have hlo : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) t := ⟨le_rfl, by linarith [ht.1]⟩
  have hhi : t ∈ Icc (1 / 3 : ℝ) t := ⟨hlo.2, le_rfl⟩
  induction k generalizing t with
  | zero =>
    have key : ∀ s ≤ t, ∀ θ, (∀ k : ℤ, η < |θ - θ₀ - k * (2 * Real.pi)|) →
        fingerHeight ε r θ₀ (s, θ) < 0 := fun s hs θ hθ =>
      growth_neg hδ h.short h.width_pos h.pos (by nlinarith [mul_pos h.width_pos h.pos])
        fun k => lt_of_le_of_lt (by linarith [monotone_fingerEnd h.short hs]) (hθ k)
    have main : ∀ a ∈ Icc (1 / 3) t, ∀ b ∈ Icc (1 / 3) t, h.Keeps hy T θ₀ S a b :=
      fun a ha b hb X Y E hE => (h.keeps_of_still hy T (by norm_num) ht₂ (hend ▸ hbk) ha hb
        (half_pos hρ).le (half_lt_self hρ) (fun θ x hθ hx => hη θ₀ θ x hθ (hx.trans hr))
        (fun s hs θ hθ => .inr ⟨key s hs.2 θ hθ, key _ hlo.2 θ hθ⟩) hE).mono
          (hS θ₀).subset_compl_left
    exact ⟨main _ hlo _ hhi, main _ hhi _ hlo⟩
  | succ k ih =>
    have hb₁ := hb (Nat.zero_le k)
    have hb₂ := hb (Nat.le_succ k)
    obtain ⟨t', ⟨h1, h2⟩, e⟩ := intermediate_value_Icc ht.1
      (contDiff_fingerEnd (2 * ε * r)).continuous.continuousOn
      (show b k ∈ Icc (fingerEnd (2 * ε * r) (2 / 3)) (fingerEnd (2 * ε * r) t) from
        ⟨by rw [fingerEnd_of_le (by norm_num)]; exact hb₀.trans hb₁, by rwa [hend]⟩)
    have hbk' : fingerEnd (2 * ε * r) t' ≤ 2 * Real.pi - 2 * (2 * ε * r) := by linarith
    obtain ⟨Z, hZ⟩ := h.exists_drawnLink hD hg hT hε hy hκ hκ' h0 (t := t') (by linarith)
      (h2.trans_lt ht₂) hbk' (.inr ⟨by linarith, e ▸ hk k k.lt_succ_self⟩)
    obtain ⟨h3, h4⟩ := ih (fun l hl => hk l (hl.trans k.lt_succ_self)) (by linarith)
      ⟨h1, h2.trans ht.2⟩ e (h2.trans_lt ht₂) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    have main : ∀ a ∈ Icc t' t, ∀ b ∈ Icc t' t, h.Keeps hy T θ₀ S a b :=
      fun a ha b hb X Y E hE => (h.keeps_of_still hy T (by linarith) ht₂ (hend ▸ hbk) ha hb
        (half_pos hρ).le (half_lt_self hρ)
        (fun θ x hθ hx => hη (θ₀ + fingerEnd (2 * ε * r) t') θ x hθ (hx.trans hr))
        (fun s hs θ hθ => .inl (growth_eq_of_forall hδ h.short (by linarith) hs.1 (η := η)
          (by linarith [monotone_fingerEnd h.short hs.2, hb' k])
          fun l => by rw [sub_sub θ]; exact hθ l)) hE).mono (hS _).subset_compl_left
    have ht' : t' ∈ Icc (1 / 3 : ℝ) t := ⟨by linarith, h2⟩
    exact ⟨Keeps.trans h hy T (by norm_num) ht₂ (hend ▸ hbk) hlo ht' hhi h3
        (main _ ⟨le_rfl, h2⟩ _ ⟨h2, le_rfl⟩) hZ,
      Keeps.trans h hy T (by norm_num) ht₂ (hend ▸ hbk) hhi ht' hlo
        (main _ ⟨h2, le_rfl⟩ _ ⟨le_rfl, h2⟩) h4 hZ⟩

/-- **The growth of a thin finger keeps what lies off the core**: from the round circle until the
gap between its ends has a small width `β`, and back. -/
theorem exists_keeps_growth (hy0 : ∀ l, y ⟨i, l⟩ ≠ 0) {θ₀ : ℝ} (h₀ : IsFreeAngle T i y θ₀)
    {S : Set (ℝ × ℝ)} {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ θ, Disjoint (roundDisc (planeProj (L i θ)) ρ) S) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ β ∈ Ioo 0 β₀, ∀ᶠ r in 𝓝[>] 0, ∃ (h : IsThin ε r i y) (t : ℝ) (V W : DrawnLink),
      4 * (2 * ε * r) ≤ β ∧ t ∈ Icc (2 / 3 : ℝ) 1 ∧
        fingerEnd (2 * ε * r) t = 2 * Real.pi - β ∧
        (h.family hy T θ₀).IsLevelLink (0, 1 / 3) ⟨_, V.link⟩ ∧
        (h.family hy T θ₀).IsLevelLink (0, t) ⟨_, W.link⟩ ∧
        h.Keeps hy T θ₀ S (1 / 3) t ∧ h.Keeps hy T θ₀ S t (1 / 3) := by
  obtain ⟨η, hη, hdisc⟩ := exists_mem_roundDisc hD hT i (half_pos hρ)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / min (η / 2) β₀)
  have hm := lt_min (half_pos hη) hβ₀
  have hM0 : 0 < (M : ℝ) := (div_pos Real.two_pi_pos hm).trans hM
  set s := 2 * Real.pi / M with hs
  have hs0 : 0 < s := div_pos Real.two_pi_pos hM0
  have hsm : s < min (η / 2) β₀ := by
    rw [div_lt_iff₀ hm] at hM
    rwa [hs, div_lt_iff₀' hM0]
  obtain ⟨hs1, hs2⟩ := lt_min_iff.1 hsm
  have hsM : M * s = 2 * Real.pi := mul_div_cancel₀ _ hM0.ne'
  -- the places of the end
  choose φ hφ hφ' using fun k : ℕ => exists_isFreeAngle hD hg hT hε hy0
    (show θ₀ + (k * s + s / 4) < θ₀ + (k * s + s / 2) by linarith)
  choose κ hκ hκ' using fun k : ℕ => (hφ' k).exists_isClear hD hg hT hε
  obtain ⟨κ₀, hκ₀, hκ₀'⟩ := h₀.exists_isClear hD hg hT hε
  set b : ℕ → ℝ := fun k => φ k - θ₀ with hb
  have hb1 : ∀ k : ℕ, b k ∈ Ioo (k * s + s / 4) (k * s + s / 2) := fun k =>
    ⟨by linarith [(hφ k).1], by linarith [(hφ k).2]⟩
  have hb2 : ∀ k : ℕ, b (k + 1) ∈ Ioo (k * s + 5 * s / 4) (k * s + 3 * s / 2) := fun k => by
    have := hb1 (k + 1)
    push_cast at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at hM0)
  push_cast at hsM
  have hbN := hb1 N
  refine ⟨2 * Real.pi - b N, ⟨by linarith [hbN.2], by linarith [hbN.1]⟩, ?_⟩
  have small : ∀ c {d : ℝ}, 0 < d → ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r < d := fun c d hd =>
    (((by fun_prop : Continuous fun r : ℝ => c * r).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hd
  filter_upwards [eventually_isThin hT.1 hy0, small 1 hη,
    small (2 * ε) (show 0 < s / 16 by linarith), small (1 + 3 * (2 * ε)) hκ₀,
    (eventually_all_finset (Finset.range (N + 1))).2 fun k _ =>
      small (1 + 3 * (2 * ε)) (hκ k)] with r h h1 h2 h3 h4
  have hδ := h.length_pos
  have hr := h.pos
  have hclear : ∀ l < N + 1, IsClear T i y ((1 + 3 * (2 * ε)) * r) (θ₀ + b l) := fun l hl => by
    rw [hb, add_sub_cancel]
    exact (hκ' l).mono (h4 l (Finset.mem_range.2 hl)).le
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    (contDiff_fingerEnd (2 * ε * r)).continuous.continuousOn
    (show b N ∈ Icc (fingerEnd (2 * ε * r) (2 / 3)) (fingerEnd (2 * ε * r) 1) by
      rw [fingerEnd_of_le (by norm_num), fingerEnd_of_ge (by norm_num)]
      have : 0 ≤ N * s := by positivity
      exact ⟨by linarith [hbN.1], by linarith [hbN.2]⟩)
  have hend : fingerEnd (2 * ε * r) t ≤ 2 * Real.pi - 2 * (2 * ε * r) := by linarith [hbN.2]
  have hκ1 : r ≤ (1 + 3 * (2 * ε)) * r := by nlinarith
  have hκ2 : 3 * (2 * ε * r) ≤ (1 + 3 * (2 * ε)) * r := by linarith
  have h0 := hκ₀'.mono h3.le
  obtain ⟨V, hV⟩ := h.exists_drawnLink hD hg hT hε hy hκ1 hκ2 h0 (t := 1 / 3) (by norm_num)
    (by norm_num) ((monotone_fingerEnd h.short (by linarith [ht.1])).trans hend)
    (.inl (by norm_num))
  obtain ⟨W, hW⟩ := h.exists_drawnLink hD hg hT hε hy hκ1 hκ2 h0 (t := t) (by linarith [ht.1])
    (by linarith [ht.2]) hend (.inr ⟨by linarith [ht.1], e ▸ hclear N N.lt_succ_self⟩)
  refine ⟨h, t, V, W, by linarith [hbN.2], ht, by rw [e]; ring, hV, hW, ?_⟩
  exact h.keeps_growth hD hT hg hε hy hκ1 hκ2 hρ hdisc hS (by linarith) h0 (b := b)
    (by linarith [(hb1 0).1]) (by linarith [(hb1 0).2])
    (monotone_nat_of_le_succ fun k => by linarith [(hb1 k).2, (hb2 k).1])
    (fun k => by linarith [(hb1 k).1, (hb2 k).2]) (fun l hl => hclear l (hl.trans N.lt_succ_self))
    (by linarith) ht e

end FoamCat.KirbyColour

end

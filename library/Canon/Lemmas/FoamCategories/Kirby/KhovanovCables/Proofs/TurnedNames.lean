/-
The arcs of parallels of which two turn back.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PictureNames
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedPicture

/-!
# Arcs at a turn

A drawn link runs along parallels of a plane diagram of which two turn back.  These two lie on one
component of the link, and on one arc at each end of the turn.

## Main results

* `FoamCat.IsTurnedPicture.exists_name`: names of the arcs after their parallels.
* `FoamCat.IsTurnedPicture.parallelArc_turn`: the arcs at the turn.
* `FoamCat.IsTurnedPicture.isOver_freeCircle`: free circles.
-/

noncomputable section

open Diagram Set KhRTwo

namespace FoamCat.IsTurnedPicture

variable {r : ℕ} {D : PlaneDiagram r} {δ ε : ℝ} {Z : Canon.DrawnDiagram} {z : Fin r → ℝ → ℝ}
  {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ} {i₀ : Fin r} {g : ℕ} {θ₁ : ℝ}
  (h : IsTurnedPicture Z D z ε δ m lev i₀ g θ₁)
include h

/-- **Names of the arcs after their parallels**, where the two parallels at the turn have one
name. -/
theorem exists_name [Nonempty (CodeArc Z.diagram)] : ∃ name : CodeArc Z.diagram → Fin r × ℕ,
    (∀ c s, name (codeArc _ (.inl (c, s + 2))) = name (codeArc _ (.inl (c, s)))) ∧
    ∀ i, ∀ n < m i, ∀ θ ∉ turnGap i₀ g θ₁ δ i n,
      (∀ j a b, D.IsCrossingParam i j a b → δ ≤ |θ - a|) →
        name (parallelArc Z D z lev i θ n) = (i, if i = i₀ ∧ n = g + 1 then g else n) := by
  have hg := h.lt
  let I : Fin r × ℕ → Set ℝ := fun k =>
    if k = (i₀, g) then Icc (lev i₀ (g + 1)) (lev i₀ g) else {lev k.1 k.2}
  let F : Set (Fin r × ℕ) := {k | k.2 < m k.1} \ {(i₀, g + 1)}
  have hI : ∀ i n, lev i n ∈ I (i, if i = i₀ ∧ n = g + 1 then g else n) := by
    intro i n
    by_cases hn : i = i₀ ∧ n = g + 1
    · obtain ⟨rfl, rfl⟩ := hn
      simpa [I] using (h.lev_lt i g (g + 1) (by omega) hg).le
    · rw [if_neg hn]
      by_cases hn' : (i, n) = (i₀, g)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hn'
        simpa [I] using (h.lev_lt i n (n + 1) (by omega) hg).le
      · simp [I, if_neg hn']
  have hF : ∀ i, ∀ n < m i, (i, if i = i₀ ∧ n = g + 1 then g else n) ∈ F := by
    intro i n hn
    by_cases hn' : i = i₀ ∧ n = g + 1
    · obtain ⟨rfl, rfl⟩ := hn'
      simpa [F] using Nat.lt_of_succ_lt hg
    · rw [if_neg hn']
      exact ⟨hn, fun he => hn' (Prod.mk.inj he)⟩
  have hle : ∀ k ∈ F, k ≠ (i₀, g) → k.1 = i₀ → lev k.1 k.2 ∉ Icc (lev i₀ (g + 1)) (lev i₀ g) := by
    rintro ⟨i, n⟩ ⟨hn, hn1⟩ hn2 rfl hmem
    dsimp only at hg hn hmem
    have h1 : n ≠ g + 1 := fun e => hn1 (by rw [e]; rfl)
    have h2 : n ≠ g := fun e => hn2 (by rw [e])
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · exact (h.lev_lt i n g h3 (by omega)).not_ge hmem.2
    · exact (h.lev_lt i (g + 1) n (by omega) hn).not_ge hmem.1
  have h1 : ∀ k ∈ F, IsCompact (I k) ∧ ∀ s ∈ I k, |s| ≤ ε := fun k hk => by
    simp only [I]
    split_ifs with hk'
    · refine ⟨isCompact_Icc, fun s hs => _root_.abs_le.2 ⟨?_, ?_⟩⟩
      · exact (_root_.abs_le.1 (h.abs_le i₀ _ hg)).1.trans hs.1
      · exact hs.2.trans (_root_.abs_le.1 (h.abs_le i₀ g (by omega))).2
    · refine ⟨isCompact_singleton, ?_⟩
      rintro _ rfl
      exact h.abs_le _ _ hk.1
  have h2 : ∀ k ∈ F, ∀ l ∈ F, k ≠ l → k.1 = l.1 → Disjoint (I k) (I l) := by
    intro k hk l hl hne he
    simp only [I]
    split_ifs with hk' hl' hl'
    · exact absurd (hk'.trans hl'.symm) hne
    · exact disjoint_singleton_right.2 (hle l hl hl' (by rw [← he, hk']))
    · exact disjoint_singleton_left.2 (hle k hk hk' (by rw [he, hl']))
    · exact disjoint_singleton.2 fun e => hne (Prod.ext he
        (h.eq_of_lev_eq hk.1 (he ▸ hl.1) (by rw [e, he])))
  obtain ⟨name, h3, h4⟩ := h.toIsParallelPicture.exists_name
    ((finite_setOf_lt m).subset sdiff_subset) h1 h2 fun P hP => by
      obtain ⟨i, n, hn, s, θ, hP, hs⟩ := h.exists_level P hP
      refine ⟨_, hF i n hn, s, ?_, θ, hP⟩
      rcases hs with rfl | ⟨hn', hs, hθ⟩
      · exact hI i n
      · obtain ⟨⟨rfl, h3, -⟩, -, h4, -⟩ := hθ
        obtain rfl : n = g := by omega
        simpa [I] using hs
  exact ⟨name, h3, fun i n hn θ hθ hc => h4 _ (hF i n hn) n hn (hI i n) θ hθ hc⟩

/-- **The arcs at the turn**: on each side the two parallels lie on one arc. -/
theorem parallelArc_turn [Nonempty (CodeArc Z.diagram)] (hc : IsClear D δ i₀ (θ₁ - δ / 2) θ₁) :
    (∀ b : Bool, parallelArc Z D z lev i₀ (if b then θ₁ else θ₁ - δ / 2) (g + 1) =
      parallelArc Z D z lev i₀ (if b then θ₁ else θ₁ - δ / 2) g) ∧
    ∀ n < m i₀, n ≠ g → n ≠ g + 1 →
      parallelArc Z D z lev i₀ (θ₁ - δ / 2) n = parallelArc Z D z lev i₀ θ₁ n := by
  obtain ⟨C, hC, -⟩ := h.exists_turns
  refine ⟨fun b => ?_, fun n hn h1 h2 => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC b
    refine arcOver_eq_of_isPreconnected h1 h2 (fun P hP => ?_) (h4 _ (.inr rfl)) (h4 _ (.inl rfl))
    obtain ⟨s, θ, hs, hθ, rfl⟩ := h3 P hP
    exact h.isSingle hs (hc θ hθ)
  · exact h.parallelArc_eq hn (by linarith [h.grid.δ_pos]) (fun u _ hu => hu.2.1.elim h1 h2) hc

/-- **A free circle** lies on a parallel that does not turn back or on one at an end of the turn. -/
theorem isOver_freeCircle (k : Fin Z.diagram.numFreeCircles) :
    (∃ i, ∃ n < m i, (∀ θ, IsOver Z (.inr k) (planePoint (ribbonPoint D z i (lev i n) θ)))) ∨
      ∃ b : Bool, ∃ n < m i₀, IsOver Z (.inr k)
        (planePoint (ribbonPoint D z i₀ (lev i₀ n) (if b then θ₁ else θ₁ - δ / 2))) := by
  have hg := h.lt
  obtain ⟨i, a, ha, s, θ, hP, hs⟩ := h.exists_level (Z.link.curve (Z.drawing.freeCircle k).1 0)
    (mem_iUnion.2 ⟨_, 0, rfl⟩)
  by_cases hcut : i = i₀ ∧ (a = g ∨ a = g + 1)
  · obtain ⟨rfl, hag⟩ := hcut
    right
    by_cases hgap : θ ∈ turnGap i g θ₁ δ i a
    · obtain ⟨-, -, t, ht⟩ := hgap
      have hs' : s ∈ Icc (lev i (g + 1)) (lev i g) := by
        have h1 := (h.lev_lt i g (g + 1) (by omega) hg).le
        rcases hs with rfl | ⟨-, hs, -, -, h3, -⟩
        · rcases hag with rfl | rfl
          exacts [⟨h1, le_rfl⟩, ⟨le_rfl, h1⟩]
        · obtain rfl : a = g := by omega
          exact hs
      have hP' : ribbonPoint D z i s (θ + t * (2 * Real.pi)) =
          Z.link.curve (Z.drawing.freeCircle k).1 0 := by
        rw [← hP]
        exact h.ribbonPoint_eq_of_sameParam s ⟨rfl, t, by ring⟩
      obtain ⟨C, hC, hC'⟩ := h.exists_turns
      obtain ⟨b, hb⟩ := hC' s hs' _ ht (hP' ▸ mem_iUnion.2 ⟨_, 0, rfl⟩)
      obtain ⟨h1, h2, -, h4⟩ := hC b
      exact ⟨b, g, by omega, FoamCat.isOver_freeCircle h1 h2 (hP' ▸ hb) (h4 g (.inl rfl))⟩
    · obtain rfl : s = lev i a := hs.resolve_right fun hs => hgap hs.2.2.1
      have hδ := h.δ_lt
      have h1 := toIocMod_mem_Ioc Real.two_pi_pos (θ₁ - δ / 2) θ
      have h2 : toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ =
          θ + (-toIocDiv Real.two_pi_pos (θ₁ - δ / 2) θ : ℤ) * (2 * Real.pi) := by
        rw [toIocMod, zsmul_eq_mul]
        push_cast
        ring
      have h3 : θ₁ ≤ toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ := by
        by_contra hlt
        have h4 : toIocMod Real.two_pi_pos (θ₁ - δ / 2) θ ∈ Ioo (θ₁ - δ / 2) θ₁ :=
          ⟨h1.1, not_le.1 hlt⟩
        exact hgap ⟨rfl, hag, _, h2 ▸ h4⟩
      refine ⟨true, a, ha, FoamCat.isOver_freeCircle (u := 0)
        (S := ribbonPoint D z i (lev i a) '' Icc θ₁ (θ₁ - δ / 2 + 2 * Real.pi))
        (isPreconnected_Icc.image _ (contDiff_ribbonPoint (h.contDiff i) _).continuous.continuousOn)
        ?_ ⟨_, ⟨h3, h1.2⟩, ?_⟩ ⟨θ₁, ⟨le_rfl, by linarith⟩, rfl⟩⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact h.mem i a ha u (notMem_turnGap hu)
      · rw [← hP]
        exact h.ribbonPoint_eq_of_sameParam _ ⟨rfl, _, by rw [h2, add_sub_cancel_left]⟩
  · have hgap : ∀ θ, θ ∉ turnGap i₀ g θ₁ δ i a := fun θ hθ => hcut ⟨hθ.1, hθ.2.1⟩
    obtain rfl : s = lev i a := hs.resolve_right fun hs => hgap θ hs.2.2.1
    exact .inl ⟨i, a, ha, fun θ' => FoamCat.isOver_freeCircle (isPreconnected_range
      (contDiff_ribbonPoint (h.contDiff i) (lev i a)).continuous) (by
        rintro _ ⟨u, rfl⟩
        exact h.mem i a ha u (hgap u)) ⟨θ, hP⟩ ⟨_, rfl⟩⟩

end FoamCat.IsTurnedPicture

end

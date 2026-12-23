/-
Values do not depend on the valid levels.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Additivity
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.ValueOn

/-!
# Independence of the levels

A star-like ball has only its star-like value at any levels, as cutting it gives star-like balls
whose values glue to it. So more levels do not change values: a cut at one of the old levels is
shrunk to be one at the new levels, and a ball without such a cut is star-like. Thus values at two
sets of valid levels of a ball agree, both agreeing with one at their union.

## Main results

* `HandleCalculus.Gamma4.IsValueN.isStarValue`
* `HandleCalculus.Gamma4.IsValue.markingEquiv_of_subset`
* `HandleCalculus.Gamma4.IsValueOn.markingEquiv`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A A' : Finset ℝ} {B : Set (ℂ × ℝ)} {φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- A ball straight at levels is straight at fewer of them. -/
theorem IsStraight.mono (h : IsStraight A' B) (hA : A ⊆ A') : IsStraight A B := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, fun a ha => h a (hA ha)⟩

/-- The union of valid levels is valid. -/
theorem IsValid.union (h : IsValid A B) (h' : IsValid A' B) : IsValid (A ∪ A') B := by
  refine ⟨fun a ha => (Finset.mem_union.1 ha).elim (h.1 a) (h'.1 a), fun x hx hxA => ?_⟩
  obtain ⟨σ, hσ⟩ := h.2 x hx fun hm => hxA (Finset.mem_union_left _ hm)
  have hsub : frontier B ∩ {p | p.2 ∉ A ∪ A'} ⊆ frontier B ∩ {p | p.2 ∉ A} :=
    fun p hp => ⟨hp.1, fun hm => hp.2 (Finset.mem_union_left A' hm)⟩
  exact ⟨σ, fun y hy => hσ y (connectedComponentIn_mono x hsub hy)⟩

/-- A cut at a level shrinks to one at more levels. -/
theorem Cut.IsAt.exists_shrink {c : Cut} (hc : c.IsAt A) (hA : A ⊆ A') :
    ∃ (l : ℝ) (hl : 0 < l), l ≤ 1 ∧ (c.shrink hl).IsAt A' := by
  obtain ⟨r, hr, hsep⟩ := exists_separation A'
  have hs : 0 < |c.scale| := abs_pos.2 c.scale_ne_zero
  refine ⟨min 1 (r / (10 * |c.scale|)), lt_min one_pos (by positivity), min_le_left _ _, hA hc.1,
    fun a ha hne => ?_⟩
  show 10 * |min 1 (r / (10 * |c.scale|)) * c.scale| < |a - c.height|
  rw [abs_mul, abs_of_pos (lt_min one_pos (by positivity : 0 < r / (10 * |c.scale|)))]
  calc 10 * (min 1 (r / (10 * |c.scale|)) * |c.scale|)
      ≤ 10 * (r / (10 * |c.scale|) * |c.scale|) := by gcongr; exact min_le_right _ _
    _ = r := by field_simp
    _ < |a - c.height| := hsep a ha _ (hA hc.1) hne

/-- **Star-like balls have only star-like values.** -/
theorem IsValueN.isStarValue {n : ℕ} (h : IsValueN A n B φ) (hB : IsStar B) :
    IsStarValue B φ := by
  induction n using Nat.strong_induction_on generalizing B φ with
  | _ n ih =>
  rcases h.cases_glue with
    ⟨-, hsv, -⟩ | ⟨c, B₁, B₂, φ₁, φ₂, n₁, n₂, -, hd, h₁, h₂, rfl, hg⟩
  · exact hsv
  obtain ⟨hS₁, hS₂, ψ₁, ψ₂, ψ, hψ₁, hψ₂, hψ, hg'⟩ := hB.exists_starGlue hd
  exact hψ.congr (hg'.markingEquiv hg hd hψ₁.isPositive hψ₂.isPositive hψ₁.choose_spec.2.2.2.1
    hψ₂.choose_spec.2.2.2.1 (hψ₁.markingEquiv (ih n₁ (by omega) h₁ hS₁))
    (hψ₂.markingEquiv (ih n₂ (by omega) h₂ hS₂)))

/-- **More levels do not change values.** -/
theorem IsValue.markingEquiv_of_subset (hA : A ⊆ A') (hs : IsStraight A' B)
    (ha : IsAdmissible A B) (ha' : IsAdmissible A' B) (h : IsValue A B φ) (h' : IsValue A' B φ') :
    MarkingEquiv φ φ' := by
  obtain ⟨n, hn⟩ := isValue_iff.1 h'
  clear h'
  induction n using Nat.strong_induction_on generalizing B φ φ' with
  | _ n ih =>
  obtain ⟨m, hm⟩ := isValue_iff.1 h
  rcases hm.cases_glue with
    ⟨-, hsv, -⟩ | ⟨c, B₁, B₂, φ₁, φ₂, m₁, m₂, hc, hd, h₁, h₂, -, hg⟩
  · exact hsv.markingEquiv (hn.isStarValue hsv.isStar)
  obtain ⟨l, hl, hl1, hc'⟩ := hc.exists_shrink hA
  obtain ⟨D₁, D₂, hD, hmove, -⟩ := hd.exists_glueMoves_shrink (hs.mono hA) ha hc hl hl1
  obtain ⟨ψ₁, ψ₂, hv₁, hv₂, hg₁⟩ := hmove m₁ m₂ φ₁ φ₂ φ h₁ h₂ hg
  obtain ⟨n₁, n₂, φ₁', φ₂', rfl, h₁', h₂', hg'⟩ := hn.exists_isGlue hs ha' hc' hD
  have hcA : (c.shrink hl).IsAt A := hc.shrink hl hl1
  exact hg₁.markingEquiv hg' hD hv₁.isPositive hv₂.isPositive hv₁.image_eq hv₂.image_eq
    (ih n₁ (by omega) (hD.isStraight_left hc' hs) (hD.isAdmissible_left hcA (hs.mono hA) ha)
      (hD.isAdmissible_left hc' hs ha') (isValue_iff.2 ⟨m₁, hv₁⟩) h₁')
    (ih n₂ (by omega) (hD.isStraight_right hc' hs) (hD.isAdmissible_right hcA (hs.mono hA) ha)
      (hD.isAdmissible_right hc' hs ha') (isValue_iff.2 ⟨m₂, hv₂⟩) h₂')

/-- **Values do not depend on the valid levels.** -/
theorem IsValueOn.markingEquiv (hB : IsBall B) (hA : IsValid A B) (hA' : IsValid A' B)
    (h : IsValueOn A B φ) (h' : IsValueOn A' B φ') : MarkingEquiv φ φ' := by
  obtain ⟨φ₀, hφ₀, rfl⟩ := id hB
  have hU : IsValid (A ∪ A') (φ₀ '' unitBall) := hA.union hA'
  obtain ⟨L, hL, hLi, hL0, hLz, -, ⟨r, hr, hrB⟩, -⟩ :=
    exists_straight_family (IsDiffeoPath.const φ₀) fun _ _ => hU.1
  have hLpath : IsDiffeoPath (L 0) :=
    ⟨hL.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)),
      hLi.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))⟩
  set B₁ := L 0 1 '' (φ₀ '' unitBall)
  have hB₁ : IsBall B₁ :=
    ⟨φ₀.trans (L 0 1), hφ₀.trans (isPositive_of_path_refl hLpath (hL0 0) 1), image_trans _ _ _⟩
  have hs : IsStraight (A ∪ A') B₁ := ⟨r, hr, hrB 0 (left_mem_Icc.2 zero_le_one)⟩
  have key : ∀ {C : Finset ℝ} {χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, C ⊆ A ∪ A' →
      IsValid C (φ₀ '' unitBall) → IsValueOn C (φ₀ '' unitBall) χ →
      ∀ ψ, IsValue (A ∪ A') B₁ ψ → MarkingEquiv χ (ψ.trans (L 0 1).symm) := by
    intro C χ hC hCv hχ ψ hψ
    have hCa : IsAdmissible C B₁ := (hCv.image (hLz 0 1)).isAdmissible
    obtain ⟨ξ, -, hξ⟩ := exists_isValue hB₁ (hs.mono hC) hCa
    exact (hχ.markingEquiv_self
        (.of_straightening hLpath (hL0 0) (hLz 0) hCv (hs.mono hC) hξ)).trans
      ((hξ.markingEquiv_of_subset hC hs hCa (hU.image (hLz 0 1)).isAdmissible hψ).comp_left _)
  obtain ⟨ψ, -, hψ⟩ := exists_isValue hB₁ hs (hU.image (hLz 0 1)).isAdmissible
  exact (key Finset.subset_union_left hA h ψ hψ).trans
    (key Finset.subset_union_right hA' h' ψ hψ).symm

end HandleCalculus.Gamma4

end

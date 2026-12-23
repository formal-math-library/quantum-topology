/-
The tether of a frame shrinks to the connected set of the frame.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Frame
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.Segment

/-!
# The tether shrinks

Each side of the tether of a frame is a segment of a window that meets the connected set of the
frame in one corner and no other side.  So the tether shrinks to the connected set, side by side.

## Main results

* `FurtherProofs.ContactClass.shrinksTo_union_segments`: finitely many segments.
* `FurtherProofs.ContactClass.IsFrame.shrinksTo_tether`: the tether.
-/

open Set Function Metric FloerAnalysis
open Complex (I)
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Finitely many segments of discs** that are disjoint shrink to the closed set that each of
them meets in its first end point. -/
theorem shrinksTo_union_segments {ι : Type*} [Finite ι] {L : Set S} (hL : IsClosed L)
    {ψ : ι → ℂ → S} {O : ι → Set ℂ} (hψ : ∀ i, BP.IsDisc (ψ i) (O i)) {p q : ι → ℂ}
    (hpq : ∀ i, segment ℝ (p i) (q i) ⊆ O i)
    (h : ∀ i, L ∩ ψ i '' segment ℝ (p i) (q i) = {ψ i (p i)})
    (hd : Pairwise fun i j => Disjoint (ψ i '' segment ℝ (p i) (q i))
      (ψ j '' segment ℝ (p j) (q j))) :
    ShrinksTo (L ∪ ⋃ i, ψ i '' segment ℝ (p i) (q i)) L := by
  suffices hs : ∀ s : Set ι, s.Finite →
      ShrinksTo (L ∪ ⋃ i ∈ s, ψ i '' segment ℝ (p i) (q i)) L by
    simpa using hs univ finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro V _ _ U _ hLU
    exact ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, by simpa using hLU⟩
  | @insert i s hi hs ih =>
    rw [biUnion_insert, union_left_comm, ← union_comm]
    have hc : ∀ j, IsClosed (ψ j '' segment ℝ (p j) (q j)) := fun j => by
      refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
        ((hψ j).contMDiffOn.continuousOn.mono (hpq j)))
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    refine (shrinksTo_union_segment (hL.union (hs.isClosed_biUnion fun j _ => hc j)) (hψ i) (hpq i)
      ?_).trans ih subset_union_left
    rw [union_inter_distrib_right, h i, iUnion₂_inter, union_eq_left]
    refine iUnion₂_subset fun j hj => ?_
    rw [(hd (ne_of_mem_of_not_mem hj hi)).inter_eq]
    exact empty_subset _

/-- The turned vertical segments of the plane. -/
theorem segment_eq_image_vertical (ζ : ℂ) (t : ℝ) {y : ℝ} (hy : |y| = 1 / 2) :
    segment ℝ (ζ * (t + y * I)) (ζ * (t - y * I)) =
      (fun s : ℝ => ζ * (t + s * I)) '' {s | |s| ≤ 1 / 2} := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  have hy2 : y * y = 1 / 2 * (1 / 2) := by rw [← abs_mul_abs_self, hy]
  rw [segment_eq_image]
  apply subset_antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨y * (1 - 2 * θ), ?_, ?_⟩
    · have h1 : |1 - 2 * θ| ≤ 1 := abs_le.2 ⟨by linarith [hθ.2], sub_le_self _
        (mul_nonneg zero_le_two hθ.1)⟩
      rw [mem_ofPred_eq, abs_mul, hy]
      exact mul_le_of_le_one_right (by norm_num) h1
    · simp only [Complex.real_smul]
      push_cast
      ring
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨1 / 2 - 2 * (y * s), ?_, ?_⟩
    · have h1 : |y * s| ≤ 1 / 4 := by
        rw [abs_mul, hy]
        linarith [mem_ofPred_eq ▸ hs]
      constructor <;> linarith [abs_le.1 h1]
    · simp only [Complex.real_smul]
      push_cast
      have h2 : (y : ℂ) * y = 1 / 2 * (1 / 2) := by
        rw [← Complex.ofReal_mul, hy2]
        push_cast
        rfl
      linear_combination 4 * ζ * s * I * h2

variable {κ : Type*} {Z : Set S} {Ψ : κ → OpenPartialHomeomorph S ℂ}

/-- **The tether of a frame** with smooth disjoint windows shrinks to its connected set, when the
set meets the squares in the corners only. -/
theorem IsFrame.shrinksTo_tether [Finite κ] (hF : IsFrame Z Ψ)
    (hd : ∀ j, BP.IsDisc (Ψ j).symm (ball 0 1))
    (h : ∀ j, Z ∩ square (Ψ j) ⊆ {corner (Ψ j) 1, corner (Ψ j) (-1)})
    (h' : Pairwise fun j k => Disjoint (square (Ψ j)) (square (Ψ k))) {ζ : ℂ}
    (hζ : ζ = 1 ∨ ζ = I) : ShrinksTo (tether Z Ψ ζ) Z := by
  have hζ4 : ζ ^ 4 = 1 := by rcases hζ with rfl | rfl <;> simp
  have hζ0 : ζ ≠ 0 := by rcases hζ with rfl | rfl <;> simp
  have hζ1 : ‖ζ‖ = 1 := by rcases hζ with rfl | rfl <;> simp
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ t : ℝ, ζ * (t + (ε * t : ℝ) * I) = t * (1 + I) := by
    rcases hζ with rfl | rfl
    · exact ⟨1, abs_one, fun t => by push_cast; ring⟩
    · exact ⟨-1, by norm_num, fun t => by push_cast; linear_combination -t * Complex.I_sq⟩
  set t : Bool → ℝ := fun b => cond b (1 / 2) (-(1 / 2)) with ht
  have htb : ∀ b, |t b| = 1 / 2 := by rintro (_ | _) <;> norm_num [ht]
  have hseg := fun b => segment_eq_image_vertical ζ (t b) (y := ε * t b)
    (by rw [abs_mul, hε, one_mul, htb])
  have hball : ∀ {x y : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → ζ * (x + y * I) ∈ ball (0 : ℂ) 1 :=
    fun hx hy => mem_ball_of_abs_le hζ1 (hx.trans (by norm_num)) (hy.trans (by norm_num))
  have hinj : ∀ j {x y x' y' : ℝ}, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → |x'| ≤ 1 / 2 → |y'| ≤ 1 / 2 →
      (Ψ j).symm (ζ * (x + y * I)) = (Ψ j).symm (ζ * (x' + y' * I)) → x = x' := by
    intro j x y x' y' hx hy hx' hy' he
    have h1 := mul_left_cancel₀ hζ0 ((hd j).injOn (hball hx hy) (hball hx' hy') he)
    simpa using congrArg Complex.re h1
  have hT : tether Z Ψ ζ = Z ∪ ⋃ i : κ × Bool, (Ψ i.1).symm ''
      segment ℝ (ζ * (t i.2 + (ε * t i.2 : ℝ) * I)) (ζ * (t i.2 - (ε * t i.2 : ℝ) * I)) := by
    simp only [hseg]
    refine congrArg (Z ∪ ·) (subset_antisymm ?_ (iUnion_subset fun i => ?_))
    · rintro p ⟨j, x, y, hx, hy, rfl⟩
      obtain ⟨b, rfl⟩ : ∃ b, t b = x := by
        rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
        exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
      exact mem_iUnion.2 ⟨(j, b), mem_image_of_mem _ (mem_image_of_mem _ hy)⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨i.1, t i.2, y, htb _, hy, rfl⟩
  have htinj : Injective t := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, by norm_num [ht] at h, by norm_num [ht] at h, rfl]
  have hcor : ∀ j b, (Ψ j).symm (ζ * (t b + (ε * t b : ℝ) * I)) =
      corner (Ψ j) (cond b 1 (-1)) := by
    rintro j (_ | _) <;> rw [hεt, corner] <;> congr 1 <;> simp [ht] <;> ring
  have hsq : ∀ j b {s : ℝ}, |s| ≤ 1 / 2 → (Ψ j).symm (ζ * (t b + s * I)) ∈ square (Ψ j) :=
    fun j b s hs => (mem_square_iff hζ4).2 ⟨t b, s, (htb b).le, hs, rfl⟩
  rw [hT]
  refine shrinksTo_union_segments (ψ := fun i : κ × Bool => (Ψ i.1).symm)
    (O := fun _ => ball (0 : ℂ) 1)
    (p := fun i => ζ * (t i.2 + (ε * t i.2 : ℝ) * I))
    (q := fun i => ζ * (t i.2 - (ε * t i.2 : ℝ) * I)) hF.isClosed (fun i => hd i.1) (fun i => ?_)
    (fun i => ?_) ?_
  · rw [hseg]
    rintro _ ⟨s, hs, rfl⟩
    exact hball (htb _).le hs
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨?_, mem_image_of_mem _
      (left_mem_segment ℝ _ _)⟩)
    · rintro x ⟨hxZ, hx⟩
      rw [hseg] at hx
      obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hx
      obtain ⟨b, hb⟩ : ∃ b, (Ψ i.1).symm (ζ * (t i.2 + s * I)) = corner (Ψ i.1) (cond b 1 (-1)) :=
        (h i.1 ⟨hxZ, hsq _ _ hs⟩).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
      rw [← hcor] at hb
      have h1 := htinj (hinj _ (htb _).le hs (htb _).le (by rw [abs_mul, hε, one_mul, htb]) hb)
      rwa [← h1] at hb
    · rw [hcor]
      rcases i with ⟨j, _ | _⟩
      exacts [(hF.corner_mem j).2, (hF.corner_mem j).1]
  · intro i k hik
    simp only [hseg, disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, he⟩
    by_cases hj : i.1 = k.1
    · refine hik (Prod.ext hj (htinj (hinj i.1 (htb _).le hs (htb _).le hs' ?_)))
      rw [← he, hj]
    · exact disjoint_left.1 (h' hj) (hsq _ _ hs) (he ▸ hsq _ _ hs')

end FurtherProofs.ContactClass

end

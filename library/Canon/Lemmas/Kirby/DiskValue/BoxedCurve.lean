/-
The places at which a closed component passes through the windows.
-/
import Canon.Lemmas.Kirby.DiskValue.SlideBoxes

/-!
# The places of a closed component in the windows

A closed component of a Kirby tangle in good position passes through the windows at some crossings,
and long boxes lie along it between them.

## Main results

* `Kirby.DiskValue.IsInPosition.injOn_place`: it passes through each window at different places.
* `Kirby.DiskValue.IsBoxed.range_subset`: it lies in the boxes and in the windows.
* `Kirby.DiskValue.IsBoxed.exists_place`: it meets the middle level of a window there only.
-/

open Set RibbonGraphB FurtherNotions.KirbyCable

noncomputable section

namespace Kirby.DiskValue

variable {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool}
  {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ} {ψ : Fin (n + 1) → ℝ → ℝ}

section Position

variable {T : ℝ}

/-- The middle of a crossing. -/
theorem IsInPosition.apply_eq (h : IsInPosition G Ω A T i dir y μ β ψ) (j : Fin (n + 1)) :
    G (A (ψ j 0, 0, 0)) = Ω (i j) (1 / 2, y j, 1 / 2) := by
  obtain ⟨τ, hτ, h1⟩ := (h.isPassage j).eq
  simpa using h1 0 (by norm_num) 0 0 (by simpa) (by simpa)

/-- The curve passes through a window at different places. -/
theorem IsInPosition.injOn_place (h : IsInPosition G Ω A T i dir y μ β ψ)
    (hG : Function.Injective G) (l : ι) : InjOn y {j | i j = l} := by
  have h0 : ∀ j, StrictMonoOn (ψ j) (Icc (-7 / 12) (7 / 12)) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.isPassage j).contDiff.continuous.continuousOn
      fun v hv => (h.isPassage j).deriv_pos v (interior_subset hv)
  have h1 : ∀ j, ψ j (-7 / 12) < ψ j 0 ∧ ψ j 0 < ψ j (7 / 12) := fun j =>
    ⟨h0 j (by norm_num) (by norm_num) (by norm_num), h0 j (by norm_num) (by norm_num) (by norm_num)⟩
  have h2 : StrictMono fun j => ψ j 0 :=
    Fin.strictMono_iff_lt_succ.2 fun j => (h1 _).2.trans ((h.lt j).trans (h1 _).1)
  have h3 : ∀ j, ψ j 0 ∈ Ico 0 T := fun j => by
    refine ⟨h.zero.ge.trans (h2.monotone (Fin.zero_le j)),
      (h2.monotone (Fin.le_last j)).trans_lt ?_⟩
    have h4 := h.lt_last
    have h5 := h1 (Fin.last n)
    have h6 := h1 0
    rw [h.zero] at h6
    linarith
  intro j hj k hk e
  have hj : i j = l := hj
  have hk : i k = l := hk
  exact h2.injective (h.injOn (h3 j) (h3 k) (hG (by rw [h.apply_eq, h.apply_eq, hj, hk, e])))

/-- The widths in the windows which the curve does not meet may be any. -/
theorem IsInPosition.exists_pos (h : IsInPosition G Ω A T i dir y μ β ψ) :
    ∃ β', (∀ l, 0 < β' l) ∧ IsInPosition G Ω A T i dir y μ β' ψ := by
  classical
  refine ⟨fun l => if ∃ j, i j = l then β l else 1, fun l => ?_,
    { h with isPassage := fun j => ?_ }⟩
  · dsimp only
    split_ifs with hl
    · obtain ⟨j, rfl⟩ := hl
      exact (h.isPassage j).pos.2
    · exact one_pos
  · rw [if_pos ⟨j, rfl⟩]
    exact h.isPassage j

end Position

variable {L : Set (ℝ × ℝ × ℝ)} {ε : ℝ} {θ : Fin (n + 1) → ℝ → ℝ}

/-- A closed curve runs through its boxes and through the middles of its crossings. -/
theorem IsBoxed.exists_apply_eq (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (s : ℝ) :
    (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, G (A (s, 0, 0)) = (G ∘ A ∘ tubeCoord (θ k) ε) (1 / 2, 3 / 4, z)) ∨
      ∃ j, ∃ v ∈ Icc (0 : ℝ) 1, G (A (s, 0, 0)) = Ω (i j) (1 / 2, y j, v) := by
  have hε := hb.pos
  obtain ⟨k, z, hz, h⟩ | ⟨j, v, hv, h⟩ := hb.exists_time s
  · exact Or.inl ⟨k, z, hz, by simp [h, tubeCoord]⟩
  · refine Or.inr ⟨j, 1 / 2 - outward (dir j) * v, ?_, ?_⟩
    · cases dir j <;> simp only [outward, if_true, Bool.false_eq_true, if_false] <;>
        constructor <;> linarith [hv.1, hv.2]
    · rw [h, hb.crossing j v hv 0 0 (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)]
      simp

/-- A closed curve lies in its boxes and in the windows. -/
theorem IsBoxed.range_subset (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ)
    (hy : ∀ j, y j ∈ Ioo (0 : ℝ) 1) : (range fun s => G (A (s, 0, 0))) ⊆
      (⋃ l, Ω l '' Icc 0 1) ∪ ⋃ k, G ∘ A ∘ tubeCoord (θ k) ε '' Icc 0 1 := by
  rintro _ ⟨s, rfl⟩
  obtain ⟨k, z, hz, h⟩ | ⟨j, v, hv, h⟩ := hb.exists_apply_eq s
  · exact Or.inr (mem_iUnion.2 ⟨k, _, ⟨⟨by norm_num, by norm_num, hz.1⟩, by norm_num, by norm_num,
      hz.2⟩, h.symm⟩)
  · exact Or.inl (mem_iUnion.2 ⟨i j, _, ⟨⟨by norm_num, (hy j).1.le, hv.1⟩, by norm_num, (hy j).2.le,
      hv.2⟩, h.symm⟩)

/-- A closed curve meets the middle level of a window at the places of its crossings. -/
theorem IsBoxed.exists_place (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hμ : ∀ j, 0 < μ j)
    (hβ : ∀ l, ε * β l ∈ Ioc (0 : ℝ) 1)
    (hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1) (hy : ∀ j, y j ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ l, InjOn (Ω l) (Icc 0 1))
    (hdisj : Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) {l : ι} {x s : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h : G (A (s, 0, 0)) = Ω l (1 / 2, x, 1 / 2)) :
    ∃ j, i j = l ∧ y j = x := by
  have hx' : ((1 / 2, x, 1 / 2) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    ⟨⟨by norm_num, hx.1, by norm_num⟩, by norm_num, hx.2, by norm_num⟩
  obtain ⟨k, z, hz, h1⟩ | ⟨j, v, hv, h1⟩ := hb.exists_apply_eq s
  · obtain ⟨e, hq, rfl⟩ := hb.exists_end k l (1 / 2, 3 / 4, z)
      ⟨⟨by norm_num, by norm_num, hz.1⟩, by norm_num, by norm_num, hz.2⟩
      ⟨_, hx', (h1.symm.trans h).symm⟩
    obtain ⟨p, hp, h2, h3⟩ := hb.exists_mem hμ hβ hrange (k, e) hq
    rw [hinj _ hp hx' (h2.symm.trans (h1.symm.trans h))] at h3
    norm_num at h3
  · have hv' : ((1 / 2, y j, v) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      ⟨⟨by norm_num, (hy j).1.le, hv.1⟩, by norm_num, (hy j).2.le, hv.2⟩
    obtain rfl : i j = l := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨_, hv', rfl⟩ ⟨_, hx', (h1.symm.trans h).symm⟩
    exact ⟨j, rfl, congrArg (fun q => q.2.1) (hinj _ hv' hx' (h1.symm.trans h))⟩

end Kirby.DiskValue

end

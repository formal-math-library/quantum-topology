/-
Nested Jordan curves.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Topology.Homotopy.Contractible

/-!
# Nested Jordan curves

* `Jordan.subset_inside_or_subset_outside`: a connected set that does not meet a compact set lies
  inside it or outside it.
* `Jordan.IsJordanCurve.cell_subset_of_subset_inside`: a Jordan curve lying inside another Jordan
  curve bounds a cell contained in the cell of the other.
* `Jordan.exists_radial_cut_between`: two nested Jordan curves around the origin are joined by a
  radial arc in any direction: the arc runs between the two curves, from the last point of the inner
  curve on the ray to the next point of the outer curve.
* `Jordan.exists_annulus_map_nested`: the annulus theorem for nested Jordan curves around the
  origin.
* `Jordan.eq_exp_log_mul_dir`: a non-zero complex number in polar form.
-/

open Set Metric

namespace Jordan

/-! ### Null-homotopic curves bound discs -/

/-- A connected set that does not meet a compact set lies inside it or outside it. -/
theorem subset_inside_or_subset_outside {K S : Set ℂ} (hS : IsPreconnected S)
    (hSK : Disjoint S K) : S ⊆ inside K ∨ S ⊆ outside K := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact Or.inl (empty_subset _)
  · rcases mem_inside_or_mem_outside (fun h => hSK.le_bot ⟨ha, h⟩ : a ∉ K) with h | h
    · exact Or.inl (subset_inside_of_isPreconnected hS hSK ha h)
    · exact Or.inr (subset_outside_of_isPreconnected hS hSK ha h)

/-- A Jordan curve lying inside another Jordan curve bounds a cell contained in the cell of the
other. -/
theorem IsJordanCurve.cell_subset_of_subset_inside {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (h : K ⊆ inside J) : cell K ⊆ cell J := by
  obtain ⟨R, hR⟩ := (hJ.isCompact.union hK.isCompact).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨a, ha⟩ := nonempty_compl_closedBall (0 : ℂ) R
  have haJ : a ∈ outside J := compl_closedBall_subset_outside (subset_union_left.trans hR) ha
  have haK : a ∈ outside K := compl_closedBall_subset_outside (subset_union_right.trans hR) ha
  have hdisj : Disjoint (outside J) K :=
    (disjoint_inside_outside J).symm.mono_right h
  have hout : outside J ⊆ outside K :=
    subset_outside_of_isPreconnected (isPreconnected_outside hJ.isCompact) hdisj haJ haK
  have hJK : J ⊆ outside K := by
    intro x hx
    have hx1 : x ∈ closure (outside J) := by
      rw [hJ.closure_outside]; exact Or.inr hx
    have hx2 : x ∈ closure (outside K) := closure_mono hout hx1
    rw [hK.closure_outside] at hx2
    exact hx2.resolve_right fun hxK => (disjoint_inside J).le_bot ⟨h hxK, hx⟩
  rintro x (hx | hx)
  · have hxJ : x ∉ J := fun hxJ => (disjoint_inside_outside K).le_bot ⟨hx, hJK hxJ⟩
    rcases mem_inside_or_mem_outside hxJ with h' | h'
    · exact Or.inl h'
    · exact absurd (hout h') fun h'' => (disjoint_inside_outside K).le_bot ⟨hx, h''⟩
  · exact Or.inl (h hx)

/-! ### Nested Jordan curves around the origin -/

section Nested

/-- Two nested Jordan curves around the origin are joined by a radial arc in any direction: the
arc runs between the two curves, from the last point of the inner curve on the ray to the next
point of the outer curve. -/
theorem exists_radial_cut_between {γ : Circle → ℂ} (hγ : Continuous γ) {a : ℝ} (ha : 0 < a)
    (hball : closedBall (0 : ℂ) a ⊆ inside (range γ)) {J₁ : Set ℂ} (hJ₁ : IsJordanCurve J₁)
    (h01 : range γ ⊆ inside J₁) (u : Circle) :
    ∃ ζ : Circle, ∃ q₁ ∈ J₁, ∃ L : Set ℂ, IsArc L (γ ζ) q₁ ∧
      L ⊆ inside J₁ ∩ outside (range γ) ∪ {γ ζ, q₁} ∧
      L ⊆ (fun t : ℝ => (t : ℂ) * u) '' Ici a := by
  have hJ : IsCompact (range γ) := isCompact_range hγ
  obtain ⟨b, hb⟩ := (hJ.union hJ₁.isCompact).isBounded.subset_ball (0 : ℂ)
  have hbγ : range γ ⊆ ball 0 b := subset_union_left.trans hb
  have hbJ₁ : J₁ ⊆ ball 0 b := subset_union_right.trans hb
  obtain ⟨q, ⟨ζ, rfl⟩, L₀, hL₀, hL₀s, hL₀r⟩ := exists_radial_cut_outer hγ ha hball hbγ u
  have hqin : γ ζ ∈ inside J₁ := h01 (mem_range_self ζ)
  have hb0 : 0 ≤ b := by
    have := mem_ball_zero_iff.1 (hbγ (mem_range_self ζ))
    exact (norm_nonneg _).trans this.le
  have hbu : (b : ℂ) * u ∈ outside J₁ :=
    compl_ball_subset_outside hJ₁.isCompact hbJ₁ (by
      rw [mem_compl_iff, mem_ball_zero_iff, norm_ofReal_mul_circle hb0]
      exact lt_irrefl b)
  have hne : (L₀ ∩ J₁).Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have hsub := subset_inside_of_isPreconnected hL₀.isPreconnected
      (disjoint_iff_inter_eq_empty.2 hcon) hL₀.left_mem hqin
    exact (disjoint_inside_outside _).le_bot ⟨hsub hL₀.right_mem, hbu⟩
  obtain ⟨q₁, ⟨hq₁L, hq₁J⟩, hq₁⟩ := hL₀.exists_first_mem hJ₁.isCompact.isClosed hne
  rcases hq₁ with rfl | ⟨L, hLL₀, hL, hLJ⟩
  · exact absurd hq₁J hqin.1
  have hin : L \ {q₁} ⊆ inside J₁ := by
    have hdisj : Disjoint (L \ {q₁}) J₁ := disjoint_left.2 fun w hw hwJ => hw.2 (by
      have : w ∈ L ∩ J₁ := ⟨hw.1, hwJ⟩
      rwa [hLJ] at this)
    exact subset_inside_of_isPreconnected hL.isPreconnected_diff_right hdisj
      ⟨hL.left_mem, fun h => hqin.1 (h ▸ hq₁J)⟩ hqin
  refine ⟨ζ, q₁, hq₁J, L, hL, fun z hz => ?_, hLL₀.trans hL₀r⟩
  by_cases hzq₁ : z = q₁
  · exact Or.inr (Or.inr hzq₁)
  by_cases hzq : z = γ ζ
  · exact Or.inr (Or.inl hzq)
  have hzin : z ∈ inside J₁ := hin ⟨hz, hzq₁⟩
  refine Or.inl ⟨hzin, ?_⟩
  rcases hL₀s (hLL₀ hz) with h | h | h
  · exact h.2
  · exact absurd h hzq
  · exact absurd (h ▸ hzin) fun h' => (disjoint_inside_outside _).le_bot ⟨h', hbu⟩

/-- **The annulus theorem for nested Jordan curves around the origin.** Let `γ` parametrise a
Jordan curve with the origin in its inside, and let `J₁` be a Jordan curve whose inside contains
that curve.  Then the closed region between the two curves is mapped onto `Circle × [0, 1]` by a
map `G` that is continuous and injective on the region, with `G (γ ζ) = (ζ, 0)` for all `ζ` and
with `J₁` going onto `Circle × {1}`. -/
theorem exists_annulus_map_nested {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (h0 : (0 : ℂ) ∈ inside (range γ)) {J₁ : Set ℂ}
    (hJ₁ : IsJordanCurve J₁) (h01 : range γ ⊆ inside J₁) :
    ∃ G : ℂ → Circle × ℝ, ContinuousOn G ((inside J₁ ∪ J₁) \ inside (range γ)) ∧
      InjOn G ((inside J₁ ∪ J₁) \ inside (range γ)) ∧
      G '' ((inside J₁ ∪ J₁) \ inside (range γ)) = univ ×ˢ Icc 0 1 ∧
      (∀ ζ, G (γ ζ) = (ζ, 0)) ∧ G '' J₁ = univ ×ˢ {1} := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (isOpen_inside (isCompact_range hγ).isClosed) 0 h0
  have hball : closedBall (0 : ℂ) (ε / 2) ⊆ inside (range γ) :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεsub
  obtain ⟨ζ₁, q₁, hq₁, L₁, hL₁, hL₁s, hL₁r⟩ :=
    exists_radial_cut_between hγ (half_pos hε) hball hJ₁ h01 1
  obtain ⟨ζ₂, q₂, hq₂, L₂, hL₂, hL₂s, hL₂r⟩ :=
    exists_radial_cut_between hγ (half_pos hε) hball hJ₁ h01 (-1)
  exact exists_annulus_map hγ hinj hJ₁ h01 hq₁ hq₂ hL₁ hL₂
    ((disjoint_radial (half_pos hε)).mono hL₁r hL₂r) hL₁s hL₂s

end Nested

/-! ### The covering of the torus by the punctured plane -/

section Cover

/-- A non-zero complex number in polar form. -/
theorem eq_exp_log_mul_dir {z : ℂ} (hz : z ≠ 0) :
    z = (Real.exp (Real.log ‖z‖) : ℂ) * dir z := by
  rw [Real.exp_log (norm_pos_iff.2 hz), norm_mul_dir hz]

end Cover

end Jordan

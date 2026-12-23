/-
Plane Jordan curves with at most one common point, and caps over them.
-/
import Canon.Lemmas.Schoenflies.BallSeparates
import Canon.Lemmas.SkeinStructure.Guts.PlaneCaps

/-!
# Caps over touching curves

Let finitely many Jordan curves be given in the plane, any two of them with at most one common
point.  Then of two cells one holds the other, or they meet in the common point only.  So the
graphs of the heights of `SkeinStructure.Guts.capHeight` meet in common points of the curves only.

## Main results

* `FurtherTheory.TameDisc.cell_cases_of_subsingleton`: two cells.
* `FurtherTheory.TameDisc.mem_of_capHeight_eq`: two caps.
-/

open Set Metric Jordan SkeinStructure.Guts Schoenflies

namespace FurtherTheory.TameDisc

/-- A Jordan curve without at most one point is connected. -/
theorem isPreconnected_sdiff_of_subsingleton {X : Type*} [TopologicalSpace X] {J K : Set X}
    (hK : IsJordanCurve K) (h : (J ∩ K).Subsingleton) : IsPreconnected (K \ J) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hK
  rcases (J ∩ range γ).eq_empty_or_nonempty with he | ⟨_, hx, c, rfl⟩
  · rw [sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 (inter_comm J _ ▸ he))]
    exact isPreconnected_range hγ
  · have hc : range γ \ J = (fun u => γ (c * u)) '' {1}ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨u, rfl⟩, hu⟩
        refine ⟨c⁻¹ * u, fun h1 => hu ?_, by simp⟩
        rwa [← inv_mul_eq_one.1 (mem_singleton_iff.1 h1)]
      · rintro ⟨u, hu, rfl⟩
        refine ⟨mem_range_self _, fun hJ => hu ?_⟩
        simpa using hinj (h ⟨hJ, mem_range_self _⟩ ⟨hx, mem_range_self c⟩)
    rw [hc]
    exact isPreconnected_circle_compl_one.image _
      (hγ.comp (continuous_const.mul continuous_id)).continuousOn

/-- A Jordan curve has many points. -/
theorem not_subsingleton_of_isJordanCurve {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsJordanCurve K) : ¬K.Subsingleton := by
  obtain ⟨γ, -, hinj, rfl⟩ := hK
  exact fun h => Circle.exp_pi_ne_one (hinj (h (mem_range_self _) (mem_range_self 1)))

variable {J K : Set ℂ} (hJ : IsJordanCurve J) (hK : IsJordanCurve K)
include hJ hK

/-- A curve in a cell has its cell there. -/
theorem cell_subset_of_subset_cell (h : K ⊆ cell J) : cell K ⊆ cell J := by
  have hd : Disjoint (outside J) K := (disjoint_cell_outside J).symm.mono_right h
  have hout : outside J ⊆ outside K := by
    obtain ⟨a, ha⟩ := hJ.isConnected_outside.nonempty
    refine subset_outside_of_isPreconnected hJ.isConnected_outside.isPreconnected hd ha ?_
    refine (mem_inside_or_mem_outside fun h' => disjoint_left.1 hd ha h').resolve_left fun h' => ?_
    exact not_isBounded_outside hJ.isCompact ((isBounded_inside hK.isCompact).subset
      (subset_inside_of_isPreconnected hJ.isConnected_outside.isPreconnected hd ha h'))
  intro z hz
  by_contra hzJ
  have hzo : z ∈ outside J := (mem_inside_or_mem_outside fun h' => hzJ (Or.inr h')).resolve_left
    fun h' => hzJ (Or.inl h')
  exact disjoint_left.1 (disjoint_cell_outside K) hz (hout hzo)

omit hJ in
/-- The curve `K` lies in the cell of `J`, or outside it but for the common point. -/
theorem subset_cell_or (h : (J ∩ K).Subsingleton) : K ⊆ cell J ∨ K \ J ⊆ outside J := by
  obtain ⟨x, hx⟩ : (K \ J).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    exact not_subsingleton_of_isJordanCurve hK (inter_eq_right.2 hne ▸ h)
  have hp := isPreconnected_sdiff_of_subsingleton hK h
  refine (mem_inside_or_mem_outside hx.2).imp (fun hin y hy => ?_) fun hout =>
    subset_outside_of_isPreconnected hp disjoint_sdiff_left hx hout
  by_cases hyJ : y ∈ J
  · exact Or.inr hyJ
  · exact Or.inl (subset_inside_of_isPreconnected hp disjoint_sdiff_left hx hin ⟨hy, hyJ⟩)

/-- **Two cells.**  Of the cells of two curves with at most one common point one holds the other
one, or they have at most this point in common. -/
theorem cell_cases_of_subsingleton (h : (J ∩ K).Subsingleton) :
    cell K ⊂ cell J ∨ cell J ⊂ cell K ∨ cell J ∩ cell K ⊆ J ∩ K := by
  have hne : cell J ≠ cell K := fun he => by
    have : J = K := by
      rw [← hJ.frontier_inside, ← hK.frontier_inside, ← hJ.interior_cell, ← hK.interior_cell, he]
    exact not_subsingleton_of_isJordanCurve hK (by simpa [this] using h)
  rcases subset_cell_or hK h with h₁ | h₁
  · exact Or.inl ((cell_subset_of_subset_cell hJ hK h₁).ssubset_of_ne hne.symm)
  rcases subset_cell_or hJ (inter_comm J K ▸ h) with h₂ | h₂
  · exact Or.inr (Or.inl ((cell_subset_of_subset_cell hK hJ h₂).ssubset_of_ne hne))
  refine Or.inr (Or.inr fun x ⟨hxJ, hxK⟩ => ?_)
  rcases hxJ with hx | hx
  · have hd : Disjoint (inside J) K := disjoint_left.2 fun y hy hyK =>
      disjoint_left.1 (disjoint_inside_outside J) hy
        (h₁ ⟨hyK, disjoint_left.1 (disjoint_inside J) hy⟩)
    have hp := hJ.isConnected_inside.isPreconnected
    rcases mem_inside_or_mem_outside (disjoint_left.1 hd hx) with hin | hout
    · have hJK : J ⊆ cell K := fun y hy => hK.cell_eq_closure ▸
        closure_mono (subset_inside_of_isPreconnected hp hd hx hin) (hJ.closure_inside ▸ Or.inr hy)
      have hsub : J ⊆ K := fun y hy => by_contra fun hyK =>
        disjoint_left.1 (disjoint_cell_outside K) (hJK hy) (h₂ ⟨hy, hyK⟩)
      exact absurd (inter_eq_left.2 hsub ▸ h) (not_subsingleton_of_isJordanCurve hJ)
    · exact absurd hout (disjoint_left.1 (disjoint_cell_outside K) hxK)
  · by_contra hxn
    exact disjoint_left.1 (disjoint_cell_outside K) hxK (h₂ ⟨hx, fun h' => hxn ⟨hx, h'⟩⟩)

end FurtherTheory.TameDisc

namespace FurtherTheory.TameDisc

variable {ι : Type*} [Finite ι] {J : ι → Set ℂ} (hJ : ∀ i, IsJordanCurve (J i))
include hJ

/-- A smaller cell has a lower cap. -/
theorem capHeight_lt_of_ssubset {i j : ι} (h : cell (J j) ⊂ cell (J i)) {z : ℂ}
    (hz : z ∈ inside (J i)) : capHeight J j z < capHeight J i z := by
  have hr : capRank J j < capRank J i := (toFinite _).card_lt_card
    ⟨fun k hk => hk.trans h.1, fun hsub => h.2 (hsub (subset_refl (cell (J i))))⟩
  have hd : capDepth J j z ≤ capDepth J i z := by
    refine infDist_le_infDist_of_subset (compl_subset_compl.2 ?_) (nonempty_compl_inside (hJ i))
    rw [← (hJ i).interior_cell, ← (hJ j).interior_cell]
    exact interior_mono h.1
  calc capHeight J j z ≤ capRank J j * capDepth J i z := by
        exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ < capHeight J i z := mul_lt_mul_of_pos_right (Nat.cast_lt.2 hr) (capDepth_pos (hJ i) hz)

/-- **Two caps.**  The caps over two curves with at most one common point meet there only. -/
theorem mem_of_capHeight_eq {i j : ι} (h : (J i ∩ J j).Subsingleton) {z : ℂ}
    (hi : z ∈ cell (J i)) (hj : z ∈ cell (J j)) (he : capHeight J i z = capHeight J j z) :
    z ∈ J i ∩ J j := by
  have key : ∀ {i j : ι}, cell (J j) ⊂ cell (J i) → z ∈ cell (J i) → z ∈ cell (J j) →
      capHeight J i z = capHeight J j z → z ∈ J i ∩ J j := fun {i j} hs hi hj he => by
    have hi' : z ∈ J i := hi.resolve_left fun hz => (capHeight_lt_of_ssubset hJ hs hz).ne' he
    refine ⟨hi', hj.resolve_left fun hz => disjoint_left.1 (disjoint_inside (J i)) ?_ hi'⟩
    rw [← (hJ j).interior_cell] at hz
    rw [← (hJ i).interior_cell]
    exact interior_mono hs.1 hz
  rcases cell_cases_of_subsingleton (hJ i) (hJ j) h with h₁ | h₁ | h₁
  · exact key h₁ hi hj he
  · exact inter_comm (J j) _ ▸ key h₁ hj hi he.symm
  · exact h₁ ⟨hi, hj⟩

end FurtherTheory.TameDisc

/-
The first level curve about the hole of a plane annulus.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CellFilling

/-!
# Fillings next to the hole of an annulus

Let the finitely many Jordan curves in the open annulus `1 < ‖z‖ < 2` carry the level `t` of a
function which is below `t` on the inner rim and at most `t` on the outer one. If the curves
that do not wind about the hole fill in `S`, replacing the map on their cells pushes the region
between the inner rim and the first curve about the hole, or the whole annulus if there is none,
into the lower side, without moving the two boundary circles. If there is none, it does not
move some arc across either.

## Main results

* `Jordan.exists_annulus_filling`

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Function Topology Filter

noncomputable section

namespace Jordan

/-- The cell of a round circle is the round disc. -/
theorem cell_sphere {r : ℝ} (hr : 0 < r) : cell (sphere (0 : ℂ) r) = closedBall 0 r := by
  rw [cell, inside_sphere hr, ball_union_sphere]

/-- A Jordan curve off the round disc winds about its centre or has a cell off it. -/
theorem IsJordanCurve.closedBall_subset_or_disjoint {C : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Disjoint C (closedBall 0 r)) :
    closedBall (0 : ℂ) r ⊆ inside C ∨ Disjoint (cell C) (closedBall 0 r) := by
  by_cases h0 : (0 : ℂ) ∈ inside C
  · exact Or.inl (subset_inside_of_isPreconnected (convex_closedBall _ _).isPreconnected h.symm
      (mem_closedBall_self hr) h0)
  · refine Or.inr (disjoint_union_left.2 ⟨disjoint_left.2 fun z hz hzB => h0 ?_, h⟩)
    exact subset_inside_of_isPreconnected (convex_closedBall _ _).isPreconnected h.symm hzB hz
      (mem_closedBall_self hr)

variable {M : Type*} [TopologicalSpace M]

/-- **The annulus pushed into the lower side up to the first curve about the hole.** -/
theorem exists_annulus_filling {a : ℂ → M} {g : ℂ → ℝ} {t : ℝ}
    (ha : ContinuousOn a (closedBall 0 2 \ ball 0 1))
    (hg : ContinuousOn g (closedBall 0 2 \ ball 0 1)) {𝒞 : Set (Set ℂ)}
    (hfin : 𝒞.Finite) (hC : ∀ C ∈ 𝒞, IsJordanCurve C) (hd : 𝒞.PairwiseDisjoint id)
    (hin : ∀ C ∈ 𝒞, C ⊆ ball 0 2 \ closedBall 0 1)
    (hlev : ∀ z ∈ ball (0 : ℂ) 2 \ closedBall 0 1, g z = t → z ∈ ⋃₀ 𝒞)
    (hgC : ∀ C ∈ 𝒞, ∀ z ∈ C, g z = t) (hinner : ∀ z ∈ sphere (0 : ℂ) 1, g z < t)
    (houter : ∀ z ∈ sphere (0 : ℂ) 2, g z ≤ t) {S lo : Set M}
    (hlo : ∀ z ∈ closedBall (0 : ℂ) 2 \ ball 0 1, g z ≤ t → a z ∈ lo) (hSlo : S ⊆ lo)
    (hfill : ∀ C ∈ 𝒞, (0 : ℂ) ∉ inside C → HasFilling a C S) :
    ∃ J, (J = sphere 0 2 ∨ J ∈ 𝒞 ∧ closedBall (0 : ℂ) 1 ⊆ inside J) ∧ ∃ F : ℂ → M,
      ContinuousOn F (cell J \ ball 0 1) ∧ MapsTo F (cell J \ ball 0 1) lo ∧
      EqOn F a (sphere 0 1 ∪ J) ∧ (J = sphere 0 2 → ∃ p : Path (1 : ℂ) 2,
        (∀ r, p r ∈ closedBall (0 : ℂ) 2 \ ball 0 1) ∧ EqOn F a (range p)) := by
  have hdB : ∀ C ∈ 𝒞, Disjoint C (closedBall 0 1) := fun C hC' =>
    disjoint_left.2 fun z hz => (hin C hC' hz).2
  -- the first curve about the hole
  obtain ⟨J, hJmem, hJmin⟩ :=
    ((hfin.subset (sep_subset 𝒞 fun C => (0 : ℂ) ∈ inside C)).insert (sphere 0 2))
      |>.exists_minimalFor cell _ ⟨sphere 0 2, mem_insert _ _⟩
  have hJ : IsJordanCurve J := hJmem.elim (fun h => h ▸ isJordanCurve_sphere two_pos)
    fun h => hC J h.1
  have hBJ : closedBall (0 : ℂ) 1 ⊆ inside J := by
    rcases hJmem with rfl | ⟨h, h0⟩
    · rw [inside_sphere two_pos]
      exact closedBall_subset_ball one_lt_two
    · exact (IsJordanCurve.closedBall_subset_or_disjoint zero_le_one (hdB J h)).resolve_right
        fun hd' => hd'.le_bot ⟨inside_subset_cell J h0, mem_closedBall_self zero_le_one⟩
  have hJ2 : cell J ⊆ closedBall 0 2 := by
    rcases hJmem with rfl | ⟨h, -⟩
    · rw [cell_sphere two_pos]
    · obtain ⟨x, hx⟩ := (hC J h).nonempty
      have hsub := (isJordanCurve_sphere two_pos).cell_subset_inside_of_mem (hC J h)
        (disjoint_left.2 fun z hz hzS => by
          have := (hin J h hz).1
          rw [mem_ball_zero_iff] at this
          rw [mem_sphere_zero_iff_norm] at hzS
          exact this.ne hzS) hx (by rw [cell_sphere two_pos]; exact ball_subset_closedBall (hin J h hx).1)
      rw [inside_sphere two_pos] at hsub
      exact hsub.trans ball_subset_closedBall
  have hKR : cell J \ ball (0 : ℂ) 1 ⊆ closedBall 0 2 \ ball 0 1 := sdiff_subset_sdiff_left hJ2
  -- the curves before it fill
  set 𝒲 : Set (Set ℂ) := {C ∈ 𝒞 | C ⊆ inside J} with h𝒲
  have hJd : ∀ C ∈ 𝒲, Disjoint C J := fun C hC' =>
    (disjoint_inside J).mono_left hC'.2
  have hW : ∀ C ∈ 𝒲, cell C ⊆ inside J \ closedBall 0 1 ∧ HasFilling a C S := by
    rintro C ⟨hC𝒞, hCin⟩
    obtain ⟨x, hx⟩ := (hC C hC𝒞).nonempty
    have hsub : cell C ⊆ inside J := hJ.cell_subset_inside_of_mem (hC C hC𝒞)
      (hJd C ⟨hC𝒞, hCin⟩) hx (inside_subset_cell J (hCin hx))
    have h0 : (0 : ℂ) ∉ inside C := fun h0 => by
      have hle : cell C ⊆ cell J := hsub.trans (inside_subset_cell J)
      have := hJmin (mem_insert_of_mem _ ⟨hC𝒞, h0⟩) hle
      obtain ⟨y, hy⟩ := hJ.nonempty
      exact (disjoint_inside J).le_bot ⟨hsub (this (subset_cell J hy)), hy⟩
    refine ⟨fun z hz => ⟨hsub hz, fun hzB => ?_⟩, hfill C hC𝒞 h0⟩
    rcases IsJordanCurve.closedBall_subset_or_disjoint zero_le_one (hdB C hC𝒞) with h | h
    · exact h0 (h (mem_closedBall_self zero_le_one))
    · exact h.le_bot ⟨hz, hzB⟩
  have h𝒲fin : 𝒲.Finite := hfin.subset (sep_subset 𝒞 _)
  obtain ⟨ℐ, hℐW, hℐd, hcovW⟩ := exists_outermost h𝒲fin (fun C hC' => hC C hC'.1)
    (hd.subset (sep_subset 𝒞 _))
  have hℐfin : ℐ.Finite := h𝒲fin.subset hℐW
  -- what is left is below the level
  set D := (inside J \ closedBall 0 1) \ ⋃ C ∈ ℐ, cell C
  have hU : IsPreconnected (inside J \ closedBall (0 : ℂ) 1) := by
    have := (isJordanCurve_sphere one_pos).isPreconnected_diff_cell hJ.isOpen_inside
      hJ.isConnected_inside.isPreconnected (by rwa [cell_sphere one_pos])
    rwa [cell_sphere one_pos] at this
  have hDc : IsPreconnected D := isPreconnected_diff_cells
    (hJ.isOpen_inside.sdiff isClosed_closedBall) hU hℐfin (fun C hC' => hC C (hℐW hC').1)
    (fun C hC' => (hW C (hℐW hC')).1) hℐd
  have hinJ : inside J ⊆ ball (0 : ℂ) 2 := by
    rw [← hJ.interior_cell, ← interior_closedBall (0 : ℂ) two_ne_zero]
    exact interior_mono hJ2
  have hDt : ∀ z ∈ D, g z ≠ t := by
    rintro z ⟨⟨hz, hzB⟩, hzU⟩ hzt
    obtain ⟨C, hC𝒞, hzC⟩ := hlev z ⟨hinJ hz, hzB⟩ hzt
    have hCJ : Disjoint C J := by
      rcases hJmem with rfl | ⟨h, -⟩
      · refine disjoint_left.2 fun w hw hwS => ?_
        have := (hin C hC𝒞 hw).1
        rw [mem_ball_zero_iff] at this
        rw [mem_sphere_zero_iff_norm] at hwS
        exact this.ne hwS
      · exact hd hC𝒞 h fun e => (disjoint_inside J).le_bot ⟨hz, e ▸ hzC⟩
    have hCW : C ∈ 𝒲 := ⟨hC𝒞, subset_inside_of_isPreconnected (hC C hC𝒞).isPreconnected
      hCJ hzC hz⟩
    obtain ⟨E, hE, hCE⟩ := hcovW C hCW
    exact hzU (mem_biUnion hE (hCE (subset_cell C hzC)))
  obtain ⟨w, hwD, hwt⟩ : ∃ w ∈ D, g w < t := by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hO : IsOpen (inside J \ ⋃ C ∈ ℐ, cell C) := hJ.isOpen_inside.sdiff
      (hℐfin.isClosed_biUnion fun C hC' => (hC C (hℐW hC').1).isCompact_cell.isClosed)
    have h1O : (1 : ℂ) ∈ inside J \ ⋃ C ∈ ℐ, cell C := by
      refine ⟨hBJ (sphere_subset_closedBall h1), ?_⟩
      simp only [mem_iUnion, not_exists]
      exact fun C hC' h => ((hW C (hℐW hC')).1 h).2 (sphere_subset_closedBall h1)
    have hpath : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 1)
        (𝓝[closedBall (0 : ℂ) 2 \ ball 0 1] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_lt_two] with r hr
        simp [abs_of_pos (one_pos.trans hr.1), hr.1.le, hr.2.le]
    have e1 : ∀ᶠ r : ℝ in 𝓝[>] 1, g r < t :=
      (((hg 1 ⟨by simp, by simp⟩).tendsto).comp hpath).eventually_lt_const (hinner 1 h1)
    have e2 : ∀ᶠ r : ℝ in 𝓝[>] 1, (r : ℂ) ∈ inside J \ ⋃ C ∈ ℐ, cell C :=
      (hpath.mono_right nhdsWithin_le_nhds).eventually (hO.mem_nhds h1O)
    obtain ⟨r, hr1, hr2, hr3⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    refine ⟨r, ⟨⟨hr2.1, ?_⟩, hr2.2⟩, hr1⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_pos.trans hr3), not_le]
    exact hr3
  have hDsub : D ⊆ closedBall 0 2 \ ball 0 1 := fun z hz =>
    ⟨hJ2 (inside_subset_cell J hz.1.1), fun h => hz.1.2 (ball_subset_closedBall h)⟩
  have hside : ∀ z ∈ D, g z ≤ t := fun z hz => by
    by_contra! h
    obtain ⟨v, hv, hvt⟩ := hDc.intermediate_value hwD hz (hg.mono hDsub) ⟨hwt.le, h.le⟩
    exact hDt v hv hvt
  obtain ⟨F, hF, hFlo, hFa⟩ := exists_continuousOn_fillings
    (hJ.isCompact_cell.isClosed.sdiff isOpen_ball) (ha.mono hKR) hℐfin
    (fun C hC' => hC C (hℐW hC').1) hℐd (fun C hC' => (hW C (hℐW hC')).2) hSlo
    fun z hz hzU => hlo z (hKR hz) (by
      rcases hz.1 with hzi | hzJ
      · by_cases hzB : z ∈ closedBall (0 : ℂ) 1
        · exact (hinner z (mem_closedBall.1 hzB |>.eq_or_lt.resolve_right hz.2)).le
        · exact hside z ⟨⟨hzi, hzB⟩, hzU⟩
      · rcases hJmem with rfl | ⟨h, -⟩
        exacts [houter z hzJ, (hgC J h z hzJ).le])
  refine ⟨J, hJmem.imp id fun h => ⟨h.1, hBJ⟩, F, hF, hFlo, fun z hz => hFa ⟨?_, ?_⟩, ?_⟩
  · rcases hz with hz | hz
    · exact ⟨inside_subset_cell J (hBJ (sphere_subset_closedBall hz)), fun h => by
        rw [mem_ball] at h
        rw [mem_sphere] at hz
        exact h.ne hz⟩
    · refine ⟨subset_cell J hz, fun h => (disjoint_inside J).le_bot
        ⟨hBJ (ball_subset_closedBall h), hz⟩⟩
  · simp only [mem_iUnion, not_exists]
    intro C hC' hzC
    have := (hW C (hℐW hC')).1 (inside_subset_cell C hzC)
    rcases hz with hz | hz
    exacts [this.2 (sphere_subset_closedBall hz), (disjoint_inside J).le_bot ⟨this.1, hz⟩]
  · rintro rfl
    -- an arc across that misses the cells
    set X := (cell (sphere (0 : ℂ) 2) \ ball 0 1) \ ⋃ C ∈ ℐ, cell C with hX
    have hDX : D ⊆ X := fun z hz =>
      ⟨⟨inside_subset_cell _ hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩, hz.2⟩
    have hcl : IsClosed (⋃ C ∈ ℐ, cell C) :=
      hℐfin.isClosed_biUnion fun C hC' => (hC C (hℐW hC').1).isCompact_cell.isClosed
    have hDo : IsOpen D := (hJ.isOpen_inside.sdiff isClosed_closedBall).sdiff hcl
    have hDp : IsPathConnected D :=
      hDo.isConnected_iff_isPathConnected.1 ⟨⟨w, hwD⟩, hDc⟩
    have hend : ∀ e : ℝ, e = 1 ∨ e = 2 → ∃ r : ℝ, (r : ℂ) ∈ D ∧ JoinedIn X (e : ℂ) r := by
      intro e he
      have heU : (e : ℂ) ∉ ⋃ C ∈ ℐ, cell C := by
        simp only [mem_iUnion, not_exists]
        intro C hC' h
        obtain ⟨h1, h2⟩ := (hW C (hℐW hC')).1 h
        rw [inside_sphere two_pos, mem_ball_zero_iff] at h1
        rcases he with rfl | rfl
        · exact h2 (by simp)
        · simp at h1
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ heU
      obtain ⟨r, hr1, hr2, hre⟩ : ∃ r : ℝ, 1 < r ∧ r < 2 ∧ |r - e| < ε := by
        have h4 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) one_half_pos
        have h5 := min_le_right (ε / 2) (1 / 2)
        have h6 := min_le_left (ε / 2) (1 / 2)
        rcases he with rfl | rfl
        · exact ⟨1 + min (ε / 2) (1 / 2), by linarith, by linarith,
            by rw [add_sub_cancel_left, abs_of_pos h4]; linarith⟩
        · exact ⟨2 - min (ε / 2) (1 / 2), by linarith, by linarith,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos h4]; linarith⟩
      have hmem : ∀ v ∈ uIcc e r, (v : ℂ) ∈ X := fun v hv => by
        have hv12 : v ∈ Icc (1 : ℝ) 2 := by
          rcases he with rfl | rfl <;> rcases mem_uIcc.1 hv with h | h <;>
            constructor <;> linarith
        refine ⟨?_, hεU (mem_ball.2 ?_)⟩
        · rw [cell_sphere two_pos]
          exact ⟨by simp [abs_of_pos (one_pos.trans_le hv12.1), hv12.2],
            by simp [abs_of_pos (one_pos.trans_le hv12.1), hv12.1]⟩
        · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact (abs_sub_left_of_mem_uIcc hv).trans_lt hre
      refine ⟨r, ⟨⟨?_, ?_⟩, (hmem r right_mem_uIcc).2⟩,
        (((convex_uIcc e r).isPathConnected nonempty_uIcc).image Complex.continuous_ofReal).joinedIn _ (mem_image_of_mem _ left_mem_uIcc) _
          (mem_image_of_mem _ right_mem_uIcc) |>.mono (image_subset_iff.2 hmem)⟩
      · rw [inside_sphere two_pos]
        simp [abs_of_pos (one_pos.trans hr1), hr2]
      · simp [abs_of_pos (one_pos.trans hr1), hr1]
    obtain ⟨r₁, hr₁, h₁⟩ := hend 1 (Or.inl rfl)
    obtain ⟨r₂, hr₂, h₂⟩ := hend 2 (Or.inr rfl)
    have hjoin := (h₁.trans ((hDp.joinedIn _ hr₁ _ hr₂).mono hDX)).trans h₂.symm
    simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at hjoin
    obtain ⟨p, hp⟩ := hjoin
    exact ⟨p, fun s => cell_sphere two_pos ▸ (hp s).1, forall_mem_range.2 fun s =>
      hFa ⟨(hp s).1, fun h => (hp s).2 (iUnion₂_mono (fun C _ => inside_subset_cell C) h)⟩⟩

end Jordan

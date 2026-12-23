/-
An exchange of one circle of a system is made by isotopies and handleslides.
-/
import Canon.Lemmas.FloerAnalysis.MOV.RadialIsotopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ExchangeModel

/-!
# Exchanges are chains of moves

In the plane model of an exchange the old circle is at the origin, the new one is the round circle
of radius `3 · 12 ^ m`, and the marked points are outside.  If the disc has no further puncture
the radial isotopy carries the old circle to the new one, and otherwise the nested circles give
`m` handleslides through systems.

## Main results

* `FloerAnalysis.MOV.IsExchange.systemsJoined`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ω X]
  {n : ℕ} {avoid : Set X} {γ : Fin n → Circle → X} {j : Fin n} {J : Set X}

/-- Each nested circle of an exchange model, with the other circles, is a system. -/
private theorem isSystem_nestedFamily (hγ : IsSystem avoid γ) (M : ExchangeModel γ j J)
    (hb : ∀ z ∉ M.P, ‖z‖ ≤ nestedRadius M.m → M.f z ∉ avoid) {k : ℕ} (hk : k ≤ M.m) :
    IsSystem avoid (nestedFamily M.f γ j k) := by
  rcases k with _ | k
  · rwa [nestedFamily_zero]
  set r := nestedRadius (k + 1) with hr
  have hr0 : 0 < r := nestedRadius_pos _
  have hrm : r ≤ nestedRadius M.m := nestedRadius_mono hk
  have hsub : sphere (0 : ℂ) r ⊆ M.Pᶜ := fun z hz hzP => by
    rw [mem_sphere_zero_iff_norm] at hz
    obtain ⟨l, -, rfl⟩ := M.eq_axisPoint z hzP (hz.trans_le hrm)
    rcases norm_axisPoint_cases l (k + 1) with h | h <;> linarith
  have hγf : ∀ l, Disjoint (range (γ l)) (M.f '' M.Pᶜ) := fun l => by
    rw [M.image_compl]
    exact disjoint_compl_right.mono_left (subset_iUnion (fun i => range (γ i)) l)
  have hrg : range (nestedFamily M.f γ j (k + 1) j) = M.f '' sphere 0 r :=
    range_nestedFamily_self _ _ _ _
  refine ⟨fun i => ?_, fun i l hil => ?_, fun i => ?_, ?_⟩
  · rcases eq_or_ne i j with rfl | hi
    · rw [nestedFamily, if_neg k.succ_ne_zero, Function.update_self]
      exact isSmoothEmbedding_roundCircle M.finite_P.isClosed.isOpen_compl hr0 hsub M.contMDiffOn
        M.injective_mfderiv (M.injOn.mono hsub)
    · rw [nestedFamily_of_ne _ _ _ hi]
      exact hγ.isSmoothEmbedding i
  · simp only
    rcases eq_or_ne i j with rfl | hi
    · rw [hrg, nestedFamily_of_ne _ _ _ hil.symm]
      exact ((hγf l).mono_right (image_mono hsub)).symm
    · rw [nestedFamily_of_ne _ _ _ hi]
      rcases eq_or_ne l j with rfl | hl
      · rw [hrg]
        exact (hγf i).mono_right (image_mono hsub)
      · rw [nestedFamily_of_ne _ _ _ hl]
        exact hγ.disjoint hil
  · rcases eq_or_ne i j with rfl | hi
    · rw [hrg, Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩
      exact hb z (hsub hz) ((mem_sphere_zero_iff_norm.1 hz).trans_le hrm)
    · rw [nestedFamily_of_ne _ _ _ hi]
      exact hγ.disjoint_avoid i
  -- the complement is the old circle with the two parts which adhere to it
  set Vi := M.f '' (ball 0 r \ M.P) with hVi
  set Vo := M.f '' ((closedBall 0 r)ᶜ \ M.P) with hVo
  have hVi_conn : IsPreconnected Vi :=
    (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) isOpen_ball (convex_ball _ _).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint) M.finite_P).image _
      (M.contMDiffOn.continuousOn.mono fun z hz => hz.2)
  have hVo_conn : IsPreconnected Vo :=
    (isPreconnected_compl_closedBall_diff hr0 M.finite_P).image _
      (M.contMDiffOn.continuousOn.mono fun z hz => hz.2)
  have hci : range (γ j) ⊆ closure Vi := by
    rw [← M.image_end_zero]
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hζ
    have hend := M.isSmoothEnd 0 (Nat.zero_le _)
    have hc : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ) * ζ) (𝓝[>] 0) (𝓝 ζ) := by
      have h : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * ζ :=
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hat : ContinuousAt (M.A 0) ζ := (hend.contMDiffOn.contMDiffAt
      ((isOpen_unitAnnulus _).mem_nhds (show |‖ζ‖ - 1| <
        M.ε 0 by simp [hζ, hend.pos]))).continuousAt
    refine mem_closure_of_tendsto (hat.tendsto.comp hc) ?_
    have hP : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) r ∧ z ∉ M.P \ {0} :=
      (isOpen_ball.eventually_mem (mem_ball_self hr0)).and
        ((M.finite_P.subset sdiff_subset).isClosed.isOpen_compl.eventually_mem (by simp))
    have h0 : Tendsto (fun t : ℝ => (t : ℂ) * ζ) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => (t : ℂ) * ζ := Complex.continuous_ofReal.mul continuous_const
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [h0.eventually hP, Ioo_mem_nhdsGT hend.pos] with t ht hte
    have hn : ‖((1 + t : ℝ) : ℂ) * ζ‖ = 1 + t := by
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [hte.1])]
    have hne : (t : ℂ) * ζ ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hte.1.ne') (norm_pos_iff.1 (hζ ▸ one_pos))
    refine ⟨(t : ℂ) * ζ, ⟨ht.1, fun h => ht.2 ⟨h, hne⟩⟩, ?_⟩
    rw [Function.comp_apply, hend.eq _ (show |‖_‖ - 1| < _ by
      rw [hn, add_sub_cancel_left, abs_of_pos hte.1]; exact hte.2) (by rw [hn]; linarith [hte.1]),
      axisPoint, if_pos rfl, zero_add, radialMap, hn, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul]
    congr 3
    have : (1 + t : ℝ) ≠ 0 := by linarith [hte.1]
    field_simp
    ring
  have hco : range (γ j) ⊆ closure Vo := (M.subset_closure_outside r).trans
    (closure_mono (image_mono fun z hz =>
      ⟨fun h => hz.1.not_ge (mem_closedBall_zero_iff.1 h), hz.2⟩))
  obtain ⟨x, hx⟩ : (range (γ j)).Nonempty := range_nonempty _
  have key : (⋃ i, range (nestedFamily M.f γ j (k + 1) i))ᶜ =
      (Vi ∪ range (γ j)) ∪ (Vo ∪ range (γ j)) := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_union]
    constructor
    · intro h
      by_cases hy : y ∈ range (γ j)
      · exact Or.inl (Or.inr hy)
      have hyU : y ∈ M.f '' M.Pᶜ := by
        rw [M.image_compl, mem_compl_iff, mem_iUnion, not_exists]
        intro i hi
        rcases eq_or_ne i j with rfl | hij
        · exact hy hi
        · exact h i (nestedFamily_of_ne M.f γ (k + 1) hij ▸ hi)
      obtain ⟨z, hz, rfl⟩ := hyU
      rcases lt_trichotomy ‖z‖ r with h' | h' | h'
      · exact Or.inl (Or.inl ⟨z, ⟨mem_ball_zero_iff.2 h', hz⟩, rfl⟩)
      · exact absurd (hrg.symm ▸ ⟨z, mem_sphere_zero_iff_norm.2 h', rfl⟩) (h j)
      · exact Or.inr (Or.inl ⟨z, ⟨fun hc => h'.not_ge (mem_closedBall_zero_iff.1 hc), hz⟩, rfl⟩)
    · rintro ((⟨z, hz, rfl⟩ | hy) | (⟨z, hz, rfl⟩ | hy)) i hi
      all_goals rcases eq_or_ne i j with rfl | hij
      all_goals first
        | rw [nestedFamily_of_ne _ _ _ hij] at hi
        | rw [hrg] at hi
      all_goals first
        | exact Set.disjoint_left.1 (hγ.disjoint hij) hi hy
        | exact Set.disjoint_left.1 (hγf i) hi ⟨z, hz.2, rfl⟩
        | exact Set.disjoint_left.1 (hγf i) hy (image_mono hsub hi)
        | skip
      all_goals
        obtain ⟨w, hw, hwe⟩ := hi
        rw [M.injOn (hsub hw) hz.2 hwe, mem_sphere_zero_iff_norm] at hw
        rcases hz with ⟨hz, -⟩
        simp [hw] at hz
  rw [key]
  exact (hVi_conn.subset_closure subset_union_left (union_subset subset_closure hci)).union x
    (Or.inr hx) (Or.inr hx)
    (hVo_conn.subset_closure subset_union_left (union_subset subset_closure hco))

/-- An exchange of one circle of a system on a compact connected Riemann surface, as many circles
as the genus, is made by isotopies and handleslides off the marked points through systems. -/
theorem IsExchange.systemsJoined [CompactSpace X] {γ' : Fin n → Circle → X}
    (hX : Surface.IsOfType X n 0 0) (h : IsExchange avoid γ γ') : SystemsJoined avoid γ γ' := by
  obtain ⟨hγ, hγ', j, hl, hd, C, hC, hsub, hdis⟩ := h
  have hcd : ∀ l, Disjoint (range (γ' j)) (range (γ l)) := fun l => by
    rcases eq_or_ne l j with rfl | hlj
    · exact hd
    · rw [← hl l hlj]; exact hγ'.disjoint hlj.symm
  have hunion : (⋃ l ∈ ({j}ᶜ : Set (Fin n)), range (γ l)) ∪ range (γ' j) =
      ⋃ i, range (γ' i) := by
    apply Subset.antisymm
    · refine union_subset (iUnion₂_subset fun l hlj => ?_)
        (subset_iUnion (fun i => range (γ' i)) j)
      rw [← hl l hlj]
      exact subset_iUnion (fun i => range (γ' i)) l
    · refine iUnion_subset fun i => ?_
      rcases eq_or_ne i j with rfl | hi
      · exact subset_union_right
      · rw [hl i hi]
        exact subset_union_of_subset_left (subset_biUnion_of_mem (u := fun l => range (γ l)) hi) _
  obtain ⟨M, hM⟩ := exists_exchangeModel hX hγ (hγ'.isSmoothEmbedding j) hcd
    (hunion ▸ hγ'.isPreconnected_compl) hC hdis
  have hb : ∀ z ∉ M.P, ‖z‖ ≤ nestedRadius M.m → M.f z ∉ avoid :=
    fun z hz hle hmem => hM z hz hle (hsub hmem)
  rcases Nat.eq_zero_or_pos M.m with hm | hm
  · refine .single ⟨hγ, hγ', Or.inl (isSmoothCircleIsotopy_radial
      (fun i => ⟨hγ.isSmoothEmbedding i, hγ.disjoint_avoid i⟩) hγ.disjoint
      M.finite_P.isClosed M.contMDiffOn M.injective_mfderiv M.injOn
      (fun l => by
        rw [M.image_compl]
        exact disjoint_compl_right.mono_left (subset_iUnion (fun i => range (γ i)) l))
      (by simpa [axisPoint] using M.isSmoothEnd 0 (Nat.zero_le _)) M.image_end_zero
      (nestedRadius_pos M.m) (fun z hz hle => ?_) hb hl M.image_sphere.symm)⟩
    obtain ⟨k, hk, rfl⟩ := M.eq_axisPoint z hz hle
    obtain rfl : k = 0 := by omega
    exact if_pos rfl
  have hchain : ∀ k ≤ M.m, SystemsJoined avoid γ (nestedFamily M.f γ j k) := by
    intro k
    induction k with
    | zero => intro; rw [nestedFamily_zero]; exact .refl avoid γ
    | succ k ih =>
      intro hk
      refine (ih (Nat.le_of_succ_le hk)).trans (.single
        ⟨isSystem_nestedFamily hγ M hb (Nat.le_of_succ_le hk), isSystem_nestedFamily hγ M hb hk,
          Or.inr ?_⟩)
      exact isSmoothHandleslide_nestedFamily M.finite_P.isClosed M.contMDiffOn M.injective_mfderiv
        M.injOn M.isSmoothEnd M.image_end_zero M.image_end hγ.disjoint
        (fun l => by
          rw [M.image_compl]
          exact disjoint_compl_right.mono_left (subset_iUnion (fun i => range (γ i)) l))
        M.eq_axisPoint (fun l => (hγ.disjoint_avoid l).symm) hb (Nat.lt_of_succ_le hk)
  obtain ⟨k, hk⟩ : ∃ k, M.m = k + 1 := ⟨M.m - 1, by omega⟩
  have hlast := isSystem_nestedFamily hγ M hb le_rfl
  refine (hchain M.m le_rfl).trans (.single ⟨hlast, hγ', Or.inl
    (hlast.isSmoothCircleIsotopy (congrArg range (funext fun i => ?_)))⟩)
  simp only [Function.comp_apply]
  rcases eq_or_ne i j with rfl | hi
  · rw [hk, range_nestedFamily_self, ← hk, M.image_sphere]
  · rw [nestedFamily_of_ne _ _ _ hi, hl i hi]

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

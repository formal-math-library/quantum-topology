/-
Complete systems of circles stay complete when one circle is moved inside a disc with one hole.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Systems changed in a disc

A surface carries a complete system and a map of a round disc with one hole bounded by one of its
circles, and a second circle is moved inside the disc by a homeomorphism of the plane that is the
identity off the open disc, so that it ends off the hole.  The new system is complete: a component
of its complement with compact closure would, with the disc added, hold one of the old system.

## Main results

* `FarFloer.Sutured.isCompleteSystem_update_of_discChange`: the new system is complete.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured.Slides (IsCompleteSystem)

/-- A connected set in the plane that holds a round annulus around a closed disc inside it, or
misses the disc, stays connected without the disc. -/
private theorem isPreconnected_sdiff_closedBall {C : Set ℂ} (hC : IsPreconnected C) {c : ℂ}
    {ρ ρ₁ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < ρ₁)
    (hCB : (C ∩ closedBall c ρ).Nonempty → ball c ρ₁ ⊆ C) :
    IsPreconnected (C \ closedBall c ρ) := by
  rcases (C ∩ closedBall c ρ).eq_empty_or_nonempty with h | h
  · rwa [(disjoint_iff_inter_eq_empty.2 h).sdiff_eq_left]
  have hA : IsPreconnected (ball c ρ₁ \ closedBall c ρ) := by
    have he : ball c ρ₁ \ closedBall c ρ =
        (fun x : ℝ × ℝ => c + (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) ''
          (Ioo ρ ρ₁ ×ˢ univ) := by
      ext z
      simp only [Set.mem_sdiff, mem_ball, mem_closedBall, dist_eq_norm, not_le, mem_image, mem_prod,
        mem_Ioo, mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨‖z - c‖, Complex.arg (z - c), ⟨h₂, h₁⟩, ?_⟩
        rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
      · rintro ⟨s, θ, ⟨hs, hs'⟩, rfl⟩
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hρ.trans hs.le)]
        exact ⟨hs', hs⟩
    rw [he]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have key : ∀ u v, IsOpen u → IsOpen v → C \ closedBall c ρ ⊆ u ∪ v →
      (C \ closedBall c ρ) ∩ (u ∩ v) = ∅ → ball c ρ₁ \ closedBall c ρ ⊆ u →
      C \ closedBall c ρ ⊆ u := by
    intro u v hu hv hcov hd hA'
    have h' := isPreconnected_iff_subset_of_disjoint.1 hC (u ∪ ball c ρ₁) (v \ closedBall c ρ)
      (hu.union isOpen_ball) (hv.sdiff isClosed_closedBall) (fun x hx => ?_) (by
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hx, hxu, hxv, hxH⟩
        exact (Set.eq_empty_iff_forall_notMem.1 hd) x
          ⟨⟨hx, hxH⟩, hxu.elim id fun hxB => hA' ⟨hxB, hxH⟩, hxv⟩)
    · rcases h' with h' | h'
      · exact fun x hx => (h' hx.1).elim id fun hxB => hA' ⟨hxB, hx.2⟩
      · obtain ⟨y, hy, hyH⟩ := h
        exact absurd hyH (h' hy).2
    · by_cases hxH : x ∈ closedBall c ρ
      · exact Or.inl (Or.inr (closedBall_subset_ball hρ₁ hxH))
      · exact (hcov ⟨hx, hxH⟩).imp Or.inl fun hxv => ⟨hxv, hxH⟩
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov hd => ?_
  have hAC : ball c ρ₁ \ closedBall c ρ ⊆ C \ closedBall c ρ :=
    sdiff_subset_sdiff_left (hCB h)
  rcases isPreconnected_iff_subset_of_disjoint.1 hA u v hu hv (hAC.trans hcov)
      (subset_empty_iff.1 ((inter_subset_inter_left _ hAC).trans hd.le)) with hA' | hA'
  · exact Or.inl (key u v hu hv hcov hd hA')
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hA')

/-- An injective immersion of an open piece of the plane in a surface carries neighbourhoods to
neighbourhoods. -/
private theorem image_mem_nhds_of_injOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {z : ℂ} {s : Set ℂ}
    (hs : s ∈ 𝓝 z) (hsU : s ⊆ U) : P '' s ∈ 𝓝 (P z) := by
  obtain ⟨e, hes, -, rfl, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_injOn (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (n := ∞) hU hinj
      fun w hw => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hU.mem_nhds hw) fun y hy => hP.contMDiffAt (hU.mem_nhds hy))
        (by
          let T : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P w
          exact ⟨hPd w hw, LinearMap.surjective_of_injective (f := T.toLinearMap) (hPd w hw)⟩)
  exact e.image_mem_nhds (hes ▸ hsU (mem_of_mem_nhds hs)) hs

/-- **A circle moved in a disc with a hole keeps a system complete.** -/
theorem isCompleteSystem_update_of_discChange {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ X] [T2Space X] {n : ℕ} {γ : Fin n → Circle → X}
    (hγ : IsCompleteSystem γ) {i j : Fin n}
    (hij : i ≠ j) {δ : Circle → X} (hδs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ)
    {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hPd : ∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    {o c : ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (hin : ‖c - o‖ + ρ < R)
    (hsub : closedBall o R \ ball c ρ ⊆ U) (hi : P '' sphere c ρ = range (γ i))
    (hmiss : ∀ l, l ≠ i → l ≠ j →
      Disjoint (P '' (closedBall o R \ ball c ρ)) (range (γ l)))
    (G : ℂ ≃ₜ ℂ) (hGfix : ∀ z ∉ ball o R, G z = z)
    (hG : ∀ z ∈ closedBall o R \ ball c ρ, P z ∈ range (γ j) → G z ∉ closedBall c ρ)
    (hδ : range δ = range (γ j) \ P '' (closedBall o R \ ball c ρ) ∪
      P '' (G '' {z | z ∈ closedBall o R \ ball c ρ ∧ P z ∈ range (γ j)})) :
    IsCompleteSystem (update γ j δ) := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set H := closedBall c ρ with hH
  set Δ := closedBall o R \ ball c ρ with hΔ
  set σ := {z | z ∈ Δ ∧ P z ∈ range (γ j)} with hσ
  set J := G '' σ with hJ
  have hγc : ∀ l, IsClosed (range (γ l)) := fun l =>
    (isCompact_range (hγ.isSmoothEmbedding l).contMDiff.continuous).isClosed
  have hPc : ContinuousOn P U := hP.continuousOn
  have hΔc : IsCompact Δ := (isCompact_closedBall o R).diff isOpen_ball
  have hPΔ : IsCompact (P '' Δ) := hΔc.image_of_continuousOn (hPc.mono hsub)
  have hσc : IsCompact σ := hΔc.of_isClosed_subset
    ((hPc.mono hsub).preimage_isClosed_of_isClosed hΔc.isClosed (hγc j)) (fun z hz => hz.1)
  have hmem : ∀ {y}, P y ∈ P '' Δ → y ∈ U → y ∈ Δ := fun ⟨w, hw, he⟩ hy =>
    hinj (hsub hw) hy he ▸ hw
  have hGball : ∀ z ∈ closedBall o R, G z ∈ closedBall o R := fun z hz => by
    by_contra h
    rw [G.injective (hGfix _ fun h' => h (ball_subset_closedBall h'))] at h
    exact h hz
  have hHR : H ⊆ ball o R := fun z hz => mem_ball.2 <|
    (dist_triangle z c o).trans_lt (by rw [dist_eq_norm c o]; linarith [mem_closedBall.1 hz])
  have hsph : ∀ z ∈ sphere c ρ, z ∈ Δ := fun z hz =>
    ⟨ball_subset_closedBall (hHR (sphere_subset_closedBall hz)),
      fun h => (mem_ball.1 h).ne (mem_sphere.1 hz)⟩
  have hσH : Disjoint σ H := by
    refine disjoint_left.2 fun z hz hzH => ?_
    exact disjoint_left.1 (hγ.disjoint hij) (hi ▸ mem_image_of_mem P (mem_sphere.2
      (le_antisymm (mem_closedBall.1 hzH) (not_lt.1 fun h => hz.1.2 (mem_ball.2 h))))) hz.2
  have hJH : Disjoint J H := disjoint_left.2 fun y ⟨z, hz, he⟩ hy => hG z hz.1 hz.2 (he ▸ hy)
  have hJΔ : J ⊆ Δ := fun y hy => ⟨by
    obtain ⟨z, hz, rfl⟩ := hy
    exact hGball z hz.1.1, fun h => disjoint_left.1 hJH hy (ball_subset_closedBall h)⟩
  -- the two sets of circles
  have hold : ∀ {z}, z ∈ Δ → z ∉ H → (P z ∈ ⋃ l, range (γ l) ↔ z ∈ σ) := by
    intro z hz hzH
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, h.2⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rcases eq_or_ne l j with rfl | hlj
    · exact ⟨hz, hl⟩
    rcases eq_or_ne l i with rfl | hli
    · obtain ⟨w, hw, he⟩ := hi ▸ hl
      exact absurd (hinj (hsub (hsph w hw)) (hsub hz) he ▸ sphere_subset_closedBall hw) hzH
    · exact absurd hl (disjoint_left.1 (hmiss l hli hlj) (mem_image_of_mem P hz))
  have hdisj : ∀ l, l ≠ j → Disjoint (range δ) (range (γ l)) := by
    intro l hlj
    rw [hδ, disjoint_union_left]
    refine ⟨(hγ.disjoint hlj.symm).mono_left sdiff_subset, ?_⟩
    rcases eq_or_ne l i with rfl | hli
    · rw [← hi]
      refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, he⟩
      exact disjoint_left.1 hJH hy
        (hinj (hsub (hsph w hw)) (hsub (hJΔ hy)) he ▸ sphere_subset_closedBall hw)
    · exact (hmiss l hli hlj).mono_left (image_mono hJΔ)
  have hnewΔ : ∀ {y}, y ∈ Δ → y ∉ H → y ∉ J → P y ∉ ⋃ l, range (update γ j δ l) := by
    intro y hy hyH hyJ h
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rcases eq_or_ne l j with rfl | hlj
    · rw [update_self, hδ] at hl
      rcases hl with hl | ⟨w, hw, he⟩
      · exact hl.2 (mem_image_of_mem P hy)
      · exact hyJ (hinj (hsub (hJΔ hw)) (hsub hy) he ▸ hw)
    · rw [update_of_ne hlj] at hl
      exact disjoint_left.1 (hγ.disjoint hlj) hl ((hold hy hyH).1 (mem_iUnion.2 ⟨l, hl⟩)).2
  have hnew_out : ∀ {x}, x ∉ P '' Δ →
      (x ∈ ⋃ l, range (update γ j δ l) ↔ x ∈ ⋃ l, range (γ l)) := by
    intro x hx
    simp only [mem_iUnion]
    refine exists_congr fun l => ?_
    rcases eq_or_ne l j with rfl | hlj
    · rw [update_self, hδ]
      exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd (image_mono hJΔ h) hx,
        fun h => Or.inl ⟨h, hx⟩⟩
    · rw [update_of_ne hlj]
  refine ⟨fun l => ?_, fun l l' hne => ?_, fun p hp hcomp => ?_⟩
  · rcases eq_or_ne l j with rfl | h
    · rw [update_self]; exact hδs
    · rw [update_of_ne h]; exact hγ.isSmoothEmbedding l
  · show Disjoint (range (update γ j δ l)) (range (update γ j δ l'))
    rcases eq_or_ne l j with rfl | h
    · rw [update_self, update_of_ne hne.symm]
      exact hdisj l' hne.symm
    rw [update_of_ne h]
    rcases eq_or_ne l' j with rfl | h'
    · rw [update_self]
      exact (hdisj l h).symm
    · rw [update_of_ne h']
      exact hγ.disjoint hne
  set V₀ := (⋃ l, range (γ l))ᶜ with hV₀
  set V₁ := (⋃ l, range (update γ j δ l))ᶜ with hV₁
  have hV₀o : IsOpen V₀ := (isClosed_iUnion_of_finite hγc).isOpen_compl
  have hV₁o : IsOpen V₁ := (isClosed_iUnion_of_finite fun l => IsCompact.isClosed (by
    rcases eq_or_ne l j with rfl | h
    · rw [update_self]; exact isCompact_range hδs.contMDiff.continuous
    · rw [update_of_ne h]
      exact isCompact_range (hγ.isSmoothEmbedding l).contMDiff.continuous)).isOpen_compl
  set W₁ := connectedComponentIn V₁ p with hW₁
  have hW : ∀ {s : Set X} {a b}, IsPreconnected s → s ⊆ V₁ → a ∈ s → b ∈ s →
      (a ∈ W₁ ↔ b ∈ W₁) := by
    intro s a b hs hsV ha hb
    constructor <;> intro h <;> rw [hW₁, connectedComponentIn_eq h]
    · exact hs.subset_connectedComponentIn ha hsV hb
    · exact hs.subset_connectedComponentIn hb hsV ha
  -- a round margin of the hole
  obtain ⟨t, ht, hρt⟩ := (isCompact_closedBall c ρ).exists_thickening_subset_open
    (((hσc.union (hσc.image G.continuous)).isClosed.isOpen_compl).inter (isOpen_ball :
      IsOpen (ball o R))) fun z hz => ⟨fun h => h.elim (fun h => disjoint_left.1 hσH h hz)
        (fun h => disjoint_left.1 hJH h hz), hHR hz⟩
  rw [thickening_closedBall ht hρ.le] at hρt
  set E := closedBall o R \ J with hE
  have hBE : ball c (t + ρ) ⊆ E := fun z hz =>
    ⟨ball_subset_closedBall (hρt hz).2, fun h => (hρt hz).1 (Or.inr h)⟩
  -- a component of the disc off the moved circle decides one component of the surface
  set g : ℂ → Prop := fun z => ∃ y ∈ connectedComponentIn E (G z), y ∉ H ∧ P y ∈ W₁ with hg
  have hgiff : ∀ {z y}, y ∈ connectedComponentIn E (G z) → y ∉ H → (g z ↔ P y ∈ W₁) := by
    intro z y hy hyH
    refine ⟨fun ⟨y', hy', hy'H, h⟩ => ?_, fun h => ⟨y, hy, hyH, h⟩⟩
    have hsubΔ : connectedComponentIn E (G z) \ H ⊆ Δ := fun w hw =>
      ⟨(connectedComponentIn_subset _ _ hw.1).1, fun h' => hw.2 (ball_subset_closedBall h')⟩
    refine (hW (((isPreconnected_sdiff_closedBall isPreconnected_connectedComponentIn hρ.le
      (lt_add_of_pos_left ρ ht) ?_).image P (hPc.mono (hsubΔ.trans hsub))))
      ?_ (mem_image_of_mem P ⟨hy', hy'H⟩) (mem_image_of_mem P ⟨hy, hyH⟩)).1 h
    · rintro ⟨a, ha, haH⟩
      rw [connectedComponentIn_eq ha]
      exact (convex_ball c _).isPreconnected.subset_connectedComponentIn
        (closedBall_subset_ball (lt_add_of_pos_left ρ ht) haH) hBE
    · rintro _ ⟨w, hw, rfl⟩
      exact hnewΔ (hsubΔ hw) hw.2 (connectedComponentIn_subset _ _ hw.1).2
  set Good : Set X := {x | (x ∉ P '' Δ ∧ x ∈ W₁) ∨ ∃ z ∈ Δ, P z = x ∧ g z} with hGood
  have hgood_out : ∀ {x}, x ∉ P '' Δ → (x ∈ Good ↔ x ∈ W₁) := fun {x} hx =>
    ⟨fun h => h.elim (fun h => h.2) fun ⟨z, hz, he, _⟩ => absurd ⟨z, hz, he⟩ hx,
      fun h => Or.inl ⟨hx, h⟩⟩
  have hgood_in : ∀ {z}, z ∈ Δ → (P z ∈ Good ↔ g z) := fun {z} hz =>
    ⟨fun h => h.elim (fun h => absurd (mem_image_of_mem P hz) h.1) fun ⟨w, hw, he, h⟩ =>
      hinj (hsub hw) (hsub hz) he ▸ h, fun h => Or.inr ⟨z, hz, rfl, h⟩⟩
  have hconst : ∀ x ∈ V₀, ∀ᶠ y in 𝓝 x, (y ∈ Good ↔ x ∈ Good) := by
    intro x hx
    by_cases hxΔ : x ∈ P '' Δ
    swap
    · have hx₁ : x ∈ V₁ := fun h => hx ((hnew_out hxΔ).1 h)
      filter_upwards [hPΔ.isClosed.isOpen_compl.mem_nhds hxΔ,
        hV₁o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx₁)] with y hy hyC
      rw [hgood_out hxΔ, hgood_out hy]
      exact hW isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hyC
        (mem_connectedComponentIn hx₁)
    obtain ⟨z, hz, rfl⟩ := hxΔ
    have hzH : z ∉ H := fun h => hx (mem_iUnion.2 ⟨i, hi ▸ mem_image_of_mem P (mem_sphere.2
      (le_antisymm (mem_closedBall.1 h) (not_lt.1 fun h' => hz.2 (mem_ball.2 h'))))⟩)
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1
      ((hPc.isOpen_inter_preimage hU hV₀o).sdiff (isClosed_closedBall (x := c) (ε := ρ))) z
      ⟨⟨hsub hz, hx⟩, hzH⟩
    have hnear : P '' ball z (r / 2) ∈ 𝓝 (P z) :=
      image_mem_nhds_of_injOn hU hinj hP hPd (ball_mem_nhds z (by positivity)) fun w hw =>
        (hrW (ball_subset_ball (by linarith) hw)).1.1
    have hGE : G '' (ball z r ∩ closedBall o R) ⊆ connectedComponentIn E (G z) := by
      refine ((convex_ball z r).inter (convex_closedBall o R)).isPreconnected.image G
        G.continuous.continuousOn |>.subset_connectedComponentIn
          (mem_image_of_mem G ⟨mem_ball_self hr, hz.1⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨hGball w hw.2, fun ⟨v, hv, he⟩ => ?_⟩
      rw [G.injective he] at hv
      exact (hrW hw.1).1.2 (mem_iUnion.2 ⟨j, hv.2⟩)
    refine mem_of_superset hnear ?_
    rintro _ ⟨w, hw, rfl⟩
    show P w ∈ Good ↔ P z ∈ Good
    have hwr : w ∈ ball z r := ball_subset_ball (by linarith) hw
    rw [hgood_in hz]
    by_cases hwR : w ∈ closedBall o R
    · have hwΔ : w ∈ Δ := ⟨hwR, fun h => (hrW hwr).2 (ball_subset_closedBall h)⟩
      rw [hgood_in hwΔ]
      simp only [hg, connectedComponentIn_eq (hGE (mem_image_of_mem G ⟨hwr, hwR⟩))]
    have hwout : P w ∉ P '' Δ := fun h => hwR (hmem h (hrW hwr).1.1).1
    rw [hgood_out hwout]
    -- cross the outer circle radially
    have hR0 : 0 ≤ R := (norm_nonneg (c - o)).trans (by linarith)
    rw [mem_closedBall, dist_eq_norm, not_le] at hwR
    set k := R / ‖w - o‖ with hk
    have hn : 0 < ‖w - o‖ := hR0.trans_lt hwR
    have hk1 : 0 ≤ k ∧ k ≤ 1 := ⟨by positivity, (div_le_one hn).2 hwR.le⟩
    set m := o + k • (w - o) with hm
    have hmo : ‖m - o‖ = R := by
      rw [hm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hk1.1, hk,
        div_mul_cancel₀ _ hn.ne']
    have hmz : m ∈ ball z r := by
      have h1 : ‖w - m‖ = ‖w - o‖ - R := by
        rw [show w - m = (1 - k) • (w - o) by rw [hm, sub_smul, one_smul]; abel, norm_smul,
          Real.norm_of_nonneg (by linarith), hk, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      have h2 := mem_closedBall.1 hz.1
      have h3 := mem_ball.1 hw
      rw [dist_eq_norm] at h2 h3
      have h4 := norm_sub_le_norm_sub_add_norm_sub w z o
      have h5 := norm_sub_le_norm_sub_add_norm_sub m w z
      rw [norm_sub_rev] at h1
      rw [mem_ball, dist_eq_norm]
      linarith
    have hmR : m ∈ closedBall o R := by rw [mem_closedBall, dist_eq_norm, hmo]
    have hGm : G m = m := hGfix m fun h => by rw [mem_ball, dist_eq_norm, hmo] at h; linarith
    have hmC : m ∈ connectedComponentIn E (G z) := hGm ▸ hGE (mem_image_of_mem G ⟨hmz, hmR⟩)
    have hmΔ : m ∈ Δ := ⟨hmR, fun h => (hrW hmz).2 (ball_subset_closedBall h)⟩
    rw [hgiff hmC (hrW hmz).2]
    have hseg : segment ℝ m w ⊆ ball z r := (convex_ball z r).segment_subset hmz hwr
    refine hW ((convex_segment m w).isPreconnected.image P
      (hPc.mono fun u hu => (hrW (hseg hu)).1.1)) ?_ (mem_image_of_mem P (right_mem_segment ℝ m w))
      (mem_image_of_mem P (left_mem_segment ℝ m w))
    rintro _ ⟨u, hu, rfl⟩
    by_cases huΔ : P u ∈ P '' Δ
    swap
    · exact fun h => (hrW (hseg hu)).1.2 ((hnew_out huΔ).1 h)
    -- the segment meets the disc at its first end only
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
    have hu' := mem_closedBall.1 (hmem huΔ (hrW (hseg ⟨a, b, ha, hb, hab, rfl⟩)).1.1).1
    have he : a • m + b • w - o = (a * k + b) • (w - o) := by
      obtain rfl : a = 1 - b := by linarith
      rw [hm]; module
    rw [dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by nlinarith [hk1.1]), add_mul,
      mul_assoc, hk, div_mul_cancel₀ _ hn.ne'] at hu'
    obtain rfl : b = 0 := by nlinarith
    obtain rfl : a = 1 := by linarith
    rw [one_smul, zero_smul, add_zero]
    exact hnewΔ hmΔ (hrW hmz).2 (connectedComponentIn_subset _ _ hmC).2
  -- a good point
  obtain ⟨q, hq, hqgood⟩ : ∃ q ∈ V₀, q ∈ Good := by
    by_cases hpΔ : p ∈ P '' Δ
    swap
    · exact ⟨p, fun h => hp ((hnew_out hpΔ).2 h),
        (hgood_out hpΔ).2 (mem_connectedComponentIn hp)⟩
    obtain ⟨y, hy, rfl⟩ := hpΔ
    have hyH : y ∉ H := fun h => hp (mem_iUnion.2 ⟨i, by
      rw [update_of_ne hij, ← hi]
      exact mem_image_of_mem P (mem_sphere.2
        (le_antisymm (mem_closedBall.1 h) (not_lt.1 fun h' => hy.2 (mem_ball.2 h'))))⟩)
    have hyJ : y ∉ J := fun h => hp (mem_iUnion.2 ⟨j, by
      rw [update_self, hδ]
      exact Or.inr (mem_image_of_mem P h)⟩)
    set z := G.symm y with hz
    have hGz : G z = y := G.apply_symm_apply y
    have hzR : z ∈ closedBall o R := by
      by_contra h
      rw [← hGz, hGfix z fun h' => h (ball_subset_closedBall h')] at hy
      exact h hy.1
    have hyE : y ∈ connectedComponentIn E y := mem_connectedComponentIn ⟨hy.1, hyJ⟩
    have hgz : g z := ⟨y, hGz.symm ▸ hyE, hyH, mem_connectedComponentIn hp⟩
    by_cases hzH : z ∈ H
    swap
    · have hzΔ : z ∈ Δ := ⟨hzR, fun h => hzH (ball_subset_closedBall h)⟩
      exact ⟨P z, fun h => hyJ ⟨z, (hold hzΔ hzH).1 h, hGz⟩, (hgood_in hzΔ).2 hgz⟩
    -- the margin of the hole
    set z' := c + ((t / 2 + ρ : ℝ) : ℂ) with hz'
    have hz'n : dist z' c = t / 2 + ρ := by
      rw [dist_eq_norm, hz', add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hz'b : z' ∈ ball c (t + ρ) := mem_ball.2 (by linarith)
    have hz'H : z' ∉ H := fun h => by linarith [mem_closedBall.1 h]
    have hz'Δ : z' ∈ Δ :=
      ⟨ball_subset_closedBall (hρt hz'b).2, fun h => hz'H (ball_subset_closedBall h)⟩
    refine ⟨P z', fun h => (hρt hz'b).1 (Or.inl ((hold hz'Δ hz'H).1 h)), (hgood_in hz'Δ).2 ?_⟩
    have hsubE : G '' ball c (t + ρ) ⊆ E := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨hGball w (ball_subset_closedBall (hρt hw).2), fun ⟨v, hv, he⟩ => ?_⟩
      exact (hρt hw).1 (Or.inl (G.injective he ▸ hv))
    have := ((convex_ball c (t + ρ)).isPreconnected.image G
      G.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem G (closedBall_subset_ball (lt_add_of_pos_left ρ ht) hzH)) hsubE
      (mem_image_of_mem G hz'b)
    simp only [hg, ← connectedComponentIn_eq this]
    exact hgz
  -- its component
  have hcompW : connectedComponentIn V₀ q ⊆ W₁ ∪ P '' Δ := by
    have h1 : IsOpen (V₀ ∩ Good) := isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hV₀o.mem_nhds hx.1, hconst x hx.1] with y hy h using ⟨hy, h.2 hx.2⟩
    have h2 : IsOpen (V₀ \ Good) := isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hV₀o.mem_nhds hx.1, hconst x hx.1] with y hy h
        using ⟨hy, fun h' => hx.2 (h.1 h')⟩
    have := isPreconnected_connectedComponentIn.subset_left_of_subset_union h1 h2
      (disjoint_left.2 fun x h h' => h'.2 h.2)
      (fun x hx => (em (x ∈ Good)).imp (⟨connectedComponentIn_subset _ _ hx, ·⟩)
        (⟨connectedComponentIn_subset _ _ hx, ·⟩))
      ⟨q, mem_connectedComponentIn hq, hq, hqgood⟩
    intro x hx
    rcases (this hx).2 with h | ⟨z, hz, rfl, -⟩
    · exact Or.inl h.2
    · exact Or.inr (mem_image_of_mem P hz)
  exact hγ.reaches q hq ((hcomp.union hPΔ).of_isClosed_subset isClosed_closure (closure_minimal
    (hcompW.trans (union_subset_union subset_closure Subset.rfl))
    (isClosed_closure.union hPΔ.isClosed)))

end FarFloer.Sutured

end

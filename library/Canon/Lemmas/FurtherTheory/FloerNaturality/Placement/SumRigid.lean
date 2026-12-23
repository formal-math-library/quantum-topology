/-
Rigid points of connected sums with long necks.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.NeckRigid
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.JoinedPath

/-!
# Rigid points of a connected sum

On the connected sums of two compact Riemann surfaces with long necks, rigid points of the two
summands are rigid points of the sum.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_isRigid_sum`: they are rigid.
* `FurtherTheory.FloerNaturality.Placement.IsRigid.comp_surjective`: rigidity for other numberings.
-/

open Filter Set Topology Function Metric Asymptotics StableMappingClass.Moduli FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- Rigidity depends on the set of the points alone. -/
theorem IsRigid.comp_surjective {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {ι κ : Type*} {p : ι → S} (h : IsRigid p) {σ : κ → ι} (hσ : Surjective σ) :
    IsRigid (p ∘ σ) := fun F hF => by
  obtain ⟨h1, h2, h3, h4⟩ := hF
  rw [hσ.range_comp] at h1
  rw [hσ.range_comp]
  exact h F ⟨h1, hσ.forall.2 h2, hσ.forall.2 h3, h4⟩

variable {S T S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] {ι κ ν : Type*} {z : OpenPartialHomeomorph S ℂ}
  {w : OpenPartialHomeomorph T ℂ} {x : ι → S} {y : κ → T} {ε : ℝ}

/-- A function on the sum with simple poles is one on each summand. -/
theorem isOffDisc_comp [Finite ν] {e : OpenPartialHomeomorph S S'}
    (he : e.source = (z.symm '' closedBall 0 ε)ᶜ) (hol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e e.source)
    {p : ν → S'} (hx : ∀ i, x i ∈ e.source) (hp : ∀ i, e (x i) ∈ range p)
    (hp' : ∀ s ∈ e.source, e s ∈ range p → s ∈ range x) {F : S' → ℂ}
    (hF : F ∈ polarFunctions (κ := Empty) Empty.elim p) : IsOffDisc z x ε (F ∘ e) where
  mdifferentiableAt s hs hsx := by
    have hse : s ∈ e.source := he ▸ hs
    have hF' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (e s) :=
      hF.1.mdifferentiableAt ((finite_range p).isClosed.isOpen_compl.mem_nhds fun h =>
        hsx (hp' s hse h))
    exact hF'.comp s (hol.mdifferentiableAt (e.open_source.mem_nhds hse))
  isBigO i := by
    obtain ⟨j, hj⟩ := hp i
    obtain ⟨hω, hω'⟩ := FloerTheory.StageEdges.contMDiffOn_omega_and_symm hol
    have hψ := Stab.trans_mem_maximalAtlas hω hω'
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p j))
    have hmem : x i ∈ (e ≫ₕ chartAt ℂ (p j)).source := ⟨hx i, by
      show e (x i) ∈ (chartAt ℂ (p j)).source
      rw [← hj]
      exact mem_chart_source ℂ (p j)⟩
    refine polarFunctions.isBigO_mul_of_coordinate (IsManifold.chart_mem_maximalAtlas (x i)) hψ
      (mem_chart_source ℂ (x i)) hmem ?_
    have hlim : Tendsto e (𝓝[≠] (x i)) (𝓝[≠] (p j)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [hj]
        exact (e.continuousAt (hx i)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (e.open_source.mem_nhds (hx i))] with s hs hse h
        exact hs (e.injOn hse (hx i) (h.trans hj))
    refine ((hF.2.2.1 j).comp_tendsto hlim).congr_left fun s => ?_
    simp only [comp_apply, OpenPartialHomeomorph.coe_trans, ← hj]

omit [RiemannSurface S] [RiemannSurface T] [RiemannSurface S'] in
/-- The parts of a sum meet in the neck. -/
theorem mem_disc_of_eq {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}
    (h : IsPlumbing z w ε e₁ e₂) (hε : 0 < ε) {s : S} {t : T} (hs : s ∈ e₁.source)
    (ht : t ∈ e₂.source) (he : e₁ s = e₂ t) :
    s ∈ z.symm '' closedBall 0 1 ∧ t ∈ w.symm '' closedBall 0 1 := by
  obtain ⟨hsz, htw, hs1, hst⟩ := (h.2.2.2.2.2 s hs t ht).1 he
  have h1 : ε < ‖z s‖ := not_le.1 fun hn => by
    rw [h.1] at hs
    exact hs ⟨z s, mem_closedBall_zero_iff.2 hn, z.left_inv hsz⟩
  refine ⟨⟨z s, mem_closedBall_zero_iff.2 hs1.le, z.left_inv hsz⟩,
    ⟨w t, mem_closedBall_zero_iff.2 ?_, w.left_inv htw⟩⟩
  have h2 := congrArg norm hst
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at h2
  by_contra hn
  rw [not_le] at hn
  nlinarith [norm_nonneg (z s)]

/-- A function on the sum with simple poles at points of the summands is a matching pair. -/
theorem isNeckPair_comp [Finite ι] [Finite κ] {e₁ : OpenPartialHomeomorph S S'}
    {e₂ : OpenPartialHomeomorph T S'} (h : IsPlumbing z w ε e₁ e₂) (hε : 0 < ε) (hε1 : ε < 1)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
    (hxz : ∀ i, x i ∉ z.symm '' closedBall 0 1) (hyw : ∀ i, y i ∉ w.symm '' closedBall 0 1)
    {F : S' → ℂ} (hF : F ∈ polarFunctions (κ := Empty) Empty.elim (Sum.elim (e₁ ∘ x) (e₂ ∘ y))) :
    IsNeckPair z w x y ε (F ∘ e₁) (F ∘ e₂) := by
  have hx : ∀ i, x i ∈ e₁.source := fun i => h.1 ▸ fun hm =>
    hxz i (image_mono (closedBall_subset_closedBall hε1.le) hm)
  have hy : ∀ i, y i ∈ e₂.source := fun i => h.2.1 ▸ fun hm =>
    hyw i (image_mono (closedBall_subset_closedBall hε1.le) hm)
  refine ⟨isOffDisc_comp h.1 h.2.2.1 hx (fun i => ⟨Sum.inl i, rfl⟩) ?_ hF,
    isOffDisc_comp h.2.1 h.2.2.2.1 hy (fun i => ⟨Sum.inr i, rfl⟩) ?_ hF, fun v hv hv1 => ?_⟩
  · rintro s hs ⟨i | i, hi⟩
    · exact ⟨i, e₁.injOn (hx i) hs hi⟩
    · exact absurd (mem_disc_of_eq h hε hs (hy i) hi.symm).2 (hyw i)
  · rintro t ht ⟨i | i, hi⟩
    · exact absurd (mem_disc_of_eq h hε (hx i) ht hi).1 (hxz i)
    · exact ⟨i, e₂.injOn (hy i) ht hi⟩
  · have hn : ‖(ε : ℂ) / v‖ = ε / ‖v‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hv0 : 0 < ‖v‖ := hε.trans hv
    have hvt : v ∈ z.target := hz (mem_closedBall_zero_iff.2 hv1.le)
    have hvw : (ε : ℂ) / v ∈ w.target := hw (mem_closedBall_zero_iff.2 (by
      rw [hn, div_le_one hv0]
      exact hv.le))
    refine congrArg F ((h.2.2.2.2.2 _ ?_ _ ?_).2 ⟨z.map_target hvt, w.map_target hvw, ?_, ?_⟩)
    · rw [h.1]
      rintro ⟨v', hv', he⟩
      have := z.symm.injOn (hz (closedBall_subset_closedBall hε1.le hv')) hvt he
      subst this
      exact (mem_closedBall_zero_iff.1 hv').not_gt hv
    · rw [h.2.1]
      rintro ⟨v', hv', he⟩
      have := w.symm.injOn (hw (closedBall_subset_closedBall hε1.le hv')) hvw he
      subst this
      have := mem_closedBall_zero_iff.1 hv'
      rw [hn, div_le_iff₀ hv0] at this
      nlinarith
    · rwa [z.right_inv hvt]
    · rw [z.right_inv hvt, w.right_inv hvw]
      exact mul_div_cancel₀ _ (norm_pos_iff.1 hv0)

/-- **Rigid points of the summands are rigid on the sum** when the neck is long. -/
theorem exists_isRigid_sum [CompactSpace S] [CompactSpace T] [Finite ι] [Finite κ]
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hwm : w ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω T)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hw : closedBall (0 : ℂ) 1 ⊆ w.target)
    (hx : Injective x) (hy : Injective y) (hxz : ∀ i, x i ∉ z.symm '' closedBall 0 1)
    (hyw : ∀ i, y i ∉ w.symm '' closedBall 0 1) (hrx : IsRigid x) (hry : IsRigid y) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
      [RiemannSurface S'] {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'},
      IsPlumbing z w ε e₁ e₂ → IsRigid (Sum.elim (e₁ ∘ x) (e₂ ∘ y)) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_neck_const hzm hwm hz hw hx hy hxz hyw hrx hry
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun ε hε hlt S' _ _ _ e₁ e₂ hp F hF => ?_⟩
  obtain ⟨a, ha, ha'⟩ := h ε hε (hlt.trans_le (min_le_left _ _)) _ _
    (isNeckPair_comp hp hε (hlt.trans_le (min_le_right _ _)) hz hw hxz hyw hF)
  refine ⟨a, fun q hq => ?_⟩
  rcases (hp.2.2.2.2.1 ▸ mem_univ q : q ∈ e₁.target ∪ e₂.target) with hq1 | hq1
  · rw [← e₁.right_inv hq1]
    refine ha _ (hp.1.le (e₁.map_target hq1)) fun ⟨i, hi⟩ => hq ⟨Sum.inl i, ?_⟩
    rw [Sum.elim_inl, comp_apply, hi, e₁.right_inv hq1]
  · rw [← e₂.right_inv hq1]
    refine ha' _ (hp.2.1.le (e₂.map_target hq1)) fun ⟨i, hi⟩ =>
      hq ⟨Sum.inr i, ?_⟩
    rw [Sum.elim_inr, comp_apply, hi, e₂.right_inv hq1]

end FurtherTheory.FloerNaturality.Placement

end

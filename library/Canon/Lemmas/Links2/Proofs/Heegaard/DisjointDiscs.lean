/-
Disjoint curves of a surface that are null on one side bound disjoint discs there.
-/
import Canon.Bridge.Proofs.Waldhausen.SystemPair
import Canon.Bridge.Proofs.Waldhausen.SystemSide
import Canon.Lemmas.Links2.Proofs.Manifold3.SplittingDiscs
import Canon.Published2.BoundingDiscs

/-!
# Disjoint null curves bound disjoint discs

A surface in a three-manifold is the compact regular zero set of a function `h`.  The proof of
Waldhausen's theorem calls a curve of the surface null in the side `0 ≤ h` when it spans a singular
disc there.  Finitely many disjoint curves are null in this side exactly when they officially bound
disjoint smooth discs there: Dehn's lemma gives the discs one after another, each in the side cut
along the previous ones.

## Main results

* `Published2.Links.Heegaard.exists_discSystem`: the discs, with slabs about them.
* `Published2.Links.Heegaard.boundDisjointDiscsIn_iff_isNullIn`: the two notions agree.
-/

open Set Metric Filter Function Topology WaldhausenSphere Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Heegaard

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- The middle disc of a meridian chart is a smooth disc. -/
theorem isSmoothDisc_disc (D : DiscSystem h) (i : Fin D.card) :
    Manifold3.IsSmoothDisc (D.disc i) (D.rim i) := by
  have he := D.isMeridianChart i
  have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun z : ℂ => (z, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ (D.chart i).source := fun z hz =>
    he.disc_subset ⟨hz, rfl⟩
  refine ⟨fun z => D.chart i (z, 0), ⟨{z | (z, (0 : ℝ)) ∈ (D.chart i).source},
    (D.chart i).open_source.preimage hincl.continuous, hmem,
    he.contMDiffOn.comp hincl.contMDiffOn fun z hz => hz⟩, fun z hz w hw hzw =>
      congrArg Prod.fst ((D.chart i).injOn (hmem z hz) (hmem w hw) hzw), fun z hz => ?_, rfl, rfl⟩
  have hP : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun x => ((D.chart i).symm x).1) (D.chart i (z, 0)) :=
    (contDiff_fst.contMDiff.contMDiffAt).comp _ (he.contMDiffOn_symm.contMDiffAt
      ((D.chart i).open_target.mem_nhds ((D.chart i).map_source (hmem z hz))))
  have hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => D.chart i (z, 0)) z :=
    (he.contMDiffOn.contMDiffAt ((D.chart i).open_source.mem_nhds (hmem z hz))).comp z
      hincl.contMDiffAt
  have hid : (fun x => ((D.chart i).symm x).1) ∘ (fun z => D.chart i (z, 0)) =ᶠ[𝓝 z] id := by
    filter_upwards [hincl.continuous.continuousAt.preimage_mem_nhds
      ((D.chart i).open_source.mem_nhds (hmem z hz))] with w hw
    simp [(D.chart i).left_inv hw]
  have h1 := mfderiv_comp z (hP.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at h1
  exact fun u v huv => (congrArg (fun L => L u) h1).trans
    ((congrArg _ huv).trans (congrArg (fun L => L v) h1).symm)

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- A band off the discs of a system that is null in the side is the rim of one more disc. -/
theorem exists_cons_disc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0})
    (D : DiscSystem h) (b : Band h) (hb : Disjoint b.core D.rims)
    (hn : b.IsNullIn {x | 0 ≤ h x}) :
    ∃ (D' : DiscSystem h) (e : D'.card = D.card + 1), D'.rim (Fin.cast e.symm 0) = b.core ∧
      ∀ i : Fin D.card, D'.rim (Fin.cast e.symm i.succ) = D.rim i := by
  have hbD : Disjoint b.core D.discs := disjoint_left.2 fun x hx hD =>
    (D.mem_rims_or_pos hD).elim (disjoint_left.1 hb hx) fun hp => hp.ne' (b.core_subset hx)
  -- slabs clear of the band, and the side cut along them
  obtain ⟨τ, hτ, hle, hsl⟩ := D.exists_withHeights_subset b.isCompact_core.isClosed.isOpen_compl
    hbD.subset_compl_left
  set D₁ := D.withHeights τ hτ hle
  have hSc : IsClosed D₁.slabs := isClosed_iUnion_of_finite D₁.isClosed_slab
  have hbs : ∀ x ∈ b.core, x ∉ D₁.slabs := fun x hx hs => hsl hs hx
  obtain ⟨g, hg⟩ := D₁.exists_isCut hh hreg
  have hgS : IsCompact {x | g x = 0} := by
    refine (hS.union (isCompact_iUnion fun i => (isCompact_slab (D₁.height i)).image_of_continuousOn
      ((D₁.chart i).continuousOn.mono (D₁.slab_subset i)))).of_isClosed_subset
        (isClosed_eq hg.contMDiff.continuous continuous_const) fun x hx => ?_
    by_cases hs : x ∈ D₁.slabs
    exacts [Or.inr hs, Or.inl ((hg.eq_zero_iff x hs).1 hx)]
  -- Dehn's lemma in the cut side
  obtain ⟨F, hF, hF0, hFb⟩ := hn
  obtain ⟨F', hF', hF'0, hF'1⟩ := D₁.exists_disc_side hh hreg hg hF (fun z hz => hF0 hz)
    fun z hz => by
      have hz' := mem_sphere_zero_iff_norm.2 hz
      rw [hFb hz']
      exact ⟨b.core_subset (mem_image_of_mem _ hz'), hbs _ (mem_image_of_mem _ hz')⟩
  obtain ⟨b', hb', -⟩ := b.exists_of_isOpen (h' := g) hSc.isOpen_compl hbs
    fun x hx h0 => (hg.eq_zero_iff x hx).2 h0
  obtain ⟨e, hes, hes', hdisc, hsign, hrim⟩ := exists_meridianChart_of_isCompact_zeros
    hg.contMDiff hg.regular hgS (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (by norm_num : (1 : ℝ) < 2) b'.contMDiffOn b'.injOn b'.exists_leftInverse b'.map_eq_zero
    hF' hF'0 fun z hz => (hF'1 z hz).trans ((hFb (mem_sphere_zero_iff_norm.2 hz)).trans
      (hb' (mem_sphere_zero_iff_norm.2 hz)).symm)
  have hrim' : (fun z : ℂ => e (z, 0)) '' sphere 0 1 = b.core := hrim.trans (EqOn.image_eq hb')
  -- near the new disc the signs are those of the function
  set W : Set N := {x | 0 < g x} ∪ D₁.slabsᶜ
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hg.contMDiff.continuous).union hSc.isOpen_compl
  have hdiscW : ∀ z ∈ closedBall (0 : ℂ) 1, e (z, 0) ∈ W := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact Or.inl ((hsign (z, 0) (hdisc ⟨hz, rfl⟩)).1.2 h1)
    · exact Or.inr (hbs _ (hrim' ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h1)))
  have he : IsMeridianChart h (e.restrOpen (e.source ∩ e ⁻¹' W) (e.isOpen_inter_preimage hW)) :=
    isMeridianChart_restrOpen (h := g) ⟨hes, hes', hdisc, fun p hp => (hsign p hp).1,
      fun p hp => (hsign p hp).2⟩ _ (fun p hp => ⟨hdisc hp, by
        rw [mem_preimage, show p = (p.1, 0) from Prod.ext rfl hp.2]
        exact hdiscW p.1 hp.1⟩) fun p _ hp => by
      rcases hp.2 with (h1 : 0 < g (e p)) | h1
      · have := hg.pos_of_pos h1
        exact ⟨iff_of_true this h1, iff_of_false this.ne' h1.ne'⟩
      · exact ⟨(hg.pos_iff _ h1).symm, (hg.eq_zero_iff _ h1).symm⟩
  -- thin slabs, clear of the new disc
  have hdc : IsCompact ((fun z : ℂ => e (z, 0)) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn
      (e.continuousOn.comp (by fun_prop) fun z hz => hdisc ⟨hz, rfl⟩)
  obtain ⟨σ, hσ, hσle, hσW⟩ := D₁.exists_withHeights_subset hdc.isClosed.isOpen_compl
    fun x hx ⟨z, hz, hzx⟩ => by
      obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hx
      have hs : ((w, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D₁.height i) :=
        ⟨closedBall_subset_closedBall (by linarith [D₁.height_pos i]) hw,
          by simp [(D₁.height_pos i).le]⟩
      replace hzx : e (z, 0) = D₁.chart i (w, 0) := hzx
      rcases hdiscW z hz with (h1 : 0 < g (e (z, 0))) | h1
      · rw [hzx, hg.pos_iff_chart i _ hs] at h1
        exact (handleModel_neg w).not_gt h1
      · exact h1 (hzx ▸ D₁.mem_slabs hs)
  set D₂ := D₁.withHeights σ hσ hσle
  have hD₂ : IsClosed D₂.slabs := isClosed_iUnion_of_finite D₂.isClosed_slab
  set e' := e.restrOpen (e.source ∩ e ⁻¹' W) (e.isOpen_inter_preimage hW)
  obtain ⟨ρ, hρ, hρU⟩ := exists_slab_subset (U := e'.source ∩ e ⁻¹' D₂.slabsᶜ)
    (e'.isOpen_inter_preimage hD₂.isOpen_compl) fun p hp => ⟨he.disc_subset hp, fun hs =>
      hσW hs ⟨p.1, hp.1, by rw [← hp.2]⟩⟩
  refine ⟨D₂.cons e' he hρ (fun p hp => (hρU ρ le_rfl hp).1) (disjoint_left.2 fun _ ⟨p, hp, hpx⟩ =>
    hpx ▸ (hρU ρ le_rfl hp).2), rfl, hrim', fun i => rfl⟩

/-- Finitely many disjoint bands that are null in the side are the rims of a system of discs. -/
theorem exists_discSystem (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0}) {n : ℕ}
    (a : Fin n → Band h) (ha : Pairwise fun i j => Disjoint (a i).core (a j).core)
    (hn : ∀ i, (a i).IsNullIn {x | 0 ≤ h x}) :
    ∃ (D : DiscSystem h) (e : D.card = n), ∀ i, D.rim (Fin.cast e.symm i) = (a i).core := by
  induction n with
  | zero => exact ⟨.empty h, rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨D, rfl, hD⟩ := ih (fun i => a i.succ)
      (fun i j hij => ha fun e => hij (Fin.succ_injective _ e)) fun i => hn _
    obtain ⟨D', e, h0, hs⟩ := exists_cons_disc hh hreg hS D (a 0) (disjoint_iUnion_right.2
      fun i => (hD i).symm ▸ ha (Fin.succ_ne_zero i).symm) (hn 0)
    exact ⟨D', e, Fin.cases h0 fun i => (hs i).trans (hD i)⟩

/-- **Disjoint discs.**  For every function with compact regular zero set and finitely many bands of
it, the cores officially bound disjoint discs where the function is positive exactly when they are
disjoint and each is null in the side where it is nonnegative. -/
theorem boundDisjointDiscsIn_iff_isNullIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0}) {n : ℕ}
    (a : Fin n → Band h) :
    BoundingDiscs.BoundDisjointDiscsIn {x | 0 < h x} (fun i => (a i).core) ↔
      (Pairwise fun i j => Disjoint (a i).core (a j).core) ∧
        ∀ i, (a i).IsNullIn {x | 0 ≤ h x} := by
  constructor
  · rintro ⟨D, hD, hdisj⟩
    have hsub (i) : (a i).core ⊆ D i := by
      obtain ⟨f, -, -, -, hf, hC⟩ := (hD i).1
      exact hC.superset.trans (hf ▸ image_mono sphere_subset_closedBall)
    refine ⟨fun i j hij => (hdisj hij).mono (hsub i) (hsub j), fun i =>
      Manifold3.isNullIn_of_isSmoothDisc (hD i).1 (fun x hx => ?_) subset_rfl⟩
    by_cases hc : x ∈ (a i).core
    exacts [((a i).core_subset hc).ge, (show 0 < h x from (hD i).2 ⟨hx, hc⟩).le]
  · rintro ⟨ha, hn⟩
    obtain ⟨D, rfl, hD⟩ := exists_discSystem hh hreg hS a ha hn
    rw [← (funext hD : D.rim = _)]
    refine ⟨D.disc, fun i => ⟨isSmoothDisc_disc D i, fun x ⟨hx, hxr⟩ => ?_⟩,
      fun i j hij => (D.pairwise_disjoint hij).mono (D.disc_subset_slab i) (D.disc_subset_slab j)⟩
    obtain ⟨z, hz, rfl⟩ := hx
    refine ((D.isMeridianChart i).pos_iff _ (D.disc_subset_source
      (mem_closedBall_zero_iff.1 hz))).2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => ?_)
    exact hxr (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h1))

/-- The same for the other side: the cores officially bound disjoint discs where the function is
negative exactly when they are disjoint and each is null in the side where it is nonpositive. -/
theorem boundDisjointDiscsIn_neg_iff_isNullIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0}) {n : ℕ}
    (a : Fin n → Band h) :
    BoundingDiscs.BoundDisjointDiscsIn {x | h x < 0} (fun i => (a i).core) ↔
      (Pairwise fun i j => Disjoint (a i).core (a j).core) ∧
        ∀ i, (a i).IsNullIn {x | h x ≤ 0} := by
  have := boundDisjointDiscsIn_iff_isNullIn hh.neg (regular_neg hreg)
    (by simpa only [neg_eq_zero] using hS) fun i => (a i).neg
  simp only [Left.neg_pos_iff, Left.nonneg_neg_iff] at this
  exact this

end Published2.Links.Heegaard

end

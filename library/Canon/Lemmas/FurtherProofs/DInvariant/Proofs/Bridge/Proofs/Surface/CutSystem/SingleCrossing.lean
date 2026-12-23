import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingKernel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Crossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.SurgeryClass

/-!
# Reaching the intersection number inside an open set

Two transverse curves of an open set, the first not separating the surface, are replaced by two
curves of the set with the same classes which cross no more often than the intersection number of
the classes: while they cross more often, surgery of the first curve along two crossings on one
lifted component gives a curve of its class with fewer crossings.

## Main results

* `FurtherProofs.DInvariant.Canon.exists_surgery_curveClass_eq`: one such surgery.
* `FurtherProofs.DInvariant.Canon.exists_curveClass_eq_ncard_le`: the intersection number is
  reached. -/

noncomputable section

open Set Function Filter Surface Topology

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon

open _root_.Canon

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve that does not separate has, for a second curve transverse to it, a dual transverse to
both which passes none of their common points. -/
theorem exists_dual_avoiding (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (hna : IsPreconnected a.rangeᶜ) (ht : a.IsTransverse b) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, a.IsTransverse d ∧ (a.range ∩ d.range).ncard = 1 ∧
      b.IsTransverse d ∧ ∀ z ∈ a.range ∩ b.range, z ∉ d.range := by
  obtain ⟨d, -, had, had1⟩ := exists_dual o (U := univ) isOpen_univ (subset_univ a.range)
    (by rwa [← compl_eq_univ_sdiff])
  obtain ⟨e, he, hed, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ d.range)
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (he.eventually_ncard_eq o (g := a) (hed.symm ▸ had.symm))
  obtain ⟨s, hsI, hsS, hst⟩ := he.exists_isTransverse_parallel (fun _ : Unit => b) hδ
    (S := bandHeight e '' (a.range ∩ b.range)) ((finite_inter_range o ht).image _)
  obtain ⟨hsa, hcard⟩ := hev (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2)
  refine ⟨he.parallel s, hsa.symm, ?_, (hst ()).symm, fun z hz hzd => hsS ⟨z, hz, ?_⟩⟩
  · rw [inter_comm, hcard, hed, inter_comm, had1]
  · exact (he.mem_range_parallel_iff.1 hzd).2

variable [CompactSpace F] [ConnectedSpace F]

/-- While two curves of an open set cross more often than the classes need, they cross at least
twice and the first has in the set a curve of its class crossing the second less often. -/
theorem exists_surgery_curveClass_eq (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) (hna : IsPreconnected a.rangeᶜ)
    (hlt : a.curveClass.intersection b.curveClass < (a.range ∩ b.range).ncard) :
    2 ≤ (a.range ∩ b.range).ncard ∧
    ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.range ⊆ U ∧ a'.curveClass = a.curveClass ∧
      IsPreconnected a'.rangeᶜ ∧ a'.IsTransverse b ∧
      (a'.range ∩ b.range).ncard < (a.range ∩ b.range).ncard := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := F)
    (exists_nhds_loops_nullhomotopic_of_model (𝓡 2) (M := F))
  obtain ⟨e₀, he₀⟩ := hps (b 0)
  obtain ⟨β, g, -, hβ, hg⟩ :=
    exists_periodic_lift hp b.contMDiff_toFun.continuous b.periodic he₀
  -- a loop of the class of `b` meeting `a` no more often than the classes need
  obtain ⟨β', hβ', hcard⟩ := exists_isotopic_encard_inter_eq a.range b.range
  obtain ⟨G, hG, h0, -, him⟩ := hβ'
  set ψ : ℝ → F := fun t => G 1 (b t) with hψdef
  have hψ : LoopHomotopic b.toFun ψ :=
    ⟨fun q => G (projIcc (0 : ℝ) 1 zero_le_one q.1) (b q.2),
      hG.comp (f := fun q : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one q.1, b q.2))
        ((continuous_projIcc.comp continuous_fst).prodMk
          (b.contMDiff_toFun.continuous.comp continuous_snd)),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 0) (b t) = b t
        rw [projIcc_left]
        exact DFunLike.congr_fun h0 (b t),
      fun t => by
        show G (projIcc (0 : ℝ) 1 zero_le_one 1) (b t) = ψ t
        rw [projIcc_right]
        rfl,
      fun u t => congrArg _ (b.periodic t)⟩
  have hψr : range ψ = β' := by
    rw [← him, SimpleClosedCurve.range, ← range_comp]
    rfl
  rcases ncard_le_or_exists_return o ht hp hβ hg (ψ := ψ)
      (fun s t h => b.injective_mod s t ((G 1).injective h)) hψ with hle | hret
  · exfalso
    rw [hψr, hcard] at hle
    exact absurd hle (not_le.2 hlt)
  obtain ⟨φ₀, φ₁, hφ, hφ', hp₀, hp₁, hfree, hC⟩ := hret
  obtain ⟨d, had, had1, hbd, hdoff⟩ := exists_dual_avoiding o hna ht
  obtain ⟨w, hw⟩ := ncard_eq_one.1 had1
  have hwd : w ∈ d.range := (hw.symm.subset rfl).2
  have hd₀ := hdoff _ ⟨hp₀, φ₀, rfl⟩
  have hd₁ := hdoff _ ⟨hp₁, φ₁, rfl⟩
  have hpq : b φ₀ ≠ b φ₁ := fun h => hφ.ne (b.injOn_Ico φ₀ ⟨le_rfl, by linarith⟩ ⟨hφ.le, hφ'⟩ h)
  obtain ⟨x₀, x₁, hx, hx', hends, hodd⟩ := exists_arc_odd (S := b.toFun '' Ioo φ₀ φ₁) hw hp₀ hp₁
    hpq (fun h => hd₀ (h ▸ hwd)) (fun h => hd₁ (h ▸ hwd))
    ((finite_inter_range o hbd).subset (inter_subset_inter_left _ (image_subset_range _ _)))
    (disjoint_left.2 fun z ⟨t, htI, hz⟩ hza => hfree t htI (hz ▸ hza))
  -- the first curve traversed as the arc of the second requires
  obtain ⟨A, y₀, y₁, hAr, hAt, hy, hy', hy₀, hy₁, hAim, hAneg⟩ :
      ∃ (A : SimpleClosedCurve (𝓡 2) F) (y₀ y₁ : ℝ), A.range = a.range ∧
        (∀ g : SimpleClosedCurve (𝓡 2) F, a.IsTransverse g → A.IsTransverse g) ∧ y₀ < y₁ ∧
        y₁ < y₀ + 1 ∧ A y₀ = b φ₀ ∧ A y₁ = b φ₁ ∧
        A.toFun '' Ioo y₀ y₁ = a.toFun '' Ioo x₀ x₁ ∧
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∃ ε' : ℝ, (ε' = 1 ∨ ε' = -1) ∧
          (fun s => A (ε * s)) = fun s => a (ε' * s) := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨a, x₀, x₁, rfl, fun _ h => h, hx, hx', e₀, e₁, rfl, fun ε hε => ⟨ε, hε, rfl⟩⟩
    refine ⟨a.reparam _ SimpleClosedCurve.isParameterChange_neg, -x₁, -x₀, a.range_reparam _,
      fun g hag s t hst => ?_, neg_lt_neg hx, by linarith,
      (congrArg a.toFun (neg_neg x₁)).trans e₁, (congrArg a.toFun (neg_neg x₀)).trans e₀, ?_,
      fun ε hε => ⟨-ε, hε.symm.imp (fun h => by rw [h]; norm_num) (fun h => by rw [h]), ?_⟩⟩
    · rw [a.velocity_reparam_neg, ← neg_one_smul ℝ (a.velocity (-s)),
        SimpleClosedCurve.span_smul_pair (neg_ne_zero.2 one_ne_zero)]
      exact hag _ t hst
    · change (a.toFun ∘ Neg.neg) '' _ = _
      rw [image_comp, image_neg_Ioo, neg_neg, neg_neg]
    · funext s
      exact congrArg a.toFun (neg_mul ε s).symm
  have hAb : A.IsTransverse b := hAt b ht
  -- a parallel of the second curve which the arc meets less
  obtain ⟨f, hf, hfb, hfU⟩ := exists_annularBand_subset o hU hb
  obtain ⟨r, hr, -, hrt, hrcard⟩ := hf.exists_parallel_arc o (g := A) (hfb.symm ▸ hAb.symm) hy hy'
    (hfb.symm ▸ hy₀ ▸ ⟨φ₀, rfl⟩) one_pos
  set b' := hf.parallel r
  have hbd' : Disjoint b.range b'.range := hfb ▸ hf.disjoint_parallel (Ne.symm hr)
  have hnot : ∀ φ, b φ ∉ b'.range := fun φ => disjoint_left.1 hbd' ⟨φ, rfl⟩
  obtain ⟨γ, hγU, hγK, hγt, hγhom⟩ := exists_surgery_loopHomotopic o hU (hAr ▸ ha) hb hAb hp hps
    hβ hy hy' hφ hφ' hy₀ hy₁ (hAr ▸ hfree) (hAr ▸ hC)
    (d.isCompact_range.isClosed.union b'.isCompact_range.isClosed)
    (by rw [hy₀]; rintro (h | h); exacts [hd₀ h, hnot _ h])
    (by rw [hy₁]; rintro (h | h); exacts [hd₁ h, hnot _ h])
  have hres : ∀ S ⊆ d.range ∪ b'.range, γ.range ∩ S =
      (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ S := fun S hS => by
    have hk := congrArg (· ∩ S) hγK
    simpa only [inter_assoc, inter_eq_right.2 hS, hAim] using hk
  have hsep : IsPreconnected γ.rangeᶜ := by
    have := isPreconnected_diff_of_odd o isOpen_univ
      (isPreconnected_univ : IsPreconnected (univ : Set F)) (subset_univ γ.range)
      (subset_univ d.range) (hγt d subset_union_left (hAt d had) hbd)
      (by rw [hres _ subset_union_left]; exact hodd)
    rwa [← compl_eq_univ_sdiff] at this
  have hclass : γ.curveClass = a.curveClass := by
    obtain ⟨ε, hε, hh⟩ := hγhom hsep
    obtain ⟨ε', hε', heq⟩ := hAneg ε hε
    exact γ.curveClass_eq_of_loopHomotopic o hsep ⟨ε', hε', heq ▸ hh⟩
  have hfew : (γ.range ∩ b'.range).ncard < (a.range ∩ b.range).ncard := by
    rw [hres _ subset_union_right, union_inter_distrib_right,
      (hbd'.mono_left (image_subset_range b.toFun _)).inter_eq, union_empty, inter_comm, ← hAim]
    refine hrcard.trans_lt ?_
    rw [hfb]
    refine ncard_lt_ncard ⟨fun z hz => ⟨hAr.subset (image_subset_range _ _ hz.2), hz.1⟩, fun h => ?_⟩
      (finite_inter_range o ht)
    obtain ⟨t, htI, hta⟩ := (h ⟨hAr.subset ⟨y₀, rfl⟩, hy₀ ▸ ⟨φ₀, rfl⟩⟩).2
    have := A.injOn_Ico y₀ ⟨le_rfl, by linarith⟩ ⟨htI.1.le, htI.2.trans_lt hy'⟩ hta.symm
    linarith [htI.1]
  -- back to the second curve
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU hf hfU r 0
  have hT : IsTwistGenerated (𝓡 2) h := .of_isotopy hh.isCompactlyIsotopicToId
  obtain ⟨a', ha', -⟩ := γ.exists_map hT
  have hbh : b.toFun = h ∘ b'.toFun := by
    funext t
    show b t = h (hf.parallel r t)
    rw [hmove t, hfb]
  have hr' : a'.range = h '' γ.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ha', range_comp]
  have hrb : b.range = h '' b'.range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, hbh, range_comp]
  refine ⟨(one_lt_ncard (finite_inter_range o ht)).2 ⟨_, ⟨hp₀, φ₀, rfl⟩, _, ⟨hp₁, φ₁, rfl⟩, hpq⟩,
    a', hr' ▸ (image_mono hγU).trans hh.mapsTo.image_subset,
    (SimpleClosedCurve.curveClass_eq_of_image hh.isCompactlyIsotopicToId hr'.symm).symm.trans
      hclass, ?_,
    (hγt b' subset_union_right hrt.symm
      (SimpleClosedCurve.isTransverse_of_disjoint hbd')).map hT ha' hbh, ?_⟩
  · rw [hr', ← image_compl_eq hT.bijective]
    exact hsep.image h hT.contMDiff.continuous.continuousOn
  · rw [hr', hrb, ← image_inter hT.bijective.1, ncard_image_of_injective _ hT.bijective.1, ← hrb]
    exact hfew

/-- Transverse curves of an open set, the first not separating, have in it curves of their
classes crossing no more often than the intersection number. -/
theorem exists_curveClass_eq_ncard_le (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {b : SimpleClosedCurve (𝓡 2) F} (hb : b.range ⊆ U) :
    ∀ a : SimpleClosedCurve (𝓡 2) F, a.range ⊆ U → a.IsTransverse b → IsPreconnected a.rangeᶜ →
      ∃ a' : SimpleClosedCurve (𝓡 2) F, a'.range ⊆ U ∧ a'.curveClass = a.curveClass ∧
        IsPreconnected a'.rangeᶜ ∧ a'.IsTransverse b ∧
        ((a'.range ∩ b.range).ncard : ℕ∞) ≤ a.curveClass.intersection b.curveClass := by
  intro a
  induction hk : (a.range ∩ b.range).ncard using Nat.strong_induction_on generalizing a with
  | h k ih =>
    intro ha ht hna
    by_cases hle : ((a.range ∩ b.range).ncard : ℕ∞) ≤ a.curveClass.intersection b.curveClass
    · exact ⟨a, ha, rfl, hna, ht, hle⟩
    obtain ⟨-, a', ha', hcl, hna', ht', hlt⟩ :=
      exists_surgery_curveClass_eq o hU ha hb ht hna (not_le.1 hle)
    obtain ⟨a'', h1, h2, h3, h4, h5⟩ := ih _ (hk ▸ hlt) a' rfl ha' ht' hna'
    exact ⟨a'', h1, h2.trans hcl, h3, h4, hcl ▸ h5⟩

/-- A curve that does not separate and a curve crossing it once have intersection number one. -/
theorem intersection_curveClass_eq_one (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (h1 : (a.range ∩ b.range).ncard = 1)
    (hna : IsPreconnected a.rangeᶜ) : a.curveClass.intersection b.curveClass = 1 := by
  refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
  · refine (geometricIntersection_le_encard_inter_self _ _).trans (le_of_eq ?_)
    rw [← (finite_inter_range o ht).cast_ncard_eq, h1]
    rfl
  · have := (exists_surgery_curveClass_eq o isOpen_univ (subset_univ _) (subset_univ _) ht hna
      (by rw [h1]; exact_mod_cast hlt)).1
    omega

omit [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] in
/-- Disjoint curves have intersection number zero. -/
theorem intersection_curveClass_eq_zero {a b : SimpleClosedCurve (𝓡 2) F}
    (h : Disjoint a.range b.range) : a.curveClass.intersection b.curveClass = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self h

end FurtherProofs.DInvariant.Canon

/-
From threaded loops to loops on a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LastChord
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.LoopBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.LoopPage

/-!
# From threaded loops to loops on a page

Half twists along the chords of threaded loops, an isotopy that turns the rest to the opposite page,
and one more half twist for each threaded loop lead to an open book with the loops on one page.
Other loops at the same point may stay in the page of the strips all the time.

## Main results

* `ContactClass.IsLoopBook.hasLoopBook`: threaded loops lie on a page after half twists.
* `ContactClass.IsThreadedLoops.hasLoopBook`: so do threaded loops together with loops in the page
  that cross the strips.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {w : M} {κ : Type*} [Finite κ] [Nonempty κ]
  {K : κ → ℝ → M} {a b : κ → ℝ} {φ f : M → ℝ} {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}
  {N : (x : M) → TangentSpace (𝓡 3) x}

/-- Loops without chords are put on a page. -/
theorem IsLoopBook.hasLoopBook_of_empty (h : IsLoopBook o T ρ δ F w K a b φ (∅ : Finset ι) c τ)
    (hN : IsForward o L.carrier ρ (⋃ k, K k '' Icc 0 1) φ N)
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, K k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, K k '' Icc 0 1, f x = 0)
    (hfN : ∀ x ∈ ⋃ k, K k '' Icc 0 1, 0 < rate f x (N x)) : HasLoopBook o T ρ δ F w K f := by
  classical
  have := Fintype.ofFinite κ
  have hone : (1 : ℂ) ≠ -1 := by norm_num
  obtain ⟨v, hv, ht⟩ := h.exists_isThreaded
  obtain ⟨ψ, hψ, hnear, hpage, N', hN'x, -, hN'⟩ := ht.exists_toPage L.isClosed_carrier hv hN
  have hI : ∀ k, Icc (a k) (b k) ⊆ Ioo 0 1 := fun k u hu =>
    ⟨(h.le k).1.trans_le hu.1, hu.2.trans_lt (h.le k).2.2⟩
  have hΓ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K k u ∈ ⋃ k, K k '' Icc 0 1 := fun k u hu =>
    mem_iUnion.2 ⟨k, u, hu, rfl⟩
  -- the root is at rest
  have hI' : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, u ∈ Icc (0 : ℝ) 1 := fun k u hu =>
    hu.elim (fun h1 => ⟨h1.1, by linarith [h1.2, h.le k]⟩) fun h1 =>
      ⟨by linarith [h1.1, h.le k], h1.2⟩
  have hR : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1,
      K k u ∈ ⋃ k, K k '' (Icc 0 (a k) ∪ Icc (b k) 1) := fun k u hu => mem_iUnion.2 ⟨k, u, hu, rfl⟩
  have hfix : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, ∀ᶠ x in 𝓝 (K k u), ∀ t, ψ t x = x :=
    fun k u hu => hnear.filter_mono (nhds_le_nhdsSet (hR k u hu))
  have haR : ∀ k, a k ∈ Icc 0 (a k) ∪ Icc (b k) 1 := fun k => Or.inl ⟨(h.le k).1.le, le_rfl⟩
  have hbR : ∀ k, b k ∈ Icc 0 (a k) ∪ Icc (b k) 1 := fun k => Or.inr ⟨le_rfl, (h.le k).2.2.le⟩
  have hw : ∀ t, ψ t w = w := fun t => by
    obtain ⟨k⟩ := id ‹Nonempty κ›
    have h1 := (hfix k 0 (Or.inl ⟨le_rfl, (h.le k).1.le⟩)).self_of_nhds t
    rwa [h.isBouquet.apply_zero] at h1
  have hγ : IsBouquet w fun k u => ψ 1 (K k u) := by
    have h1 := h.isBouquet.mapDiffeo (ψ 1)
    rwa [hw] at h1
  -- the rest lies in the opposite page
  have hplus : ∀ k, ∀ u ∈ Ioo (a k) (b k), ψ 1 (K k u) ∉ L.carrier ∧ ρ (ψ 1 (K k u)) = 1 :=
    fun k u hu => (hpage _ (hΓ k u (Ioo_subset_Icc_self (hI k (Ioo_subset_Icc_self hu))))
      ).resolve_left fun h1 => by
        obtain ⟨l, u', hu', he⟩ := mem_iUnion.1 h1
        obtain ⟨rfl, rfl⟩ := h.isBouquet.eq_of_eq k l u (hI k (Ioo_subset_Icc_self hu)) u'
          (hI' l u' hu') he.symm
        rcases hu' with h2 | h2
        · exact h2.2.not_gt hu.1
        · exact h2.1.not_gt hu.2
  have hminus : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, ¬(a k < b k ∧ (u = a k ∨ u = b k)) →
      ψ 1 (K k u) ∈ openPage L ρ := fun k u hu hu' => by
    rw [(hfix k u hu).self_of_nhds 1]
    have h1 := mt (h.mem_carrier_iff k u hu).1 hu'
    exact ⟨(ht.root_page _ (hR k u hu)).resolve_left h1, h1⟩
  have htr : ∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, ψ 1 (K k u) ∈ L.carrier →
      ∃ f, IsAcross ρ f (ψ 1 (K k u)) ∧ (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (ψ 1 (K k u))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => ψ 1 (K k u)) u (1 : ℝ))) ≠ 0 := fun k u hu h1 => by
    rw [(hfix k u hu).self_of_nhds 1] at h1
    refine exists_isAcross_of_eventuallyEq (γ' := fun u => ψ 1 (K k u)) ?_
      (h.transverse k u (hI' k u hu) h1)
    filter_upwards [(h.isBouquet.contMDiff k).continuous.continuousAt.eventually (hfix k u hu)]
      with t ht using ht 1
  have hcases : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Icc 0 (a k) ∪ Icc (b k) 1 ∨ u ∈ Ioo (a k) (b k) :=
    fun k u hu => by
      rcases le_or_gt u (a k) with h1 | h1
      · exact Or.inl (Or.inl ⟨hu.1, h1⟩)
      rcases le_or_gt (b k) u with h2 | h2
      · exact Or.inl (Or.inr ⟨h2, hu.2⟩)
      · exact Or.inr ⟨h1, h2⟩
  have himage : ψ 1 '' (⋃ k, K k '' Icc 0 1) = ⋃ k, (fun u => ψ 1 (K k u)) '' Icc 0 1 := by
    rw [image_iUnion]
    exact iUnion_congr fun k => image_image _ _ _
  let J : Finset κ := {k | a k < b k}
  have hJ : ∀ k, k ∈ J ↔ a k < b k := fun k => by simp [J]
  have hstage : IsLoopStage o T ρ δ F w (fun k u => ψ 1 (K k u)) a b J := by
    refine ⟨h.isStripBook, h.apply_eq_zero, h.mem_openPage, h.notMem_strip, fun k hk => ?_,
      fun k u hu => ?_, ?_, fun k u hu hL => ?_⟩
    · have hab := (hJ k).1 hk
      have hI'' := fun u hu => Ioo_subset_Icc_self (hI k (a := u) hu)
      refine isChord_of_page (η := min (a k) (1 - b k)) hab (hγ.contMDiff k)
        (fun u hu => hγ.mfderiv_ne_zero k u (hI'' u hu))
        (fun u hu u' hu' he => (hγ.eq_of_eq k k u (hI k hu) u' (hI'' u' hu') he).2) ?_ ?_
        (fun u hu => ?_) (lt_min (h.le k).1 (sub_pos.2 (h.le k).2.2)) (fun u hu => ?_)
        (fun _ _ => Eventually.of_forall fun _ => rfl) (fun u hu => ?_) ?_ fun ε hε =>
          hγ.eventually_mem_image (hI k) isOpen_Ioo fun u hu =>
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [(hfix k _ (haR k)).self_of_nhds 1]
        exact (h.mem_carrier_iff k _ (haR k)).2 ⟨hab, Or.inl rfl⟩
      · rw [(hfix k _ (hbR k)).self_of_nhds 1]
        exact (h.mem_carrier_iff k _ (hbR k)).2 ⟨hab, Or.inr rfl⟩
      · rw [Complex.exp_pi_mul_I, neg_neg]
        exact hplus k u hu
      · have h1 := min_le_left (a k) (1 - b k)
        have h2 := min_le_right (a k) (1 - b k)
        have h3 : u ∈ Ico 0 (a k) ∪ Ioc (b k) 1 := hu.imp
          (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨h.1, by linarith [h.2]⟩
        have h4 : u ∈ Icc 0 (a k) ∪ Icc (b k) 1 :=
          union_subset_union Ico_subset_Icc_self Ioc_subset_Icc_self h3
        have h5 := hminus k u h4 fun h5 => by
          rcases h3 with h3 | h3 <;> rcases h5.2 with rfl | rfl
          exacts [h3.2.false, h3.2.not_gt hab, h3.1.not_gt hab, h3.1.false]
        exact ⟨mem_iUnion.2 ⟨k, u, hI' k u h4, rfl⟩, h5.2, h5.1.trans Complex.exp_pi_mul_I.symm⟩
      · rcases hu with rfl | rfl
        · refine htr k _ (haR k) ?_
          rw [(hfix k _ (haR k)).self_of_nhds 1]
          exact (h.mem_carrier_iff k _ (haR k)).2 ⟨hab, Or.inl rfl⟩
        · refine htr k _ (hbR k) ?_
          rw [(hfix k _ (hbR k)).self_of_nhds 1]
          exact (h.mem_carrier_iff k _ (hbR k)).2 ⟨hab, Or.inr rfl⟩
      · exact (image_mono hI'').trans
          (subset_iUnion (fun k => (fun u => ψ 1 (K k u)) '' Icc 0 1) k)
    · by_cases h1 : a k < b k ∧ u ∈ Icc (a k) (b k)
      · exact Or.inl ⟨(hJ k).2 h1.1, h1.2⟩
      · refine Or.inr (hminus k u ((hcases k u hu).resolve_right fun h2 =>
          h1 ⟨h2.1.trans h2.2, Ioo_subset_Icc_self h2⟩) fun h2 => h1 ⟨h2.1, ?_⟩)
        rcases h2.2 with rfl | rfl
        exacts [⟨le_rfl, h2.1.le⟩, ⟨h2.1.le, le_rfl⟩]
    · rw [show (J : Set κ) = {k | a k < b k} from ext fun k => by simp [J]]
      refine h.crossesStrips.congr (fun k hk i => Set.disjoint_left.2 ?_) fun k hk u hu =>
        (hfix k u ((hcases k u hu).resolve_right fun h1 => hk (h1.1.trans h1.2))).self_of_nhds 1
      rintro _ ⟨u, hu, rfl⟩ ⟨p, hp, (he : F i p = ψ 1 (K k u))⟩
      rcases hcases k u hu with h1 | h1
      · rw [(hfix k u h1).self_of_nhds 1] at he
        exact Set.disjoint_left.1 (h.crossesStrips.disjoint k hk i) ⟨u, hu, rfl⟩ ⟨p, hp, he⟩
      · obtain ⟨h2, h3⟩ := hplus k u h1
        rw [← he] at h2 h3
        exact hone (h3.symm.trans ((h.isStripBook.eq_neg_one_or_mem i hp).resolve_right h2))
    · exact htr k u ((hcases k u hu).resolve_right fun h1 => (hplus k u h1).1 hL) hL
  have hf' : ∀ᶠ y in 𝓝ˢ (ψ 1 '' ⋃ k, K k '' Icc 0 1),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ (ψ 1).symm) y := by
    have h1 : MapsTo (ψ 1).symm (ψ 1 '' ⋃ k, K k '' Icc 0 1) (⋃ k, K k '' Icc 0 1) := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [(ψ 1).symm_apply_apply]
    filter_upwards [((ψ 1).symm.continuous.tendsto_nhdsSet h1).eventually hf] with y hy
    exact hy.comp y (ψ 1).symm.contMDiff.contMDiffAt
  refine (hstage.hasLoopBook (f := f ∘ (ψ 1).symm) hγ (fun k hk => ⟨(h.le k).1, (hJ k).1 hk,
    (h.le k).2.2⟩) (himage ▸ hN') (himage ▸ hf') ?_ ?_).of_isotopy hψ hw (fun k u hu => rfl)
    (fun k i u hu hi => ?_) fun k u hu => Eventually.of_forall fun x =>
      congrArg f ((ψ 1).symm_apply_apply x)
  · rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    exact (congrArg f ((ψ 1).symm_apply_apply x)).trans (hf0 x hx)
  · rw [← himage]
    rintro _ ⟨x, hx, rfl⟩
    have h1 := mfderiv_comp_apply x ((hf'.self_of_nhdsSet _ ⟨x, hx, rfl⟩).mdifferentiableAt
      (by simp)) ((ψ 1).contMDiff.mdifferentiable (by simp) x) (N x)
    rw [show (f ∘ (ψ 1).symm) ∘ ψ 1 = f from
      funext fun x => congrArg f ((ψ 1).symm_apply_apply x)] at h1
    have h2 := hfN x hx
    rw [rate, h1] at h2
    rw [rate, hN'x]
    exact h2
  · refine hnear.self_of_nhdsSet _ (by_contra fun h1 => Set.disjoint_left.1 (h.disjoint_strip i)
      ⟨hΓ k u hu, h1⟩ (image_mono (prod_mono_right ?_) hi)) 1
    exact Icc_subset_Icc (by norm_num) (by norm_num)

/-- **Threaded loops lie on a page after half twists.** -/
theorem IsLoopBook.hasLoopBook (h : IsLoopBook o T ρ δ F w K a b φ S c τ)
    (hN : IsForward o L.carrier ρ (⋃ k, K k '' Icc 0 1) φ N)
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, K k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, K k '' Icc 0 1, f x = 0)
    (hfN : ∀ x ∈ ⋃ k, K k '' Icc 0 1, 0 < rate f x (N x)) : HasLoopBook o T ρ δ F w K f := by
  classical
  induction hm : S.card generalizing n d L T ρ δ F S N f with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hm
    exact h.hasLoopBook_of_empty hN hf hf0 hfN
  | succ m ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨n', L', T', ρ', δ', F', C, hB', hadd, hlast, hC, hRC, hΓC, hoff, hfwd⟩ :=
      h.exists_erase hi
    obtain ⟨N', hN₁, hN₂, hNw⟩ := hfwd N hN
    obtain ⟨v, hv, ht⟩ := h.exists_isThreaded
    have hΓ : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K k u ∈ ⋃ k, K k '' Icc 0 1 := fun k u hu =>
      mem_iUnion.2 ⟨k, u, hu, rfl⟩
    obtain ⟨g, ψ, hg, hg0, hgN, hψ, hψΓ, hψg⟩ := h.isBouquet.exists_isotopy_of_isForward
      L.isClosed_carrier hv.contMDiffAt ht.contMDiffAt_phase.self_of_nhdsSet
      (fun x => ht.eq_or_eq_neg) h.transverse hN hN₁ hNw hf hf0 hfN
    have h' : IsLoopBook o T' ρ' δ' F' w K a b φ (S.erase i) c τ := by
      refine ⟨hB', h.isBouquet, h.le, fun k u hu => (hoff _ (Set.disjoint_left.1 hRC
        (mem_iUnion.2 ⟨k, u, hu, rfl⟩))).1.trans (h.mem_carrier_iff k u hu), fun k u hu hL => ?_,
        h.crossesStrips.of_addsStrip hadd Subset.rfl (by simp) (fun k u hu p hp he => absurd
          ⟨p, hp, he.symm⟩ (Set.disjoint_left.1 hlast (hΓ k u hu))) fun k hk => absurd hk.1 hk.2⟩
      have h1 := hΓC _ (hΓ k u hu) hL
      obtain ⟨f, hf, hfd⟩ := h.transverse k u hu ((hoff _ h1).1.1 hL)
      exact ⟨f, hf.congr (eventually_of_mem (hC.isOpen_compl.mem_nhds h1) fun x hx =>
        (hoff x hx).2), hfd⟩
    obtain ⟨k⟩ := id ‹Nonempty κ›
    exact ((ih h' hN₂ hg hg0 hgN (by rw [Finset.card_erase_of_mem hi, hm, Nat.add_sub_cancel])
      ).of_addsStrip hadd hB'.isStripBook hB'.mem_openPage hB'.notMem_strip).of_isotopy hψ
      (fun t => hψΓ t w (h.isBouquet.apply_zero k ▸ hΓ k 0 ⟨le_rfl, zero_le_one⟩))
      (fun k u hu => (hψΓ 1 _ (hΓ k u hu)).symm) (fun _ _ _ _ _ => rfl)
      fun k u hu => hψg.filter_mono (nhds_le_nhdsSet (hΓ k u hu))

omit [Nonempty κ] in
/-- **Half twists with loops in the page.**  The loops `K k` are threaded through the open book off
the strips, and the loops `K' k` lie in the page and cross the strips.  After half twists they lie
on a page all together. -/
theorem IsThreadedLoops.hasLoopBook {κ' : Type*} [Finite κ'] [Nonempty (κ' ⊕ κ)] {K' : κ' → ℝ → M}
    {v : (x : M) → TangentSpace (𝓡 3) x} (h : IsThreadedLoops L.carrier ρ v w K a b φ S c τ)
    (hv : IsTurningField L.carrier ρ v) (hB : IsStripBook o T ρ δ F) (hρ : ∀ x ∈ L.carrier, ρ x = 0)
    (hw : w ∈ openPage L ρ) (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1))
    (hKF : ∀ k i, Disjoint (K k '' Icc 0 1) (F i '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hK : IsBouquet w (Sum.elim K' K)) (hK' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, K' k u ∈ openPage L ρ)
    (hK'F : CrossesStrips F K' ∅) (hN : IsForward o L.carrier ρ (⋃ k, K k '' Icc 0 1) φ N)
    (hN' : ∀ x ∈ ⋃ k, K' k '' Icc 0 1,
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (N x))).im)
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, Sum.elim K' K k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, Sum.elim K' K k '' Icc 0 1, f x = 0)
    (hfN : ∀ x ∈ ⋃ k, Sum.elim K' K k '' Icc 0 1, 0 < rate f x (N x)) :
    HasLoopBook o T ρ δ F w (Sum.elim K' K) f := by
  obtain ⟨φ', hφ, hφ', h'⟩ := (h.isLoopBook hB hρ hw hwF hKF hv).exists_sumElim hK hK' (by
    convert hK'F.sumElim hKF
    ext (k | k)
    · simp
    · simpa using (h.lt k).2.1)
  refine h'.hasLoopBook ?_ hf hf0 hfN
  rw [iUnion_sum, union_comm]
  refine hN.union hφ hφ' (fun x hx => ?_) hN'
  obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
  exact (hK' k u hu).2

end FurtherProofs.ContactClass

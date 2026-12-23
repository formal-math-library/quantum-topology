/-
Removing the extrema of a Morse function between two levels of a closed surface.
-/
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.BandCancel
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Saddle

/-!
# Only saddles between two levels of a surface

A Morse function on a closed surface is changed in an open region, each component of which is a
band between the same two levels, until all its critical points there are saddles.  A minimum
forces a saddle with a branch from a lower minimum and is cancelled with it, and maxima are minima
of the function turned upside down.

## Main results

* `FurtherProofs.ContactClass.exists_only_saddles`: only saddles in a band of a surface;
* `FurtherProofs.ContactClass.exists_only_saddles_region`: only saddles in a region.
-/

noncomputable section

open Set Function Filter Canon HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ} {O : Set M} {b c : ℝ}

/-- A Morse function on a closed surface is changed inside a band until it has no minimum there;
the critical points that remain keep their germs. -/
private theorem exists_no_minimum (hband : IsHeightBand 2 f O b c) (hf : IsMorseFunction (𝓡 2) f)
    (hinj : InjOn f ({z | IsCriticalPoint (𝓡 2) f z} ∩ O))
    (hidx : ∀ p, IsCriticalPoint (𝓡 2) f p → ∃ i, HasMorseIndex 2 f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 2) g ∧ IsHeightBand 2 g O b c ∧ (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧
      (∀ p, IsCriticalPoint (𝓡 2) g p → IsCriticalPoint (𝓡 2) f p ∧ g =ᶠ[𝓝 p] f) ∧
      ∀ p ∈ O, IsCriticalPoint (𝓡 2) g p → ¬HasMorseIndex 2 g p 0 := by
  classical
  induction hk : hf.finite_setOf_isCriticalPoint.toFinset.card using Nat.strong_induction_on
    generalizing f with
  | _ k ih =>
  by_cases hmin : ∃ p ∈ O, IsCriticalPoint (𝓡 2) f p ∧ HasMorseIndex 2 f p 0
  swap
  · exact ⟨f, hf, hband, fun z _ => .refl _ _, fun p hp => ⟨hp, .refl _ _⟩,
      fun p hpO hp hi => hmin ⟨p, hpO, hp, hi⟩⟩
  obtain ⟨p, hpO, hp, hp0⟩ := hmin
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf fun q hq =>
    let ⟨i, hi⟩ := hidx q hq; ⟨i, hi.2⟩
  obtain ⟨X, hX, -, -, hbr⟩ := hX₀.exists_branches_push (n := 1) hf isClosed_empty
    fun _ _ hx => hx.elim
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX.1
  obtain ⟨p₀, p', q, x, x', hp₀, hp', hq, hp₀O, hqO, hlt, hb, ht, hb', ht'⟩ :=
    hband.exists_saddle_to_lower_minimum (n := 1) hX hf hφ le_rfl hinj
      (fun x q hq hxq h => hbr φ hφ q hq x hxq h) ((hX.hasMorseIndex_iff hp).1 hp0) hpO
  obtain ⟨g, K, hg, -, hKO, hgK, hgc, hgf⟩ :=
    hband.exists_cancel_minimum (n := 1) hX hf hφ hp₀ hp' hq hb ht hb' ht' hlt hp₀O hqO
  have hgcr : ∀ z, IsCriticalPoint (𝓡 2) g z → IsCriticalPoint (𝓡 2) f z ∧ g z = f z :=
    fun z hz => ⟨((hgc z).1 hz).1, (hgf z hz).eq_of_nhds⟩
  obtain ⟨g', hg', hband', hout', hcr', hno⟩ := ih _ (by
      rw [← hk]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact ((hgc z).1 hz).1
      · have := hsub ((Set.Finite.mem_toFinset _).2
          (hX.isCriticalPoint_of_field_eq_zero hp₀.field_eq_zero))
        rw [Set.Finite.mem_toFinset] at this
        exact ((hgc p₀).1 this).2.1 rfl)
    (hband.congr hg hKO hgK fun z hz hzc => (hgcr z hzc).2 ▸ hband.mem_Ioo z hz) hg
    (fun u hu v hv e => hinj ⟨(hgcr u hu.1).1, hu.2⟩ ⟨(hgcr v hv.1).1, hv.2⟩ (by
      rwa [← (hgcr u hu.1).2, ← (hgcr v hv.1).2]))
    (fun z hz => by
      obtain ⟨i, hi⟩ := hidx z ((hgcr z hz).1)
      exact ⟨i, (Cerf.hasMorseIndex_congr (hgf z hz)).2 hi⟩) rfl
  exact ⟨g', hg', hband', fun z hz => (hout' z hz).trans (hgK z fun hzK => hz (hKO hzK)),
    fun z hz => ⟨(hgcr z (hcr' z hz).1).1, (hcr' z hz).2.trans (hgf z (hcr' z hz).1)⟩, hno⟩

/-- A Morse function on a closed surface is changed inside a band until all its critical points
there are saddles; the critical points that remain keep their germs. -/
theorem exists_only_saddles (hband : IsHeightBand 2 f O b c) (hf : IsMorseFunction (𝓡 2) f)
    (hinj : InjOn f ({z | IsCriticalPoint (𝓡 2) f z} ∩ O))
    (hidx : ∀ p, IsCriticalPoint (𝓡 2) f p → ∃ i, HasMorseIndex 2 f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 2) g ∧ IsHeightBand 2 g O b c ∧ (∀ z ∉ O, g =ᶠ[𝓝 z] f) ∧
      (∀ p, IsCriticalPoint (𝓡 2) g p → IsCriticalPoint (𝓡 2) f p ∧ g =ᶠ[𝓝 p] f) ∧
      ∀ p ∈ O, IsCriticalPoint (𝓡 2) g p → HasMorseIndex 2 g p 1 := by
  obtain ⟨g, hg, hgband, hgout, hgcr, hgmin⟩ := exists_no_minimum hband hf hinj hidx
  have hgidx : ∀ p, IsCriticalPoint (𝓡 2) g p → ∃ i, HasMorseIndex 2 g p i :=
    fun p hp => let ⟨i, hi⟩ := hidx p (hgcr p hp).1
      ⟨i, (Cerf.hasMorseIndex_congr (hgcr p hp).2).2 hi⟩
  have hneg : ∀ {z}, IsCriticalPoint (𝓡 2) (fun z => -g z) z → IsCriticalPoint (𝓡 2) g z :=
    fun h => isCriticalPoint_neg_iff.1 h
  obtain ⟨h, hh, hhband, hhout, hhcr, hhmin⟩ := exists_no_minimum hgband.neg hg.neg
    (fun u hu v hv e => hinj ⟨(hgcr u (hneg hu.1)).1, hu.2⟩ ⟨(hgcr v (hneg hv.1)).1, hv.2⟩ (by
      rw [← (hgcr u (hneg hu.1)).2.eq_of_nhds, ← (hgcr v (hneg hv.1)).2.eq_of_nhds]
      exact neg_injective e))
    fun p hp => let ⟨i, hi⟩ := hgidx p (hneg hp); ⟨_, hi.neg⟩
  have hback : ∀ {z}, h =ᶠ[𝓝 z] (fun w => -g w) → (fun w => -h w) =ᶠ[𝓝 z] g := fun e =>
    e.mono fun w hw => by simp [hw]
  have hcrit : ∀ {z}, IsCriticalPoint (𝓡 2) (fun w => -h w) z →
      IsCriticalPoint (𝓡 2) g z ∧ (fun w => -h w) =ᶠ[𝓝 z] g := fun {z} hz =>
    have hz' := hhcr z (isCriticalPoint_neg_iff.1 hz)
    ⟨hneg hz'.1, hback hz'.2⟩
  refine ⟨fun w => -h w, hh.neg, by simpa using hhband.neg,
    fun z hz => (hback (hhout z hz)).trans (hgout z hz),
    fun p hp => ⟨(hgcr p (hcrit hp).1).1, (hcrit hp).2.trans (hgcr p (hcrit hp).1).2⟩,
    fun p hpO hp => ?_⟩
  obtain ⟨i, hi⟩ := hgidx p (hcrit hp).1
  have h0 : i ≠ 0 := fun e => hgmin p hpO (hcrit hp).1 (e ▸ hi)
  have h2 : i ≠ 2 := fun e => by
    have hp' := isCriticalPoint_neg_iff.1 hp
    exact hhmin p hpO hp' ((Cerf.hasMorseIndex_congr (hhcr p hp').2).2
      (by simpa [e] using hi.neg))
  obtain rfl : i = 1 := by have := hi.1; omega
  exact (Cerf.hasMorseIndex_congr (hcrit hp).2).2 hi

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M] in
/-- A band is one of every function with the same germs on its closure. -/
private theorem isHeightBand_congr {g : M → ℝ} (h : IsHeightBand 2 f O b c)
    (hg : ∀ x ∈ closure O, g =ᶠ[𝓝 x] f) : IsHeightBand 2 g O b c where
  isOpen := h.isOpen
  isPreconnected := h.isPreconnected
  lt := h.lt
  mem_Ioo x hx := (hg x (subset_closure hx)).eq_of_nhds ▸ h.mem_Ioo x hx
  eq_or_eq x hx hxO := (hg x hx).eq_of_nhds ▸ h.eq_or_eq x hx hxO
  not_critical x hx hxO hc :=
    h.not_critical x hx hxO ((isCriticalPoint_iff_of_eventuallyEq (hg x hx)).1 hc)
  exists_eq_low := let ⟨x, hx, e⟩ := h.exists_eq_low; ⟨x, hx, (hg x hx).eq_of_nhds.trans e⟩
  exists_eq_high := let ⟨x, hx, e⟩ := h.exists_eq_high; ⟨x, hx, (hg x hx).eq_of_nhds.trans e⟩

/-- A Morse function on a closed surface is changed in a region, each component of which is a band
between the same two levels, until all its critical points there are saddles. -/
theorem exists_only_saddles_region {W : Set M} (hW : IsOpen W)
    (hband : ∀ p ∈ W, IsHeightBand 2 f (connectedComponentIn W p) b c)
    (hf : IsMorseFunction (𝓡 2) f) (hinj : InjOn f ({z | IsCriticalPoint (𝓡 2) f z} ∩ W))
    (hidx : ∀ p, IsCriticalPoint (𝓡 2) f p → ∃ i, HasMorseIndex 2 f p i) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 2) g ∧ (∀ p ∈ W, g p ∈ Ioo b c) ∧ (∀ z ∉ W, g =ᶠ[𝓝 z] f) ∧
      ∀ p ∈ W, IsCriticalPoint (𝓡 2) g p → HasMorseIndex 2 g p 1 := by
  classical
  have hfin : {p | IsCriticalPoint (𝓡 2) f p ∧ p ∈ W ∧ ¬HasMorseIndex 2 f p 1}.Finite :=
    hf.finite_setOf_isCriticalPoint.subset fun p hp => hp.1
  induction hk : hfin.toFinset.card using Nat.strong_induction_on generalizing f with
  | _ k ih =>
  by_cases hbad : ∃ p ∈ W, IsCriticalPoint (𝓡 2) f p ∧ ¬HasMorseIndex 2 f p 1
  swap
  · simp only [not_exists, not_and, not_not] at hbad
    exact ⟨f, hf, fun p hp => (hband p hp).mem_Ioo p (mem_connectedComponentIn hp),
      fun _ _ => .refl _ _, hbad⟩
  obtain ⟨p, hpW, hp, hp1⟩ := hbad
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have hsub : connectedComponentIn W p ⊆ W := connectedComponentIn_subset W p
  obtain ⟨g, hg, hgband, hgout, hgcr, hg1⟩ := exists_only_saddles (hband p hpW) hf
    (hinj.mono (inter_subset_inter_right _ hsub)) hidx
  have hgc : ∀ z, IsCriticalPoint (𝓡 2) g z → g z = f z := fun z hz => (hgcr z hz).2.eq_of_nhds
  obtain ⟨g', hg', hval, hout, hg'1⟩ := ih _ (by
      rw [← hk]
      refine Finset.card_lt_card ⟨fun z hz => ?_, fun hsub' => ?_⟩
      · simp only [Set.Finite.mem_toFinset, mem_ofPred_eq] at hz ⊢
        exact ⟨(hgcr z hz.1).1, hz.2.1,
          fun h => hz.2.2 ((Cerf.hasMorseIndex_congr (hgcr z hz.1).2).2 h)⟩
      · have h := hsub' ((Set.Finite.mem_toFinset _).2 ⟨hp, hpW, hp1⟩)
        rw [Set.Finite.mem_toFinset] at h
        exact h.2.2 (hg1 p (mem_connectedComponentIn hpW) h.1))
    (fun q hq => by
      by_cases hqp : connectedComponentIn W q = connectedComponentIn W p
      · rw [hqp]
        exact hgband
      refine isHeightBand_congr (hband q hq) fun x hx => hgout x fun hxO => ?_
      obtain ⟨y, hyp, hyq⟩ := mem_closure_iff.1 hx _ hW.connectedComponentIn hxO
      exact hqp ((connectedComponentIn_eq hyq).trans (connectedComponentIn_eq hyp).symm))
    hg (fun u hu v hv e => hinj ⟨(hgcr u hu.1).1, hu.2⟩ ⟨(hgcr v hv.1).1, hv.2⟩ (by
      rwa [← hgc u hu.1, ← hgc v hv.1]))
    (fun z hz => by
      obtain ⟨i, hi⟩ := hidx z (hgcr z hz).1
      exact ⟨i, (Cerf.hasMorseIndex_congr (hgcr z hz).2).2 hi⟩)
    (hg.finite_setOf_isCriticalPoint.subset fun p hp => hp.1) rfl
  exact ⟨g', hg', hval, fun z hz => (hout z hz).trans (hgout z fun h => hz (hsub h)), hg'1⟩

end FurtherProofs.ContactClass

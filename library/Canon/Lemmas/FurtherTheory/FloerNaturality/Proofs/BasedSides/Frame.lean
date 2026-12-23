/-
Sides of Morse functions between two closed sets, through a given point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Displace
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Retime
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Raise

/-!
# Frames and the sides in them

A frame consists of two closed sets `A` and `B` with one common point `w`, of the germ of a function
about them and of a field along a seam in them, such that `A` contains the backward and `B` the
forward orbits of its points under every field which is the given one near the seam. A side in the
frame of a Morse function with this germ is a splitting set which has `A` below, `B` above and `w`
on its boundary, and which is near `w` a sublevel of the function.

Every Morse function with the germ has a side in the frame, and the sides of one function are moved
into each other by flows which fix a neighbourhood of the two sets.

## Main definitions and results

* `FurtherTheory.FloerNaturality.IsFrame`, `FurtherTheory.FloerNaturality.IsFrameSide`;
* `FurtherTheory.FloerNaturality.IsFrame.exists_isFrameSide`: existence;
* `FurtherTheory.FloerNaturality.IsFrame.isFlowMovableOff`: uniqueness for one function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- The closed sets `A` and `B` with the common point `w`, the germ of `g` about them and the field
`Z` along the seam `S` form a frame. -/
structure IsFrame (g : M → ℝ) (Z : M → E3) (S A B : Set M) (w : M) : Prop where
  isClosed_seam : IsClosed S
  isClosed_low : IsClosed A
  isClosed_high : IsClosed B
  inter_eq : A ∩ B = {w}
  seam_subset : S ⊆ A ∪ B
  mem_seam : w ∈ S
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 3) M)
  pos : ∀ x ∈ S, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (Z x)
  eq_of_level : ∀ᶠ x in 𝓝 w, x ∈ A ∪ B → g x = g w → x = w
  flow_mem_low : ∀ {X : M → E3} {φ : ℝ → M → M}, IsFlowOf φ X →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x ∈ S, X =ᶠ[𝓝 x] Z) → ∀ x ∈ A, ∀ t ≤ 0, φ t x ∈ A
  flow_mem_high : ∀ {X : M → E3} {φ : ℝ → M → M}, IsFlowOf φ X →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x ∈ S, X =ᶠ[𝓝 x] Z) → ∀ x ∈ B, ∀ t, 0 ≤ t → φ t x ∈ B
  nondegenerate : ∀ p ∈ A ∪ B, IsCriticalPoint (𝓡 3) g p → IsNondegenerateCriticalPoint (𝓡 3) g p
  low : ∀ p ∈ A, IsCriticalPoint (𝓡 3) g p → IsLowCritical g p
  high : ∀ p ∈ B, IsCriticalPoint (𝓡 3) g p → ¬IsLowCritical g p

/-- The set `U` is a splitting set of `f` with `A` below and `B` above which is near their common
point `w` the sublevel of `f` through it. -/
structure IsFrameSide (A B : Set M) (w : M) (f : M → ℝ) (U : Set M) : Prop where
  isSplittingSet : IsSplittingSet f U
  mem_of_low : ∀ x ∈ A, x ≠ w → x ∈ U
  notMem_of_high : ∀ x ∈ B, x ≠ w → x ∉ closure U
  mem_iff : ∀ᶠ x in 𝓝 w, (x ∈ U ↔ f x < f w)

/-- The closure of the lower side of a cut contains its level. -/
theorem mem_closure_of_cut {X : M → E3} {k : M → ℝ} {φ : ℝ → M → M} (hk : IsFlowCut X k)
    (hφ : IsFlowOf φ X) {x : M} (hx : k x ≤ 0) : x ∈ closure {x | k x < 0} := by
  rcases hx.lt_or_eq with hx | hx
  · exact subset_closure hx
  have hc : Tendsto (fun t => φ t x) (𝓝[<] 0) (𝓝 x) :=
    ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x
      (hφ.map_zero x)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
  by_contra hge
  have := hk.pos_of_lt hφ (s := t) (t := 0) (x := x) (not_lt.1 hge) ht
  rw [hφ.map_zero] at this
  exact this.ne' hx

variable {g f : M → ℝ} {Z : M → E3} {S A B U V : Set M} {w : M}

namespace IsFrame

/-- The common point belongs to both sets. -/
theorem mem_low (h : IsFrame g Z S A B w) : w ∈ A ∧ w ∈ B := by
  have : w ∈ A ∩ B := by rw [h.inter_eq]; rfl
  exact this

/-- A function with the germ increases along the seam. -/
theorem pos_of_eq (h : IsFrame g Z S A B w) (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) {x : M} (hx : x ∈ S) :
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) := by
  rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f x = differential (𝓡 3) 𝓘(ℝ, ℝ) g x from
    (hf x (h.seam_subset hx)).mfderiv_eq]
  exact h.pos x hx

/-- A function with the germ has no critical point on the seam. -/
theorem not_isCriticalPoint (h : IsFrame g Z S A B w) (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) {x : M}
    (hx : x ∈ S) : ¬IsCriticalPoint (𝓡 3) f x := fun hc =>
  (h.pos_of_eq hf hx).ne' (DFunLike.congr_fun hc.2 (Z x))

variable [T2Space M] [CompactSpace M]

/-- A splitting field which is the given one near the seam has a cut which is a side in the
frame and near the common point a level of the function. -/
theorem exists_cut (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) {X : M → E3} {k : M → ℝ} (hs : IsSplitting f X k)
    (hX : ∀ x ∈ S, X =ᶠ[𝓝 x] Z) :
    ∃ k', IsSplitting f X k' ∧ (∀ x ∈ A, x ≠ w → k' x < 0) ∧ (∀ x ∈ B, x ≠ w → 0 < k' x) ∧
      k' =ᶠ[𝓝 w] fun x => f x - f w := by
  have hp := hs.pseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hp.contMDiff_field
  have hψ := hp.isLyapunovFlow hfm hφ
  obtain ⟨l, hl, hlf⟩ := hp.exists_isFlowCut_eq_sub hfm (h.not_isCriticalPoint hf h.mem_seam)
  have hfw : f =ᶠ[𝓝 w] g := hf w (.inl h.mem_low.1)
  have hiff : ∀ p ∈ A ∪ B, X p = 0 →
      IsCriticalPoint (𝓡 3) f p ∧ IsCriticalPoint (𝓡 3) g p ∧
        (k p < 0 ↔ IsLowCritical g p) := fun p hpAB hp0 => by
    have hc := hp.eq_zero_iff.1 hp0
    exact ⟨hc, (isCriticalPoint_iff_of_eventuallyEq (hf p hpAB)).1 hc,
      (hs.neg_iff p hc).trans (isLowCritical_iff_of_eventuallyEq (hf p hpAB))⟩
  obtain ⟨k', hk', hz, hA, hB, he⟩ := exists_cut_between hs.cut hl hφ hp.contMDiff_field
    (fun x => by
      obtain ⟨a, ha, hal⟩ := hψ.reverse.exists_tendsto x
      exact ⟨a, ha, by simpa [comp_def] using hal.comp tendsto_neg_atBot_atTop⟩)
    (fun x => hψ.exists_tendsto x) h.isClosed_low h.isClosed_high
    (h.flow_mem_low hφ hp.contMDiff_field hX) (h.flow_mem_high hφ hp.contMDiff_field hX)
    (fun p hpA hp0 => by
      obtain ⟨-, hg, hk⟩ := hiff p (.inl hpA) hp0
      exact hk.2 (h.low p hpA hg))
    (fun p hpB hp0 => by
      obtain ⟨-, hg, hk⟩ := hiff p (.inr hpB) hp0
      exact lt_of_le_of_ne (not_lt.1 fun hlt => h.high p hpB hg (hk.1 hlt))
        (hs.cut.ne_zero_of_field_eq_zero hp0).symm)
    h.inter_eq (hlf.eq_of_nhds.trans (sub_self _)) (by
      filter_upwards [hlf, hfw, h.eq_of_level] with x h1 h2 h3 hx h0
      refine h3 hx ?_
      rw [← h2, ← hfw.eq_of_nhds]
      linarith [h1.symm.trans h0])
  exact ⟨k', ⟨hp, hk', fun p hc => by rw [hz p (hp.eq_zero p hc), hs.neg_iff p hc]⟩, hA, hB,
    he.trans hlf⟩

/-- A pseudo-gradient is changed near the seam to the given field there, off a closed set. -/
theorem exists_seamField (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) {X : M → E3} (hX : IsPseudoGradient f X) {K : Set M}
    (hK : IsClosed K) (hKS : Disjoint K S) :
    ∃ Y, IsPseudoGradient f Y ∧ (∀ x ∈ S, Y =ᶠ[𝓝 x] Z) ∧ ∀ x, ∃ c ∈ Icc (0 : ℝ) 1,
      Y x = (1 - c) • X x + c • Z x ∧ (c ≠ 0 → x ∉ K ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x)) := by
  set O : Set M := {x | 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x)} ∩ Kᶜ
  have hO : IsOpen O := (isOpen_lt continuous_const
    (continuous_differential_apply h.contMDiff_field hfm.1)).inter hK.isOpen_compl
  have hSO : S ⊆ O := fun x hx => ⟨h.pos_of_eq hf hx, disjoint_right.1 hKS hx⟩
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hO.isClosed_compl h.isClosed_seam (disjoint_left.2 fun x hx hxS => hx (hSO hxS))
  have hout : ∀ x ∉ O, χ x = 0 := fun x hx =>
    (eventually_nhdsSet_iff_forall.1 hχ0 x hx).self_of_nhds
  have hsm : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, (1 - χ x) • X x + χ x • Z x⟩ : TangentBundle (𝓡 3) M) :=
    ((contMDiff_const.sub χ.contMDiff).smul_section hX.contMDiff_field).add_section
      (χ.contMDiff.smul_section h.contMDiff_field)
  refine ⟨fun x => (1 - χ x) • X x + χ x • Z x, ⟨hsm, fun p hp => ?_, fun x hx => ?_⟩,
    fun x hx => ?_, fun x => ⟨χ x, hχI x, rfl, fun hc => ?_⟩⟩
  · have h0 : differential (𝓡 3) 𝓘(ℝ, ℝ) f p (Z p) = 0 := DFunLike.congr_fun hp.2 (Z p)
    have : p ∉ O := fun hpO => (show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f p (Z p) from hpO.1).ne' h0
    simp [hout p this, hX.eq_zero p hp]
  · have h1 := hX.pos x hx
    have e : differential (𝓡 3) 𝓘(ℝ, ℝ) f x ((1 - χ x) • X x + χ x • Z x) =
        (1 - χ x) * differential (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) +
          χ x * differential (𝓡 3) 𝓘(ℝ, ℝ) f x (Z x) := by
      rw [map_add, map_smul, map_smul]
      rfl
    rw [e]
    by_cases hxO : x ∈ O
    · exact convex_Ioi (0 : ℝ) h1 hxO.1 (sub_nonneg.2 (hχI x).2) (hχI x).1 (by ring)
    · simpa [hout x hxO] using h1
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [hy]
  · have : x ∈ O := by_contra fun hx => hc (hout x hx)
    exact ⟨this.2, this.1⟩

end IsFrame

/-- A side in a frame is cut out by a splitting with the given field near the seam which is near
the common point a level of the function. -/
theorem IsFrameSide.exists_isSplitting [T2Space M] [CompactSpace M] (hU : IsFrameSide A B w f U)
    (h : IsFrame g Z S A B w) (hfm : IsMorseFunction (𝓡 3) f) (hf : ∀ x ∈ A ∪ B, f =ᶠ[𝓝 x] g) :
    ∃ X k, IsSplitting f X k ∧ (∀ x ∈ S, X =ᶠ[𝓝 x] Z) ∧ {x | k x < 0} = U ∧
      (∀ x ∈ A, x ≠ w → k x < 0) ∧ (∀ x ∈ B, x ≠ w → 0 < k x) ∧
      k =ᶠ[𝓝 w] fun x => f x - f w := by
  obtain ⟨⟨X, k, hs, rfl⟩, hA, hB, hw⟩ := hU
  have hp := hs.pseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hp.contMDiff_field
  obtain ⟨l, hl, hlf⟩ := hp.exists_isFlowCut_eq_sub hfm (h.not_isCriticalPoint hf h.mem_seam)
  have hkc := hs.cut.contMDiff.continuous
  have hkB : ∀ x ∈ B, x ≠ w → 0 < k x := fun x hx hxw => by
    by_contra hle
    exact hB x hx hxw (mem_closure_of_cut hs.cut hφ (not_lt.1 hle))
  have hsign : ∀ᶠ x in 𝓝 w, (0 < k x ↔ 0 < l x) ∧ (k x = 0 ↔ l x = 0) := by
    have hlim : ∀ {u v : M → ℝ} {x : M}, Continuous v → (∀ᶠ y in 𝓝 x, u y < 0 → v y < 0) →
        x ∈ closure {y | u y < 0} → v x ≤ 0 := fun {u v x} hv huv hx => by
      by_contra hpos
      obtain ⟨y, ⟨h1, h2⟩, h3⟩ := mem_closure_iff_nhds.1 hx _
        (huv.and ((hv.tendsto x).eventually (eventually_gt_nhds (not_le.1 hpos))))
      exact (h1 h3).asymm h2
    filter_upwards [hw.eventually_nhds, hlf.eventually_nhds] with x h1 h2
    have h3 : ∀ᶠ y in 𝓝 x, (k y < 0 ↔ l y < 0) := by
      filter_upwards [h1, h2] with y h1 h2
      rw [h2, sub_neg]
      exact h1
    have h0 := h3.self_of_nhds
    have e : k x = 0 ↔ l x = 0 := by
      constructor
      · intro hx
        exact le_antisymm (hlim hl.contMDiff.continuous (h3.mono fun y hy => hy.1)
          (mem_closure_of_cut hs.cut hφ hx.le)) (not_lt.1 fun hlt => (h0.2 hlt).ne hx)
      · intro hx
        exact le_antisymm (hlim hkc (h3.mono fun y hy => hy.2)
          (mem_closure_of_cut hl hφ hx.le)) (not_lt.1 fun hlt => (h0.1 hlt).ne hx)
    refine ⟨?_, e⟩
    rw [← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, h0, e]
  obtain ⟨k', hk', hsgn, he⟩ := exists_blend_sign hs.cut hl hφ hsign
  have hk'f : k' =ᶠ[𝓝 w] fun x => f x - f w := he.trans hlf
  obtain ⟨O, hO, hOo, hwO⟩ := eventually_nhds_iff.1 hk'f
  have hk'A : ∀ x ∈ A, x ≠ w → k' x < 0 := fun x hx hxw => (hsgn x).1.2 (hA x hx hxw)
  have hk'B : ∀ x ∈ B, x ≠ w → 0 < k' x := fun x hx hxw => by
    have := hkB x hx hxw
    exact lt_of_le_of_ne (not_lt.1 fun hlt => ((hsgn x).1.1 hlt).asymm this)
      fun h0 => this.ne' ((hsgn x).2.1 h0.symm)
  obtain ⟨Y, hY, hYS, hYc⟩ := h.exists_seamField hfm hf hp (K := {x | k' x = 0} \ O)
    ((isClosed_eq hk'.contMDiff.continuous continuous_const).sdiff hOo)
    (disjoint_left.2 fun x hx hxS => by
      have hxw : x ≠ w := fun e => hx.2 (e ▸ hwO)
      rcases h.seam_subset hxS with hxA | hxB
      · exact (hk'A x hxA hxw).ne hx.1
      · exact (hk'B x hxB hxw).ne' hx.1)
  refine ⟨Y, k', ⟨hY, ⟨hk'.contMDiff, fun x hx => ?_⟩, fun p hc => by
    rw [(hsgn p).1, hs.neg_iff p hc]⟩, hYS, by ext x; exact (hsgn x).1, hk'A, hk'B, hk'f⟩
  obtain ⟨c, hc, hcY, hc0⟩ := hYc x
  have h1 := hk'.pos x hx
  rw [hcY]
  by_cases hc' : c = 0
  · simpa [hc'] using h1
  obtain ⟨hxK, hpos⟩ := hc0 hc'
  have hxO : x ∈ O := by_contra fun hxO => hxK ⟨hx, hxO⟩
  have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) k' x = differential (𝓡 3) 𝓘(ℝ, ℝ) f x := by
    have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => f z - f w) x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x) :=
      ((hfm.1.mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const (f w) x)
        ).congr_mfderiv (sub_zero _)
    exact (Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hOo.mem_nhds hxO) hO)).trans h2.mfderiv
  have e : differential (𝓡 3) 𝓘(ℝ, ℝ) k' x ((1 - c) • X x + c • Z x) =
      (1 - c) * differential (𝓡 3) 𝓘(ℝ, ℝ) k' x (X x) +
        c * differential (𝓡 3) 𝓘(ℝ, ℝ) k' x (Z x) := by
    rw [map_add, map_smul, map_smul]
    rfl
  rw [e]
  exact convex_Ioi (0 : ℝ) h1 (hd ▸ hpos) (sub_nonneg.2 hc.2) hc.1 (by ring)

end FurtherTheory.FloerNaturality

end

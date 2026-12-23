/-
Good sides carried into another manifold by a diffeomorphism of their closures.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Normalise
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Good sides carried into another manifold

A splitting set of a three-manifold whose closure is carried by a local diffeomorphism onto that of
a good side in another three-manifold is a good side of the domain carried onto the other one: near
the frontier the functions of both sides may be taken affine in one cut.  For tubes only the maps
have to correspond.

## Main results

* `HandleCalculus.isGoodSide_of_image`: the gluing;
* `HandleCalculus.isGoodSide_tubeDomain_of_image`: the case of tubes.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {M' : Type*} [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M']
  [T2Space M'] [CompactSpace M'] {k : M → ℝ} {U V : Set M} {U' : Set M'} {Ψ : M → M'}

/-- A splitting set whose closure is carried by a local diffeomorphism onto that of a good side is
a good side of a domain carried into the domain of that one. -/
theorem isGoodSide_of_image [Nonempty M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hneg : {x | k x < 0} = U) (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x)
    (hN : ∃ f, IsMorseFunction (𝓡 3) f ∧ IsSplittingSet f U) (hV : IsOpen V)
    (hUV : closure U ⊆ V) (hΨ : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x)
    (hinj : InjOn Ψ V) (hΨU : Ψ '' U = U') {g' : M' → ℝ} {D' : Set M'}
    (hU' : IsGoodSide g' D' U') {g : M → ℝ} {D : Set M} (hD : IsClosed D) (hDU : D ⊆ U)
    (hDD : MapsTo Ψ D D') (hg : ∀ x ∈ D, g =ᶠ[𝓝 x] g' ∘ Ψ) : IsGoodSide g D U := by
  classical
  obtain ⟨fb, hfb, hfbg, hbs, hDU'⟩ := hU'
  obtain ⟨fn, hfn, hns⟩ := hN
  obtain ⟨X', kb, hkb, hkb'⟩ := id hbs
  have hΨc : ContinuousOn Ψ V := fun x hx => (hΨ x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hUo : IsOpen U := hneg ▸ isOpen_lt hk.continuous continuous_const
  have hUv : U ⊆ V := subset_closure.trans hUV
  have hcl : ∀ x, x ∈ closure U ↔ k x ≤ 0 := fun x => by
    rw [← hneg]
    refine ⟨fun h => closure_lt_subset_le hk.continuous continuous_const h, fun h => ?_⟩
    rcases h.lt_or_eq with h | h
    exacts [subset_closure h,
      mem_closure_setOf_neg (hk.mdifferentiableAt (by simp)) h (hreg x h)]
  have hKV : ∀ x, k x ≤ 0 → x ∈ V := fun x hx => hUV ((hcl x).2 hx)
  have himcl : Ψ '' closure U = closure U' := by
    refine Subset.antisymm ((hΨc.mono hUV).image_closure.trans (congrArg closure hΨU).subset) ?_
    exact closure_minimal (hΨU ▸ image_mono subset_closure)
      ((isClosed_closure.isCompact).image_of_continuousOn (hΨc.mono hUV)).isClosed
  set Ψi : M' → M := invFunOn Ψ V
  have hleft : ∀ x ∈ V, Ψi (Ψ x) = x := hinj.leftInvOn_invFunOn
  have hopen : IsOpen (Ψ '' V) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hΨ x hx
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hV.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxΦ⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyΦ⟩, rfl⟩
    exact ⟨y, hy, hΦ hyΦ⟩)
  have hΨi : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψi (Ψ '' V) := by
    rintro _ ⟨x, hx, rfl⟩
    refine (ContMDiffAt.congr_of_eventuallyEq (hΨ x hx).localInverse_contMDiffAt
      ?_).contMDiffWithinAt
    have hc := (hΨ x hx).localInverse_contMDiffAt.continuousAt.eventually_mem
      (hV.mem_nhds (x := (hΨ x hx).localInverse (Ψ x)) ?_)
    · filter_upwards [hc, (hΨ x hx).localInverse_eventuallyEq_right] with y hyV hy
      exact (congrArg Ψi hy).symm.trans (hleft _ hyV)
    · rwa [show (hΨ x hx).localInverse (Ψ x) = x from
        (hΨ x hx).localInverse_eventuallyEq_left.self_of_nhds]
  -- the cut of the other side which is `k` near the frontier
  set Z : Set M' := Ψ '' {x | k x = 0}
  have hZ : ∀ y, kb y = 0 ↔ y ∈ Z := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ : y ∈ Ψ '' closure U := himcl ▸ hkb' ▸ mem_closure_setOf_neg
        (hkb.cut.contMDiff.mdifferentiableAt (by simp)) hy fun hc => (hkb.cut.pos y hy).ne'
          (DFunLike.congr_fun hc.2 _)
      refine ⟨x, ((hcl x).1 hx).eq_or_lt.resolve_right fun hlt => ?_, rfl⟩
      have : Ψ x ∈ U' := hΨU ▸ ⟨x, hneg.subset hlt, rfl⟩
      rw [← hkb'] at this
      exact this.ne hy
    · rintro ⟨x, hx, rfl⟩
      have h1 : Ψ x ∈ closure U' := himcl ▸ ⟨x, (hcl x).2 hx.le, rfl⟩
      rw [← hkb'] at h1
      refine (closure_lt_subset_le hkb.cut.contMDiff.continuous continuous_const h1).eq_or_lt
        |>.resolve_right fun hlt => ?_
      obtain ⟨z, hz, hze⟩ : Ψ x ∈ Ψ '' U := hΨU.symm ▸ hkb'.subset hlt
      exact (hneg.superset (hinj (hUv hz) (hKV x hx.le) hze ▸ hz) : k x < 0).ne hx
  have hZc : IsClosed Z :=
    ((isClosed_eq hk.continuous continuous_const).isCompact.image_of_continuousOn
      (hΨc.mono fun x hx => hKV x (le_of_eq hx))).isClosed
  obtain ⟨K, hKc, hZK, hKV'⟩ := exists_compact_between hZc.isCompact hopen
    (image_mono fun x hx => hKV x (le_of_eq hx))
  obtain ⟨σ, hσ1, hσ0, hσI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤) hZc hZK
  set k' : M' → ℝ := fun y => σ y * k (Ψi y) + (1 - σ y) * kb y
  have hk's : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' :=
    (contMDiff_of_tsupport fun y hy => ((σ.contMDiff y).mul
      ((hk (Ψi y)).comp y ((hΨi.contMDiffAt (hopen.mem_nhds (hKV'
        (closure_minimal (fun z (hz : σ z * k (Ψi z) ≠ 0) => by_contra fun hzK =>
          hz (by simp [hσ0 z hzK])) hKc.isClosed
          hy))))))) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => σ y * k (Ψi y)).add
      ((contMDiff_const.sub σ.contMDiff).mul hkb.cut.contMDiff)
  have hsign : ∀ y, (k' y < 0 ↔ kb y < 0) ∧ (k' y = 0 → y ∈ Z) := fun y => by
    have key : σ y ≠ 0 → (kb y < 0 → k (Ψi y) < 0) ∧ (0 < kb y → 0 < k (Ψi y)) := fun hσy => by
      obtain ⟨x, hx, rfl⟩ := hKV' (by_contra fun h => hσy (hσ0 y h))
      rw [hleft x hx]
      refine ⟨fun h => ?_, fun h => not_le.1 fun hle => ?_⟩
      · obtain ⟨z, hz, hze⟩ : Ψ x ∈ Ψ '' U := hΨU.symm ▸ hkb'.subset h
        exact hneg.superset (hinj (hUv hz) hx hze ▸ hz)
      · have h1 : Ψ x ∈ closure U' := himcl ▸ ⟨x, (hcl x).2 hle, rfl⟩
        rw [← hkb'] at h1
        exact (closure_lt_subset_le hkb.cut.contMDiff.continuous continuous_const h1).not_gt h
    obtain ⟨hs0, hs1⟩ := hσI y
    rcases lt_trichotomy (kb y) 0 with h | h | h
    · have : k' y < 0 := by
        by_cases hσy : σ y = 0
        · simp [k', hσy, h]
        · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (hs0.lt_of_ne' hσy)
            ((key hσy).1 h)) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs1) h.le)
      exact ⟨iff_of_true this h, fun h0 => absurd h0 this.ne⟩
    · have h1 := (hZ y).1 h
      have : k' y = 0 := by
        obtain ⟨x, hx, rfl⟩ := h1
        simp [k', h, hleft x (hKV x (le_of_eq hx)), show k x = 0 from hx]
      exact ⟨iff_of_false this.not_lt h.not_lt, fun _ => h1⟩
    · have : 0 < k' y := by
        by_cases hσy : σ y = 0
        · simp [k', hσy, h]
        · exact add_pos_of_pos_of_nonneg (mul_pos (hs0.lt_of_ne' hσy) ((key hσy).2 h))
            (mul_nonneg (sub_nonneg.2 hs1) h.le)
      exact ⟨iff_of_false this.not_gt h.not_gt, fun h0 => absurd h0 this.ne'⟩
  have hk'near : ∀ x, k x = 0 → k' ∘ Ψ =ᶠ[𝓝 x] k := fun x hx => by
    have hxV := hKV x hx.le
    filter_upwards [hV.mem_nhds hxV, (hΨ x hxV).contMDiffAt.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hσ1 _ ⟨x, hx, rfl⟩)] with z hz hσz
    simp [k', hσz, hleft z hz]
  have hk'reg : ∀ y, k' y = 0 → ¬IsCriticalPoint (𝓡 3) k' y := fun y hy hc => by
    obtain ⟨x, hx, rfl⟩ := (hsign y).2 hy
    refine hreg x hx ((isCriticalPoint_iff_of_eventuallyEq (hk'near x hx)).1 ?_)
    exact (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hΨ x (hKV x (le_of_eq hx)))
      (hk's.mdifferentiableAt (by simp))).2 hc
  have hk'neg : {y | k' y < 0} = U' := by
    rw [← hkb']; exact Set.ext fun y => (hsign y).1
  -- both functions affine in the cut with one constant
  obtain ⟨d₁, h₁⟩ := exists_isSplittingSet_eq_add hfn hns hk hneg hreg isClosed_empty
    (empty_subset _)
  obtain ⟨d₂, h₂⟩ := exists_isSplittingSet_eq_add hfb hbs hk's hk'neg hk'reg
    (hD.isCompact.image_of_continuousOn (hΨc.mono (hDU.trans hUv))).isClosed
    ((mapsTo_iff_image_subset.1 hDD).trans hDU')
  obtain ⟨F₁, hF₁, hF₁s, -, hF₁0⟩ := h₁ _ (le_max_left d₁ d₂)
  obtain ⟨F₂, hF₂, hF₂s, hF₂D, hF₂0⟩ := h₂ _ (le_max_right d₁ d₂)
  set F : M → ℝ := fun x => if k x ≤ 0 then F₂ (Ψ x) else F₁ x
  have hFneg : ∀ x, k x < 0 → F =ᶠ[𝓝 x] F₂ ∘ Ψ := fun x hx => by
    filter_upwards [(hk.continuous.tendsto x).eventually (eventually_lt_nhds hx)] with z hz
    exact if_pos hz.le
  have hFpos : ∀ x, 0 < k x → F =ᶠ[𝓝 x] F₁ := fun x hx => by
    filter_upwards [(hk.continuous.tendsto x).eventually (eventually_gt_nhds hx)] with z hz
    exact if_neg hz.not_ge
  have hFzero : ∀ x, k x = 0 → F =ᶠ[𝓝 x] fun z => k z + max d₁ d₂ := fun x hx => by
    have hxV := hKV x hx.le
    have hy : k' (Ψ x) = 0 := (hk'near x hx).self_of_nhds.trans hx
    filter_upwards [hF₁0 x hx, hk'near x hx,
      (hΨ x hxV).contMDiffAt.continuousAt.eventually (hF₂0 _ hy)] with z h1 h2 h3
    simp only [F]
    split_ifs with hz
    · rw [h3]; exact congrArg (· + _) h2
    · exact h1
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := fun x => by
    rcases lt_trichotomy (k x) 0 with h | h | h
    · exact ((hF₂.1 _).comp x (hΨ x (hKV x h.le)).contMDiffAt).congr_of_eventuallyEq (hFneg x h)
    · exact ((hk x).add contMDiffAt_const).congr_of_eventuallyEq (hFzero x h)
    · exact (hF₁.1 x).congr_of_eventuallyEq (hFpos x h)
  have hcrit : ∀ p, IsCriticalPoint (𝓡 3) F p →
      IsNondegenerateCriticalPoint (𝓡 3) F p ∧ (k p < 0 ↔ IsLowCritical F p) := fun p hp => by
    rcases lt_trichotomy (k p) 0 with h | h | h
    · have hd := hΨ p (hKV p h.le)
      have hc := (isCriticalPoint_comp_isLocalDiffeomorphAt_iff hd
        (hF₂.1.mdifferentiableAt (by simp))).1 ((isCriticalPoint_iff_of_eventuallyEq
          (hFneg p h)).1 hp)
      refine ⟨((hF₂.2 _ hc).comp_isLocalDiffeomorphAt hd).congr_of_eventuallyEq (hFneg p h),
        iff_of_true h ?_⟩
      obtain ⟨X₂, u, hu, hu'⟩ := hF₂s
      have hlow := (isLowCritical_comp_iff hd hF₂.1).2 ((hu.neg_iff _ hc).1
        (hu'.superset (hΨU ▸ ⟨p, hneg.subset h, rfl⟩)))
      obtain ⟨-, P, hP⟩ := hlow
      exact ⟨hp, P, fun v hv => by
        rw [chartHessian_congr_of_eventuallyEq (hFneg p h)]; exact hP v hv⟩
    · exact absurd (((isCriticalPoint_iff_of_eventuallyEq (hFzero p h)).1 hp)) fun hc => hreg p h
        ((isCriticalPoint_affine_iff (hk.mdifferentiableAt (by simp)) (max d₁ d₂)
          (one_ne_zero (α := ℝ))).1 (by simpa [add_comm] using hc))
    · have hc := (isCriticalPoint_iff_of_eventuallyEq (hFpos p h)).1 hp
      refine ⟨(hF₁.2 p hc).congr_of_eventuallyEq (hFpos p h), iff_of_false h.not_gt fun hl => ?_⟩
      obtain ⟨X₁, u, hu, hu'⟩ := hF₁s
      obtain ⟨-, P, hP⟩ := hl
      have := hu'.subset ((hu.neg_iff p hc).2
        ⟨hc, P, fun v hv => by
          rw [← chartHessian_congr_of_eventuallyEq (hFpos p h)]; exact hP v hv⟩)
      exact (hneg.superset this : k p < 0).not_gt h
  have hm : IsMorseFunction (𝓡 3) F := ⟨hs, fun p hp => (hcrit p hp).1⟩
  refine ⟨F, hm, fun x hx => ?_, hneg ▸ isSplittingSet_of_forall hm hk (fun x hx => ?_)
    (fun p hp => (hcrit p hp).2), hDU⟩
  · have hxk : k x < 0 := hneg.superset (hDU hx)
    have hcont := (hΨ x (hKV x hxk.le)).contMDiffAt.continuousAt
    filter_upwards [hFneg x hxk, hg x hx, hcont.eventually (hF₂D _ (mem_image_of_mem Ψ hx)),
      hcont.eventually (hfbg _ (hDD hx))] with z h1 h2 h3 h4
    rw [h1, h2]
    exact h3.trans h4
  · obtain ⟨W, hW, Y, -, hY⟩ := exists_local_field_pos hk (hreg x hx)
    refine ⟨Y x, ?_, hY x (mem_of_mem_nhds hW)⟩
    refine lt_of_lt_of_eq (hY x (mem_of_mem_nhds hW)) ?_
    have hkd := (hk.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    exact congrArg (fun D : E3 →L[ℝ] ℝ => D (Y x))
      (((hFzero x hx).mfderiv_eq).trans
        ((hkd.add (hasMFDerivAt_const (max d₁ d₂) x)).mfderiv.trans (add_zero _))).symm

/-- A splitting set whose closure is carried by a local diffeomorphism onto that of a good side
of tubes is a good side of the tubes carried onto them. -/
theorem isGoodSide_tubeDomain_of_image [Nonempty M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hneg : {x | k x < 0} = U) (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x)
    (hN : ∃ f, IsMorseFunction (𝓡 3) f ∧ IsSplittingSet f U) (hV : IsOpen V)
    (hUV : closure U ⊆ V) (hΨ : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x)
    (hinj : InjOn Ψ V) (hΨU : Ψ '' U = U') {n : ℕ} {T : Fin n → ℝ × ℂ → M}
    {T' : Fin n → ℝ × ℂ → M'} (hT : IsTubes T) (hTΨ : ∀ l p, T l p ∈ closure U ∧ Ψ (T l p) = T' l p)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) {g' : M' → ℝ} (hg' : IsTubeFun T' ρ g')
    (hU' : IsGoodSide g' (tubeDomain T' ρ) U') {g : M → ℝ} (hg : IsTubeFun T ρ g) :
    IsGoodSide g (tubeDomain T ρ) U := by
  have hD : IsClosed (tubeDomain T ρ) := isClosed_iUnion_of_finite fun l =>
    (isCompact_tube_image (hT.contMDiff l).continuous (hT.periodic l) ρ).isClosed
  have hDD : MapsTo Ψ (tubeDomain T ρ) (tubeDomain T' ρ) := fun x hx => by
    obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (hTΨ l p).2 ▸ mem_iUnion.2 ⟨l, p, hp, rfl⟩
  have hDU : tubeDomain T ρ ⊆ U := fun x hx => by
    obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨z, hz, hze⟩ : Ψ (T l p) ∈ Ψ '' U :=
      hΨU.symm ▸ hU'.choose_spec.2.2.2 (hDD (mem_iUnion.2 ⟨l, p, hp, rfl⟩))
    exact hinj (hUV (subset_closure hz)) (hUV (hTΨ l p).1) hze ▸ hz
  refine isGoodSide_of_image hk hneg hreg hN hV hUV hΨ hinj hΨU hU' hD hDU hDD fun x hx => ?_
  obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
  have hw1 : ‖w‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt hρ.2
  show ∀ᶠ z in 𝓝 (T l (s, w)), g z = g' (Ψ z)
  rw [← map_nhds_tube hT l (s, w), eventually_map]
  filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
    (show ((s, w) : ℝ × ℂ) ∈ {p : ℝ × ℂ | ‖p.2‖ < 1} from hw1)] with p hp
  rw [(hTΨ l p).2, hg.eq_germ l p.1 p.2 hp, hg'.eq_germ l p.1 p.2 hp]

end HandleCalculus

end

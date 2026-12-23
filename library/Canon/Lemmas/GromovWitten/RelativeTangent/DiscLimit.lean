/-
Converging holomorphic discs in converging curves.
-/
import Canon.Lemmas.GromovWitten.Hodge.NearLimit
import Canon.Lemmas.GromovWitten.Tangent.Basic

/-!
# Converging discs

Holomorphic discs in converging stable curves tend to a disc in the limit when they do so off their
centres.  Then their velocities at the centre tend to that of the limit, in the sense that for two
such sequences with the same centres the ratio of the velocities converges.

## Main definitions

* `GromovWitten.IsDisc`, `GromovWitten.IsDiscLimit`.

## Main results

* `GromovWitten.IsDiscLimit.exists_tendstoUniformlyOn`: the discs arise from each other by
  converging functions.
* `GromovWitten.IsDiscLimit.tendsto_div`: the ratio of the velocities converges.
* `GromovWitten.IsDiscLimit.comp_iso`: isomorphisms of converging curves carry the discs along.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A holomorphic disc of radius `ρ` in a curve. -/
structure IsDisc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (ρ : ℝ) (P : ℂ → X) :
    Prop where
  isOpenEmbedding : IsOpenEmbedding ((ball 0 ρ).domRestrict P)
  mdifferentiableAt : ∀ z, ‖z‖ < ρ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P z

namespace IsDisc

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ρ : ℝ} {P : ℂ → X}

/-- An isomorphism carries discs to discs. -/
theorem comp_iso {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {P : ℂ → X} (H : IsDisc ρ P)
    (e : Biholomorph X Y) : IsDisc ρ (e.toEquiv ∘ P) :=
  ⟨(biholHomeomorph e).isOpenEmbedding.comp H.isOpenEmbedding, fun z hz =>
    (e.mdifferentiable_toFun _).comp z (H.mdifferentiableAt z hz)⟩

/-- Smaller discs are discs. -/
theorem mono (H : IsDisc ρ P) {r : ℝ} (hr : r ≤ ρ) : IsDisc r P := by
  have hb : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hr
  refine ⟨H.isOpenEmbedding.comp (f := inclusion hb) ⟨.inclusion hb, ?_⟩, fun z hz =>
    H.mdifferentiableAt z (hz.trans_le hr)⟩
  rw [range_inclusion]
  exact isOpen_ball.preimage continuous_subtype_val

/-- A disc has a holomorphic coordinate. -/
theorem exists_coord [IsManifold 𝓘(ℂ) 1 X] (H : IsDisc ρ P) : ∃ y : X → ℂ,
    (∀ z, ‖z‖ < ρ → y (P z) = z) ∧ ∀ z, ‖z‖ < ρ → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) y (P z) := by
  obtain ⟨hc, hi, ho⟩ := disc_spec H.isOpenEmbedding
  have hb := ho _ Subset.rfl isOpen_ball
  have hl : LeftInvOn (invFunOn P (ball 0 ρ)) P (ball 0 ρ) := hi.leftInvOn_invFunOn
  refine ⟨invFunOn P (ball 0 ρ), fun z hz => hl (mem_ball_zero_iff.2 hz), fun z hz => ?_⟩
  refine (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_ball hb
    (fun w hw => (H.mdifferentiableAt w (mem_ball_zero_iff.1 hw)).mdifferentiableWithinAt)
    hi.bijOn_image ⟨hl, fun _ ⟨w, hw, hwx⟩ => hwx ▸ congrArg P (hl hw)⟩ ?_).mdifferentiableAt
      (hb.mem_nhds ⟨z, mem_ball_zero_iff.2 hz, rfl⟩)
  refine (continuousOn_open_iff hb).2 fun S hS => ?_
  rw [show P '' ball 0 ρ ∩ invFunOn P (ball 0 ρ) ⁻¹' S = P '' (ball 0 ρ ∩ S) from ?_]
  · exact ho _ inter_subset_left (isOpen_ball.inter hS)
  · ext x
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hS⟩
      rw [mem_preimage, hl hw] at hS
      exact ⟨w, ⟨hw, hS⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hS⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, by rwa [mem_preimage, hl hw]⟩

/-- The velocity of a disc at its centre is not zero. -/
theorem curveDeriv_ne_zero [IsManifold 𝓘(ℂ) 1 X] (H : IsDisc ρ P) (hρ : 0 < ρ) :
    curveDeriv P 0 1 ≠ 0 := fun h0 => by
  obtain ⟨y, hy, hyd⟩ := H.exists_coord
  have h1 : y ∘ P =ᶠ[𝓝 0] id := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with z hz
    exact hy z (mem_ball_zero_iff.1 hz)
  have h2 := curveDeriv_comp_at (hyd 0 (by simpa)) (H.mdifferentiableAt 0 (by simpa)) 1
  rw [h0, map_zero, curveDeriv, h1.mfderiv_eq] at h2
  exact one_ne_zero ((DFunLike.congr_fun (curveDeriv_id 0) 1).symm.trans h2)

/-- A disc that arises from one with the same centre by a function has the velocity of this disc
times the derivative of the function. -/
theorem deriv_eq_div [IsManifold 𝓘(ℂ) 1 X] (H : IsDisc ρ P) (hρ : 0 < ρ) {P' : ℂ → X} {f : ℂ → ℂ}
    {r : ℝ} (hr : 0 < r)
    (hf : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℂ f z ∧ ‖f z‖ < ρ ∧ P (f z) = P' z) (h0 : P' 0 = P 0) :
    f 0 = 0 ∧ deriv f 0 = curveDeriv P' 0 1 / curveDeriv P 0 1 := by
  obtain ⟨hd, hρ0, hf0⟩ := hf 0 (by simpa using hr.le)
  have h1 : f 0 = 0 := (disc_spec H.isOpenEmbedding).2.1 (mem_ball_zero_iff.2 hρ0)
    (mem_ball_self hρ) (hf0.trans h0)
  have h2 : P ∘ f =ᶠ[𝓝 0] P' := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact (hf z (mem_ball_zero_iff.1 hz).le).2.2
  refine ⟨h1, (eq_div_iff (H.curveDeriv_ne_zero hρ)).2 ?_⟩
  have h3 := curveDeriv_comp_at (H.mdifferentiableAt (f 0) hρ0) hd.mdifferentiableAt 1
  have h4 : curveDeriv f 0 1 = deriv f 0 • (1 : ℂ) := by
    rw [curveDeriv, mfderiv_eq_fderiv, smul_eq_mul, mul_one]
    rfl
  rw [h4, map_smul, h1, curveDeriv, h2.mfderiv_eq] at h3
  exact h3.symm

end IsDisc

variable {g n : ℕ} {C C' : StableNodalCurve g n} {D D' : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier} {h' : ∀ k, C'.carrier → (D' k).carrier} {ρ ρ' : ℝ}
  {P P' : ∀ k, ℂ → (D k).carrier} {Q Q' : ℂ → C.carrier}

/-- The maps of converging curves are in the end continuous and injective on compact sets off the
special points. -/
theorem IsNearLimit.eventually_injOn (hD : IsNearLimit C D h) {K : Set C.carrier}
    (hK : IsCompact K) (hKd : Disjoint K (C.branchSet ∪ range C.mark)) :
    ∀ᶠ k in atTop, ContinuousOn (h k) K ∧ InjOn (h k) K := by
  obtain ⟨z, hz, hev⟩ := hD
  have := C.compactSpace
  obtain ⟨r, hr0, hKr⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, K ⊆ core z r :=
    ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hz.eventually_subset_core hK
      (by rwa [range_specialPoint]))).and (Ioc_mem_nhdsGT one_pos)).exists.imp
        fun r hr => ⟨hr.2, hr.1⟩
  filter_upwards [hev r hr0 1 one_pos] with k hk
  obtain ⟨U, -, -, -, hKU, hh, hinj, -⟩ := hk
  exact ⟨hh.continuousOn.mono (hKr.trans hKU), hinj.mono (hKr.trans hKU)⟩

/-- Holomorphic discs `P k` in converging curves tend to the disc `Q` in the limit, off their
centres. -/
structure IsDiscLimit (h : ∀ k, C.carrier → (D k).carrier) (ρ : ℝ) (P : ∀ k, ℂ → (D k).carrier)
    (Q : ℂ → C.carrier) : Prop where
  pos : 0 < ρ
  isDisc : ∀ᶠ k in atTop, IsDisc ρ (P k)
  isDisc_limit : IsDisc ρ Q
  notMem_special : ∀ z ≠ 0, ‖z‖ < ρ → Q z ∉ C.branchSet ∪ range C.mark
  tendsto : ∀ z ≠ 0, ‖z‖ < ρ → ∀ V ∈ 𝓝 (Q z), ∃ N ∈ 𝓝 z, ∀ᶠ k in atTop, MapsTo (P k) N (h k '' V)

namespace IsDiscLimit

/-- A subsequence tends to the disc too. -/
theorem comp (H : IsDiscLimit h ρ P Q) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsDiscLimit (fun k => h (φ k)) ρ (fun k => P (φ k)) Q :=
  ⟨H.pos, hφ.tendsto_atTop.eventually H.isDisc, H.isDisc_limit, H.notMem_special,
    fun z hz hzρ V hV => (H.tendsto z hz hzρ V hV).imp fun _ hN =>
      ⟨hN.1, hφ.tendsto_atTop.eventually hN.2⟩⟩

/-- **Converging isomorphisms** carry converging discs to converging discs. -/
theorem comp_iso (H : IsDiscLimit h ρ P Q) {e : ∀ k, Biholomorph (D k).carrier (D' k).carrier}
    {γ : Biholomorph C.carrier C'.carrier} (hγ : IsNodalIso C C' γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) :
    IsDiscLimit h' ρ (fun k => (e k).toEquiv ∘ P k) (γ.toEquiv ∘ Q) where
  pos := H.pos
  isDisc := H.isDisc.mono fun k hk => hk.comp_iso (e k)
  isDisc_limit := H.isDisc_limit.comp_iso γ
  notMem_special z hz hzρ := by
    rw [comp_apply, ← hγ.image_special, γ.toEquiv.injective.mem_set_image]
    exact H.notMem_special z hz hzρ
  tendsto z hz hzρ V hV := by
    obtain ⟨N, hN, hev⟩ := hl _ (H.notMem_special z hz hzρ) V hV
    obtain ⟨N', hN', hev'⟩ := H.tendsto z hz hzρ N hN
    refine ⟨N', hN', (hev.and hev').mono fun k hk v hv => ?_⟩
    obtain ⟨u, hu, huv⟩ := hk.2 hv
    rw [comp_apply, ← huv]
    exact hk.1 hu

/-- Converging discs fill neighbourhoods of the points of the limit off its centre. -/
theorem exists_image_subset (H : IsDiscLimit h ρ P Q) (hD : IsNearLimit C D h) {w : ℂ}
    (hw : w ≠ 0) (hwρ : ‖w‖ < ρ) {V : Set ℂ} (hV : V ∈ 𝓝 w) :
    ∃ W ∈ 𝓝 (Q w), ∀ᶠ k in atTop, h k '' W ⊆ P k '' V := by
  obtain ⟨hc, hi, ho⟩ := disc_spec H.isDisc_limit.isOpenEmbedding
  obtain ⟨ε, hε, hεV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hV (inter_mem
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hwρ)) (isOpen_compl_singleton.mem_nhds hw)))
  have hsub : closedBall w ε ⊆ ball 0 ρ := fun v hv => (hεV hv).2.1
  have hne : ∀ v ∈ closedBall w ε, v ≠ 0 := fun v hv => (hεV hv).2.2
  have hb : ∀ {s}, s ≤ ε → ball w s ⊆ ball 0 ρ := fun hs =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hs)).trans hsub
  -- a disc round the point, and a ring round this
  set W := Q '' ball w (ε / 3)
  set W' := Q '' (ball w ε \ closedBall w (ε / 3))
  have hW : IsOpen W := ho _ (hb (by linarith)) isOpen_ball
  have hW' : IsOpen W' := ho _ (sdiff_subset.trans (hb le_rfl))
    (isOpen_ball.sdiff isClosed_closedBall)
  refine ⟨W, hW.mem_nhds ⟨w, mem_ball_self (by positivity), rfl⟩, ?_⟩
  have hK := hD.eventually_injOn ((isCompact_closedBall w ε).image_of_continuousOn (hc.mono hsub))
    (disjoint_left.2 (by
      rintro _ ⟨v, hv, rfl⟩
      exact H.notMem_special v (hne v hv) (mem_ball_zero_iff.1 (hsub hv))))
  have hcircle : ∀ᶠ k in atTop, ∀ v ∈ sphere w (ε / 2), P k v ∈ h k '' W' := by
    refine (isCompact_sphere w (ε / 2)).induction_on (p := fun S => ∀ᶠ k in atTop, ∀ v ∈ S,
      P k v ∈ h k '' W') (by simp) (fun s t hst ht => ht.mono fun k hk v hv => hk v (hst hv))
      (fun s t hs ht => (hs.and ht).mono fun k hk v hv => hv.elim (hk.1 v) (hk.2 v)) fun v hv => ?_
    have hv' : v ∈ ball w ε \ closedBall w (ε / 3) := by
      rw [mem_sphere] at hv
      exact ⟨by rw [mem_ball]; linarith, by rw [mem_closedBall]; linarith⟩
    obtain ⟨N, hN, hev⟩ := H.tendsto v (hne v (ball_subset_closedBall hv'.1))
      (mem_ball_zero_iff.1 (hb le_rfl hv'.1)) W' (hW'.mem_nhds ⟨v, hv', rfl⟩)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hev.mono fun k hk v hv => hk hv⟩
  obtain ⟨N, hN, hev⟩ := H.tendsto w hw hwρ W (hW.mem_nhds ⟨w, mem_ball_self (by positivity), rfl⟩)
  filter_upwards [hK, hcircle, hev, H.isDisc] with k ⟨hkc, hki⟩ hks hkw hkd
  obtain ⟨hPc, hPi, hPo⟩ := disc_spec hkd.isOpenEmbedding
  have hWK : W ⊆ Q '' closedBall w ε := image_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith)))
  have h2 : closedBall w (ε / 2) ⊆ ball 0 ρ :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  refine (IsPreconnected.subset_left_of_subset_union (u := P k '' ball w (ε / 2))
    (v := (P k '' closedBall w (ε / 2))ᶜ) (hPo _ (hb (by linarith)) isOpen_ball)
    ((isCompact_closedBall _ _).image_of_continuousOn (hPc.mono h2)).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) ?_
    ⟨P k w, hkw (mem_of_mem_nhds hN), w, mem_ball_self (by positivity), rfl⟩
    (((convex_ball w (ε / 3)).isPreconnected.image _ (hc.mono (hb (by linarith)))).image _
      (hkc.mono hWK))).trans (image_mono fun v hv => (hεV (ball_subset_closedBall
        (ball_subset_ball (by linarith) hv))).1)
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  obtain ⟨u, hu, huv⟩ := hn.2
  have hus : u ∈ sphere w (ε / 2) := le_antisymm (mem_closedBall.1 hu) <| not_lt.1 fun hlt =>
    hn.1 ⟨u, hlt, huv⟩
  obtain ⟨_, ⟨v', hv', rfl⟩, hv'u⟩ := hks u hus
  have := hki ⟨v', ball_subset_closedBall hv'.1, rfl⟩ (hWK ⟨v, hv, rfl⟩) (hv'u.trans huv)
  have hvv := hi (hb le_rfl hv'.1) (hb (by linarith) hv) this
  exact hv'.2 (hvv ▸ ball_subset_closedBall hv)

/-- **Converging discs with the same centres** arise from each other by converging holomorphic
functions. -/
theorem exists_tendstoUniformlyOn (H : IsDiscLimit h ρ P Q) (hD : IsNearLimit C D h)
    (H' : IsDiscLimit h ρ' P' Q') (hP : ∀ᶠ k in atTop, P k 0 = P' k 0) (hQ : Q 0 = Q' 0) :
    ∃ (r : ℝ) (f : ℕ → ℂ → ℂ) (f₀ : ℂ → ℂ), 0 < r ∧ r < ρ ∧
      (∀ᶠ k in atTop, ∀ z, ‖z‖ ≤ r →
        DifferentiableAt ℂ (f k) z ∧ ‖f k z‖ < ρ' ∧ P' k (f k z) = P k z) ∧
      (∀ z, ‖z‖ ≤ r → DifferentiableAt ℂ f₀ z ∧ ‖f₀ z‖ < ρ' ∧ Q' (f₀ z) = Q z) ∧
      TendstoUniformlyOn f f₀ atTop (closedBall 0 r) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.isDisc.and (H'.isDisc.and hP))
  have hy (k : ℕ) : ∃ y : (D k).carrier → ℂ, N ≤ k → (∀ z, ‖z‖ < ρ' → y (P' k z) = z) ∧
      ∀ z, ‖z‖ < ρ' → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) y (P' k z) := by
    by_cases hk : N ≤ k
    · exact (hN k hk).2.1.exists_coord.imp fun y hy _ => hy
    · exact ⟨0, fun h => absurd h hk⟩
  choose y hy using hy
  obtain ⟨y₀, hy₀, hy₀d⟩ := H'.isDisc_limit.exists_coord
  obtain ⟨hc, hi, -⟩ := disc_spec H.isDisc_limit.isOpenEmbedding
  obtain ⟨-, -, ho'⟩ := disc_spec H'.isDisc_limit.isOpenEmbedding
  obtain ⟨R, hR, hRρ, hRm⟩ : ∃ R, 0 < R ∧ R ≤ ρ ∧ ∀ z, ‖z‖ < R → Q z ∈ Q' '' ball 0 ρ' := by
    have hev := (hc.continuousAt (ball_mem_nhds 0 H.pos)).eventually_mem
      ((ho' _ Subset.rfl isOpen_ball).mem_nhds (hQ ▸ ⟨0, mem_ball_self H'.pos, rfl⟩))
    obtain ⟨s, hs, hs'⟩ := nhds_basis_ball.eventually_iff.1 hev
    exact ⟨min s ρ, lt_min hs H.pos, min_le_right _ _, fun z hz => hs'
      (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  have hf : ∀ z, ‖z‖ < R → DifferentiableAt ℂ (fun z => y₀ (Q z)) z ∧ ‖y₀ (Q z)‖ < ρ' ∧
      Q' (y₀ (Q z)) = Q z := fun z hz => by
    obtain ⟨v, hv, hvz⟩ := hRm z hz
    rw [mem_ball_zero_iff] at hv
    have hd := hy₀d v hv
    rw [hvz] at hd
    refine ⟨mdifferentiableAt_iff_differentiableAt.1
      (hd.comp z (H.isDisc_limit.mdifferentiableAt z (hz.trans_le hRρ))), ?_⟩
    rw [← hvz, hy₀ v hv]
    exact ⟨hv, rfl⟩
  have hf0 : y₀ (Q 0) = 0 := by rw [hQ, hy₀ 0 (by simpa using H'.pos)]
  have hne : ∀ z ≠ 0, ‖z‖ < R → y₀ (Q z) ≠ 0 := fun z hz hzR h0 => hz <|
    hi (mem_ball_zero_iff.2 (hzR.trans_le hRρ)) (mem_ball_self H.pos) <| by
      rw [hQ, ← (hf z hzR).2.2, h0]
  have hk (k : ℕ) := hN (k + N) (Nat.le_add_left _ _)
  have hyk (k : ℕ) := hy (k + N) (Nat.le_add_left _ _)
  have hd (k : ℕ) (z : ℂ) (hz : ‖z‖ < R) (hzk : P (k + N) z ∈ P' (k + N) '' ball 0 ρ') :
      DifferentiableAt ℂ (fun z => y (k + N) (P (k + N) z)) z := by
    obtain ⟨v, hv, hvz⟩ := hzk
    have hd := (hyk k).2 v (mem_ball_zero_iff.1 hv)
    rw [hvz] at hd
    exact mdifferentiableAt_iff_differentiableAt.1
      (hd.comp z ((hk k).1.mdifferentiableAt z (hz.trans_le hRρ)))
  obtain ⟨r, hr, hrR, hev, hu⟩ := GromovWitten.exists_tendstoUniformlyOn (l := atTop) (R := R)
    (R' := ρ') (p := fun k => P (k + N)) (q := fun k => P' (k + N)) (y := fun k => y (k + N))
    (f := fun z => y₀ (Q z))
    (fun k => ((hk k).1.mono hRρ).isOpenEmbedding) (fun k => (hk k).2.1.isOpenEmbedding)
    (fun k => (hyk k).1) (fun k => Homeomorph.refl _) (fun k => (hk k).2.2) hd
    (fun z hz => (hf z hz).1) (fun z hz => (hf z hz).2.1) hR hf0
    (Frequently.filter_mono (Eventually.frequently (f := 𝓝[≠] 0) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hR)]
        with z hz hzR
      exact hne z hz (mem_ball_zero_iff.1 hzR))) nhdsWithin_le_nhds)
    fun z hz hzR V hV => by
      obtain ⟨W, hW, hWV⟩ := H'.exists_image_subset hD (hne z hz hzR) (hf z hzR).2.1 hV
      rw [(hf z hzR).2.2] at hW
      obtain ⟨N', hN', hev⟩ := H.tendsto z hz (hzR.trans_le hRρ) W hW
      exact ⟨N', hN', ((tendsto_add_atTop_nat N).eventually (hev.and hWV)).mono
        fun k hk v hv => hk.2 (hk.1 hv)⟩
  refine ⟨r, fun k z => y k (P k z), fun z => y₀ (Q z), hr, hrR.trans_le hRρ, ?_,
    fun z hz => hf z (hz.trans_lt hrR), Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    filter_upwards [hev] with k hkz z hz
    refine ⟨hd k z (hz.trans_lt hrR) (hkz z hz), ?_⟩
    obtain ⟨v, hv, hvz⟩ := hkz z hz
    rw [mem_ball_zero_iff] at hv
    change P' (k + N) v = P (k + N) z at hvz
    rw [← hvz, (hyk k).1 v hv]
    exact ⟨hv, rfl⟩
  · rw [← map_add_atTop_eq_nat N, eventually_map]
    exact Metric.tendstoUniformlyOn_iff.1 hu ε hε

/-- **Discs with the same centres** which converge have converging ratios of velocities. -/
theorem tendsto_div (H : IsDiscLimit h ρ P Q) (hD : IsNearLimit C D h)
    (H' : IsDiscLimit h ρ' P' Q') (hP : ∀ᶠ k in atTop, P k 0 = P' k 0) (hQ : Q 0 = Q' 0) :
    Tendsto (fun k => curveDeriv (P k) 0 1 / curveDeriv (P' k) 0 1) atTop
      (𝓝 (curveDeriv Q 0 1 / curveDeriv Q' 0 1)) := by
  obtain ⟨r, f, f₀, hr, -, hf, hf₀, hu⟩ := H.exists_tendstoUniformlyOn hD H' hP hQ
  rw [← (H'.isDisc_limit.deriv_eq_div H'.pos hr hf₀ hQ).2]
  refine ((((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).deriv (hf.mono
    fun k hk z hz => (hk z (mem_ball_zero_iff.1 hz).le).1.differentiableWithinAt)
      isOpen_ball).tendsto_at (mem_ball_self hr)).congr' ?_
  filter_upwards [hf, H'.isDisc, hP] with k hk hd h0 using (hd.deriv_eq_div H'.pos hr hk h0).2

end IsDiscLimit

/-- The discs round a mark of converging curves of a model family converge. -/
theorem IsModelLimit.isDiscLimit {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}
    {a : Fin F.paramDim → ℂ} {p h} (H : IsModelLimit F hN a p h) (i : Fin n) :
    IsDiscLimit h (1 / 8) (fun k => familyPatch F hN i (p k)) (familyPatch F hN i a) := by
  have hd : ∀ b, IsDisc (1 / 8) (familyPatch F hN i b) := fun b =>
    ⟨isOpenEmbedding_familyPatch (by norm_num), fun z hz =>
      mdifferentiableAt_familyPatch (hz.trans (by norm_num))⟩
  refine ⟨by norm_num, .of_forall fun k => hd _, hd a, fun z hz hz8 =>
    familyPatch_notMem_special (hz8.trans (by norm_num)) hz, fun z hz hz8 V hV => ?_⟩
  refine ⟨familyPatch F hN i a ⁻¹' V ∩ ball 0 (1 / 8), inter_mem
    (((hd a).mdifferentiableAt z hz8).continuousAt.preimage_mem_nhds hV)
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz8)), ?_⟩
  filter_upwards [H.apply_familyPatch] with k hk v hv
  exact ⟨_, hv.1, hk i v (mem_ball_zero_iff.1 hv.2).le⟩

end GromovWitten

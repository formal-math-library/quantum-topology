/-
A good side whose function is affine on a ball of a chart off the domain.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Raise
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Cuts
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Moving
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Position
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The affine position of a good side

In a connected manifold a good side is moved off its domain so that on a given ball of a chart off
the domain its Morse function is an affine function of the height with a large constant, and its
cut is the height less the level.

## Main results

* `HandleCalculus.IsGoodSide.exists_affine_at`: affine to first order at a point;
* `HandleCalculus.IsGoodSide.exists_affine_position`: affine on a ball.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g f k : M → ℝ} {N U : Set M}

/-- A vector of a chart read at a point is a tangent vector with the derivatives of the readings. -/
theorem exists_tangent_of_chart {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : M} (hx : x ∈ e.source) (v : E3) :
    ∃ w : TangentSpace (𝓡 3) x, ∀ u : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      differential (𝓡 3) 𝓘(ℝ, ℝ) u x w = fderiv ℝ (fun y => u (e.symm y)) (e x) v := by
  obtain ⟨V, -, hV⟩ := exists_chartField he (v := fun _ => v) contDiff_const
  exact ⟨V x, fun u hu => (hV x hx).2 u (hu.mdifferentiableAt (by simp))⟩

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A compact set off a good domain is off a larger sublevel. -/
theorem IsGoodDomain.exists_lt_of_disjoint (hg : IsGoodDomain g N) {K : Set M} (hK : IsCompact K)
    (hd : Disjoint K N) : ∃ δ > 0, ∀ x ∈ K, δ < g x := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_forall_le' hg.contMDiff.continuous.continuousOn fun x hx =>
    not_le.1 fun h => disjoint_left.1 hd hx (hg.eq_sublevel ▸ h : x ∈ N)
  exact ⟨δ / 2, by positivity, fun x hx => (half_lt_self hδ).trans_le (h x hx)⟩

omit [CompactSpace M] in
/-- A move off a larger sublevel carries a splitting with a good domain below to one. -/
theorem IsGoodDomain.exists_isSplitting_comp_move (hg : IsGoodDomain g N) {δ : ℝ} (hδ : 0 < δ)
    {h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsMoveOff {x | g x ≤ δ} h) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) {X : M → E3} (hs : IsSplitting f X k) (hN : ∀ x ∈ N, k x < 0)
    (hU : IsFlowMovableOff 3 N U {x | k x < 0}) :
    IsMorseFunction (𝓡 3) (f ∘ h) ∧ (∀ x ∈ N, (f ∘ h) =ᶠ[𝓝 x] g) ∧
      (∀ x ∈ N, k (h x) < 0) ∧ IsFlowMovableOff 3 N U {x | k (h x) < 0} ∧
      ∃ X', IsSplitting (f ∘ h) X' (k ∘ h) := by
  have hNδ : N ⊆ {x | g x < δ} := fun x hx => by
    rw [hg.eq_sublevel] at hx
    exact lt_of_le_of_lt hx hδ
  have hfix : ∀ x, g x ≤ δ → h x = x := fun x hx => by
    obtain ⟨Φ, hΦ, hΦfix⟩ := (hh {x}).exists_diffeomorph
    rw [image_singleton, image_singleton, singleton_eq_singleton_iff, hΦfix x hx] at hΦ
    exact hΦ.symm
  have hhN : IsMoveOff N h := fun A => (hh A).mono fun x hx =>
    show g x ≤ δ from le_of_lt (hNδ hx : g x < δ)
  refine ⟨⟨hfm.1.comp h.contMDiff, fun x hx =>
    (hfm.2 _ ((isCriticalPoint_comp_diffeomorph_iff h).1 hx)).comp_diffeomorph h⟩,
    fun x hx => ?_, fun x hx => by rw [hfix x (le_of_lt (hNδ hx : g x < δ))]; exact hN x hx,
    isFlowMovableOff_comp hU hhN, ⟨_, isSplitting_comp_diffeomorph hfm.1 hs h⟩⟩
  filter_upwards [(isOpen_lt hg.contMDiff.continuous continuous_const).mem_nhds (hNδ hx), hf x hx]
    with y hy hfy
  rw [comp_apply, hfix y hy.le, hfy]

/-- A shear along the height about a point of a chart is done near it by a move. -/
theorem exists_isMoveOff_shear {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {p : E3}
    (hp : p ∈ ψ.target) {L : E3 →L[ℝ] ℝ} (hL : L (EuclideanSpace.single 2 1) = 0) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧
      ∀ᶠ y in 𝓝 p, h (ψ.symm y) = ψ.symm (y + L (y - p) • EuclideanSpace.single 2 1) := by
  set e₂ : E3 := EuclideanSpace.single 2 1
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds hp)
  obtain ⟨h, hh, hc⟩ := exists_isMoveOff_of_field hψ hψN (v := fun y => L (y - p) • e₂)
    (by fun_prop) isOpen_univ (isCompact_closedBall p r) (subset_univ _) hrt
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ y in 𝓝 p, ‖y - p‖ + |L (y - p)| ≤ r := by
    have : ContinuousAt (fun y => ‖y - p‖ + |L (y - p)|) p := by fun_prop
    exact (this.eventually (eventually_lt_nhds (show ‖p - p‖ + |L (p - p)| < r by simpa))).mono
      fun y hy => hy.le
  filter_upwards [hev] with y hy
  have := hc (fun s => y + (s * L (y - p)) • e₂) (fun s hs => ?_) fun s _ => ?_
  · simpa using this
  · rw [mem_closedBall_iff_norm, show y + (s * L (y - p)) • e₂ - p =
      (y - p) + (s * L (y - p)) • e₂ by abel]
    refine (norm_add_le _ _).trans (le_trans ?_ hy)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
    simp only [e₂, PiLp.norm_single, norm_one, mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hs.2)
  · have := ((hasDerivAt_id s).mul_const (L (y - p))).smul_const e₂ |>.const_add y
    simpa [hL, add_sub_right_comm] using this

/-- In a connected manifold a good side is moved off its domain so that at a given point of a
chart off the domain its function is, up to a large constant, its cut, and this is to first order
a multiple of the height. -/
theorem IsGoodSide.exists_affine_at [PreconnectedSpace M] (hU : IsGoodSide g N U)
    (hg : IsGoodDomain g N) {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {p : E3}
    (hp : p ∈ ψ.target) (C : ℝ) :
    ∃ (f k : M → ℝ) (X : M → E3) (c d : ℝ), IsMorseFunction (𝓡 3) f ∧
      (∀ x ∈ N, f =ᶠ[𝓝 x] g) ∧ IsSplitting f X k ∧ (∀ x ∈ N, k x < 0) ∧
      IsFlowMovableOff 3 N U {x | k x < 0} ∧ C ≤ c ∧ 0 < d ∧
      (∀ᶠ y in 𝓝 p, f (ψ.symm y) = k (ψ.symm y) + c) ∧ k (ψ.symm p) = 0 ∧
      HasFDerivAt (fun y => k (ψ.symm y)) (d • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ)) p := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E3 M
  obtain ⟨f₀, hfm₀, hf₀, ⟨X, k₀, hs₀, rfl⟩, hNU⟩ := hU
  have hpN : ψ.symm p ∉ N := disjoint_left.1 hψN (ψ.map_target hp)
  obtain ⟨z, hz, hz0⟩ := exists_eq_zero_of_isSplitting hg hfm₀ hf₀ hs₀ (fun x hx => hNU hx) hpN
  have hzN : z ∉ N := connectedComponentIn_subset _ _ hz
  -- the cut through the point and the raising
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hs₀.pseudoGradient.contMDiff_field
  obtain ⟨k', hs', hN', hev⟩ := hg.exists_eq_sub_nhds hfm₀ hf₀ hs₀ hφ (fun x hx => hNU hx)
    (p := z) ⟨0, by rwa [hφ.map_zero]⟩ hzN
  have hk'z : k' z = 0 := hev.eq_of_nhds.trans (sub_self _)
  have hmv := hg.isFlowMovableOff_of_isSplitting hfm₀ hf₀ hs₀ hs' (fun x hx => hNU hx) hN'
  set K := max 0 (C - f₀ z)
  obtain ⟨f₁, hfm₁, hs₁, hA, hraise⟩ :=
    exists_raise hfm₀ hs' hg.isClosed.isCompact hN' (le_max_left 0 (C - f₀ z))
  have hf₁ : ∀ x ∈ N, f₁ =ᶠ[𝓝 x] g := fun x hx => (hA x hx).trans (hf₀ x hx)
  set c := K + f₀ z
  have hev₁ : ∀ᶠ x in 𝓝 z, f₁ x = k' x + c := by
    filter_upwards [hraise z hk'z, hev] with x hx hx'
    rw [hx, hx']
    simp only [K, c]
    ring
  -- a larger sublevel off a path from the point to the zero
  have hCpc : IsPathConnected (connectedComponentIn Nᶜ (ψ.symm p)) :=
    (hg.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hpN)
  obtain ⟨γ, hγ⟩ := hCpc.joinedIn _ (mem_connectedComponentIn hpN) z hz
  obtain ⟨δ, hδ, hδγ⟩ := hg.exists_lt_of_disjoint (isCompact_range γ.continuous)
    (disjoint_left.2 fun x ⟨t, ht⟩ hxN =>
      (show x ∉ N from connectedComponentIn_subset _ _ (ht ▸ hγ t)) hxN)
  set N₁ : Set M := {x | g x ≤ δ}
  have hN₁ : IsClosed N₁ := isClosed_le hg.contMDiff.continuous continuous_const
  have hO : IsOpen {x : M | δ < g x} := isOpen_lt continuous_const hg.contMDiff.continuous
  set e := ψ.restr {x | δ < g x}
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := restr_mem_maximalAtlas _ hψ hO
  have hsrc : e.source = ψ.source ∩ {x | δ < g x} := ψ.restr_source' _ hO
  have heN : Disjoint e.source N₁ :=
    disjoint_left.2 fun x hx (hx' : g x ≤ δ) => hx'.not_gt (hsrc ▸ hx : x ∈ ψ.source ∩ _).2
  have hpe : p ∈ e.target := by
    have hmem : ψ.symm p ∈ e.source :=
      hsrc ▸ ⟨ψ.map_target hp, hδγ _ ⟨0, γ.source⟩⟩
    have h := e.map_source hmem
    rwa [show e (ψ.symm p) = p from ψ.right_inv hp] at h
  have hzp : z ∈ connectedComponentIn N₁ᶜ (ψ.symm p) :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (fun x hx (hx' : g x ≤ δ) => hx'.not_gt (hδγ x hx)) ⟨1, γ.target⟩
  obtain ⟨h₁, hh₁, hhz⟩ := exists_isMoveOff_apply_eq hN₁
    (fun hx' : g (ψ.symm p) ≤ δ => hx'.not_gt (hδγ _ ⟨0, γ.source⟩)) hzp
  -- upwards
  set k₁ : M → ℝ := k' ∘ h₁
  have hk₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₁ := hs'.cut.contMDiff.comp h₁.contMDiff
  have hk₁p : k₁ (e.symm p) = 0 := by
    show k' (h₁ (ψ.symm p)) = 0
    rw [hhz, hk'z]
  have hreg : ¬IsCriticalPoint (𝓡 3) k₁ (e.symm p) := fun hc => by
    have h0 := ((isCriticalPoint_comp_diffeomorph_iff h₁).1 hc).2
    rw [show h₁ (e.symm p) = z from hhz] at h0
    have := hs'.cut.pos z hk'z
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) k' z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k' z from rfl, h0] at this
    exact lt_irrefl _ this
  obtain ⟨h₂, hh₂, hfix₂, hup⟩ := exists_isMoveOff_upwards he heN hk₁ hpe hreg
  -- the shear
  set e₂ : E3 := EuclideanSpace.single 2 1 with he₂
  have hk₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (k₁ ∘ h₂) := hk₁.comp h₂.contMDiff
  set F : E3 → ℝ := fun y => k₁ (h₂ (e.symm y))
  set D := fderiv ℝ F p
  have hFd : HasFDerivAt F D p :=
    (((contMDiffOn_iff_contDiffOn.1 (hk₂.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he))).differentiableOn (by simp)).differentiableAt
        (e.open_target.mem_nhds hpe)).hasFDerivAt
  set d := D e₂ with hd
  set L : E3 →L[ℝ] ℝ := -(d⁻¹) • (D - d • EuclideanSpace.proj 2) with hL
  obtain ⟨h₃, hh₃, hshear⟩ := exists_isMoveOff_shear he heN hpe (L := L) (by simp [hL, hd, he₂])
  set H : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := h₃.trans (h₂.trans h₁)
  obtain ⟨hfm₂, hf₂, hN₂, hmv₂, X', hs₂⟩ :=
    hg.exists_isSplitting_comp_move hδ (hh₃.trans (hh₂.trans hh₁)) hfm₁ hf₁ hs₁ hN' hmv
  refine ⟨f₁ ∘ H, k' ∘ H, X', c, d, hfm₂, hf₂, hs₂, hN₂, hmv₂, ?_, hup, ?_, ?_, ?_⟩
  · simp only [c, K]
    linarith [le_max_right 0 (C - f₀ z)]
  · have hHp : H (ψ.symm p) = z := by
      show h₁ (h₂ (h₃ (e.symm p))) = z
      rw [hshear.self_of_nhds]
      simp only [sub_self, map_zero, zero_smul, add_zero]
      rw [hfix₂]
      exact hhz
    exact ((H.contMDiff.continuous.continuousAt.comp
      (ψ.continuousAt_symm hp)).tendsto.eventually (hHp ▸ hev₁ : ∀ᶠ x in 𝓝 (H (ψ.symm p)), _))
  · show k₁ (h₂ (h₃ (e.symm p))) = 0
    rw [hshear.self_of_nhds]
    simp only [sub_self, map_zero, zero_smul, add_zero]
    rw [hfix₂]
    exact hk₁p
  · have hT : HasFDerivAt (fun y => y + L (y - p) • e₂)
        (ContinuousLinearMap.id ℝ E3 + L.smulRight e₂) p :=
      (hasFDerivAt_id p).add (((L.hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const p)).smul_const
        e₂)
    have h := (show HasFDerivAt F D ((fun y => y + L (y - p) • e₂) p) by simpa using hFd).comp p hT
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (hshear.mono fun y hy => ?_)
    · ext u
      simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_id', id_eq, map_add, map_smul, smul_eq_mul]
      rw [← hd]
      simp [hL]
      field_simp [hup.ne']
      ring
    · show k₁ (h₂ (h₃ (e.symm y))) = F _
      rw [hy]

/-- In a connected manifold a good side is moved off its domain so that on a given ball of a chart
off the domain its Morse function is affine in the height with a large constant and a factor at
most one, and its cut is the height less the level. -/
theorem IsGoodSide.exists_affine_position [PreconnectedSpace M] (hU : IsGoodSide g N U)
    (hg : IsGoodDomain g N) {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {R ε : ℝ}
    (hR : closedBall 0 R ⊆ ψ.target) (hε : |ε| < R) (C : ℝ) :
    ∃ (f k : M → ℝ) (a c : ℝ), IsMorseFunction (𝓡 3) f ∧ (∀ x ∈ N, f =ᶠ[𝓝 x] g) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ (∀ x ∈ N, k x < 0) ∧
      IsFlowMovableOff 3 N U {x | k x < 0} ∧ IsSplittingSet f {x | k x < 0} ∧
      0 < a ∧ a ≤ 1 ∧ C ≤ c ∧
      (∀ x, k x = 0 → ∃ w : TangentSpace (𝓡 3) x,
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x w) ∧
      (∀ x, IsCriticalPoint (𝓡 3) f x → (k x < 0 ↔ IsLowCritical f x)) ∧
      ∀ x ∈ ψ.source, ψ x ∈ closedBall 0 R →
        f x = a * (ψ x 2 - ε) + c ∧ k x = ψ x 2 - ε := by
  set e₂ : E3 := EuclideanSpace.single 2 1 with he₂
  set p : E3 := ε • e₂
  have hp2 : p 2 = ε := by simp [p, e₂]
  have hpR : p ∈ closedBall (0 : E3) R := by
    rw [mem_closedBall_zero_iff]
    simpa [p, e₂, norm_smul] using hε.le
  have hR0 : 0 < R := (abs_nonneg ε).trans_lt hε
  obtain ⟨f₂, k₂, X, c, d, hfm₂, hf₂, hs₂, hN₂, hmv₂, hc, hd, hev, hk₂p, hk₂d⟩ :=
    hU.exists_affine_at hg hψ hψN (hR hpR) C
  -- a larger ball and a larger sublevel
  obtain ⟨s, hs, hst⟩ :=
    (isCompact_closedBall (0 : E3) R).exists_cthickening_subset_open ψ.open_target hR
  rw [cthickening_closedBall hs.le hR0.le] at hst
  set R₂ := s + R
  have hcB : IsCompact (ψ.symm '' closedBall 0 R₂) :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hst)
  obtain ⟨δ, hδ, hδB⟩ := hg.exists_lt_of_disjoint hcB (disjoint_left.2 fun x hx hxN =>
    disjoint_left.1 hψN (by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ψ.map_target (hst hy)) hxN)
  have hO : IsOpen {x : M | δ < g x} := isOpen_lt continuous_const hg.contMDiff.continuous
  set e := ψ.restr {x | δ < g x}
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := restr_mem_maximalAtlas _ hψ hO
  have hsrc : e.source = ψ.source ∩ {x | δ < g x} := ψ.restr_source' _ hO
  have heN : Disjoint e.source {x | g x ≤ δ} :=
    disjoint_left.2 fun x hx (hx' : g x ≤ δ) => hx'.not_gt (hsrc ▸ hx : x ∈ ψ.source ∩ _).2
  have hBt : closedBall 0 R₂ ⊆ e.target := fun y hy => by
    have h := e.map_source (hsrc ▸ ⟨ψ.map_target (hst hy), hδB _ ⟨y, hy, rfl⟩⟩ :
      ψ.symm y ∈ e.source)
    rwa [show e (ψ.symm y) = y from ψ.right_inv (hst hy)] at h
  -- the reading of the cut and the bump
  set F : E3 → ℝ := fun y => k₂ (ψ.symm y)
  have hF : ContDiffOn ℝ ∞ F ψ.target := contMDiffOn_iff_contDiffOn.1
    (hs₂.cut.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hψ))
  set P2 : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2
  set G : E3 → ℝ := fun y => F y - d * (y 2 - ε)
  have hG : ContDiffOn ℝ ∞ G ψ.target :=
    hF.sub (contDiffOn_const.mul ((P2.contDiff.contDiffOn).sub contDiffOn_const))
  have hdG : ∀ y ∈ ψ.target, HasFDerivAt G (fderiv ℝ F y - d • P2) y := fun y hy =>
    ((hF.differentiableOn (by simp)).differentiableAt (ψ.open_target.mem_nhds hy)).hasFDerivAt.sub
      ((P2.hasFDerivAt.sub_const ε).const_mul d)
  have hGp : G p = 0 := by
    show k₂ (ψ.symm p) - d * (p 2 - ε) = 0
    rw [hk₂p, hp2]; ring
  let ρ : ContDiffBump (0 : E3) := ⟨R, (R + R₂) / 2, hR0, by simp only [R₂]; linarith⟩
  have hρs : tsupport (ρ : E3 → ℝ) ⊆ ball 0 R₂ := by
    rw [ρ.tsupport_eq]
    exact closedBall_subset_ball (show (R + R₂) / 2 < R₂ by simp only [R₂]; linarith)
  obtain ⟨B, hB⟩ := ((ρ.contDiff (n := (⊤ : ℕ∞))).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (ρ.hasCompactSupport.fderiv ℝ)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  -- the factor of the blowing up
  set η := d / (2 * (1 + 2 * R₂ * B))
  have hR₂ : 0 < R₂ := by simp only [R₂]; linarith
  have hη : 0 < η := by positivity
  have hsmall : ∀ᶠ y in 𝓝 p, y ∈ ψ.target ∧ f₂ (ψ.symm y) = k₂ (ψ.symm y) + c ∧
      ‖fderiv ℝ F y - d • P2‖ < η := by
    refine (ψ.open_target.eventually_mem (hR hpR)).and (hev.and ?_)
    have hc' : ContinuousAt (fun y => ‖fderiv ℝ F y - d • P2‖) p :=
      (((hF.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).continuousAt
        (ψ.open_target.mem_nhds (hR hpR))).sub continuousAt_const).norm
    refine hc'.eventually (eventually_lt_nhds ?_)
    simp only [show fderiv ℝ F p = d • P2 from hk₂d.fderiv, sub_self, norm_zero]
    exact hη
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hsmall
  set α := min 1 (min (r / (2 * R₂ + 1)) d⁻¹)
  have hα : 0 < α := lt_min one_pos (lt_min (by positivity) (inv_pos.2 hd))
  have hαd : d * α ≤ 1 := by
    calc d * α ≤ d * d⁻¹ :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hd.le
      _ = 1 := mul_inv_cancel₀ hd.ne'
  have hpR₂ : p ∈ closedBall (0 : E3) R₂ :=
    closedBall_subset_closedBall (by simp only [R₂]; linarith) hpR
  set L : E3 → E3 := fun y => p + α • (y - p)
  have hLball : ∀ y ∈ closedBall (0 : E3) R₂, L y ∈ ball p r ∧ ‖L y - p‖ ≤ α * (2 * R₂) := by
    intro y hy
    have h1 : ‖y - p‖ ≤ 2 * R₂ := (norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.1 hy, mem_closedBall_zero_iff.1 hpR₂])
    have h2 : ‖L y - p‖ ≤ α * (2 * R₂) := by
      simp only [L, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα.le]
      exact mul_le_mul_of_nonneg_left h1 hα.le
    refine ⟨?_, h2⟩
    rw [mem_ball_iff_norm]
    have h3 : α * (2 * R₂ + 1) ≤ r :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have hGsmall : ∀ y ∈ ball p r, |G y| ≤ η * ‖y - p‖ := fun y hy => by
    have := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hdG z (hrB hz).1).hasFDerivWithinAt) (fun z hz => (hrB hz).2.2.le)
      (mem_ball_self hr) hy
    rwa [hGp, sub_zero, Real.norm_eq_abs] at this
  -- the move
  obtain ⟨h₄, hh₄, hmove⟩ :=
    exists_isMoveOff_homothety he heN hpR₂ hBt hα (min_le_left _ _)
  obtain ⟨hfm₄, hf₄, hN₄, hmv₄, X', hs₄⟩ :=
    hg.exists_isSplitting_comp_move hδ hh₄ hfm₂ hf₂ hs₂ hN₂ hmv₂
  have hmove' : ∀ y ∈ closedBall (0 : E3) R₂, h₄ (ψ.symm y) = ψ.symm (L y) := hmove
  have hval : ∀ x ∈ e.source, e x ∈ closedBall (0 : E3) R₂ →
      k₂ (h₄ x) = F (L (e x)) ∧ f₂ (h₄ x) = F (L (e x)) + c := fun x hx hy => by
    have h1 := hmove' _ hy
    rw [show ψ.symm (e x) = x from ψ.left_inv (hsrc ▸ hx : x ∈ ψ.source ∩ _).1] at h1
    rw [h1]
    exact ⟨rfl, (hrB (hLball _ hy).1).2.1⟩
  -- the change
  set Q : E3 → ℝ := fun y => ρ y * G (L y)
  set A : Set M := e.source ∩ e ⁻¹' ball 0 R₂
  have hA : IsOpen A := e.isOpen_inter_preimage isOpen_ball
  set K₂ : Set M := e.symm '' tsupport (ρ : E3 → ℝ)
  have hK₂ : IsClosed K₂ := (ρ.hasCompactSupport.image_of_continuousOn
    (e.continuousOn_symm.mono (hρs.trans (ball_subset_closedBall.trans hBt)))).isClosed
  have hK₂A : K₂ ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    have hyt := hBt (ball_subset_closedBall (hρs hy))
    exact ⟨e.map_target hyt, by rw [mem_preimage, e.right_inv hyt]; exact hρs hy⟩
  set P : M → ℝ := A.indicator fun x => Q (e x)
  have hPout : ∀ x ∉ K₂, P =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hK₂.isOpen_compl.mem_nhds hx] with z hz
    by_cases hzA : z ∈ A
    · have : ρ (e z) = 0 := by
        by_contra h
        exact hz ⟨e z, subset_tsupport _ h, e.left_inv hzA.1⟩
      simp [P, indicator_of_mem hzA, Q, this]
    · simp [P, indicator_of_notMem hzA]
  have hPin : ∀ x ∈ A, P =ᶠ[𝓝 x] fun z => Q (e z) := fun x hx =>
    eventually_of_mem (hA.mem_nhds hx) fun z hz => indicator_of_mem hz _
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P := fun x => by
    by_cases hx : x ∈ A
    · have hy := hLball (e x) (ball_subset_closedBall hx.2)
      have hQ : ContDiffAt ℝ ∞ Q (e x) :=
        ρ.contDiffAt.mul (((hG.contDiffAt (ψ.open_target.mem_nhds (hrB hy.1).1)).comp (e x)
          (f := L) (contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).const_smul α))))
      exact (hQ.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas he hx.1)).congr_of_eventuallyEq
        (hPin x hx)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hPout x fun h => hx (hK₂A h))
  set Ff : ℝ → M → ℝ := fun t x => f₂ (h₄ x) - t * P x with hFf
  set Fk : ℝ → M → ℝ := fun t x => k₂ (h₄ x) - t * P x with hFk
  have hsmf : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Ff t) := fun t =>
    hfm₄.1.sub (contMDiff_const.mul hP)
  have hsmk : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Fk t) := fun t =>
    hs₄.cut.contMDiff.sub (contMDiff_const.mul hP)
  -- inside both rise along the height
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (Ff t) x w ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (Fk t) x w := fun t ht x hx => by
    set y := e x
    obtain ⟨w, hw⟩ := exists_tangent_of_chart he hx.1 e₂
    obtain ⟨hLy, hLn⟩ := hLball y (ball_subset_closedBall hx.2)
    have hL : HasFDerivAt L (α • ContinuousLinearMap.id ℝ E3) y :=
      (((hasFDerivAt_id y).sub_const p).const_smul α).const_add p
    have hφ : HasFDerivAt (fun z => F (L z) - t * Q z)
        ((fderiv ℝ F (L y)).comp (α • ContinuousLinearMap.id ℝ E3) -
          t • (ρ y • (fderiv ℝ F (L y) - d • P2).comp (α • ContinuousLinearMap.id ℝ E3) +
            G (L y) • fderiv ℝ ρ y)) y :=
      (((hF.differentiableOn (by simp)).differentiableAt
        (ψ.open_target.mem_nhds (hrB hLy).1)).hasFDerivAt.comp y hL).sub
        ((((ρ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) y).hasFDerivAt.mul
          ((hdG _ (hrB hLy).1).comp y hL)).const_mul t)
    have hpos : 0 < fderiv ℝ (fun z => F (L z) - t * Q z) y e₂ := by
      rw [hφ.fderiv]
      set D := fderiv ℝ F (L y)
      have h1 : |D e₂ - d| ≤ η := by
        have h := ((D - d • P2).le_opNorm e₂).trans
          (mul_le_mul_of_nonneg_right (hrB hLy).2.2.le (norm_nonneg _))
        simpa [P2, e₂] using h
      have h2 : |fderiv ℝ ρ y e₂| ≤ B := by
        have h := ((fderiv ℝ ρ y).le_opNorm e₂).trans
          (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))
        simpa [e₂] using h
      have h3 : |G (L y)| ≤ η * (α * (2 * R₂)) :=
        (hGsmall _ hLy).trans (mul_le_mul_of_nonneg_left hLn hη.le)
      have h4 : |t * (G (L y) * fderiv ℝ ρ y e₂)| ≤ η * (α * (2 * R₂)) * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (by positivity) ht.2).trans
          (mul_le_mul h3 h2 (abs_nonneg _) (by positivity))
      have h5 : |(1 - t * ρ y) * (D e₂ - d)| ≤ η := by
        rw [abs_mul,
          abs_of_nonneg (by nlinarith [ρ.le_one (x := y), ρ.nonneg (x := y), ht.1, ht.2])]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (sub_le_self _ (mul_nonneg ht.1 ρ.nonneg))).trans h1
      have h6 : η * (1 + 2 * R₂ * B) = d / 2 := by simp only [η]; field_simp
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_id', id_eq, map_smul, smul_eq_mul]
      rw [show P2 e₂ = 1 by simp [P2, e₂]]
      nlinarith [abs_le.1 h4, mul_le_mul_of_nonneg_left (abs_le.1 h5).1 hα.le,
        mul_pos hα hd]
    have hyt : y ∈ e.target := hBt (ball_subset_closedBall hx.2)
    have hev' : ∀ᶠ z in 𝓝 y, z ∈ e.target ∧ e.symm z ∈ A :=
      (e.open_target.eventually_mem hyt).and ((e.continuousAt_symm hyt).eventually
        (show ∀ᶠ q in 𝓝 (e.symm y), q ∈ A by
          rw [e.left_inv hx.1]; exact hA.eventually_mem hx))
    have hread : ∀ᶠ z in 𝓝 y, Ff t (e.symm z) = F (L z) - t * Q z + c ∧
        Fk t (e.symm z) = F (L z) - t * Q z := hev'.mono fun z ⟨hzt, hzA⟩ => by
      obtain ⟨h1, h2⟩ := hval _ hzA.1 (ball_subset_closedBall hzA.2)
      simp only [Ff, Fk, P, indicator_of_mem hzA, h1, h2, e.right_inv hzt]
      exact ⟨by ring, trivial⟩
    refine ⟨w, ?_, ?_⟩
    · rw [hw _ (hsmf t), EventuallyEq.fderiv_eq (hread.mono fun z hz => hz.1), fderiv_add_const]
      exact hpos
    · rw [hw _ (hsmk t), EventuallyEq.fderiv_eq (hread.mono fun z hz => hz.2)]
      exact hpos
  have hout : ∀ t, ∀ x ∉ A, Ff t =ᶠ[𝓝 x] f₂ ∘ h₄ ∧ Fk t =ᶠ[𝓝 x] k₂ ∘ h₄ := fun t x hx => by
    constructor <;> filter_upwards [hPout x fun h => hx (hK₂A h)] with z hz <;>
      simp [Ff, Fk, hz]
  have hncA : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 3) (Ff t) x → x ∉ A :=
    fun t ht x hc hx => by
      obtain ⟨w, hw, -⟩ := hin t ht x hx
      exact hw.ne' (DFunLike.congr_fun hc.2 w)
  have hgA : ∀ t, ∀ x ∈ N, Ff t =ᶠ[𝓝 x] g ∧ Fk t x < 0 := fun t x hx => by
    have hxA : x ∉ A := fun h => disjoint_left.1 heN h.1
      (show g x ≤ δ from ((Set.ext_iff.1 hg.eq_sublevel x).1 hx : g x ≤ 0).trans hδ.le)
    exact ⟨(hout t x hxA).1.trans (hf₄ x hx),
      (hout t x hxA).2.eq_of_nhds ▸ hN₄ x hx⟩
  have hmorse : ∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 3) (Ff t) := fun t ht =>
    ⟨hsmf t, fun x hc => (hfm₄.2 x ((isCriticalPoint_iff_of_eventuallyEq
      (hout t x (hncA t ht x hc)).1).1 hc)).congr_of_eventuallyEq (hout t x (hncA t ht x hc)).1⟩
  have hrise : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Fk t x = 0 → ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (Ff t) x w ∧
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) (Fk t) x w := fun t ht x h0 => by
    by_cases hx : x ∈ A
    · exact hin t ht x hx
    obtain ⟨hf', hk'⟩ := hout t x hx
    obtain ⟨w, h1, h2⟩ :=
      IsSplitting.exists_rise hs₄ (show (k₂ ∘ h₄) x = 0 from hk'.eq_of_nhds ▸ h0)
    refine ⟨w, ?_, ?_⟩
    · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) (Ff t) x = differential (𝓡 3) 𝓘(ℝ, ℝ) (f₂ ∘ h₄) x
        from hf'.mfderiv_eq]
      exact h1
    · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) (Fk t) x = differential (𝓡 3) 𝓘(ℝ, ℝ) (k₂ ∘ h₄) x
        from hk'.mfderiv_eq]
      exact h2
  have hiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 3) (Ff t) x →
      (Fk t x < 0 ↔ IsLowCritical (Ff t) x) := fun t ht x hc => by
    obtain ⟨hf', hk'⟩ := hout t x (hncA t ht x hc)
    rw [hk'.eq_of_nhds, isLowCritical_iff_of_eventuallyEq hf']
    exact hs₄.neg_iff x ((isCriticalPoint_iff_of_eventuallyEq hf').1 hc)
  have hset : ∀ t ∈ Icc (0 : ℝ) 1, IsSplittingSet (Ff t) {x | Fk t x < 0} := fun t ht =>
    isSplittingSet_of_forall (hmorse t ht) (hsmk t) (hrise t ht) (hiff t ht)
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hFam : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry Ff) :=
    (hfm₄.1.comp contMDiff_snd).sub (contMDiff_fst.mul (hP.comp contMDiff_snd))
  have hmv₅ : IsFlowMovableOff 3 N U {x | Fk 1 x < 0} := by
    refine hmv₄.trans ?_
    have h0 : {x | k₂ (h₄ x) < 0} = {x | Fk 0 x < 0} := by simp [Fk]
    rw [h0]
    exact hg.isFlowMovableOff_of_path isPreconnected_Icc hFam hmorse
      (fun t _ x hx => (hgA t x hx).1) h0I h1I (hset 0 h0I) (hset 1 h1I)
      (fun x hx => (hgA 0 x hx).2) fun x hx => (hgA 1 x hx).2
  have ha : 0 < d * α := mul_pos hd hα
  have hneg : ∀ x, (d * α)⁻¹ * Fk 1 x < 0 ↔ Fk 1 x < 0 := fun x =>
    ⟨fun h => (neg_of_mul_neg_right (by linarith) (inv_pos.2 ha).le),
      fun h => mul_neg_of_pos_of_neg (inv_pos.2 ha) h⟩
  refine ⟨Ff 1, fun x => (d * α)⁻¹ * Fk 1 x, d * α, c, hmorse 1 h1I,
    fun x hx => (hgA 1 x hx).1, contMDiff_const.mul (hsmk 1),
    fun x hx => (hneg x).2 (hgA 1 x hx).2, ?_, ?_, ha, hαd, hc, fun x hx => ?_,
    fun x hx => (hneg x).trans (hiff 1 h1I x hx), fun x hxs hxR => ?_⟩
  · simpa only [hneg] using hmv₅
  · simpa only [hneg] using hset 1 h1I
  · have h0 : Fk 1 x = 0 := (mul_eq_zero.1 hx).resolve_left (inv_ne_zero ha.ne')
    obtain ⟨w, h1, h2⟩ := hrise 1 h1I x h0
    refine ⟨w, h1, ?_⟩
    have hd' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (d * α)⁻¹ * Fk 1 z) x
        ((d * α)⁻¹ • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Fk 1) x) :=
      ((hsmk 1).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul _
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (d * α)⁻¹ * Fk 1 z) x = _ from hd'.mfderiv]
    exact mul_pos (inv_pos.2 ha) h2
  · have hxe : x ∈ e.source := hsrc ▸ ⟨hxs, hδB x ⟨ψ x,
      closedBall_subset_closedBall (by simp only [R₂]; linarith) hxR, ψ.left_inv hxs⟩⟩
    have hxA : x ∈ A :=
      ⟨hxe, closedBall_subset_ball (by simp only [R₂]; linarith) hxR⟩
    obtain ⟨h1, h2⟩ := hval x hxe (ball_subset_closedBall hxA.2)
    have hρ1 : ρ (e x) = 1 := ρ.one_of_mem_closedBall hxR
    have hL2 : L (e x) 2 - ε = α * (ψ x 2 - ε) := by
      show L (ψ x) 2 - ε = _
      simp [L, hp2]
    have hk : Fk 1 x = d * α * (ψ x 2 - ε) := by
      simp only [Fk, P, indicator_of_mem hxA, Q, hρ1, h1, G, hL2]
      ring
    refine ⟨?_, ?_⟩
    · have : Ff 1 x = Fk 1 x + c := by simp only [Ff, Fk, h1, h2]; ring
      rw [this, hk]
    · show (d * α)⁻¹ * Fk 1 x = _
      rw [hk, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

end HandleCalculus

end

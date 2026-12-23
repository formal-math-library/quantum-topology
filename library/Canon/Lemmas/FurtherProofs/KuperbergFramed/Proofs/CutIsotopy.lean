/-
Isotopies of a handlebody which is cut along a disc of a fan.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LevelPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.MappedFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.MovedVector
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Outward

/-!
# Isotopies of the cut handlebody

A framing has a fan up to homotopy, and its first vector runs towards a disc of the fan on both
sides. Then it points out of the handlebody which is cut along this disc. So the circles may be
moved by isotopies of the cut handlebody, if these end as the identity near the two caps.

## Main results

* `FurtherProofs.KuperbergFramed.HasLooseFan.cut_isotopy`: the moved circles have a fan as well.
-/

open Set Filter Metric Function Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The caps get wider with the distance from the disc. -/
theorem deriv_capHeight_mul_sign_pos {ε s : ℝ} (h1 : ε / 2 < |s|) (h2 : |s| < ε) :
    0 < deriv (capHeight ε) s * SignType.sign s := by
  have hε : 0 < ε := by linarith [abs_nonneg s]
  rcases lt_trichotomy s 0 with h | rfl | h
  · have h3 := deriv_comp_neg (capHeight ε) (-s)
    simp only [capHeight_neg, neg_neg] at h3
    rw [abs_of_neg h] at h1 h2
    rw [sign_neg h, ← neg_neg (deriv _ s), ← h3]
    simpa using deriv_capHeight_pos h1 h2
  · rw [abs_zero] at h1
    linarith
  · rw [abs_of_pos h] at h1 h2
    rw [sign_pos h]
    simpa using deriv_capHeight_pos h1 h2

theorem deriv_capHeight_mul_sign_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    0 ≤ deriv (capHeight ε) s * SignType.sign s := by
  rcases le_or_gt |s| (ε / 2) with h1 | h1
  · have h2 : IsLocalMin (capHeight ε) s := Eventually.of_forall fun t => by
      have := Real.smoothTransition.nonneg (2 * |t| / ε - 1)
      rw [capHeight_of_le hε h1, capHeight]
      linarith
    rw [h2.deriv_eq_zero, zero_mul]
  · rcases lt_or_ge |s| ε with h2 | h2
    · exact (deriv_capHeight_mul_sign_pos h1 h2).le
    · have h3 : IsLocalMax (capHeight ε) s := Eventually.of_forall fun t => by
        rw [capHeight_of_ge hε h2]
        exact capHeight_le_one ε t
      rw [h3.deriv_eq_zero, zero_mul]

/-- The vector which runs outwards and towards the disc points out of the two caps. -/
theorem deriv_capHeight_mul_sign_lt {ε s : ℝ} {w : ℂ} (hε : 0 < ε) (hs : |s| ≤ ε)
    (h : capHeight ε s = ‖w‖ ^ 2) :
    deriv (capHeight ε) s * (-SignType.sign s : ℝ) - 2 * ‖w‖ ^ 2 < 0 := by
  have h1 := deriv_capHeight_mul_sign_nonneg hε s
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero, zero_pow two_ne_zero] at h
    have h2 : ε / 2 < |s| := by
      by_contra h3
      rw [capHeight_of_le hε (not_lt.1 h3)] at h
      norm_num at h
    have h3 : |s| < ε := hs.lt_of_ne fun h3 => by
      rw [capHeight_of_ge hε h3.ge] at h
      norm_num at h
    have := deriv_capHeight_mul_sign_pos h2 h3
    rw [norm_zero]
    linarith
  · have := norm_pos_iff.2 hw
    nlinarith

/-- Two maps which agree near the common boundary of two regions are glued. -/
theorem exists_eventuallyEq_id {X : Type*} [TopologicalSpace X] {k : X → ℝ} (hk : Continuous k)
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩk : ∀ p ∈ Ω, k p < 0) {Ψ : X → X}
    (hΨ : ∀ p ∈ closure Ω, k p = 0 → Ψ =ᶠ[𝓝 p] id) :
    ∃ T : X → X, (∀ p ∈ Ω, T =ᶠ[𝓝 p] id) ∧ (∀ p, 0 ≤ k p → T =ᶠ[𝓝 p] Ψ) ∧
      ∀ p, T p = p ∨ T p = Ψ p := by
  classical
  refine ⟨fun p => if p ∈ Ω then p else Ψ p, fun p hp => ?_, fun p hp => ?_,
    fun p => ite_eq_or_eq _ _ _⟩
  · filter_upwards [hΩ.mem_nhds hp] with q hq using if_pos hq
  · by_cases hpΩ : p ∈ closure Ω
    · have h1 : closure Ω ⊆ {q | k q ≤ 0} :=
        closure_minimal (fun q hq => (hΩk q hq).le) (isClosed_le hk continuous_const)
      filter_upwards [hΨ p hpΩ (le_antisymm (h1 hpΩ) hp)] with q hq
      split_ifs
      exacts [hq.symm, rfl]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpΩ] with q hq
      exact if_neg fun h1 => hq (subset_closure h1)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h k : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p : M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Functions with the same signs near a regular zero have proportional differentials. -/
theorem exists_pos_mul_frameGradient {f f' : M → ℝ} {p : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f p) (hf' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f' p)
    (hs : ∀ᶠ q in 𝓝 p, SignType.sign (f' q) = SignType.sign (f q)) (hp : f p = 0)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p ≠ 0) (hd' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f' p ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (i : Fin 3),
      frameGradient F f' p i = r * frameGradient F f p i := by
  classical
  let f'' : M → ℝ := fun q => if SignType.sign (f' q) = SignType.sign (f q) then f' q else f q
  have hs' : ∀ q, SignType.sign (f'' q) = SignType.sign (f q) := fun q => by
    by_cases hq : SignType.sign (f' q) = SignType.sign (f q)
    · simp only [f'', if_pos hq, hq]
    · simp only [f'', if_neg hq]
  have hev : f'' =ᶠ[𝓝 p] f' := hs.mono fun q hq => if_pos hq
  obtain ⟨r, hr, h1⟩ := exists_pos_smul_of_hasMFDerivAt hf.hasMFDerivAt
    (hf'.hasMFDerivAt.congr_of_eventuallyEq hev)
    (Set.ext fun q => by
      rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_nonpos_iff, ← hs', sign_nonpos_iff])
    (Set.ext fun q => by
      rw [mem_ofPred_eq, mem_ofPred_eq, ← sign_nonneg_iff, ← hs', sign_nonneg_iff]) hp hd hd'
  exact ⟨r, hr, fun F i => congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
    L (F p (EuclideanSpace.single i 1))) h1⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The derivative of a function along a vector of a chart. -/
theorem frameGradient_of_eventuallyEq {e : OpenPartialHomeomorph (ℂ × ℝ) M} {q : ℂ × ℝ}
    (he : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e q) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (e q)) {φ : ℂ × ℝ → ℝ}
    (hφ : (fun q => f (e q)) =ᶠ[𝓝 q] φ) {v : ℂ × ℝ} {c : ℝ}
    (hF : F (e q) (EuclideanSpace.single 0 1) = c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e q v) :
    frameGradient F f (e q) 0 = c * fderiv ℝ φ q v := by
  have h1 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (f ∘ e) q =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e q)).comp (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e q) :=
    mfderiv_comp q hf he
  have h2 : mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (f ∘ e) q = fderiv ℝ φ q := by
    rw [mfderiv_eq_fderiv]
    exact hφ.fderiv_eq
  rw [frameGradient, hF, ← h2, h1]
  exact map_smul (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (e q)) c (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e q v)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem frameGradient_const_mul (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h p) (i : Fin 3) :
    frameGradient F (fun p => σ * h p) p i = σ * frameGradient F h p i :=
  congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F p (EuclideanSpace.single i 1)))
    (const_smul_mfderiv (I := 𝓡 3) (z := p) hh σ)

/-- The derivative of a function of the height minus the squared distance from the axis. -/
theorem fderiv_sub_norm_sq {a : ℝ → ℝ} {w : ℂ} {s : ℝ} (ha : DifferentiableAt ℝ a s) (b : ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => a q.2 - ‖q.1‖ ^ 2) (w, s) (w, b) =
      deriv a s * b - 2 * ‖w‖ ^ 2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => a q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv a s)).comp (ContinuousLinearMap.snd ℝ ℂ ℝ))
      (w, s) := ha.hasDerivAt.hasFDerivAt.comp (w, s) hasFDerivAt_snd
  have h3 : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2) (2 • innerSL ℝ w) ((w, s) : ℂ × ℝ).1 :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ w).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (w, s) :=
    h3.comp (w, s) hasFDerivAt_fst
  rw [(h1.fun_sub h2).fderiv]
  simp [mul_comm]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A vector which points out of the solid cylinder of a meridian chart points out of the side. -/
theorem frameGradient_rim_neg {κ : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : IsMeridianChart κ e) {w : ℂ} {s : ℝ} (hq : (w, s) ∈ e.source) (hw : ‖w‖ = 1)
    (hκ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) κ (e (w, s)))
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) κ (e (w, s)) ≠ 0) {b c : ℝ} (hc : 0 < c)
    (hF : F (e (w, s)) (EuclideanSpace.single 0 1) =
      c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (w, s) ((w, b) : ℂ × ℝ)) :
    frameGradient F κ (e (w, s)) 0 < 0 := by
  have htar : e.target ∈ 𝓝 (e (w, s)) := e.open_target.mem_nhds (e.map_source hq)
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (w, s) :=
    (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hes : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e.symm (e (w, s)) :=
    (he.contMDiffOn_symm.contMDiffAt htar).mdifferentiableAt (by simp)
  let φ : ℂ × ℝ → ℝ := fun q => 1 - ‖q.1‖ ^ 2
  have hφ : Differentiable ℝ φ := (differentiable_const 1).sub (differentiable_fst.norm_sq ℝ)
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (φ ∘ e.symm) (e (w, s)) :=
    (hφ _).mdifferentiableAt.comp (e (w, s)) hes
  have hcomp : (fun q => (φ ∘ e.symm) (e q)) =ᶠ[𝓝 (w, s)] φ :=
    (e.eventually_left_inverse hq).mono fun q hq => congrArg φ hq
  have hval : frameGradient F (φ ∘ e.symm) (e (w, s)) 0 < 0 := by
    have h1 := fderiv_sub_norm_sq (w := w) (differentiableAt_const (c := (1 : ℝ)) (x := s)) b
    rw [frameGradient_of_eventuallyEq hed hf hcomp hF, show fderiv ℝ φ (w, s) (w, b) = _ from h1,
      deriv_const, hw]
    nlinarith
  have hsign : ∀ᶠ p in 𝓝 (e (w, s)), SignType.sign (κ p) = SignType.sign ((φ ∘ e.symm) p) := by
    filter_upwards [htar] with p hp
    obtain ⟨q, hq', rfl⟩ : ∃ q ∈ e.source, e q = p := ⟨_, e.map_target hp, e.right_inv hp⟩
    rw [comp_apply, e.left_inv hq']
    have h1 := he.pos_iff q hq'
    have h2 := he.eq_zero_iff q hq'
    rcases lt_trichotomy ‖q.1‖ 1 with h3 | h3 | h3
    · rw [sign_pos (h1.2 h3), sign_pos (sub_pos.2 (by nlinarith [norm_nonneg q.1]))]
    · rw [h2.2 h3, show φ q = 0 by simp [φ, h3]]
    · rw [sign_neg (lt_of_le_of_ne (not_lt.1 fun h4 => (h1.1 h4).not_gt h3)
        fun h4 => (h2.1 h4).not_gt h3), sign_neg (sub_neg.2 (by nlinarith))]
  have h0 : (φ ∘ e.symm) (e (w, s)) = 0 := by
    rw [comp_apply, e.left_inv hq]
    simp [φ, hw]
  obtain ⟨r, hr, h1⟩ := exists_pos_mul_frameGradient hf hκ hsign h0 (fun h2 => by
    rw [frameGradient, h2] at hval
    exact lt_irrefl _ hval) hreg
  rw [h1]
  exact mul_neg_of_pos_of_neg hr hval

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The vector of a framing which is carried by a map depends on the map near the point only. -/
theorem exists_pos_smul_congr {T S : M → M} (hTS : T =ᶠ[𝓝 p] S)
    (hS : ∃ c : ℝ, 0 < c ∧ F' (S p) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) (𝓡 3) S p (F p (EuclideanSpace.single 0 1))) :
    ∃ c : ℝ, 0 < c ∧ F' (T p) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) (𝓡 3) T p (F p (EuclideanSpace.single 0 1)) := by
  obtain ⟨c, hc, h1⟩ := hS
  refine ⟨c, hc, (congrArg (fun q => (F' q (EuclideanSpace.single 0 1) : VecThree))
    hTS.eq_of_nhds).trans (h1.trans ?_)⟩
  exact congrArg (fun L : VecThree →L[ℝ] VecThree => c • L (F p (EuclideanSpace.single 0 1)))
    hTS.mfderiv_eq.symm

/-- **Isotopies of the cut handlebody.** A handlebody is cut along a disc of a fan. Where the first
vector of the framing runs towards the disc, the circles can be moved by an isotopy of the surface
of the cut handlebody, if it ends as the identity near the two caps. -/
theorem HasLooseFan.cut_isotopy (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hγ : ∀ j, Continuous (γ j)) (hχ : Continuous χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart (fun p => σ * h p) e) {ε : ℝ}
    (hε : 0 < ε) (hslab : ∀ (w : ℂ) (s : ℝ), ‖w‖ ≤ 1 → ε / 2 ≤ |s| → |s| ≤ ε → ∃ c : ℝ, 0 < c ∧
      F (e (w, s)) (EuclideanSpace.single 0 1) =
        c • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (w, s) ((w, -SignType.sign s) : ℂ × ℝ))
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hkreg : ∀ p, k p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k p ≠ 0)
    (hsign : ∀ p ∉ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε),
      SignType.sign (k p) = SignType.sign (σ * h p))
    (hform : ∀ᶠ q : ℂ × ℝ in 𝓝ˢ (closedBall 0 1 ×ˢ Icc (-ε) ε),
      q ∈ e.source ∧ k (e q) = capHeight ε q.2 - ‖q.1‖ ^ 2) {Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ p, Φ 0 p = p) (hside : ∀ t p, SignType.sign (k (Φ t p)) = SignType.sign (k p))
    (hfix : ∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), ∀ t, Φ t p = p)
    (hcap : ∀ p ∈ e '' (closedBall 0 1 ×ˢ Icc (-ε) ε), k p = 0 → ∀ᶠ q in 𝓝 p, Φ 1 q = q) :
    HasLooseFan o h σ (fun j z => if k (γ j z) < 0 then γ j z else Φ 1 (γ j z)) χ F := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hreg' : ∀ p, σ * h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => σ * h p) p ≠ 0 := fun p hp h0 =>
      by
    have h1 := const_smul_mfderiv (I := 𝓡 3) (z := p) (hh.mdifferentiableAt (by simp)) σ
    exact hreg p ((mul_eq_zero.1 hp).resolve_left hσ0)
      ((smul_eq_zero.1 (h1.symm.trans h0)).resolve_left hσ0)
  have hκd : ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun p => σ * h p) p := fun p =>
    (contMDiff_const.mul hh).mdifferentiableAt (by simp)
  have hkd : ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k p := fun p => hk.mdifferentiableAt (by simp)
  obtain ⟨O, hO, hZO, hfixO⟩ := eventually_nhdsSet_iff_exists.1 hfix
  -- the slab
  obtain ⟨V, hV, hSV, hVk⟩ := eventually_nhdsSet_iff_exists.1 hform
  set S : Set M := e '' (closedBall 0 1 ×ˢ Icc (-ε) ε) with hS
  have hScomp : IsCompact (closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) :=
    (isCompact_closedBall 0 1).prod isCompact_Icc
  have hec : ContinuousOn e V := he.contMDiffOn.continuousOn.mono fun q hq => (hVk q hq).1
  have hScl : IsClosed S := (hScomp.image_of_continuousOn (hec.mono hSV)).isClosed
  have hmem : ∀ {q : ℂ × ℝ}, q ∈ V → |q.2| ≤ ε → 0 ≤ k (e q) → e q ∈ S := fun {q} hq hs h1 => by
    rw [(hVk q hq).2] at h1
    have h2 := capHeight_le_one ε q.2
    have h3 : ‖q.1‖ ≤ 1 := by nlinarith [norm_nonneg q.1]
    exact mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 h3, abs_le.1 hs⟩
  have hκS : ∀ p ∈ S, 0 ≤ σ * h p := by
    rintro _ ⟨q, hq, rfl⟩
    have h1 := (hVk q (hSV hq)).1
    rcases (mem_closedBall_zero_iff.1 hq.1).lt_or_eq with h2 | h2
    exacts [((he.pos_iff q h1).2 h2).le, ((he.eq_zero_iff q h1).2 h2).ge]
  have hkh : ∀ p, 0 ≤ k p → 0 ≤ σ * h p := fun p hp => by
    by_cases hpS : p ∈ S
    · exact hκS p hpS
    · rwa [← sign_nonneg_iff, ← hsign p hpS, sign_nonneg_iff]
  -- the first vector is turned outwards
  set K : Set M := e '' (closedBall 0 1 ×ˢ {s | ε / 2 ≤ |s| ∧ |s| ≤ ε}) with hK
  have hKS : closedBall (0 : ℂ) 1 ×ˢ {s | ε / 2 ≤ |s| ∧ |s| ≤ ε} ⊆
      closedBall 0 1 ×ˢ Icc (-ε) ε := prod_mono_right fun s hs => abs_le.1 hs.2
  have hKcl : IsClosed K := by
    refine ((hScomp.of_isClosed_subset ?_ hKS).image_of_continuousOn
      (hec.mono (hKS.trans hSV))).isClosed
    exact isClosed_closedBall.prod ((isClosed_le continuous_const continuous_abs).inter
      (isClosed_le continuous_abs continuous_const))
  have hKout : ∀ p ∈ K, h p = 0 → σ * frameGradient F h p 0 < 0 := by
    rintro _ ⟨⟨w, s⟩, hq, rfl⟩ hp
    obtain ⟨c, hc, hFc⟩ := hslab w s (mem_closedBall_zero_iff.1 hq.1) hq.2.1 hq.2.2
    have hqs := (hVk _ (hSV (hKS hq))).1
    have hp' : σ * h (e (w, s)) = 0 := by rw [hp, mul_zero]
    rw [← frameGradient_const_mul (hh.mdifferentiableAt (by simp))]
    exact frameGradient_rim_neg he hqs ((he.eq_zero_iff _ hqs).1 hp') (hκd _) (hreg' _ hp') hc hFc
  obtain ⟨δ, hδ, hFr, hpin⟩ : ∃ δ > 0, IsFraming o F ∧ IsSidePinned h σ γ χ δ F := by
    obtain ⟨G, Θ, ⟨δ, hδ, P, -, rfl, -, hP⟩, -⟩ := hF
    exact ⟨δ, hδ, hP 0⟩
  obtain ⟨F₁, hFF₁, hK₁, -, hout₁⟩ := exists_outward hσ hFr hδ hpin hγ hh hreg hχ hO hZO hKcl hKout
  obtain ⟨δ₁, hδ₁, hFr₁, hpin₁⟩ : ∃ δ > 0, IsFraming o F₁ ∧ IsSidePinned h σ γ χ δ F₁ := by
    obtain ⟨δ, hδ, P, -, -, rfl, hP⟩ := hFF₁
    exact ⟨δ, hδ, hP 1⟩
  have hF₁ : HasLooseFan o h σ γ χ F₁ := by
    obtain ⟨G, Θ, hFG, hΘ⟩ := hF
    exact ⟨G, Θ, hFF₁.symm.trans hFG, hΘ⟩
  have hkS : ∀ p ∉ S, ∀ᶠ q in 𝓝 p, SignType.sign (k q) = SignType.sign (σ * h q) := fun p hp =>
    (hScl.isOpen_compl.eventually_mem hp).mono hsign
  have hkout : ∀ p ∉ O, k p = 0 → frameGradient F₁ k p 0 < 0 := fun p hp hkp => by
    by_cases hpS : p ∈ S
    · obtain ⟨⟨w, s⟩, hq, rfl⟩ := hpS
      have hqk := (hVk _ (hSV hq)).2
      have hw := mem_closedBall_zero_iff.1 hq.1
      have hs : |s| ≤ ε := abs_le.2 hq.2
      have hs' : ε / 2 ≤ |s| := by
        by_contra h1
        rw [hkp, capHeight_of_le hε (not_le.1 h1).le] at hqk
        nlinarith [norm_nonneg w]
      obtain ⟨c, hc, hFc⟩ := hslab w s hw hs' hs
      rw [← hK₁ _ (mem_image_of_mem e ⟨hq.1, hs', hs⟩)] at hFc
      have hqs := (hVk _ (hSV hq)).1
      have hed : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e (w, s) :=
        (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hqs)).mdifferentiableAt (by simp)
      rw [frameGradient_of_eventuallyEq hed (hkd _)
        ((hV.eventually_mem (hSV hq)).mono fun q hq => (hVk q hq).2) hFc,
        fderiv_sub_norm_sq ((contDiff_capHeight hε).differentiable (by simp) s)]
      exact mul_neg_of_pos_of_neg hc
        (deriv_capHeight_mul_sign_lt hε hs (sub_eq_zero.1 (hqk.symm.trans hkp)))
    · have hp0 : σ * h p = 0 := by
        rw [← sign_eq_zero_iff, ← hsign p hpS, hkp, sign_zero]
      obtain ⟨r, hr, h1⟩ := exists_pos_mul_frameGradient (hκd p) (hkd p) (hkS p hpS) hp0
        (hreg' p hp0) (hkreg p hkp)
      rw [h1, frameGradient_const_mul (hh.mdifferentiableAt (by simp))]
      exact mul_neg_of_pos_of_neg hr (hout₁ p hp ((mul_eq_zero.1 hp0).resolve_left hσ0))
  -- the first vector is carried by the isotopy
  have hneck : ∀ p, 0 ≤ σ * h p → k p < 0 → p ∈ S := fun p h1 h2 => by
    by_contra hpS
    rw [← sign_nonneg_iff, ← hsign p hpS, sign_nonneg_iff] at h1
    exact h1.not_gt h2
  obtain ⟨F₂, hF₁₂, hO₂, hv₂, hw₂⟩ := exists_moved_vector hσ hFr₁ hδ₁ hpin₁ hγ hh hreg hk hkreg hkh
    hO hZO hkout hΦ h0 hside (fun t p hp => hfixO p hp t) fun p hp hkp =>
      hcap p (closure_minimal (fun q hq => hneck q hq.1 hq.2) hScl hp) hkp
  -- the map of the handlebody
  obtain ⟨r, hr, hrV⟩ := hScomp.exists_cthickening_subset_open hV hSV
  set W : Set (ℂ × ℝ) := thickening r (closedBall 0 1 ×ˢ Icc (-ε) ε) ∩ {q | |q.2| < ε} with hW
  have hWV : W ⊆ V := fun q hq => hrV (thickening_subset_cthickening _ _ hq.1)
  set Ω : Set M := e '' W ∩ {p | k p < 0} with hΩ
  have hΩo : IsOpen Ω := (e.isOpen_image_of_subset_source (isOpen_thickening.inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)) fun q hq =>
      (hVk q (hWV hq)).1).inter (isOpen_lt hk.continuous continuous_const)
  have hneckΩ : ∀ p, 0 ≤ σ * h p → k p < 0 → p ∈ Ω := fun p h1 h2 => by
    obtain ⟨q, hq, rfl⟩ := hneck p h1 h2
    refine ⟨mem_image_of_mem e ⟨self_subset_thickening hr _ hq, ?_⟩, h2⟩
    refine lt_of_le_of_ne (abs_le.2 hq.2) fun h3 => ?_
    have h4 := (hVk q (hSV hq)).2
    rw [capHeight_of_ge hε h3.ge] at h4
    have h5 := mem_closedBall_zero_iff.1 hq.1
    nlinarith [norm_nonneg q.1]
  have hΩS : ∀ p ∈ closure Ω, k p = 0 → Φ 1 =ᶠ[𝓝 p] id := fun p hp hkp => by
    have hcl : IsCompact (cthickening r (closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) ∩ {q | |q.2| ≤ ε}) :=
      hScomp.cthickening.inter_right
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
    have hΩcl : Ω ⊆ e '' (cthickening r (closedBall (0 : ℂ) 1 ×ˢ Icc (-ε) ε) ∩ {q | |q.2| ≤ ε}) :=
      inter_subset_left.trans (image_mono fun q hq =>
        ⟨thickening_subset_cthickening _ _ hq.1, (show |q.2| < ε from hq.2).le⟩)
    obtain ⟨q, hq, rfl⟩ := closure_minimal hΩcl (hcl.image_of_continuousOn
      (hec.mono fun q hq => hrV hq.1)).isClosed hp
    exact hcap _ (hmem (hrV hq.1) hq.2 hkp.ge) hkp
  obtain ⟨T, hTΩ, hTk, hT⟩ := exists_eventuallyEq_id hk.continuous hΩo (fun p hp => hp.2) hΩS
  have hT1 : ∀ p, 0 ≤ σ * h p → k p < 0 → T p = p := fun p h1 h2 =>
    (hTΩ p (hneckΩ p h1 h2)).eq_of_nhds
  have hT2 : ∀ p, 0 ≤ k p → T p = Φ 1 p := fun p hp => (hTk p hp).eq_of_nhds
  have hkΦ : ∀ p, 0 ≤ k (Φ 1 p) ↔ 0 ≤ k p := fun p => by
    rw [← sign_nonneg_iff, hside, sign_nonneg_iff]
  have hhk : ∀ p, 0 ≤ k p → h p = 0 → k p = 0 := fun p hp hhp => by
    by_cases hpS : p ∈ S
    · obtain ⟨q, hq, rfl⟩ := hpS
      have h1 := (he.eq_zero_iff q (hVk q (hSV hq)).1).1 (by rw [hhp, mul_zero])
      have h2 := (hVk q (hSV hq)).2
      rw [h1] at h2
      have h3 := capHeight_le_one ε q.2
      linarith
    · rw [← sign_eq_zero_iff, hsign p hpS, hhp, mul_zero, sign_zero]
  have hkh0 : ∀ p ∉ S, k p = 0 → h p = 0 := fun p hpS hp => by
    have h1 := hsign p hpS
    rw [hp, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    exact (mul_eq_zero.1 h1).resolve_left hσ0
  have hfan : HasLooseFan o h σ (fun j z => T (γ j z)) χ F₂ := by
    refine hF₁.of_vector_map hσ hγ hχ hh hreg ?_ (T := T) (fun p hp => ?_) ?_ ?_ (fun p hp => ?_) hO
      hZO (fun p hp => ?_) hO₂ hout₁ fun p hp => ?_
    · obtain ⟨δ, hδ, P, -, -, rfl, hP⟩ := hF₁₂
      exact (hP 1).1
    · rcases lt_or_ge (k p) 0 with h1 | h1
      · have h2 := hTΩ p (hneckΩ p hp h1)
        exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq
          ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph p) h2.symm,
          (o.preservesAt_id p).congr_of_eventuallyEq h2.symm⟩
      · have h2 := hTk p h1
        exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq ((Φ 1).isLocalDiffeomorph p) h2.symm,
          (o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext h0) 1 p).congr_of_eventuallyEq
            h2.symm⟩
    · intro p hp p' hp' hpp
      rcases lt_or_ge (k p) 0 with h1 | h1 <;> rcases lt_or_ge (k p') 0 with h2 | h2
      · rwa [hT1 p hp h1, hT1 p' hp' h2] at hpp
      · rw [hT1 p hp h1, hT2 p' h2] at hpp
        exact absurd ((hkΦ p').2 h2) (hpp ▸ h1.not_ge)
      · rw [hT2 p h1, hT1 p' hp' h2] at hpp
        exact absurd ((hkΦ p).2 h1) (hpp ▸ h2.not_ge)
      · rw [hT2 p h1, hT2 p' h2] at hpp
        exact (Φ 1).injective hpp
    · refine Subset.antisymm ?_ fun p hp => ?_
      · rintro _ ⟨p, hp, rfl⟩
        rcases lt_or_ge (k p) 0 with h1 | h1
        · rwa [hT1 p hp h1]
        · rw [hT2 p h1]
          exact hkh _ ((hkΦ p).2 h1)
      · rcases lt_or_ge (k p) 0 with h1 | h1
        · exact ⟨p, hp, hT1 p hp h1⟩
        · have h2 : 0 ≤ k ((Φ 1).symm p) := (hkΦ _).1 (by rwa [(Φ 1).apply_symm_apply])
          exact ⟨(Φ 1).symm p, hkh _ h2, (hT2 _ h2).trans ((Φ 1).apply_symm_apply p)⟩
    · rcases lt_or_ge (k p) 0 with h1 | h1
      · rw [hT1 p hp h1]
      · rw [hT2 p h1]
        by_cases h2 : Φ 1 p = p
        · rw [h2]
        have h3 : ∀ q, k q = 0 → q ∈ S → Φ 1 q = q := fun q h3 h4 => (hcap q h4 h3).self_of_nhds
        have h4 : k (Φ 1 p) = 0 ↔ k p = 0 := by
          rw [← sign_eq_zero_iff, hside, sign_eq_zero_iff]
        refine ⟨fun h5 => ?_, fun h5 => ?_⟩
        · have h6 := h4.1 (hhk _ ((hkΦ p).2 h1) h5)
          exact hkh0 p (fun h7 => h2 (h3 p h6 h7)) h6
        · have h6 := h4.2 (hhk _ h1 h5)
          exact hkh0 _ (fun h7 => h2 ((Φ 1).injective (h3 _ h6 h7))) h6
    · exact (hT p).elim id fun h1 => h1.trans (hfixO p hp 1)
    · rcases lt_or_ge (k p) 0 with h1 | h1
      · obtain ⟨c, hc, h2⟩ := hw₂ p hp h1
        refine exists_pos_smul_congr (hTΩ p (hneckΩ p hp h1)) ⟨c, hc, ?_⟩
        rw [mfderiv_id]
        exact h2
      · exact exists_pos_smul_congr (hTk p h1) (hv₂ p h1)
  -- the circles are on the surface
  have hγ0 : ∀ j z, h (γ j z) = 0 := by
    obtain ⟨G, Θ, -, hΘ⟩ := hF
    exact eq_zero_of_isFan hσ0 hΘ
  have hTγ : ∀ j z, T (γ j z) = if k (γ j z) < 0 then γ j z else Φ 1 (γ j z) := fun j z => by
    split_ifs with h1
    · exact hT1 _ (by rw [hγ0, mul_zero]) h1
    · exact hT2 _ (not_lt.1 h1)
  simp only [← hTγ]
  obtain ⟨δ', hδ', hδO⟩ := exists_pos_forall_mem_of_sideZeros hO hZO hγ
  obtain ⟨G, Θ, hG, hΘ⟩ := hfan
  exact ⟨G, Θ, ((hFF₁.trans hF₁₂).congr hδ' fun j τ hτ =>
    (hT _).elim id fun h1 => h1.trans (hfixO _ (hδO j τ hτ) 1)).trans hG, hΘ⟩

end FurtherProofs.KuperbergFramed

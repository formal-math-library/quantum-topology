/-
Maps of the model that embed its spine.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Param
import Canon.Lemmas.Knot.RectSurface.SpineIsotopy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Embeddings of the spine of the model

A map of `ℂ × ℂ` to `ℝ³` *embeds the spine* of the model if it is injective on the spine and its
restriction to the curve is immersive along the spine, read in the parameters of the circles.
Two such maps are *spine isotopic* if they send the level curves near the spine to isotopic knots.

* `Knot.SpineModel.spineIsotopic_of_family`: a smooth family of embeddings of the spine.
* `Knot.SpineModel.eventually_isSpineEmbedding`: being an embedding of the spine is an open
  condition, for families continuous with their first derivative.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k j : ℕ}

/-- The map `f` embeds the spine and immerses the curve along it. -/
structure IsSpineEmbedding (g : ℕ) (a : ℕ → ℝ) (f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  inj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ θ φ : ℝ,
    f (loop g a k θ) = f (loop g a j φ) → loop g a k θ = loop g a j φ
  immersive : ∀ k < 2 * g, ∀ θ : ℝ, Injective (fderiv ℝ (f ∘ loop g a k) θ)

/-- The knots that `f` and `f'` make of the level curves near the spine are isotopic. -/
def SpineIsotopic (g : ℕ) (a : ℕ → ℝ) (f f' : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ u₀ > 0, ∀ u ∈ Ioc 0 u₀, ∃ K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    (∀ θ, K₀ 0 θ = f (level g a u θ)) ∧ (∀ θ, K₁ 0 θ = f' (level g a u θ)) ∧ K₀.IsotopicB K₁

theorem link_eq_of_forall {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∀ θ, K 0 θ = K' 0 θ) : K = K' := by
  obtain ⟨f, _, _, _, _⟩ := K
  obtain ⟨f', _, _, _, _⟩ := K'
  have : f = f' := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact funext h
  subst this
  rfl

theorem SpineIsotopic.trans {f f' f'' : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : SpineIsotopic g a f f') (h' : SpineIsotopic g a f' f'') : SpineIsotopic g a f f'' := by
  obtain ⟨u₀, hu₀, h⟩ := h
  obtain ⟨u₁, hu₁, h'⟩ := h'
  refine ⟨min u₀ u₁, lt_min hu₀ hu₁, fun u hu => ?_⟩
  obtain ⟨K₀, K₁, h0, h1, e⟩ := h u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  obtain ⟨K₁', K₂, h1', h2, e'⟩ := h' u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩
  obtain rfl : K₁' = K₁ := link_eq_of_forall fun θ => (h1' θ).trans (h1 θ).symm
  exact ⟨K₀, K₂, h0, h2, e.trans e'⟩

theorem fderiv_real_loop (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) (c : ℂ) :
    fderiv ℝ (loop g a k) θ c = c • deriv (loop g a k) θ :=
  (((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    |>.restrictScalars ℝ).fderiv ▸ rfl

theorem fderiv_comp_loop (hr : IsRoots g a) (hk : k < 2 * g) {θ : ℝ}
    {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f (loop g a k θ)) (c : ℂ) :
    fderiv ℝ (f ∘ loop g a k) θ c =
      fderiv ℝ f (loop g a k θ) (c • deriv (loop g a k) θ) := by
  have hd : DifferentiableAt ℝ (loop g a k) θ :=
    ((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt (by simp)).restrictScalars ℝ
  rw [fderiv_comp _ hf hd, ContinuousLinearMap.comp_apply, fderiv_real_loop hr hk]

theorem IsSpineEmbedding.injOn (hr : IsRoots g a) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpineEmbedding g a f) : InjOn f (spine g a) := by
  intro q hq q' hq' he
  obtain ⟨k, hk, θ, rfl⟩ := exists_loop_eq hr hq
  obtain ⟨j, hj, φ, rfl⟩ := exists_loop_eq hr hq'
  exact h.inj k hk j hj θ φ he

theorem IsSpineEmbedding.eq_zero (hr : IsRoots g a) {f : ℂ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSpineEmbedding g a f) {q : ℂ × ℂ} (hq : q ∈ spine g a) (hf : DifferentiableAt ℝ f q)
    {v : ℂ × ℂ} (hv : fderiv ℝ f q v = 0) (hv' : fderiv ℝ (equation g a) q v = 0) : v = 0 := by
  obtain ⟨k, hk, θ, rfl⟩ := exists_loop_eq hr hq
  obtain ⟨c, rfl⟩ := exists_smul_deriv_loop hr hk (ofReal_mem_loopDomain hr hk θ) hv'
  rw [← fderiv_comp_loop hr hk hf] at hv
  rw [h.immersive k hk θ (hv.trans (map_zero _).symm), zero_smul]

/-- A smooth family of embeddings of the spine gives a spine isotopy. -/
theorem spineIsotopic_of_family (hr : IsRoots g a)
    {f : ℝ → ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (hsO : spine g a ⊆ O) (hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ O))
    (hemb : ∀ t ∈ Icc (0 : ℝ) 1, IsSpineEmbedding g a (f t)) :
    SpineIsotopic g a (f 0) (f 1) := by
  refine exists_isotopic_near_spine (G := equation g a) (Γ := spine g a) (isCompact_spine hr) hO
    hsO (contDiff_equation g a).contDiffOn hfs (fun t ht => (hemb t ht).injOn hr)
    (fun t ht q hq v hv hv' => (hemb t ht).eq_zero hr hq ?_ hv hv')
    (fun u hu => contDiff_level hu) (fun u hu θ => level_mem_curve hr hu θ)
    (fun u _ => periodic_level g a u) (fun u hu s θ => level_eq_level hu)
    (fun u hu θ => deriv_level_ne_zero hu θ) fun U hU => exists_level_mem hr hU
  have h := hfs.contDiffAt ((isOpen_univ.prod hO).mem_nhds (mk_mem_prod (mem_univ t) (hsO hq)))
  exact (h.comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-- At the common root the velocities of two neighbouring circles differ by an imaginary factor. -/
theorem exists_deriv_loop_succ (hr : IsRoots g a) (hk : k + 1 < 2 * g) :
    ∃ μ : ℝ, μ ≠ 0 ∧
      deriv (loop g a (k + 1)) 0 = ((μ : ℂ) * I) • deriv (loop g a k) (π : ℝ) := by
  have hk' : k < 2 * g := by omega
  have hx : loopX a k (π : ℝ) = a (k + 1) := by
    rw [loopX_ofReal, Real.cos_pi]
    simp only [mid, rad]
    push_cast
    ring
  have hx' : loopX a (k + 1) (0 : ℂ) = a (k + 1) := by
    simp only [loopX, Complex.cos_zero, mid, rad]
    push_cast
    ring
  have hπ := ofReal_mem_loopDomain hr hk' π
  have h0 : (0 : ℂ) ∈ loopDomain g a (k + 1) := by
    simpa using ofReal_mem_loopDomain hr hk 0
  have hsh : ∀ l, l < 2 * g → l = k ∨ l = k + 1 → ∃ s : ℝ, s ≠ 0 ∧
      sheet g a l (a (k + 1)) = I ^ l * s := by
    intro l hl hlk
    refine ⟨∏ i ∈ others g l, Real.sqrt (if i < l then a (k + 1) - a i else a i - a (k + 1)),
      Finset.prod_ne_zero_iff.2 fun i hi => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_others.1 hi
      refine (Real.sqrt_pos.2 ?_).ne'
      split_ifs with h <;> rw [sub_pos] <;> exact hr.lt (by omega) (by omega)
    · rw [sheet, ofReal_prod]
      refine congrArg _ (Finset.prod_congr rfl fun i hi => ?_)
      have hpos : 0 < (if i < l then a (k + 1) - a i else a i - a (k + 1)) := by
        obtain ⟨h1, h2⟩ := mem_others.1 hi
        split_ifs with h <;> rw [sub_pos] <;> exact hr.lt (by omega) (by omega)
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos, sqrtC, ofReal_exp, ofReal_mul,
        ofReal_log hpos.le]
      congr 1
      split_ifs <;> push_cast <;> ring
  obtain ⟨s, hs, hs'⟩ := hsh k hk' (Or.inl rfl)
  obtain ⟨s', hs'0, hs''⟩ := hsh (k + 1) hk (Or.inr rfl)
  have hrk := rad_pos hr hk'
  have hrk1 := rad_pos hr hk
  refine ⟨-(rad a (k + 1) * s') / (rad a k * s),
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero hrk1.ne' hs'0)) (mul_ne_zero hrk.ne' hs),
    Prod.ext ?_ ?_⟩
  · rw [Prod.smul_fst, deriv_fst_loop h0, deriv_fst_loop hπ, Complex.sin_zero, ← ofReal_sin,
      Real.sin_pi]
    simp
  · rw [Prod.smul_snd, deriv_snd_loop_of_sin_eq_zero h0 Complex.sin_zero,
      deriv_snd_loop_of_sin_eq_zero hπ (by rw [← ofReal_sin, Real.sin_pi]; simp), hx, hx', hs',
      hs'', Complex.cos_zero, ← ofReal_cos, Real.cos_pi, smul_eq_mul, pow_succ]
    have h1 : (rad a k : ℂ) ≠ 0 := ofReal_ne_zero.2 hrk.ne'
    have h2 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
    push_cast
    field_simp

/-- A family continuous with its derivative is uniformly injective near a point at which the
derivative is injective. -/
theorem eventually_eq_of_continuousAt_fderiv {P X Y : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : P → X → Y} {p₀ : P} {x₀ : X}
    (hd : ∀ᶠ z : P × X in 𝓝 (p₀, x₀), DifferentiableAt ℝ (F z.1) z.2)
    (hc : ContinuousAt (fun z : P × X => fderiv ℝ (F z.1) z.2) (p₀, x₀))
    (hinj : Injective (fderiv ℝ (F p₀) x₀)) :
    ∀ᶠ z : P × X × X in 𝓝 (p₀, x₀, x₀), F z.1 z.2.1 = F z.1 z.2.2 → z.2.1 = z.2.2 := by
  set A := fderiv ℝ (F p₀) x₀
  obtain ⟨m, hm, hA⟩ := A.injective_iff_antilipschitz.1 hinj
  have h1 : ∀ᶠ z : P × X in 𝓝 (p₀, x₀), DifferentiableAt ℝ (F z.1) z.2 ∧
      ‖fderiv ℝ (F z.1) z.2 - A‖ ≤ (2 * (m : ℝ))⁻¹ :=
    hd.and (((hc.sub continuousAt_const).norm.tendsto).eventually (eventually_le_nhds (by
      show ‖A - A‖ < _
      simp only [sub_self, norm_zero]
      have : (0 : ℝ) < m := hm
      positivity)))
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  filter_upwards [prod_mem_nhds hS (prod_mem_nhds (Metric.ball_mem_nhds x₀ hr)
    (Metric.ball_mem_nhds x₀ hr))] with z hz he
  obtain ⟨hp, hx, hx'⟩ := hz
  have h2 := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le' (f := F z.1) (φ := A)
    (C := (2 * (m : ℝ))⁻¹) (fun y hy => (hST (mk_mem_prod hp (hrT hy))).1)
    (fun y hy => (hST (mk_mem_prod hp (hrT hy))).2) hx' hx
  rw [he, sub_self, zero_sub, norm_neg] at h2
  have h3 : ‖z.2.1 - z.2.2‖ ≤ m * ‖A (z.2.1 - z.2.2)‖ := by
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm]
    exact hA.le_mul_dist z.2.1 z.2.2
  have hm' : (0 : ℝ) < m := hm
  by_contra hne
  have h4 : 0 < ‖z.2.1 - z.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h5 : (m : ℝ) * ((2 * (m : ℝ))⁻¹ * ‖z.2.1 - z.2.2‖) = ‖z.2.1 - z.2.2‖ / 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 hm'.le]

/-- Embedding the spine is an open condition on families continuous with their derivative. -/
theorem eventually_isSpineEmbedding {P : Type*} [TopologicalSpace P] (hr : IsRoots g a)
    {F : P → ℂ × ℂ → EuclideanSpace ℝ (Fin 3)} {p₀ : P}
    (hc : ∀ q ∈ spine g a, ContinuousAt (uncurry F) (p₀, q))
    (hd : ∀ q ∈ spine g a, ∀ᶠ z : P × (ℂ × ℂ) in 𝓝 (p₀, q), DifferentiableAt ℝ (F z.1) z.2)
    (hdc : ∀ q ∈ spine g a,
      ContinuousAt (fun z : P × (ℂ × ℂ) => fderiv ℝ (F z.1) z.2) (p₀, q))
    (h0 : IsSpineEmbedding g a (F p₀)) : ∀ᶠ p in 𝓝 p₀, IsSpineEmbedding g a (F p) := by
  classical
  -- the derivatives in the parameters of the circles
  let D : ℕ → P → ℝ → (ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun k p θ =>
    (fderiv ℝ (F p) (loop g a k θ)).comp (fderiv ℝ (loop g a k) θ)
  have hloop : ∀ k < 2 * g, ∀ θ : ℝ, ContinuousAt (fun x : ℝ => loop g a k x) θ := fun k hk θ =>
    (contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).continuousAt.comp
      continuous_ofReal.continuousAt
  have hmap : ∀ k < 2 * g, ∀ θ : ℝ, Tendsto (fun z : P × ℝ => (z.1, loop g a k z.2))
      (𝓝 (p₀, θ)) (𝓝 (p₀, loop g a k θ)) := fun k hk θ =>
    (continuousAt_fst (p := (p₀, θ))).prodMk
      ((hloop k hk θ).comp_of_eq (continuousAt_snd (p := (p₀, θ))) rfl)
  have hDc : ∀ k < 2 * g, ∀ θ : ℝ, ContinuousAt (fun z : P × ℝ => D k z.1 z.2) (p₀, θ) := by
    intro k hk θ
    have h1 : ContDiffOn ℝ 1 (loop g a k) (loopDomain g a k) := fun ζ hζ =>
      (((contDiffAt_loop hζ).restrict_scalars ℝ).of_le (by simp)).contDiffWithinAt
    have h2 : ContinuousAt (fun x : ℝ => fderiv ℝ (loop g a k) (x : ℂ)) θ :=
      ((h1.continuousOn_fderiv_of_isOpen (isOpen_loopDomain g a k) le_rfl).continuousAt
        ((isOpen_loopDomain g a k).mem_nhds (ofReal_mem_loopDomain hr hk θ))).comp
        continuous_ofReal.continuousAt
    exact ((hdc _ (loop_mem_spine hr hk θ)).comp_of_eq (hmap k hk θ) rfl).clm_comp
      (h2.comp_of_eq continuousAt_snd rfl)
  have hDd : ∀ k < 2 * g, ∀ θ : ℝ, ∀ᶠ z : P × ℝ in 𝓝 (p₀, θ),
      DifferentiableAt ℝ (F z.1) (loop g a k z.2) := fun k hk θ =>
    (hmap k hk θ).eventually (hd _ (loop_mem_spine hr hk θ))
  have hDeq : ∀ k < 2 * g, ∀ p, ∀ θ : ℝ, DifferentiableAt ℝ (F p) (loop g a k θ) →
      fderiv ℝ (F p ∘ loop g a k) θ = D k p θ := fun k hk p θ h =>
    fderiv_comp _ h
      (((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt (by simp)).restrictScalars
        ℝ)
  have hD0 : ∀ k < 2 * g, ∀ θ : ℝ, Injective (D k p₀ θ) := fun k hk θ => by
    rw [← hDeq k hk p₀ θ (hDd k hk θ).self_of_nhds]
    exact h0.immersive k hk θ
  have hreal : ∀ k < 2 * g, ∀ p, ∀ θ : ℝ, DifferentiableAt ℝ (F p) (loop g a k θ) →
      HasFDerivAt (fun x : ℝ => F p (loop g a k x)) ((D k p θ).comp ofRealCLM) θ := by
    intro k hk p θ h
    have h1 : HasFDerivAt (F p ∘ loop g a k) (D k p θ) (θ : ℂ) := by
      rw [← hDeq k hk p θ h]
      exact (h.comp _ (((contDiffAt_loop (ofReal_mem_loopDomain hr hk θ)).differentiableAt
        (by simp)).restrictScalars ℝ)).hasFDerivAt
    exact h1.comp θ ofRealCLM.hasFDerivAt
  have hper : ∀ k, Periodic (fun x : ℝ => loop g a k x) (2 * π) := fun k x => by
    push_cast
    exact loop_add_two_pi g a k x
  have hsub : ∀ k (x : ℝ) (m : ℤ), loop g a k ((x - m * (2 * π) : ℝ) : ℂ) = loop g a k x :=
    fun k x m => (hper k).sub_int_mul_eq m
  -- the immersion
  have himm : ∀ k < 2 * g, ∀ᶠ p in 𝓝 p₀, ∀ θ : ℝ, Injective (fderiv ℝ (F p ∘ loop g a k) θ) := by
    intro k hk
    have h1 : ∀ᶠ p in 𝓝 p₀, ∀ θ ∈ Icc 0 (2 * π), Injective (fderiv ℝ (F p ∘ loop g a k) θ) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
      filter_upwards [(hDc k hk θ).eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds (hD0 k hk θ)), hDd k hk θ] with z hz hzd
      rw [hDeq k hk z.1 z.2 hzd]
      exact hz
    filter_upwards [h1] with p hp θ
    have hp' : Periodic (fun x : ℝ => fderiv ℝ (F p ∘ loop g a k) x) (2 * π) := fun x => by
      show fderiv ℝ (F p ∘ loop g a k) ((x + 2 * π : ℝ) : ℂ) = fderiv ℝ (F p ∘ loop g a k) (x : ℂ)
      push_cast
      rw [← fderiv_comp_add_right]
      congr 1
      exact funext fun ζ => congrArg (F p) (loop_add_two_pi g a k ζ)
    obtain ⟨x, hx, hxθ⟩ := hp'.exists_mem_Ico₀ Real.two_pi_pos θ
    rw [show fderiv ℝ (F p ∘ loop g a k) (θ : ℂ) = fderiv ℝ (F p ∘ loop g a k) (x : ℂ) from hxθ]
    exact hp x (Ico_subset_Icc_self hx)
  -- injectivity near a pair of parameters
  have hloc : ∀ k < 2 * g, ∀ j < 2 * g, k ≤ j → ∀ θ φ : ℝ, ∀ᶠ z : P × ℝ × ℝ in 𝓝 (p₀, θ, φ),
      F z.1 (loop g a k z.2.1) = F z.1 (loop g a j z.2.2) →
        loop g a k z.2.1 = loop g a j z.2.2 := by
    intro k hk j hj hkj θ φ
    by_cases hne : loop g a k θ = loop g a j φ
    swap
    · have hval : ∀ i < 2 * g, ∀ x : ℝ,
          ContinuousAt (fun z : P × ℝ => F z.1 (loop g a i z.2)) (p₀, x) := fun i hi x =>
        (hc _ (loop_mem_spine hr hi x)).comp_of_eq (hmap i hi x) rfl
      have hkc : ContinuousAt (fun z : P × ℝ × ℝ => F z.1 (loop g a k z.2.1)) (p₀, θ, φ) :=
        (hval k hk θ).comp_of_eq
          (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)) rfl
      have hjc : ContinuousAt (fun z : P × ℝ × ℝ => F z.1 (loop g a j z.2.2)) (p₀, θ, φ) :=
        (hval j hj φ).comp_of_eq
          (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)) rfl
      filter_upwards [(hkc.sub hjc).eventually_ne
        (sub_ne_zero.2 fun h => hne (h0.inj k hk j hj θ φ h))] with z hz h
      exact absurd (sub_eq_zero.2 h) hz
    rcases hkj.lt_or_eq with hlt | rfl
    · obtain ⟨rfl, -, ⟨m, hm⟩, ⟨m', hm'⟩⟩ := loop_eq_loop_of_lt hr hlt hj hne
      set Ψ : P → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p x =>
        F p (loop g a k x.1) + F p (loop g a (k + 1) x.2)
      set DΨ : P × ℝ × ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun z =>
        ((D k z.1 z.2.1).comp ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((D (k + 1) z.1 z.2.2).comp ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hΨ : ∀ᶠ z : P × ℝ × ℝ in 𝓝 (p₀, (π, 0)), HasFDerivAt (Ψ z.1) (DΨ z) z.2 := by
        have t1 : Tendsto (fun z : P × ℝ × ℝ => (z.1, z.2.1)) (𝓝 (p₀, (π, 0))) (𝓝 (p₀, π)) :=
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
        have t2 : Tendsto (fun z : P × ℝ × ℝ => (z.1, z.2.2)) (𝓝 (p₀, (π, 0))) (𝓝 (p₀, 0)) :=
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
        filter_upwards [t1.eventually (hDd k hk π), t2.eventually (hDd (k + 1) hj 0)]
          with z h1 h2
        exact ((hreal k hk z.1 _ h1).comp z.2 hasFDerivAt_fst).add
          ((hreal (k + 1) hj z.1 _ h2).comp z.2 hasFDerivAt_snd)
      have hΨc : ContinuousAt DΨ (p₀, (π, 0)) := by
        refine ((ContinuousAt.clm_comp (ContinuousAt.clm_comp ?_ continuousAt_const)
          continuousAt_const)).add
          (ContinuousAt.clm_comp (ContinuousAt.clm_comp ?_ continuousAt_const) continuousAt_const)
        · exact (hDc k hk π).comp_of_eq
            (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)) rfl
        · exact (hDc (k + 1) hj 0).comp_of_eq
            (continuousAt_fst.prodMk (continuousAt_snd.comp continuousAt_snd)) rfl
      have hΨinj : Injective (DΨ (p₀, (π, 0))) := by
        obtain ⟨μ, hμ, hμd⟩ := exists_deriv_loop_succ hr hj
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have e : ∀ c : ℂ, D (k + 1) p₀ 0 c = D k p₀ π (c * (μ * I)) := fun c => by
          have hπ : loop g a k (π : ℝ) = loop g a (k + 1) (0 : ℝ) := by
            rw [← hsub k θ m, ← hsub (k + 1) φ m'] at hne
            simpa [hm, hm'] using hne
          simp only [D, ContinuousLinearMap.comp_apply]
          rw [fderiv_real_loop hr hj, fderiv_real_loop hr hk, ← hπ, Complex.ofReal_zero, hμd,
            smul_smul]
        have h1 : D k p₀ π ((v.1 : ℂ) + v.2 * (μ * I)) = 0 := by
          rw [map_add, ← e]
          exact hv
        have h2 := (injective_iff_map_eq_zero _).1 (hD0 k hk π) _ h1
        have h3 := congrArg Complex.re h2
        have h4 := congrArg Complex.im h2
        simp [hμ] at h3 h4
        exact Prod.ext h3 h4
      have key := eventually_eq_of_continuousAt_fderiv (F := Ψ)
        (hΨ.mono fun z hz => hz.differentiableAt)
        (hΨc.congr (hΨ.mono fun z hz => hz.fderiv.symm))
        (by rw [hΨ.self_of_nhds.fderiv]; exact hΨinj)
      have t : Tendsto (fun z : P × ℝ × ℝ =>
          (z.1, ((z.2.1 - m * (2 * π), (0 : ℝ)), ((π : ℝ), z.2.2 - m' * (2 * π)))))
          (𝓝 (p₀, θ, φ)) (𝓝 (p₀, ((π, 0), (π, 0)))) := by
        refine Continuous.tendsto' (by fun_prop) _ _ ?_
        simp [hm, hm']
      filter_upwards [t.eventually key] with z hz he
      have hπ : loop g a k (π : ℝ) = loop g a (k + 1) (0 : ℝ) := by
        rw [← hsub k θ m, ← hsub (k + 1) φ m'] at hne
        simpa [hm, hm'] using hne
      have h5 := hz (by
        show F z.1 (loop g a k _) + F z.1 (loop g a (k + 1) _) =
          F z.1 (loop g a k _) + F z.1 (loop g a (k + 1) _)
        rw [hsub, hsub, he, ← hπ, add_comm])
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h5
      simp only at e1 e2
      rw [← hsub k z.2.1 m, ← hsub (k + 1) z.2.2 m', e1, ← e2]
      exact hπ
    · obtain ⟨m, hm⟩ := loop_eq_loop_self hr hk hne
      have hk1 : ∀ᶠ z : P × ℝ in 𝓝 (p₀, φ),
          HasFDerivAt (fun x : ℝ => F z.1 (loop g a k x)) ((D k z.1 z.2).comp ofRealCLM) z.2 :=
        (hDd k hk φ).mono fun z hz => hreal k hk z.1 z.2 hz
      have key := eventually_eq_of_continuousAt_fderiv
        (F := fun p (x : ℝ) => F p (loop g a k x))
        (hk1.mono fun z hz => hz.differentiableAt)
        (((hDc k hk φ).clm_comp continuousAt_const).congr (hk1.mono fun z hz => hz.fderiv.symm))
        (by
          rw [hk1.self_of_nhds.fderiv]
          exact (hD0 k hk φ).comp ofReal_injective)
      have t : Tendsto (fun z : P × ℝ × ℝ => (z.1, z.2.1 - m * (2 * π), z.2.2))
          (𝓝 (p₀, θ, φ)) (𝓝 (p₀, φ, φ)) := by
        refine Continuous.tendsto' (by fun_prop) _ _ ?_
        simp [hm]
      filter_upwards [t.eventually key] with z hz he
      rw [← hsub k z.2.1 m] at he ⊢
      exact congrArg (fun x : ℝ => loop g a k x) (hz he)
  have hinj : ∀ k < 2 * g, ∀ j < 2 * g, ∀ᶠ p in 𝓝 p₀, ∀ θ φ : ℝ,
      F p (loop g a k θ) = F p (loop g a j φ) → loop g a k θ = loop g a j φ := by
    intro k hk j hj
    have h1 : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π),
        F p (loop g a k x.1) = F p (loop g a j x.2) → loop g a k x.1 = loop g a j x.2 := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun x _ => ?_
      rcases le_total k j with h | h
      · exact hloc k hk j hj h x.1 x.2
      · have t : Tendsto (fun z : P × ℝ × ℝ => (z.1, z.2.2, z.2.1)) (𝓝 (p₀, x))
            (𝓝 (p₀, x.2, x.1)) := Continuous.tendsto' (by fun_prop) _ _ rfl
        filter_upwards [t.eventually (hloc j hj k hk h x.2 x.1)] with z hz he
        exact (hz he.symm).symm
    filter_upwards [h1] with p hp θ φ
    obtain ⟨θ', hθ, eθ⟩ := (hper k).exists_mem_Ico₀ Real.two_pi_pos θ
    obtain ⟨φ', hφ, eφ⟩ := (hper j).exists_mem_Ico₀ Real.two_pi_pos φ
    rw [show loop g a k θ = loop g a k θ' from eθ, show loop g a j φ = loop g a j φ' from eφ]
    exact hp (θ', φ') ⟨Ico_subset_Icc_self hθ, Ico_subset_Icc_self hφ⟩
  filter_upwards [(Finset.range (2 * g)).eventually_all.2 fun k hk => himm k (Finset.mem_range.1 hk),
    (Finset.range (2 * g)).eventually_all.2 fun k hk => (Finset.range (2 * g)).eventually_all.2
      fun j hj => hinj k (Finset.mem_range.1 hk) j (Finset.mem_range.1 hj)] with p h1 h2
  exact ⟨fun k hk j hj => h2 k (Finset.mem_range.2 hk) j (Finset.mem_range.2 hj),
    fun k hk => h1 k (Finset.mem_range.2 hk)⟩

end Knot.SpineModel

end

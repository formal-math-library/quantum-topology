/-
Simple folds of functions, and the elimination of variables.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldFamily
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Folds and elimination of variables

## Main results

* `KnotContact.isFoldPoint_iff`: simple folds, read from a multiple of the gradient.
* `KnotContact.isFoldPoint_graph_iff`: folds and elimination of variables.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The derivative in the second variable. -/
theorem fderiv_zero_prod {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × E' → G}
    {x : E} {y : E'} (hf : DifferentiableAt ℝ f (x, y)) (w : E') :
    fderiv ℝ f (x, y) (0, w) = fderiv ℝ (fun y => f (x, y)) y w :=
  (DFunLike.congr_fun (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv w).symm

private theorem contDiffAt_deriv {k : ℝ → ℝ} {c : ℝ} (hk : ContDiffAt ℝ 2 k c) :
    ContDiffAt ℝ 1 (deriv k) c :=
  (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The second derivative of a product at a double zero of one of the factors. -/
theorem deriv_deriv_mul {m k : ℝ → ℝ} {c : ℝ} (hm : ContDiffAt ℝ 2 m c) (hk : ContDiffAt ℝ 2 k c)
    (h0 : k c = 0) (h1 : deriv k c = 0) :
    deriv (deriv fun c => m c * k c) c = m c * deriv (deriv k) c := by
  have h : deriv (fun c => m c * k c) =ᶠ[𝓝 c] fun c => deriv m c * k c + m c * deriv k c := by
    filter_upwards [hm.eventually (by simp), hk.eventually (by simp)] with s h₁ h₂
    exact deriv_fun_mul (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have h₁ := (((contDiffAt_deriv hm).differentiableAt (by simp)).hasDerivAt.mul
    (hk.differentiableAt (by simp)).hasDerivAt).add
      ((hm.differentiableAt (by simp)).hasDerivAt.mul
        ((contDiffAt_deriv hk).differentiableAt (by simp)).hasDerivAt)
  refine (h.deriv_eq.trans h₁.deriv).trans ?_
  rw [h0, h1]
  ring

/-- At a critical point the second derivative along a curve depends on the velocity only. -/
theorem deriv_deriv_comp {k : E → ℝ} {γ : ℝ → E} {c : ℝ} (hk : ContDiffAt ℝ 2 k (γ c))
    (hγ : ContDiffAt ℝ 2 γ c) (h0 : fderiv ℝ k (γ c) = 0) :
    deriv (deriv fun c => k (γ c)) c = fderiv ℝ (fderiv ℝ k) (γ c) (deriv γ c) (deriv γ c) := by
  have h : deriv (fun c => k (γ c)) =ᶠ[𝓝 c] fun c => fderiv ℝ k (γ c) (deriv γ c) := by
    filter_upwards [hγ.eventually (by simp), hγ.continuousAt.eventually (hk.eventually (by simp))]
      with s h₁ h₂
    exact ((h₂.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (h₁.differentiableAt (by simp)).hasDerivAt).deriv
  have h₁ : ContDiffAt ℝ 1 (deriv γ) c :=
    (hγ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h₂ := (((hk.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt c
      (hγ.differentiableAt (by simp)).hasDerivAt).clm_apply
        (h₁.differentiableAt (by simp)).hasDerivAt
  refine (h.deriv_eq.trans h₂.deriv).trans ?_
  simp [h0]

/-- Simple folds depend on the values near the point only. -/
theorem IsFoldPoint.congr {f g : ℝ → E → ℝ} {t : ℝ} {x : E} (h : IsFoldPoint f t x)
    (hfg : ∀ᶠ y in 𝓝 (t, x), f y.1 y.2 = g y.1 y.2) : IsFoldPoint g t x := by
  obtain ⟨h0, v, h1, h2, h3⟩ := h
  have h4 : ∀ᶠ s in 𝓝 t, f s =ᶠ[𝓝 x] g s := hfg.curry_nhds
  have h5 := h4.self_of_nhds
  refine ⟨by rwa [← h5.fderiv_eq], v, fun w => by rw [← h5.fderiv.fderiv_eq, h1], ?_, ?_⟩
  · have h6 : Tendsto (fun c : ℝ => x + c • v) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h7 : (fun c : ℝ => f t (x + c • v)) =ᶠ[𝓝 0] fun c => g t (x + c • v) := h6.eventually h5
    rwa [← h7.iteratedDeriv_eq 3]
  · have h6 : (fun s => fderiv ℝ (f s) x v) =ᶠ[𝓝 t] fun s => fderiv ℝ (g s) x v :=
      h4.mono fun s hs => DFunLike.congr_fun hs.fderiv_eq v
    rwa [← h6.deriv_eq]

/-- Simple folds in other linear coordinates. -/
theorem isFoldPoint_comp_iff (L : E ≃L[ℝ] E') {f : ℝ → E' → ℝ} {t : ℝ} {x : E} :
    IsFoldPoint (fun t x => f t (L x)) t x ↔ IsFoldPoint f t (L x) := by
  let Φ : (E' →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) := L.symm.arrowCongr (.refl ℝ ℝ)
  have h1 : ∀ t x, fderiv ℝ (fun x => f t (L x)) x = Φ (fderiv ℝ (f t) (L x)) := fun t x =>
    L.comp_right_fderiv
  have h2 : fderiv ℝ (fderiv ℝ fun x => f t (L x)) x =
      (Φ : (E' →L[ℝ] ℝ) →L[ℝ] _).comp
        ((fderiv ℝ (fderiv ℝ (f t)) (L x)).comp (L : E →L[ℝ] E')) := by
    rw [show (fderiv ℝ fun x => f t (L x)) = fun x => Φ (fderiv ℝ (f t) (L x)) from funext (h1 t)]
    exact Φ.comp_fderiv.trans (congrArg _ L.comp_right_fderiv)
  have h3 : ∀ v, (∀ w, fderiv ℝ (fderiv ℝ fun x => f t (L x)) x w = 0 ↔ ∃ c : ℝ, w = c • v) ↔
      ∀ w, fderiv ℝ (fderiv ℝ (f t)) (L x) w = 0 ↔ ∃ c : ℝ, w = c • L v := fun v => by
    rw [L.surjective.forall]
    refine forall_congr' fun w => iff_congr ?_ (exists_congr fun c => ?_)
    · rw [h2]
      exact Φ.map_eq_zero_iff
    · rw [← map_smul, L.injective.eq_iff]
  rw [IsFoldPoint, IsFoldPoint, h1, Φ.map_eq_zero_iff, L.surjective.exists]
  refine and_congr_right' (exists_congr fun v => and_congr (h3 v) (and_congr ?_ ?_))
  · simp only [map_add, map_smul]
  · simp only [h1]
    rfl

/-- **Simple folds**, read from a multiple of the gradient. -/
theorem isFoldPoint_iff {f : ℝ → E → ℝ} {a : ℝ × E → E →L[ℝ] ℝ} {m : ℝ × E → ℝ} {t : ℝ} {x : E}
    (ha : ContDiffAt ℝ ∞ a (t, x)) (hm : ContDiffAt ℝ ∞ m (t, x)) (hm0 : m (t, x) ≠ 0)
    (h : ∀ᶠ y in 𝓝 (t, x), HasFDerivAt (f y.1) (m y • a y) y.2) :
    IsFoldPoint f t x ↔ a (t, x) = 0 ∧ ∃ v : E,
      (∀ w, fderiv ℝ a (t, x) (0, w) = 0 ↔ ∃ c : ℝ, w = c • v) ∧
        deriv (deriv fun c : ℝ => a (t, x + c • v) v) 0 ≠ 0 ∧ fderiv ℝ a (t, x) (1, 0) v ≠ 0 := by
  rw [IsFoldPoint, h.self_of_nhds.fderiv, smul_eq_zero_iff_right hm0]
  refine and_congr_right fun h0 => exists_congr fun v => ?_
  have hD : HasFDerivAt (fun y => m y • a y) (m (t, x) • fderiv ℝ a (t, x)) (t, x) :=
    ((hm.differentiableAt (by simp)).hasFDerivAt.smul
      (ha.differentiableAt (by simp)).hasFDerivAt).congr_fderiv (by simp [h0])
  have hx : Tendsto (fun z => (t, z)) (𝓝 x) (𝓝 (t, x)) := (Continuous.prodMk_right t).tendsto x
  have hw : ∀ w, fderiv ℝ (fderiv ℝ (f t)) x w = m (t, x) • fderiv ℝ a (t, x) (0, w) := fun w => by
    have h1 : fderiv ℝ (f t) =ᶠ[𝓝 x] fun z => m (t, z) • a (t, z) :=
      (hx.eventually h).mono fun z hz => hz.fderiv
    exact DFunLike.congr_fun
      (h1.fderiv_eq.trans (hD.comp x (hasFDerivAt_prodMk_right t x)).fderiv) w
  have ht : deriv (fun s => fderiv ℝ (f s) x v) t = m (t, x) * fderiv ℝ a (t, x) (1, 0) v := by
    have h1 : (fun s => fderiv ℝ (f s) x v) =ᶠ[𝓝 t] fun s => (m (s, x) • a (s, x)) v :=
      (((Continuous.prodMk_left x).tendsto t).eventually h).mono fun s hs =>
        DFunLike.congr_fun hs.fderiv v
    have h2 : HasDerivAt (fun s => m (s, x) • a (s, x)) (m (t, x) • fderiv ℝ a (t, x) (1, 0)) t :=
      (hD.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt
    exact (h1.deriv_eq.trans (h2.clm_apply (hasDerivAt_const t v)).deriv).trans (by simp)
  simp only [hw, smul_eq_zero_iff_right hm0, ht]
  refine and_congr_right fun hv => and_congr (Iff.ne ?_) (mul_ne_zero_iff_left hm0)
  have hl : ContDiff ℝ ∞ fun c : ℝ => (t, x + c • v) := by fun_prop
  have hl0 : (t, x + (0 : ℝ) • v) = (t, x) := by simp
  have h3 : deriv (fun c : ℝ => f t (x + c • v)) =ᶠ[𝓝 0] fun c =>
      m (t, x + c • v) * a (t, x + c • v) v := by
    filter_upwards [(hl.continuous.tendsto' 0 (t, x) hl0).eventually h] with c hc
    have h1 : HasDerivAt (fun c : ℝ => x + c • v) v c := by
      simpa using ((hasDerivAt_id c).smul_const v).const_add x
    exact (hc.comp_hasDerivAt c h1).deriv
  have hm' : ContDiffAt ℝ 2 (fun c : ℝ => m (t, x + c • v)) 0 :=
    (contDiffAt_infty.1 (hl0 ▸ hm) 2).comp (0 : ℝ) (contDiff_infty.1 hl 2).contDiffAt
  have ha' : ContDiffAt ℝ 2 (fun c : ℝ => a (t, x + c • v) v) 0 :=
    ((contDiffAt_infty.1 (hl0 ▸ ha) 2).comp (0 : ℝ) (contDiff_infty.1 hl 2).contDiffAt).clm_apply
      contDiffAt_const
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one, h3.deriv.deriv_eq,
    deriv_deriv_mul hm' ha' (by simp [h0]) ?_, zero_smul, add_zero, mul_eq_zero_iff_left hm0]
  have h4 : HasDerivAt (fun c : ℝ => (t, x + c • v)) (0, v) 0 :=
    (hasDerivAt_const 0 t).prodMk
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have h5 : HasDerivAt (fun c : ℝ => a (t, x + c • v)) (fderiv ℝ a (t, x) (0, v)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (hl0 ▸ (ha.differentiableAt (by simp)).hasFDerivAt) h4
  rw [(hv v).2 ⟨1, (one_smul ℝ v).symm⟩] at h5
  exact (h5.clm_apply (hasDerivAt_const 0 v)).deriv.trans (by simp)

/-- **Elimination of variables.**  If `β t x` is for each `t` and `x` near `t₀` and `x₀` a
nondegenerate critical point in the second variable, then `f` has a simple fold exactly if
`x ↦ f t (x, β t x)` has one. -/
theorem isFoldPoint_graph_iff {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {f : ℝ → E × E' → ℝ} {β : ℝ → E → E'} {t₀ : ℝ} {x₀ : E} {U : Set (ℝ × E)}
    {O : Set (ℝ × E × E')} (hU : IsOpen U) (hO : IsOpen O) (h0 : (t₀, x₀) ∈ U)
    (hf : ContDiffOn ℝ ∞ (fun y : ℝ × E × E' => f y.1 y.2) O)
    (hβ : ContDiffOn ℝ ∞ (fun y : ℝ × E => β y.1 y.2) U)
    (hm : ∀ y ∈ U, (y.1, y.2, β y.1 y.2) ∈ O ∧
      ∀ w : E', fderiv ℝ (f y.1) (y.2, β y.1 y.2) (0, w) = 0)
    (hnd : ∀ w : E', (∀ w' : E', fderiv ℝ (fderiv ℝ (f t₀)) (x₀, β t₀ x₀) (0, w) (0, w') = 0) →
      w = 0) :
    IsFoldPoint f t₀ (x₀, β t₀ x₀) ↔ IsFoldPoint (fun t x => f t (x, β t x)) t₀ x₀ := by
  let a (y : ℝ × E × E') : E × E' →L[ℝ] ℝ := fderiv ℝ (f y.1) y.2
  let Γ (y : ℝ × E) : ℝ × E × E' := (y.1, y.2, β y.1 y.2)
  let b (y : ℝ × E) : E →L[ℝ] ℝ := (a (Γ y)).comp (.inl ℝ E E')
  have hf' : ∀ y ∈ O, ContDiffAt ℝ ∞ (fun y : ℝ × E × E' => f y.1 y.2) y := fun y hy =>
    hf.contDiffAt (hO.mem_nhds hy)
  have ha : ∀ y ∈ O, ContDiffAt ℝ ∞ a y := fun y hy => by
    refine ContDiffAt.fderiv (n := ∞) (f := fun y : ℝ × E × E' => f y.1) ?_ contDiffAt_snd
      (by simp)
    exact ContDiffAt.comp (g := fun y : ℝ × E × E' => f y.1 y.2) (y, y.2) (hf' y hy)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hfa : ∀ y ∈ O, HasFDerivAt (f y.1) (a y) y.2 := fun y hy =>
    DifferentiableAt.hasFDerivAt (f := f y.1) (DifferentiableAt.comp (f := fun z => (y.1, z))
      (g := fun y : ℝ × E × E' => f y.1 y.2) y.2 ((hf' y hy).differentiableAt (by simp))
        (by fun_prop))
  have hβ' : ∀ y ∈ U, ContDiffAt ℝ ∞ (fun y : ℝ × E => β y.1 y.2) y := fun y hy =>
    hβ.contDiffAt (hU.mem_nhds hy)
  have hΓ : ∀ y ∈ U, ContDiffAt ℝ ∞ Γ y := fun y hy =>
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hβ' y hy))
  have hz : ∀ y ∈ U, ∀ w, a (Γ y) (0, w) = 0 := fun y hy => (hm y hy).2
  have hgb : ∀ y ∈ U, HasFDerivAt (fun x => f y.1 (x, β y.1 x)) (b y) y.2 := fun y hy => by
    have h1 : HasFDerivAt (β y.1) _ y.2 := HasFDerivAt.comp (f := fun z => (y.1, z))
      (g := fun y : ℝ × E => β y.1 y.2) y.2 ((hβ' y hy).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right y.1 y.2)
    refine ((hfa _ (hm y hy).1).comp y.2 ((hasFDerivAt_id y.2).prodMk h1)).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    have h2 := map_add (a (Γ y)) (w, 0) (0, fderiv ℝ (fun y : ℝ × E => β y.1 y.2) y (0, w))
    rw [hz y hy, add_zero, Prod.mk_add_mk, add_zero, zero_add] at h2
    exact h2
  have hY := (hm _ h0).1
  have haΓ : ContDiffAt ℝ ∞ (fun y => a (Γ y)) (t₀, x₀) :=
    ContDiffAt.comp (g := a) (t₀, x₀) (ha _ hY) (hΓ _ h0)
  have hb : ContDiffAt ℝ ∞ b (t₀, x₀) := haΓ.clm_comp contDiffAt_const
  refine (isFoldPoint_iff (ha _ hY) contDiffAt_const one_ne_zero ?_).trans
    (Iff.trans ?_ (isFoldPoint_iff hb contDiffAt_const one_ne_zero ?_).symm)
  · filter_upwards [hO.mem_nhds hY] with y hy
    rw [one_smul]
    exact hfa y hy
  rotate_left
  · filter_upwards [hU.mem_nhds h0] with y hy
    rw [one_smul]
    exact hgb y hy
  set Y : ℝ × E × E' := (t₀, x₀, β t₀ x₀) with hYdef
  set a' := fderiv ℝ a Y with ha'
  set β' := fderiv ℝ (fun y : ℝ × E => β y.1 y.2) (t₀, x₀)
  have h1 : HasFDerivAt (fun y => a (Γ y)) (a'.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod
      ((ContinuousLinearMap.snd ℝ ℝ E).prod β'))) (t₀, x₀) :=
    HasFDerivAt.comp (g := a) (t₀, x₀) ((ha _ hY).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
        ((hβ' _ h0).differentiableAt (by simp)).hasFDerivAt))
  have hb' : ∀ V w, fderiv ℝ b (t₀, x₀) V w = a' (V.1, V.2, β' V) (w, 0) := fun V w => by
    rw [(h1.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ E E') (t₀, x₀))).fderiv]
    simp
  have hz' : ∀ V w, a' (V.1, V.2, β' V) (0, w) = 0 := fun V w => by
    have h2 := h1.clm_apply (hasFDerivAt_const ((0, w) : E × E') (t₀, x₀))
    have h3 : (fun y => a (Γ y) (0, w)) =ᶠ[𝓝 (t₀, x₀)] fun _ => 0 := by
      filter_upwards [hU.mem_nhds h0] with y hy using hz y hy w
    simpa using DFunLike.congr_fun (h2.fderiv.symm.trans
      (h3.fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) _).fderiv)) V
  have h2 : ∀ V, fderiv ℝ (fderiv ℝ (f t₀)) (x₀, β t₀ x₀) V = a' (0, V) := fun V =>
    DFunLike.congr_fun (HasFDerivAt.comp (g := a) (f := fun z => (t₀, z)) (x₀, β t₀ x₀)
      ((ha _ hY).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right t₀ _)).fderiv V
  have hs : ∀ V W, a' (0, V) W = a' (0, W) V := fun V W => by
    rw [← h2, ← h2]
    exact (contDiffAt_infty.1 (ContDiffAt.comp (g := fun y : ℝ × E × E' => f y.1 y.2)
      (x₀, β t₀ x₀) (hf' _ hY) (contDiffAt_const.prodMk contDiffAt_id)) 2).isSymmSndFDerivAt
        (by simp) V W
  have hn : ∀ w, (∀ w', a' (0, 0, w) (0, w') = 0) → w = 0 := fun w hw =>
    hnd w fun w' => by rw [h2, hw]
  -- the kernel of the second derivative
  have hk : ∀ W : E × E', a' (0, W) = 0 ↔ W.2 = β' (0, W.1) ∧ fderiv ℝ b (t₀, x₀) (0, W.1) = 0 := by
    intro W
    refine ⟨fun h => ?_, fun ⟨h3, h4⟩ => ContinuousLinearMap.ext fun w => ?_⟩
    · have h3 : W.2 = β' (0, W.1) := by
        refine sub_eq_zero.1 (hn _ fun w' => ?_)
        have h4 : ((0 : ℝ), (0 : E), W.2 - β' (0, W.1)) = (0, W) - (0, W.1, β' (0, W.1)) := by
          simp [Prod.ext_iff]
        rw [h4, map_sub, h, zero_sub, neg_apply, hz' (0, W.1), neg_zero]
      refine ⟨h3, ContinuousLinearMap.ext fun w => ?_⟩
      rw [hb', ← h3]
      exact DFunLike.congr_fun h _
    · have h5 := hz' (0, W.1) w.2
      have h6 := hb' (0, W.1) w.1
      rw [← h3] at h5 h6
      rw [h4] at h6
      have h7 := map_add (a' (0, W)) (w.1, 0) (0, w.2)
      rw [Prod.mk_add_mk, add_zero, zero_add] at h7
      exact h7.trans ((congrArg₂ _ h6.symm h5).trans (add_zero 0))
  have key : ∀ v, fderiv ℝ b (t₀, x₀) (0, v) = 0 →
      deriv (deriv fun c : ℝ => a (t₀, (x₀, β t₀ x₀) + c • (v, β' (0, v))) (v, β' (0, v))) 0 =
        deriv (deriv fun c : ℝ => b (t₀, x₀ + c • v) v) 0 ∧
      a' (1, 0) (v, β' (0, v)) = fderiv ℝ b (t₀, x₀) (1, 0) v := by
    intro v hv
    have hV := (hk (v, β' (0, v))).2 ⟨rfl, hv⟩
    set V := (v, β' (0, v)) with hVdef
    constructor
    · have hk2 : ContDiffAt ℝ 2 (fun X => a (t₀, X) V) (x₀, β t₀ x₀) := contDiffAt_infty.1
        ((ContDiffAt.comp (g := a) (x₀, β t₀ x₀) (ha _ hY)
          (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const) 2
      have hk0 : fderiv ℝ (fun X => a (t₀, X) V) (x₀, β t₀ x₀) = 0 := by
        have h3 : HasFDerivAt (fun X => a (t₀, X)) (a'.comp (.inr ℝ ℝ _)) (x₀, β t₀ x₀) :=
          HasFDerivAt.comp (g := a) (f := fun z => (t₀, z)) (x₀, β t₀ x₀)
            ((ha _ hY).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right t₀ _)
        refine (h3.clm_apply (hasFDerivAt_const V _)).fderiv.trans
          (ContinuousLinearMap.ext fun W => ?_)
        simpa [hV] using hs W V
      have e0 : HasDerivAt (fun c : ℝ => x₀ + c • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have e1 : HasDerivAt (fun c : ℝ => (x₀, β t₀ x₀) + c • V) V 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (x₀, β t₀ x₀)
      have e2 : HasDerivAt (fun c : ℝ => (x₀ + c • v, β t₀ (x₀ + c • v))) V 0 := by
        refine e0.prodMk ?_
        have h3 : HasDerivAt (fun c : ℝ => (t₀, x₀ + c • v)) (0, v) 0 :=
          (hasDerivAt_const 0 t₀).prodMk e0
        have h4 : HasFDerivAt (fun y : ℝ × E => β y.1 y.2) β' (t₀, x₀ + (0 : ℝ) • v) := by
          simpa using ((hβ' _ h0).differentiableAt (by simp)).hasFDerivAt
        exact h4.comp_hasDerivAt 0 h3
      have e3 : (fun c : ℝ => b (t₀, x₀ + c • v) v) =ᶠ[𝓝 0] fun c =>
          a (t₀, x₀ + c • v, β t₀ (x₀ + c • v)) V := by
        have h3 : Tendsto (fun c : ℝ => (t₀, x₀ + c • v)) (𝓝 0) (𝓝 (t₀, x₀)) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [h3.eventually (hU.mem_nhds h0)] with c hc
        have h4 := map_add (a (Γ (t₀, x₀ + c • v))) (v, 0) (0, V.2)
        rw [hz _ hc, add_zero, Prod.mk_add_mk, add_zero, zero_add] at h4
        exact h4.symm
      have h3 := deriv_deriv_comp (c := 0) (γ := fun c : ℝ => (x₀, β t₀ x₀) + c • V)
        (by simpa using hk2) (by fun_prop) (by simpa using hk0)
      have h4 := deriv_deriv_comp (c := 0) (γ := fun c : ℝ => (x₀ + c • v, β t₀ (x₀ + c • v)))
        (by simpa using hk2) ?_ (by simpa using hk0)
      · rw [e1.deriv] at h3
        rw [e2.deriv] at h4
        refine h3.trans (Eq.trans ?_ (e3.deriv.deriv_eq.trans h4).symm)
        simp
      · have h5 : ContDiff ℝ 2 fun c : ℝ => x₀ + c • v := by fun_prop
        exact h5.contDiffAt.prodMk (contDiffAt_infty.1 (ContDiffAt.comp
          (f := fun c : ℝ => (t₀, x₀ + c • v)) (g := fun y : ℝ × E => β y.1 y.2) 0
            (by simpa using hβ' _ h0) (by fun_prop)) 2)
    · have h3 := map_add (a' (1, 0, β' (1, 0))) (v, 0) (0, V.2)
      have h4 : a' (1, 0, β' (1, 0)) = a' (1, 0) + a' (0, (0, β' (1, 0))) := by
        rw [← map_add]
        simp
      rw [Prod.mk_add_mk, add_zero, zero_add] at h3
      rw [hz' (1, 0) V.2, add_zero] at h3
      refine Eq.trans ?_ (h3.trans (hb' (1, 0) v).symm)
      rw [h4, add_apply, hs (0, _), hV]
      exact (add_zero _).symm
  have hab : a Y = 0 ↔ b (t₀, x₀) = 0 := by
    refine ⟨fun h => ContinuousLinearMap.ext fun w => DFunLike.congr_fun h (w, 0),
      fun h => ContinuousLinearMap.ext fun w => ?_⟩
    have h3 := map_add (a Y) (w.1, 0) (0, w.2)
    rw [hz _ h0, add_zero, Prod.mk_add_mk, add_zero, zero_add] at h3
    exact h3.trans (DFunLike.congr_fun h w.1)
  refine and_congr hab ⟨fun ⟨V, h3, h4, h5⟩ => ?_, fun ⟨v, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨h6, h7⟩ := (hk V).1 ((h3 V).2 ⟨1, (one_smul ℝ V).symm⟩)
    obtain ⟨h8, h9⟩ := key V.1 h7
    rw [← h6] at h8 h9
    refine ⟨V.1, fun w => ⟨fun h => ?_, ?_⟩, h8 ▸ h4, h9 ▸ h5⟩
    · obtain ⟨c, hc⟩ := (h3 (w, β' (0, w))).1 ((hk _).2 ⟨rfl, h⟩)
      exact ⟨c, congrArg Prod.fst hc⟩
    · rintro ⟨c, rfl⟩
      rw [← smul_zero c, ← Prod.smul_mk, map_smul, h7, smul_zero]
  · have h6 := (h3 v).2 ⟨1, (one_smul ℝ v).symm⟩
    obtain ⟨h8, h9⟩ := key v h6
    refine ⟨(v, β' (0, v)), fun W => (hk W).trans ⟨fun ⟨h, h'⟩ => ?_, ?_⟩, h8 ▸ h4, h9 ▸ h5⟩
    · obtain ⟨c, hc⟩ := (h3 W.1).1 h'
      refine ⟨c, Prod.ext hc ?_⟩
      rw [h, hc, ← smul_zero c, ← Prod.smul_mk, map_smul]
      simp
    · rintro ⟨c, rfl⟩
      refine ⟨?_, (h3 _).2 ⟨c, rfl⟩⟩
      simp [← map_smul]

end KnotContact

end

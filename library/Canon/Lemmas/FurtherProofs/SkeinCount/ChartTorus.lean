/-
Solid tori in the cotangent bundle given by a family of isotopies of the chart at its ends.
-/
import Canon.Lemmas.Geometry.Conifold.EndAsymptotic
import Canon.Lemmas.Geometry.Conifold.KnotTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.MoserFamily
import Canon.Lemmas.FurtherProofs.SkeinCount.SegmentLagrangian

/-!
# The solid tori of a family of isotopies of the chart

The conormal of a framed knot, shifted far out, is moved by a family `Φ u` of maps of the chart at
the ends of `T^*S³` that tend to the identity.  When they carry the canonical form to that of the
conifold, step by step, the tori deform the shifted conormal to a Lagrangian.

## Main definition

* `SkeinCount.chartTorus`: the solid tori.

## Main result

* `SkeinCount.exists_chartTorus_facts`: they are Lagrangian and close to the shifted conormal.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace SkeinCount

open ConifoldTransition

/-- The conormal moved out by the time `τ` and then moved by the map `φ` of the chart. -/
def chartTorus (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4))
    (φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ) (τ : ℝ) (x : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  chartMap γ T e₁ e₂ (φ (endPoint τ (planeScale (exp (-τ)) x)))

/-- A solid torus in `T^*S³ ∖ S³` is proper if its transition to the conifold is. -/
theorem isProperSolidTorus_of_conifoldMap
    {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ G)
    (hm : ∀ x, G x ∈ cotangentSphere ∧ (G x).2 ≠ 0) (hp : ∀ t v, G (t + 2 * π, v) = G (t, v))
    (h : IsProperSolidTorus fun x => conifoldMap (G x)) : IsProperSolidTorus G := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  refine ⟨hc, hp, fun x => ?_, fun x y hxy => h4 x y (congrArg conifoldMap hxy), fun r =>
    (h5 (1 + 4 * |r|)).subset fun x hx => ⟨hx.1, ?_⟩⟩
  · have h := h3 x
    rw [fderiv_fun_comp x ((contDiffAt_conifoldMap (hm x).1 (hm x).2).differentiableAt (by simp))
      (hc.differentiable (by simp) x)] at h
    exact fun a b hab => h (by simp [hab])
  · have h1 := sum_normSq_conifoldMap (hm x).1 (hm x).2
    have h2 := (conifoldMap_mem (hm x).1 (hm x).2).1.1
    have hr : ‖(G x).2‖ ≤ |r| := (norm_snd_le _).trans (hx.2.trans (le_abs_self r))
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_)
    · have h3 : (conifoldMap (G x)).1 i * (conifoldMap (G x)).1 i ≤ 1 :=
        (Finset.single_le_sum (f := fun i => (conifoldMap (G x)).1 i * (conifoldMap (G x)).1 i)
          (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)).trans_eq h2
      rw [Real.norm_eq_abs]
      nlinarith [abs_mul_abs_self ((conifoldMap (G x)).1 i), abs_nonneg r]
    · have h3 : ‖(conifoldMap (G x)).2 i j‖ ^ 2 ≤ 4 * |r| := by
        rw [← Complex.normSq_eq_norm_sq]
        refine le_trans ?_ (h1.trans_le (mul_le_mul_of_nonneg_left hr zero_le_four))
        exact (Finset.single_le_sum (f := fun j => Complex.normSq ((conifoldMap (G x)).2 i j))
          (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum
            (f := fun i => ∑ j, Complex.normSq ((conifoldMap (G x)).2 i j))
            (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
      nlinarith [sq_nonneg (‖(conifoldMap (G x)).2 i j‖ - 1)]

/-- A partial derivative is at most the derivative. -/
theorem norm_iteratedFDeriv_prodMk_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : ℝ × E → F} (hH : ContDiff ℝ ∞ H) (u : ℝ) (x : E)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => H (u, y)) x‖ ≤ ‖iteratedFDeriv ℝ k H (u, x)‖ := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E => H (q + (u, 0)) :=
    hH.comp (contDiff_id.add contDiff_const)
  have h2 : (fun y => H (u, y)) =
      (fun q : ℝ × E => H (q + (u, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext y
    simp
  rw [h2, (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDeriv_comp_right h1 x (mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [show ContinuousLinearMap.inr ℝ ℝ E x + (u, 0) = (u, x) by simp]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)

/-- The derivative of a map after a linear one. -/
theorem derivBoundOn_fderiv_comp_clm {E E' F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiff ℝ ∞ f) {S : Set E} {N : ℕ} (h : DerivBoundOn N (fun _ => 1) (fderiv ℝ f) S)
    (L : E' →L[ℝ] E) : DerivBoundOn N (fun _ => 1) (fderiv ℝ fun p => f (L p)) (L ⁻¹' S) := by
  have h1 : fderiv ℝ (fun p => f (L p)) =
      fun p => (ContinuousLinearMap.compL ℝ E' E F).flip L (fderiv ℝ f (L p)) := funext fun p => by
    rw [fderiv_fun_comp p (hf.differentiable (by simp) _) L.differentiableAt, L.fderiv]
    rfl
  have h2 := hf.fderiv_right (m := ∞) (by simp)
  rw [h1]
  exact DerivBoundOn.clm isOpen_univ (subset_univ _) _ (h2.comp L.contDiff).contDiffOn
    (DerivBoundOn.comp isOpen_univ (subset_univ _) isOpen_univ (subset_univ _) h2.contDiffOn
      L.contDiff.contDiffOn (mapsTo_univ _ _) (fun _ hx => hx) (fun _ _ => zero_le_one) (K := 1)
      (fun _ _ => by simp) h (DerivBoundOn.fderiv_clm L _))

/-- The derivative of a map paired with a linear one. -/
theorem derivBoundOn_fderiv_prodMk {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F}
    (hf : ContDiff ℝ ∞ f) {S : Set E} {N : ℕ} (h : DerivBoundOn N (fun _ => 1) (fderiv ℝ f) S)
    (L : E →L[ℝ] G) : DerivBoundOn N (fun _ => 1) (fderiv ℝ fun p => (L p, f p)) S := by
  have h1 : fderiv ℝ (fun p => (L p, f p)) = (fun _ => (ContinuousLinearMap.inl ℝ G F).comp L) +
      fun p => ContinuousLinearMap.compL ℝ E F (G × F) (ContinuousLinearMap.inr ℝ G F)
        (fderiv ℝ f p) := by
    funext p
    rw [(L.hasFDerivAt.prodMk (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
    ext <;> simp
  have h2 := hf.fderiv_right (m := ∞) (by simp)
  rw [h1]
  exact DerivBoundOn.add isOpen_univ (subset_univ _) contDiffOn_const
    ((ContinuousLinearMap.contDiff _).comp h2).contDiffOn (DerivBoundOn.const _ _)
    (DerivBoundOn.clm isOpen_univ (subset_univ _) _ h2.contDiffOn h)

section

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)} (hF : IsKnotFrame γ T e₁ e₂)
include hF

/-- The torus of the identity is the shifted conormal. -/
theorem chartTorus_id (τ : ℝ) : chartTorus γ T e₁ e₂ id τ = displacedTorus γ T e₁ e₂ (exp τ) := by
  have h : exp τ * exp (-τ) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  funext x
  rw [chartTorus, id_eq, hF.chartMap_endPoint, planeScale_apply]
  simp only [displacedTorus, liouvilleFlow, one_smul, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    smul_add, smul_smul, ← mul_assoc, h, one_mul]

/-- The tori tend to the shifted conormal with all derivatives, uniformly in the parameter of the
family. -/
theorem exists_norm_iteratedFDeriv_chartTorus_sub_le {ε : ℝ} (τ : ℝ)
    {Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ × ℝ × ℂ => Φ p.1 p.2)
    (hΦb : ∀ N, DerivBoundOn N (fun p => FlowDecay.weight ε chartRadial p.2)
      (fun p : ℝ × ℝ × ℂ × ℝ × ℂ => Φ p.1 p.2 - p.2) univ) (k : ℕ) :
    ∃ C, ∀ u θ φ s : ℝ, 0 ≤ s → ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ =>
      liouvilleFlow (-x.2.2)
        (chartTorus γ T e₁ e₂ (Φ u) τ (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
          chartTorus γ T e₁ e₂ id τ (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))))
      (θ, φ, s)‖ ≤ C * exp (-ε * s) := by
  set S₀ : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2} with hS₀
  set d : ℝ × ℝ × ℝ → ℝ × ℂ × ℝ × ℂ :=
    fun x => endDeviation (x.2.1, exp τ * exp (-x.2.2)) with hddef
  -- the coordinates of the point, before and after it is moved back
  set f : ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ × ℝ × ℂ) → ℝ × ℝ × ℝ → ℝ × ℂ × ℝ × ℂ := fun L x =>
    (L x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))) + d x with hfdef
  set L₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ × ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℂ).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0))
  set L₀ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ × ℝ × ℂ :=
    (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℝ × ℂ)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hm : ∀ x, f L₁ x =
      endPoint τ (planeScale (exp (-τ)) (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) :=
    fun x => by
    rw [planeScale_apply, endPoint_exp]
    simp [f, d, L₁, endLimit]
  have hd : ContDiff ℝ ∞ d := by
    have h : d = fun x => endPoint τ (planeScale (exp (-τ))
        (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) -
          (L₁ x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))) := funext fun x => by
      rw [← hm, hfdef, add_sub_cancel_left]
    rw [h]
    exact ((contDiff_endPoint τ).comp ((planeScale (exp (-τ))).contDiff.comp
      (contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp))).sub
      (L₁.contDiff.add (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp))))
  have hf : ∀ L, ContDiff ℝ ∞ (f L) := fun L =>
    (L.contDiff.add (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp)))).add hd
  have hdb : ∀ M, DerivBoundOn M (fun x => exp (-ε * x.2.2)) d S₀ := fun M =>
    (derivBoundOn_endDeviation τ M).mono_weight (fun x _ => (exp_pos _).le) (K := 1) fun x hx => by
      rw [one_mul]
      exact exp_le_exp.2 (by nlinarith [show 0 ≤ x.2.2 from hx])
  have hfb : ∀ L M, DerivBoundOn M (fun _ => 1) (fderiv ℝ (f L)) S₀ := fun L M => by
    have hlin : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
        L x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I)) :=
      L.contDiff.add (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp)))
    refine (DerivBoundOn.add isOpen_univ (subset_univ _)
      (hlin.fderiv_right (m := ∞) (by simp)).contDiffOn
      (hd.fderiv_right (m := ∞) (by simp)).contDiffOn (derivBoundOn_fderiv_add_angle L M S₀)
      ((hdb (M + 1)).fderiv.mono_weight (fun x _ => (exp_pos _).le) (K := 1) fun x hx => ?_)
      ).congr_eventuallyEq fun x _ => Filter.Eventually.of_forall fun y => ?_
    · rw [one_mul, exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε.le) hx
    · exact fderiv_fun_add (hlin.differentiable (by simp) y) (hd.differentiable (by simp) y)
  -- the same on the product with the line of the parameter
  set pr := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  set S : Set (ℝ × ℝ × ℝ × ℝ) := pr ⁻¹' S₀
  set w : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => exp (-ε * p.2.2.2)
  have hw : ∀ p ∈ S, 0 ≤ w p := fun p _ => (exp_pos _).le
  have hw1 : ∀ p ∈ S, w p ≤ 1 := fun p hp =>
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε.le) hp)
  have hfp : ∀ L, ContDiff ℝ ∞ fun p => f L (pr p) := fun L => (hf L).comp pr.contDiff
  set q : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℂ × ℝ × ℂ := fun p => (p.1, f L₁ (pr p))
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk (hfp L₁)
  set G : ℝ × ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ := fun p => Φ p.1 p.2 - p.2
  have hG : ContDiff ℝ ∞ G := hΦ.sub contDiff_snd
  have hgb : ∀ M, DerivBoundOn M w (fun p => G (q p)) S := fun M => by
    refine DerivBoundOn.comp (v := fun p => FlowDecay.weight ε chartRadial p.2) (T := univ)
      isOpen_univ (subset_univ _) isOpen_univ Subset.rfl hG.contDiffOn hq.contDiffOn
      (mapsTo_univ _ _) (mapsTo_univ _ _) (fun y _ => FlowDecay.weight_nonneg ε _ _) (K := 1)
      (fun p hp => ?_) (hΦb M) (derivBoundOn_fderiv_prodMk (hfp L₁)
        (derivBoundOn_fderiv_comp_clm (hf L₁) (hfb L₁ M) pr) (ContinuousLinearMap.fst ℝ ℝ _))
    have hs : p.2.2.2 ≤ chartRadial (f L₁ (pr p)) := by
      have h : 0 ≤ log (1 + (exp τ * exp (-p.2.2.2)) ^ 2) / 2 :=
        div_nonneg (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) two_pos.le
      simpa [f, L₁, d, pr, endDeviation] using h
    rw [one_mul]
    exact exp_le_exp.2 (mul_le_mul_of_nonpos_left (hs.trans (le_max_left _ _))
      (neg_nonpos.2 hε.le))
  obtain ⟨C, hC0, hC⟩ := (hgb 0).exists_le hw
  obtain ⟨D, hD0, hD⟩ := (hdb 0).exists_le fun _ _ => (exp_pos _).le
  have hb2 : ∀ p ∈ S, ‖(f L₀ (pr p)).2‖ ≤ 1 + D := fun p hp => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_snd_le (d (pr p))).trans ?_))
    · simp [L₀, Prod.norm_def, Complex.norm_exp_ofReal_mul_I]
    · have h := hD 0 le_rfl (pr p) hp
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (mul_le_of_le_one_right hD0 (hw1 p hp))
  have key := DerivBoundOn.comp_add_sub_comp (b := fun p => f L₀ (pr p)) (g := fun p => G (q p))
    (w := w) isOpen_univ (subset_univ S) isOpen_univ
    (subset_univ (univ ×ˢ Metric.closedBall (0 : ℂ × ℝ × ℂ) (1 + D + C)))
    (convex_univ.prod (convex_closedBall _ _)) (hfp L₀).contDiffOn (hG.comp hq).contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun p hp => ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hb2 p hp).trans (le_add_of_nonneg_right hC0)⟩)
    (fun p hp => ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right, Pi.add_apply, Prod.snd_add]
      refine (norm_add_le _ _).trans (add_le_add (hb2 p hp) ((norm_snd_le _).trans ?_))
      have h := hC 0 le_rfl p hp
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (mul_le_of_le_one_right hC0 (hw1 p hp))⟩)
    hw hw1 (N := k) (derivBoundOn_fderiv_comp_clm (hf L₀) (hfb L₀ k) pr) (hgb (k + 1))
    (chartMap γ T e₁ e₂) hF.contDiff_chartMap.contDiffOn
    (IsKnotFrame.derivBoundOn_periodicTube hF.contDiff_chartMap hF.chartMap_periodic (1 + D + C)
      (k + 1))
  obtain ⟨C', hC'⟩ := key.exists_bound k le_rfl
  refine ⟨C', fun u θ φ s hs => le_of_eq_of_le ?_ ((norm_iteratedFDeriv_prodMk_le
    ((hF.contDiff_chartMap.comp ((hfp L₀).add (hG.comp hq))).sub
      (hF.contDiff_chartMap.comp (hfp L₀))) u (θ, φ, s) k).trans (hC' (u, θ, φ, s) hs))⟩
  congr 2
  funext x
  have hlin : ∀ a b, liouvilleFlow (-x.2.2) (a - b) =
      liouvilleFlow (-x.2.2) a - liouvilleFlow (-x.2.2) b := fun a b => by
    simp [liouvilleFlow, smul_sub]
  have h1 : f L₁ x + (0, 0, -x.2.2, 0) = f L₀ x := by
    simp [f, L₁, L₀, add_right_comm]
  rw [hlin, chartTorus, chartTorus, ← hm, ← chartMap_add_radial, ← chartMap_add_radial, id_eq, h1]
  simp only [Function.comp_apply, G, q, pr, ContinuousLinearMap.coe_snd']
  congr 2
  rw [← h1]
  abel

/-- **The tori of a family of isotopies** are Lagrangian solid tori off the sphere.  The first is
the shifted conormal, and the others are close to it at infinity. -/
theorem exists_chartTorus_facts
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    {r ε C s₀ : ℝ} {Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}
    (hΦ : IsChartIsotopy η γ T e₁ e₂ r ε C s₀ Φ) :
    ∃ τ₀, ∀ τ, τ₀ ≤ τ → ∃ C' : ℕ → ℝ,
      (ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => chartTorus γ T e₁ e₂ (Φ p.1) τ p.2) ∧
      chartTorus γ T e₁ e₂ (Φ 0) τ = displacedTorus γ T e₁ e₂ (exp τ) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsProperSolidTorus (chartTorus γ T e₁ e₂ (Φ u) τ) ∧
        (∀ x, chartTorus γ T e₁ e₂ (Φ u) τ x ∈ cotangentSphere ∧
          (chartTorus γ T e₁ e₂ (Φ u) τ x).2 ≠ 0) ∧
        IsLagrangianImmersion cotangentSphereTangent (canonicalForm + u • conifoldDiscrepancy η)
          (chartTorus γ T e₁ e₂ (Φ u) τ) ∧
        ∀ k (θ φ s : ℝ), 0 ≤ s → ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
          (chartTorus γ T e₁ e₂ (Φ u) τ (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
            chartTorus γ T e₁ e₂ (Φ 0) τ (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))))
              (θ, φ, s)‖ ≤ C' k * exp (-ε * s) := by
  obtain ⟨hr, -, hε, hε', hC, himm, hinj, hΦ, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb, hpull⟩ := hΦ
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, ∀ τ, τ₀ ≤ τ → 0 ≤ τ ∧ s₀ ≤ τ ∧ C * exp (-ε * τ) < r := by
    have hdec : Filter.Tendsto (fun τ : ℝ => exp (-ε * τ)) Filter.atTop (nhds 0) :=
      tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hε)).2 Filter.tendsto_id)
    exact Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop 0).and
      ((Filter.eventually_ge_atTop s₀).and
        ((hdec.const_mul C).eventually (gt_mem_nhds (by simpa using hr)))))
  refine ⟨τ₀, fun τ hτ => ?_⟩
  obtain ⟨hτ0, hτ1, hτr⟩ := hτ₀ τ hτ
  choose C' hC' using exists_norm_iteratedFDeriv_chartTorus_sub_le hF τ hε hε1 hΦ hΦb
  have hσ : exp (-τ) ≠ 0 := (exp_pos _).ne'
  have hΦu : ∀ u, ContDiff ℝ ∞ (Φ u) := fun u => hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hE : ContDiff ℝ ∞ fun x => endPoint τ (planeScale (exp (-τ)) x) :=
    (contDiff_endPoint τ).comp (planeScale _).contDiff
  have hFu : ∀ u, ContDiff ℝ ∞ (chartTorus γ T e₁ e₂ (Φ u) τ) := fun u =>
    hF.contDiff_chartMap.comp ((hΦu u).comp hE)
  have hmem : ∀ u x, chartTorus γ T e₁ e₂ (Φ u) τ x ∈ cotangentSphere ∧
      (chartTorus γ T e₁ e₂ (Φ u) τ x).2 ≠ 0 := fun u x =>
    ⟨(hF.chartMap_mem _).1, hF.chartMap_snd_ne_zero _⟩
  have hsolid : ∀ u, IsProperSolidTorus (chartTorus γ T e₁ e₂ (Φ u) τ) := fun u =>
    isProperSolidTorus_of_conifoldMap (hFu u) (hmem u)
      (fun t v => by
        rw [chartTorus, planeScale_apply, endPoint_periodic, hΦe, hF.chartMap_periodic]
        rfl)
      ((hF.isProperSolidTorus_endTorus (fun _ => rfl) hε.le hC himm hinj (hΦu u) (hΦe u) (hΦi u)
        (hΦd u) (hΦC u) hτ0 hτr).comp_scale hσ)
  have h0 : chartTorus γ T e₁ e₂ (Φ 0) τ = displacedTorus γ T e₁ e₂ (exp τ) := by
    rw [show Φ 0 = id from funext hΦ0, chartTorus_id hF]
  refine ⟨C', hF.contDiff_chartMap.comp (hΦ.comp (contDiff_fst.prodMk (hE.comp contDiff_snd))), h0,
    fun u hu => ⟨hsolid u, hmem u, ?_, fun k θ φ s hs => ?_⟩⟩
  · refine isLagrangianImmersion_segment hη hu (hFu u) (hmem u) (hsolid u).2.2.1 fun x a b => ?_
    set m := endPoint τ (planeScale (exp (-τ)) x)
    have h1 : ∀ a, fderiv ℝ (chartTorus γ T e₁ e₂ (Φ u) τ) x a =
        fderiv ℝ (chartMap γ T e₁ e₂) (Φ u m) (fderiv ℝ (Φ u) m
          (fderiv ℝ (fun x => endPoint τ (planeScale (exp (-τ)) x)) x a)) := fun a => by
      rw [show chartTorus γ T e₁ e₂ (Φ u) τ = chartMap γ T e₁ e₂ ∘ Φ u ∘
        fun x => endPoint τ (planeScale (exp (-τ)) x) from rfl,
        fderiv_comp x (hF.contDiff_chartMap.differentiable (by simp) _)
          (((hΦu u).comp hE).differentiable (by simp) x),
        fderiv_comp x ((hΦu u).differentiable (by simp) _) (hE.differentiable (by simp) x)]
      rfl
    have h2 : ∀ a, fderiv ℝ (chartMap γ T e₁ e₂) m
        (fderiv ℝ (fun x => endPoint τ (planeScale (exp (-τ)) x)) x a) =
          fderiv ℝ (displacedTorus γ T e₁ e₂ (exp τ)) x a := fun a => by
      rw [← chartTorus_id hF, show chartTorus γ T e₁ e₂ id τ = chartMap γ T e₁ e₂ ∘
        fun x => endPoint τ (planeScale (exp (-τ)) x) from rfl,
        fderiv_comp x (hF.contDiff_chartMap.differentiable (by simp) _)
          (hE.differentiable (by simp) x)]
      rfl
    rw [h1, h1]
    refine (hpull u hu m rfl (endPoint_bounds τ _).2.le (hτ1.trans (endPoint_bounds τ _).1) _
      _).trans ?_
    rw [h2, h2, show chartMap γ T e₁ e₂ m = displacedTorus γ T e₁ e₂ (exp τ) x by
      rw [← chartTorus_id hF]; rfl]
    exact (hF.displacedTorus_isLagrangianImmersion _).isotropic x a b
  · rw [h0, ← chartTorus_id hF]
    exact hC' k u θ φ s hs

/-- **Lagrangian solid tori of a knot**: a shifted conormal of the frame moves through Lagrangians
for the forms between `ω₀` and the form of the conifold, and stays close to its first position at
infinity. -/
theorem exists_lagrangianFamily {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hinf : IsAsymptoticToConeForm η) :
    ∃ (δ c : ℝ) (C : ℕ → ℝ)
      (F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)), 0 < δ ∧ 0 < c ∧
      (ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => F p.1 p.2) ∧ F 0 = displacedTorus γ T e₁ e₂ c ∧
      ∀ u ∈ Icc (0 : ℝ) 1, IsProperSolidTorus (F u) ∧
        (∀ x, F u x ∈ cotangentSphere ∧ (F u x).2 ≠ 0) ∧
        IsLagrangianImmersion cotangentSphereTangent (canonicalForm + u • conifoldDiscrepancy η)
          (F u) ∧
        ∀ k (θ φ s : ℝ), 0 ≤ s → ‖iteratedFDeriv ℝ k (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
          (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
            F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) (θ, φ, s)‖ ≤
              C k * exp (-δ * s) := by
  obtain ⟨r, ε, C, s₀, Φ, hΦ⟩ := exists_isChartIsotopy hη hinf hF
  obtain ⟨τ, hτ⟩ := exists_chartTorus_facts hF hη hΦ
  obtain ⟨C', h1, h2, h3⟩ := hτ τ le_rfl
  exact ⟨ε, _, C', _, hΦ.rate_pos, exp_pos τ, h1, h2, h3⟩

end

end SkeinCount

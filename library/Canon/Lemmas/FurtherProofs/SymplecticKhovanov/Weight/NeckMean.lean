/-
The mean of the Hamiltonian bounds its value at a zero near which a neck ends.
-/
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TermEnergy

/-!
# The mean of the Hamiltonian along a neck

A solution with a small term runs along a neck, where the flow of the Hamiltonian field makes the
term disappear.  If it is near a zero of the field at some time, then it is nearly constant there,
so the energy of the neck bounds the value of the Hamiltonian at this zero by its mean over the
first segment.

## Main results

* `SeidelSmith.exists_forall_norm_fderivWithin_lt`: small maps with bounded second derivatives have
  small derivatives.
* `SeidelSmith.exists_forall_norm_deriv_flow_lt`: short segments near fixed points of a flow stay
  short under it.
* `SeidelSmith.exists_forall_le_mean`: **the mean of the Hamiltonian**.
-/

open Set Metric Filter Function MeasureTheory HeegaardFloer EmbeddedKahler FloerAnalysis
  SymplecticKhovanov
open Topology (IsClosedEmbedding)
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace SeidelSmith

/-- **Small maps with bounded second derivatives** have small derivatives. -/
theorem exists_forall_norm_fderivWithin_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ {u : ℝ × ℝ → W} {p : W} {s : ℝ},
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDerivWithin ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)‖ ≤ C) →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (u (t, s)) p < ε) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖fderivWithin ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (t, s) (1, 0)‖ < η := by
  set δ : ℝ := min (1 / 2) (η / (4 * (|C| + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδC : |C| * δ ≤ η / 4 := by
    have h1 : δ ≤ η / (4 * (|C| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  refine ⟨δ * η / 8, by positivity, fun {u p s} hu hC hp t ht => ?_⟩
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hsub : Icc (0 : ℝ) 1 ×ˢ {s} ⊆ S := prod_mono_right (subset_univ _)
  have hslice {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ {s}) : z = (z.1, s) := Prod.ext rfl hz.2
  obtain ⟨r, hr, hrt⟩ : ∃ r ∈ Icc (0 : ℝ) 1, |r - t| = δ := by
    rcases le_total t (1 / 2) with h | h
    · exact ⟨t + δ, ⟨by linarith [ht.1], by linarith⟩, by simp [hδ0.le]⟩
    · exact ⟨t - δ, ⟨by linarith, by linarith [ht.2]⟩, by simp [hδ0.le]⟩
  have hconv : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ {s}) := (convex_Icc _ _).prod (convex_singleton _)
  -- the derivative changes slowly
  have hslow : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ {s},
      ‖fderivWithin ℝ u S z - fderivWithin ℝ u S (t, s)‖ ≤ |C| * ‖z - (t, s)‖ := fun z hz =>
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun z => fderivWithin ℝ (fderivWithin ℝ u S) S z) (fun y hy => by
        have h1 := hu y.1 hy.1
        rw [← hslice hy] at h1
        exact ((h1.fderivWithin_right hSu (m := 1) (by norm_num) (hsub hy)).differentiableWithinAt
          one_ne_zero).hasFDerivWithinAt.mono hsub) (fun y hy => by
        have h1 := hC y.1 hy.1
        rw [← hslice hy] at h1
        rw [← norm_iteratedFDerivWithin_one (fderivWithin ℝ u S) (hSu y (hsub hy)),
          norm_iteratedFDerivWithin_fderivWithin hSu (hsub hy)]
        exact h1.trans (le_abs_self C)) ⟨ht, rfl⟩ hz
  have hseg : uIcc t r ×ˢ {s} ⊆ Icc (0 : ℝ) 1 ×ˢ {s} := prod_mono_left (uIcc_subset_Icc ht hr)
  have hconv' : Convex ℝ (uIcc t r ×ˢ {s}) := (convex_uIcc t r).prod (convex_singleton s)
  have key := hconv'.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := u)
    (f' := fun z => fderivWithin ℝ u S z) (φ := fderivWithin ℝ u S (t, s)) (C := |C| * δ)
    (fun y hy => by
      have h1 := hu y.1 (hseg hy).1
      rw [← hslice (hseg hy)] at h1
      exact (h1.differentiableWithinAt two_ne_zero).hasFDerivWithinAt.mono (hseg.trans hsub))
    (fun y hy => (hslow y (hseg hy)).trans (by
      gcongr
      rw [hslice (hseg hy), Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _), Real.norm_eq_abs, ← hrt]
      exact abs_sub_left_of_mem_uIcc hy.1))
    (x := (t, s)) (y := (r, s)) ⟨left_mem_uIcc, rfl⟩ ⟨right_mem_uIcc, rfl⟩
  have h1 : ((r, s) : ℝ × ℝ) - (t, s) = (r - t) • (1, 0) := by simp
  rw [h1, map_smul, norm_smul, Real.norm_eq_abs, hrt] at key
  have h2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
  rw [h2, mul_one] at key
  have h3 := norm_le_norm_add_norm_sub (u (r, s) - u (t, s))
    ((r - t) • fderivWithin ℝ u S (t, s) (1, 0))
  rw [norm_smul, Real.norm_eq_abs, hrt, ← dist_eq_norm] at h3
  have h4 := dist_triangle_right (u (r, s)) (u (t, s)) p
  have h5 := hp t ht
  have h6 := hp r hr
  have h7 : δ * ‖fderivWithin ℝ u S (t, s) (1, 0)‖ < δ * η := by
    have h8 : |C| * δ * δ ≤ η / 4 * δ := by gcongr
    linarith [mul_pos hδ0 hη]
  exact lt_of_mul_lt_mul_left h7 hδ0.le

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Y : ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {F : ℝ → X → X}

section Flow

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W}
  (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
  (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))

include he hF

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **Zeros of a vector field** are fixed by its flow. -/
theorem flow_eq_self_of_eq_zero (hinj : Injective e) (hF0 : ∀ x, F 0 x = x)
    (hFadd : ∀ a b x, F (a + b) x = F a (F b x))
    (hFY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun b => F b x) a (1 : ℝ) = Y (F a x)) {q : X}
    (hq : Y q = 0) (a : ℝ) : F a q = q := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun b => F b q :=
    hF.comp (contMDiff_id.prodMk contMDiff_const)
  have hc (b : ℝ) : HasDerivAt (fun c => e (F c q)) 0 b := by
    have hb : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ (e ∘ F b) :=
      he.comp (hF.comp (contMDiff_const.prodMk contMDiff_id))
    have h1 : fderiv ℝ (fun c => (e ∘ F b) (F c q)) 0 1 = 0 := by
      have h2 := mfderiv_comp (0 : ℝ) ((hb (F 0 q)).mdifferentiableAt (by simp))
        ((hline 0).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h2
      have h3 : Y (F 0 q) = 0 := (hF0 q).symm ▸ hq
      exact (DFunLike.congr_fun h2 1).trans ((congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) (e ∘ F b)
        (F 0 q)) ((hFY 0 q).trans h3)).trans
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) (e ∘ F b) (F 0 q)).map_zero)
    have h2 := (contMDiff_iff_contDiff.1 (hb.comp hline)).differentiable (by simp) 0
    have h3 : HasDerivAt (fun c => (e ∘ F b) (F c q)) 0 (-b + b) := by
      rw [neg_add_cancel]
      exact h1 ▸ h2.hasDerivAt
    refine (h3.comp_const_add (-b) b).congr_of_eventuallyEq (Eventually.of_forall fun c => ?_)
    simp [← hFadd]
  exact hinj ((is_const_of_deriv_eq_zero (fun b => (hc b).differentiableAt)
    (fun b => (hc b).deriv) a 0).trans (congrArg e (hF0 q)))

/-- **The flow in the ambient space.** -/
theorem exists_contDiff_flow [FiniteDimensional ℝ W] (hemb : IsClosedEmbedding e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) :
    ∃ Ψ : ℝ × W → W, ContDiff ℝ ∞ Ψ ∧ ∀ a x, Ψ (a, e x) = e (F a x) := by
  obtain ⟨Ψ, hΨ, h⟩ := Manifold.exists_contDiff_factor (J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ))
    (M := ℝ × X) (e := fun p => (p.1, e p.2)) (f := fun p => e (F p.1 p.2))
    (contMDiff_fst.prodMk_space (he.comp contMDiff_snd)) (IsClosedEmbedding.id.prodMap hemb)
    (fun p => by
      have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ)) p
      have h2 := ((he p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ)) p)
      have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ × W)
        (fun p : ℝ × X => (p.1, e p.2)) p _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
      rw [h3.mfderiv]
      exact fun v w h => Prod.ext (congrArg (Prod.fst : ℝ × W → ℝ) h)
        (himm p.2 (congrArg (Prod.snd : ℝ × W → W) h)))
    (he.comp hF)
  exact ⟨Ψ, hΨ, fun a x => h (a, x)⟩

/-- **Segments near the zeros** of a vector field stay short under its flow, and functions change
little along them. -/
theorem exists_forall_norm_deriv_flow_lt [FiniteDimensional ℝ W] (hemb : IsClosedEmbedding e)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ f) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {P : Set X}
    (hP : P.Finite) (hfix : ∀ q ∈ P, ∀ a, F a q = q) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q ∈ P, ∀ {γ : ℝ → X} {t : ℝ} {w : W}, t ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun s => e (γ s)) w t → dist (e (γ t)) (e q) < η → ‖w‖ < η →
      ∃ w', HasDerivAt (fun s => e (F (τ s) (γ s))) w' t ∧ ‖w'‖ < ε ∧
        |f (F (τ t) (γ t)) - f q| < ε := by
  obtain ⟨Ψ, hΨ, hΨF⟩ := exists_contDiff_flow he hF hemb himm
  obtain ⟨g, hg, hgf⟩ := Manifold.exists_contDiff_factor he hemb himm hf
  let G : ℝ × W → W := fun y => Ψ (τ y.1, y.2)
  have hG : ContDiff ℝ ∞ G := hΨ.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  have hGγ (γ : ℝ → X) : (fun s => e (F (τ s) (γ s))) = fun s => G (s, e (γ s)) :=
    funext fun s => (hΨF _ _).symm
  have hder {γ : ℝ → X} {t : ℝ} {w : W} (h : HasDerivAt (fun s => e (γ s)) w t) :
      HasDerivAt (fun s => e (F (τ s) (γ s))) (fderiv ℝ G (t, e (γ t)) (1, w)) t := by
    rw [hGγ]
    exact HasFDerivAt.comp_hasDerivAt (l := G) t
      (hG.differentiable (by simp) (t, e (γ t))).hasFDerivAt ((hasDerivAt_id t).prodMk h)
  let Φ : ℝ × W × W → W × ℝ := fun x => (fderiv ℝ G (x.1, x.2.1) (1, x.2.2), g (G (x.1, x.2.1)))
  have hΦ : Continuous Φ := by
    have h1 := hG.continuous_fderiv (by simp)
    have h2 := hG.continuous
    have h3 := hg.continuous
    fun_prop
  have hC : IsCompact (Icc (0 : ℝ) 1 ×ˢ (e '' P) ×ˢ {(0 : W)}) :=
    isCompact_Icc.prod ((hP.image e).isCompact.prod isCompact_singleton)
  obtain ⟨η, hη, h⟩ := Metric.mem_uniformity_dist.1 (hC.uniformContinuousAt_of_continuousAt Φ
    (fun x _ => hΦ.continuousAt) (Metric.dist_mem_uniformity hε))
  refine ⟨η, hη, fun q hq {γ t w} ht hγ h1 h2 => ?_⟩
  have h3 : dist (t, e q, (0 : W)) (t, e (γ t), w) < η := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_comm (e q), dist_zero_left]
    exact max_lt hη (max_lt h1 h2)
  have h4 : dist (Φ (t, e q, 0)) (Φ (t, e (γ t), w)) < ε := h h3 ⟨ht, mem_image_of_mem e hq, rfl⟩
  have h5 : fderiv ℝ G (t, e q) (1, 0) = 0 := by
    have h6 := hder (γ := fun _ => q) (hasDerivAt_const t (e q))
    simp only [hfix q hq] at h6
    exact h6.unique (hasDerivAt_const t (e q))
  have h6 (s : ℝ) (x : X) : g (G (s, e x)) = f (F (τ s) x) :=
    (congrArg g (hΨF _ _)).trans (hgf _)
  have h7 : dist (fderiv ℝ G (t, e q) (1, 0)) (fderiv ℝ G (t, e (γ t)) (1, w)) < ε :=
    (le_max_left _ _).trans_lt h4
  have h8 : dist (g (G (t, e q))) (g (G (t, e (γ t)))) < ε := (le_max_right _ _).trans_lt h4
  rw [h5, dist_zero_left] at h7
  rw [h6, h6, hfix q hq, dist_comm] at h8
  exact ⟨_, hder hγ, h7, h8⟩

end Flow

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℝ W]
  {e : X → W} {h : X → ℝ} {V : Set X}

/-- **The mean of the Hamiltonian** over a short first segment of a neck bounds its value at a zero
of the field near which the neck ends, up to `δ`. -/
theorem exists_forall_le_mean (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e)
    (hh : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ h)
    (hY : ∀ x (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      symplecticForm (derivAt e x (Y x)) (derivAt e x a) = derivAt h x a)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (uncurry F))
    (hF0 : ∀ x, F 0 x = x) (hFadd : ∀ a b x, F (a + b) x = F a (F b x))
    (hFY : ∀ a x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun b => F b x) a (1 : ℝ) = Y (F a x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    {B : Set X} {k : W → ℝ} {c δ : ℝ}
    (hk : IsSquarePrimitive k (e '' (V ∩ B)) c) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ κ₀ > 0, ∀ σ ∈ Ioc 0 κ₀, ∀ S, 0 ≤ S → S * σ ≤ κ₀ → IsClosedEmbedding e →
      (∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) →
      ∀ {P : Set X}, P.Finite → (∀ q ∈ P, Y q = 0) → ∀ C : ℝ, ∃ η > 0,
      ∀ {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {κ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {v w : ℝ × ℝ → X}
          {s T T' : ℝ},
        IsTermSolution V V J Y κ U v → 0 < s + T → timeRect 0 (s + T) ⊆ U →
        (∀ z ∈ timeRect 0 (s + T), v z ∈ B) →
        (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc 0 (s + T), |h (v z)| ≤ c ∧ |deriv χ z.1| ≤ c ∧
          ‖derivAt e (v z) (Y (v z))‖ ≤ c ∧
          |fderiv ℝ κ z (1, 0)| ≤ c * σ ∧ |fderiv ℝ κ z (0, 1)| ≤ c * σ ∧
          ∀ a : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v z),
            ‖derivAt e (v z) (J z (v z) a)‖ ≤ c * ‖derivAt e (v z) a‖ ∧ ‖derivAt e (v z) a‖ ^ 2 ≤
              c * symplecticForm (derivAt e (v z) a) (derivAt e (v z) (J z (v z) a))) →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici S, κ z = σ * χ z.1) → 0 < T' →
        ∫ t in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 T' (1, 0) (t, 0)‖ ^ 2 ≤ κ₀ →
        (∀ z, w z = F (-(σ * χ z.1)) (v (z.1, z.2 + T))) →
        (∀ t ∈ Icc (0 : ℝ) 1, ContDiffWithinAt ℝ 2 (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)) →
        (∀ t ∈ Icc (0 : ℝ) 1,
          ‖iteratedFDerivWithin ℝ 2 (e ∘ w) (Icc (0 : ℝ) 1 ×ˢ univ) (t, s)‖ ≤ C) →
        ∀ q ∈ P, (∀ t ∈ Icc (0 : ℝ) 1, dist (e (w (t, s))) (e q) < η) →
        h q ≤ (∫ t in (0 : ℝ)..1, deriv χ t * h (v (t, 0))) + δ := by
  obtain ⟨C₀, hC₀, l, hl, hneck⟩ := exists_forall_isNeck (E := W) (F := Fin d → ℂ) (X := X) hc
  set C := C₀ + c + 1 + l⁻¹ * (c * c) with hC
  have hl' : 0 ≤ l⁻¹ * (c * c) := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hcC : c ≤ C := by linarith
  have hCpos : 0 < C := by positivity
  have hcomplete : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨κ₀, hκ₀, hmean⟩ := exists_forall_mean_le (E := W) hCpos (δ := l⁻¹ * (δ / 2))
    (by positivity)
  refine ⟨min κ₀ (κ₀ / (2 * l)), by positivity, fun σ hσ S hS hSσ hemb himm P hP hPY C₂ => ?_⟩
  have hlσ : 0 < l * σ := mul_pos hl hσ.1
  have hσκ : l * σ ≤ κ₀ / 2 := by
    have h1 := hσ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hSκ : (S + 1) * (l * σ) ≤ κ₀ := by
    have h1 := hSσ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hfix : ∀ q ∈ P, ∀ a, F a q = q := fun q hq =>
    flow_eq_self_of_eq_zero he hF hemb.injective hF0 hFadd hFY (hPY q hq)
  obtain ⟨η, hη, hflow⟩ := exists_forall_norm_deriv_flow_lt he hF hemb himm hh
    (τ := fun s => σ * χ s) (contDiff_const.mul hχ) hP hfix (ε := min (l * σ) (δ / (2 * c)))
    (by positivity)
  obtain ⟨η', hη', hslow⟩ := exists_forall_norm_fderivWithin_lt (W := W) C₂ hη
  refine ⟨min η η', lt_min hη hη', fun {J κ U v w s T T'} hv hs0 hTU hvB hbd hκ hT' h0 hwdef hwc hwC
    q hq hnear => ?_⟩
  have hN := hneck he hh hY hv hχ hσ.1.le hs0 hTU (C := C) (S := S + 1)
    (by linarith) (fun z hz => (hbd z hz).2)
    (fun z hz hSz => by
      have h1 : κ =ᶠ[𝓝 z] fun z => σ * χ z.1 := by
        filter_upwards [(isOpen_Ioo.prod isOpen_Ioi).mem_nhds
          (show z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi S from ⟨hz.1, show S < z.2 by linarith⟩)] with y hy
        exact hκ y ⟨Ioo_subset_Icc_self hy.1, Ioi_subset_Ici_self hy.2⟩
      have h2 : HasFDerivAt (fun z : ℝ × ℝ => σ * χ z.1)
          (σ • deriv χ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
        ((hχ.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z
          hasFDerivAt_fst).const_mul σ
      rw [h1.fderiv_eq, h2.fderiv]
      simp)
  set φ : ℝ × ℝ → ℝ := fun z => l⁻¹ * (deriv χ z.1 * h (v z)) with hφ
  have hN' : IsNeck (e '' (V ∩ B)) C (l * σ) (S + 1) (s + T) (e ∘ v) φ :=
    { hN with
      edge_zero := fun t ht => mem_image_of_mem e
        ⟨hv.edge_zero t (hTU ⟨by simp, ht⟩), hvB _ ⟨by simp, ht⟩⟩
      edge_one := fun t ht => mem_image_of_mem e
        ⟨hv.edge_one t (hTU ⟨by simp, ht⟩), hvB _ ⟨by simp, ht⟩⟩ }
  have hφc (t : ℝ) (ht : t ∈ Icc 0 (s + T)) : ContinuousOn (fun r => φ (r, t)) (Icc 0 1) :=
    continuousOn_rect_segment hN.contDiffOn_potential.continuousOn ht
  have hφC : ∀ z ∈ timeRect 0 (s + T), |φ z| ≤ C := fun z hz => by
    have h1 : closure (Ioo (0 : ℝ) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    refine le_on_closure (s := Ioo (0 : ℝ) 1) (f := fun r => |φ (r, z.2)|) (g := fun _ => C)
      (fun r hr => ?_) (h1 ▸ (hφc z.2 hz.2).abs) continuousOn_const (h1 ▸ hz.1)
    obtain ⟨h2, h3, -⟩ := hbd (r, z.2) ⟨hr, hz.2⟩
    calc |φ (r, z.2)| = l⁻¹ * (|deriv χ r| * |h (v (r, z.2))|) := by
          rw [hφ, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hl)]
      _ ≤ l⁻¹ * (c * c) := by gcongr
      _ ≤ C := by linarith
  -- the last segment
  set R' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hR'
  have hslice := hslow hwc hwC fun t ht => (hnear t ht).trans_le (min_le_right _ _)
  have hlast : ∀ t ∈ Ioo (0 : ℝ) 1, ‖rectDeriv (e ∘ v) 0 (s + T) (1, 0) (t, s + T)‖ < l * σ ∧
      |h (v (t, s + T)) - h q| < δ / (2 * c) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    have h1 : HasDerivAt (fun r => e (w (r, s))) (fderivWithin ℝ (e ∘ w) R' (t, s) (1, 0)) t :=
      HasFDerivWithinAt.comp_hasDerivAt (l := e ∘ w) t
        ((hwc t ht').differentiableWithinAt two_ne_zero).hasFDerivWithinAt
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)) (eventually_of_mem
          (Icc_mem_nhds ht.1 ht.2) fun r (hr : r ∈ Icc (0 : ℝ) 1) =>
            (show (r, s) ∈ R' from ⟨hr, mem_univ _⟩))
    obtain ⟨w', h2, h3, h4⟩ := hflow q hq ht' h1 ((hnear t ht').trans_le (min_le_left _ _))
      (hslice t ht')
    have h5 (r : ℝ) : F (σ * χ r) (w (r, s)) = v (r, s + T) := by
      rw [hwdef, ← hFadd, add_neg_cancel, hF0]
    simp only [h5] at h2 h4
    rw [(hasDerivAt_rect_segment (hN.contDiffOn.of_le one_le_two) ht
      (right_mem_Icc.2 hs0.le)).unique h2]
    exact ⟨h3.trans_le (min_le_left _ _), h4.trans_le (min_le_right _ _)⟩
  have hend : ∫ t in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 (s + T) (1, 0) (t, s + T)‖ ^ 2 ≤
      C * (l * σ) ^ 2 := by
    have h1 : ∫ t in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 (s + T) (1, 0) (t, s + T)‖ ^ 2 ≤
        ∫ _ in (0 : ℝ)..1, (l * σ) ^ 2 :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
        (((continuousOn_rect_segment (continuousOn_rectDeriv hs0 (hN.contDiffOn.of_le one_le_two)
          (1, 0)) (right_mem_Icc.2 hs0.le)).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const fun t ht => by
          have h2 := (hlast t ht).1.le
          gcongr
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at h1
    exact h1.trans (le_mul_of_one_le_left (sq_nonneg _) hC1)
  have hstart : ∫ t in (0 : ℝ)..1, ‖rectDeriv (e ∘ v) 0 (s + T) (1, 0) (t, 0)‖ ^ 2 ≤ κ₀ := by
    refine le_of_eq_of_le (intervalIntegral.integral_congr fun t _ => ?_)
      (h0.trans (min_le_left _ _))
    have h1 : timeRect 0 (s + T) =ᶠ[𝓝 (t, 0)] timeRect 0 T' := by
      filter_upwards [(isOpen_univ.prod isOpen_Iio).mem_nhds
        (show (t, (0 : ℝ)) ∈ univ ×ˢ Iio (min (s + T) T') from ⟨mem_univ _, lt_min hs0 hT'⟩)]
        with z hz
      refine propext (and_congr_right fun _ => and_congr_right fun _ => ?_)
      exact iff_of_true (lt_min_iff.1 hz.2).1.le (lt_min_iff.1 hz.2).2.le
    simp only [rectDeriv, fderivWithin_congr_set h1]
  have hm := hmean (fun p hp q hq => (hk p hp q hq).trans (by gcongr)) hN' (by positivity) hlσ
    (by linarith) hSκ hφC hstart hend
  simp only [hφ, intervalIntegral.integral_const_mul, ← mul_add] at hm
  replace hm := le_of_mul_le_mul_left hm (inv_pos.2 hl)
  have hχc : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have h1 : ∫ t in (0 : ℝ)..1, deriv χ t * h q = h q := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hχ.differentiable (by simp) t) (hχc.intervalIntegrable 0 1), hχ0, hχ1, sub_zero,
      one_mul]
  have h2 : IntervalIntegrable (fun t => deriv χ t * h (v (t, s + T))) volume 0 1 :=
    ((continuousOn_const.mul (hφc _ (right_mem_Icc.2 hs0.le))).congr fun t _ =>
      (mul_inv_cancel_left₀ hl.ne' _).symm).intervalIntegrable_of_Icc zero_le_one
  have h3 : ∫ t in (0 : ℝ)..1, deriv χ t * h q ≤
      ∫ t in (0 : ℝ)..1, (deriv χ t * h (v (t, s + T)) + δ / 2) :=
    intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      ((hχc.mul continuous_const).intervalIntegrable 0 1) (h2.add intervalIntegrable_const)
      fun t ht => by
        have h4 := (hbd (t, s + T) ⟨ht, right_mem_Icc.2 hs0.le⟩).2.1
        have h5 : |deriv χ t * (h (v (t, s + T)) - h q)| ≤ c * (δ / (2 * c)) := by
          rw [abs_mul]
          exact mul_le_mul h4 (hlast t ht).2.le (abs_nonneg _) hc.le
        have h6 : c * (δ / (2 * c)) = δ / 2 := by field_simp
        linarith [neg_le_of_abs_le h5]
  rw [h1, intervalIntegral.integral_add h2 intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] at h3
  linarith

end SeidelSmith

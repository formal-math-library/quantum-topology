/-
Solutions of Floer's equation for structures tamed by an exact form are tamed strips.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Energy
import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution.Basic

/-!
# Solutions for tame structures

Let `e` map a manifold smoothly into a normed space with a one-form `θ` whose exterior derivative
tames a path of almost complex structures on a compact set, and let `θ` be the differential of a
function on each of the two boundary conditions.  The solutions on the strip with values in this
set are tamed strips with common constants, so small squares carry little energy and the whole
energy is bounded by the difference of the actions of the ends.

## Main definitions

* `SeidelSmith.taming e θ A a`: the value of the exterior derivative on `a` and `A a`.
* `SeidelSmith.IsPrimitiveOn θ g T`: on `T` the form `θ` is the differential of `g`.

## Main results

* `SeidelSmith.exists_taming_le`: the constant of taming on a compact set.
* `SeidelSmith.exists_isTamedStrip`: solutions are tamed strips, with common constants.
* `SeidelSmith.exists_small_energy_of_solution`: no bubbles.
* `SeidelSmith.exists_dirichletIntegral_le_of_solution`: the bound on the energy.
-/

open Bundle Set Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : X → W} {θ : W → W →L[ℝ] ℝ}

/-- The exterior derivative of `θ`, pulled back to a manifold, on a tangent vector and its image
under an endomorphism. -/
def taming (e : X → W) (θ : W → W →L[ℝ] ℝ) {x : X}
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (a : TangentSpace 𝓘(ℝ, E) x) : ℝ :=
  curl θ (e x) (derivAt e x a) (derivAt e x (A a))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The derivative of a smooth map depends continuously on the tangent vector. -/
theorem continuous_derivAt (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) :
    Continuous fun a : TangentBundle 𝓘(ℝ, E) X => derivAt e a.1 a.2 :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).continuous.comp
    (he.continuous_tangentMap (by simp))).snd

/-- **One constant of taming on a compact set**, for all structures of a path. -/
theorem exists_taming_le [FiniteDimensional ℝ E] (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hθ : ContDiff ℝ 1 θ)
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J s x) a) :
    ∃ C > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x,
      ‖derivAt e x a‖ ^ 2 ≤ C * taming e θ (J s x) a := by
  have hloc : ∀ q : Icc (0 : ℝ) 1 × X, ∃ C > 0, q.2 ∈ K → ∀ᶠ y in 𝓝 q,
      ∀ a : TangentSpace 𝓘(ℝ, E) y.2, ‖derivAt e y.2 a‖ ^ 2 ≤ C * taming e θ (J y.1 y.2) a := by
    rintro ⟨s₀, x₀⟩
    by_cases hx₀ : x₀ ∈ K
    swap
    · exact ⟨1, one_pos, fun h => absurd h hx₀⟩
    set t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ with ht
    have hx : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hbase : Prod.snd ⁻¹' t.baseSet ∈ 𝓝 (s₀, x₀) :=
      continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hx)
    have hvec : ∀ a : E, ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E =>
        (⟨b.1.2, t.symmL ℝ b.1.2 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ((s₀, x₀), a) := by
      intro a
      have hmem : (x₀, a) ∈ t.target := t.mem_target.2 hx
      have hc : ContinuousAt (fun b : X × E =>
          (⟨b.1, t.symmL ℝ b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (x₀, a) := by
        refine (t.toOpenPartialHomeomorph.continuousAt_symm hmem).congr ?_
        filter_upwards [t.open_target.mem_nhds hmem] with b hb
        refine (Bundle.Trivialization.mk_symm t (t.mem_target.1 hb) b.2).symm.trans ?_
        exact congrArg (Bundle.TotalSpace.mk' E b.1)
          (t.symmL_apply (R := ℝ) (t.mem_target.1 hb) b.2).symm
      exact hc.comp_of_eq (continuous_fst.snd.prodMk continuous_snd).continuousAt rfl
    have hJvec : ∀ a : E, ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E =>
        (⟨b.1.2, J b.1.1 b.1.2 (t.symmL ℝ b.1.2 b.2)⟩ : TangentBundle 𝓘(ℝ, E) X))
        ((s₀, x₀), a) := by
      intro a
      have hc := hJ.2.continuousOn (s₀.1, ⟨x₀, t.symmL ℝ x₀ a⟩) ⟨s₀.2, mem_univ _⟩
      exact hc.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(continuous_subtype_val.comp continuous_fst.fst).continuousAt.prodMk (hvec a),
          Eventually.of_forall fun b => ⟨b.1.1.2, mem_univ _⟩⟩)
    have hθe : ∀ a : E, ContinuousAt (fun b : (Icc (0 : ℝ) 1 × X) × E =>
        fderiv ℝ θ (e b.1.2)) ((s₀, x₀), a) := fun a =>
      ((hθ.continuous_fderiv one_ne_zero).comp (he.continuous.comp continuous_fst.snd)).continuousAt
    have hder := continuous_derivAt he
    obtain ⟨C, hC0, hC⟩ := exists_eventually_forall_le_mul (x₀ := (s₀, x₀)) (F := E) hbase
      (f := fun b => ‖derivAt e b.1.2 (t.symmL ℝ b.1.2 b.2)‖ ^ 2)
      (h := fun b => taming e θ (J b.1.1 b.1.2) (t.symmL ℝ b.1.2 b.2)) (R := univ)
      (fun a => ((hder.continuousAt.comp (hvec a)).norm).pow 2)
      (fun a => (((hθe a).clm_apply (hder.continuousAt.comp (hvec a))).clm_apply
        (hder.continuousAt.comp (hJvec a))).sub (((hθe a).clm_apply
        (hder.continuousAt.comp (hJvec a))).clm_apply (hder.continuousAt.comp (hvec a))))
      (fun a ha => absurd (mem_univ _) ha) (fun x _ v c h => h)
      (fun x _ v c => by
        dsimp only
        rw [map_smul, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs])
      (fun x _ v c => by
        dsimp only [taming, curl]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring)
      (fun v hv _ => hpos s₀ s₀.2 x₀ hx₀ _ fun h0 => hv (by
        have := t.continuousLinearMapAt_symmL (R := ℝ) hx v
        rw [h0, map_zero] at this
        exact this.symm))
    refine ⟨C, hC0, fun _ => ?_⟩
    filter_upwards [hC, hbase] with y hy hyb a
    have h := hy (t.continuousLinearMapAt ℝ y.2 a) (mem_univ _)
    simp only [t.symmL_continuousLinearMapAt hyb] at h
    exact h
  choose C hC0 hC using hloc
  obtain ⟨F, hcov⟩ := (isCompact_univ.prod hK).elim_nhds_subcover' _ fun q hq => hC q hq.2
  have hsum : ∀ q ∈ F, C q.1 ≤ 1 + ∑ q ∈ F, C q.1 := fun q hq => by
    linarith [Finset.single_le_sum (fun p (_ : p ∈ F) => (hC0 p.1).le) hq]
  refine ⟨1 + ∑ q ∈ F, C q.1, ?_, fun s hs x hx a => ?_⟩
  · linarith [Finset.sum_nonneg fun p (_ : p ∈ F) => (hC0 p.1).le]
  obtain ⟨q, hq, hqx⟩ := mem_iUnion₂.1 (hcov (a := (⟨s, hs⟩, x)) ⟨mem_univ _, hx⟩)
  refine (hqx a).trans (mul_le_mul_of_nonneg_right (hsum q hq) ?_)
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hqx a)) (hC0 q.1)

/-- **Solutions for tame structures are tamed strips.** -/
theorem isTamedStrip_of_solution (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {T₀ T₁ : Set X}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {v : ℝ × ℝ → X} (hv : IsStripSolution T₀ T₁ J univ v)
    (hsq : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      J z (v z) (J z (v z) a) = -a) {B C : ℝ}
    (hB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖θ (e (v z))‖ ≤ B)
    (hC : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      ‖derivAt e (v z) a‖ ^ 2 ≤ C * taming e θ (J z (v z)) a) :
    IsTamedStrip θ B (2 * C) (e ∘ v) where
  contDiffOn := by
    have := he.comp_contMDiffOn hv.contMDiffOn
    rw [univ_inter] at this
    exact (contMDiffOn_iff_contDiffOn.1 this).of_le (WithTop.coe_le_coe.2 le_top)
  norm_le := hB
  tamed z hz := by
    have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z :=
      (hv.contMDiffOn.contMDiffAt (inter_mem univ_mem
        (Icc_prod_univ_mem_nhds hz))).mdifferentiableAt (by simp)
    have hder : ∀ ξ : ℝ × ℝ, fderiv ℝ (e ∘ v) z ξ =
        derivAt e (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z ξ) := fun ξ => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp z ((he (v z)).mdifferentiableAt (by simp)) hvd]
      rfl
    have heq := hv.equation z ⟨mem_univ _, hz⟩
    set a := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (1, 0)
    set b := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z (0, 1)
    have hb : J z (v z) b = -a := (neg_eq_of_add_eq_zero_right heq).symm
    have ha : J z (v z) a = b := by
      rw [← neg_neg a, ← hb, map_neg, hsq z hz, neg_neg]
    have h1 := hC z hz a
    have h2 := hC z hz b
    rw [taming, ha] at h1
    rw [taming, hb, map_neg] at h2
    rw [hder, hder]
    simp only [curl, map_neg, neg_apply, Function.comp_apply] at h1 h2 ⊢
    linarith

/-- The velocity along an edge that lies in `T` is in the tangent cone of the image of `T`. -/
theorem stripDeriv_mem_tangentConeAt {u : ℝ × ℝ → W} {T : Set W} {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ))
    (hT : ∀ t, u (σ, t) ∈ T) (t : ℝ) :
    stripDeriv u (0, 1) (σ, t) ∈ tangentConeAt ℝ T (u (σ, t)) := by
  have hd := (hu.differentiableOn (by norm_num) (σ, t) ⟨hσ, mem_univ _⟩).hasFDerivWithinAt
  have hc : HasDerivWithinAt (fun t' : ℝ => ((σ, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) univ t :=
    (hasDerivWithinAt_const t univ σ).prodMk (hasDerivWithinAt_id t univ)
  have hcomp := hd.comp_hasDerivWithinAt t hc fun t' _ => mk_mem_prod hσ (mem_univ _)
  have h := hcomp.hasFDerivWithinAt.mapsTo_tangent_cone
    (tangentConeAt_univ (𝕜 := ℝ) (x := t) ▸ mem_univ (1 : ℝ))
  have hsub : (u ∘ fun t' => (σ, t')) '' univ ⊆ T := by
    rintro _ ⟨t', -, rfl⟩
    exact hT t'
  simpa [stripDeriv] using tangentConeAt_mono hsub h

/-- Subtracting a differential does not change the exterior derivative. -/
theorem curl_sub_fderiv (hθ : ContDiff ℝ 1 θ) {g : W → ℝ} (hg : ContDiff ℝ 2 g) :
    curl (fun y => θ y - fderiv ℝ g y) = curl θ := by
  funext y a b
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
  have hs := hg.contDiffAt (x := y) |>.isSymmSndFDerivAt (by simp)
  rw [curl, curl, fderiv_fun_sub (hθ.differentiable one_ne_zero y) hd]
  simp only [sub_apply, hs.eq a b]
  ring

/-- A tamed strip stays tamed when a differential is subtracted from the form. -/
theorem IsTamedStrip.sub_fderiv {B B' C : ℝ} {u : ℝ × ℝ → W} (h : IsTamedStrip θ B C u)
    (hθ : ContDiff ℝ 1 θ) {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (hB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖θ (u z) - fderiv ℝ g (u z)‖ ≤ B') :
    IsTamedStrip (fun y => θ y - fderiv ℝ g y) B' C u :=
  ⟨h.contDiffOn, hB, by rw [curl_sub_fderiv hθ hg]; exact h.tamed⟩

/-- On the subset `T` of a normed space the one-form `θ` is the differential of `g`. -/
def IsPrimitiveOn (θ : W → W →L[ℝ] ℝ) (g : W → ℝ) (T : Set W) : Prop :=
  ∀ y ∈ T, ∀ w ∈ tangentConeAt ℝ T y, θ y w = fderiv ℝ g y w

/-- The constants for all solutions with values in a compact set. -/
theorem exists_isTamedStrip [FiniteDimensional ℝ E] (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    (hθ : ContDiff ℝ 1 θ) {T₀ T₁ : Set X}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J s x) a) {g₀ g₁ : W → ℝ} (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
    (h₀ : IsPrimitiveOn θ g₀ (e '' T₀)) (h₁ : IsPrimitiveOn θ g₁ (e '' T₁)) :
    ∃ B > 0, ∃ C > 0, ∀ v, IsStripSolution T₀ T₁ (fun z => J z.1) univ v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) →
      IsTamedStrip (fun y => θ y - fderiv ℝ g₀ y) B C (e ∘ v) ∧
      IsTamedStrip (fun y => θ y - fderiv ℝ g₁ y) B C (e ∘ v) ∧
      (∀ t : ℝ, (θ (e (v (0, t))) - fderiv ℝ g₀ (e (v (0, t))))
        (stripDeriv (e ∘ v) (0, 1) (0, t)) = 0) ∧
      ∀ t : ℝ, (θ (e (v (1, t))) - fderiv ℝ g₁ (e (v (1, t))))
        (stripDeriv (e ∘ v) (0, 1) (1, t)) = 0 := by
  obtain ⟨C, hC, hCK⟩ := exists_taming_le he hθ hJ hK hpos
  have hbd : ∀ f : W → W →L[ℝ] ℝ, Continuous f → ∃ B, ∀ x ∈ K, ‖f (e x)‖ ≤ B := fun f hf =>
    (hK.exists_bound_of_continuousOn (hf.comp he.continuous).continuousOn)
  obtain ⟨B, hB⟩ := hbd θ hθ.continuous
  obtain ⟨B₀, hB₀⟩ := hbd _ (hθ.continuous.sub (hg₀.continuous_fderiv two_ne_zero))
  obtain ⟨B₁, hB₁⟩ := hbd _ (hθ.continuous.sub (hg₁.continuous_fderiv two_ne_zero))
  refine ⟨max 1 (max B₀ B₁), lt_max_of_lt_left one_pos, 2 * C, by positivity,
    fun v hv hvK => ?_⟩
  have h := isTamedStrip_of_solution he hv (fun z hz a => hJ.1 z.1 (Ioo_subset_Icc_self hz.1) _ a)
    (fun z hz => hB _ (hvK z hz)) fun z hz a =>
      hCK z.1 (Ioo_subset_Icc_self hz.1) _ (hvK z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩) a
  have hedge : ∀ {σ : ℝ} {T : Set X} {g : W → ℝ}, σ ∈ Icc (0 : ℝ) 1 → (∀ t, v (σ, t) ∈ T) →
      IsPrimitiveOn θ g (e '' T) → ∀ t : ℝ, (θ (e (v (σ, t))) - fderiv ℝ g (e (v (σ, t))))
        (stripDeriv (e ∘ v) (0, 1) (σ, t)) = 0 := fun hσ hT hg t => by
    rw [sub_apply, sub_eq_zero]
    exact hg _ (mem_image_of_mem e (hT t)) _ (stripDeriv_mem_tangentConeAt hσ h.contDiffOn
      (fun t => mem_image_of_mem e (hT t)) t)
  exact ⟨h.sub_fderiv hθ hg₀ fun z hz => (hB₀ _ (hvK z hz)).trans
      ((le_max_left _ _).trans (le_max_right _ _)),
    h.sub_fderiv hθ hg₁ fun z hz => (hB₁ _ (hvK z hz)).trans
      ((le_max_right _ _).trans (le_max_right _ _)),
    hedge (by simp) (fun t => hv.edge_zero t (mem_univ _)) h₀,
    hedge (by simp) (fun t => hv.edge_one t (mem_univ _)) h₁⟩

/-- **No bubbles.**  Small squares carry little energy, uniformly in the solutions with values in a
compact set and with exact boundary conditions. -/
theorem exists_small_energy_of_solution [FiniteDimensional ℝ E]
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hθ : ContDiff ℝ 1 θ) {T₀ T₁ : Set X}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J s x) a) {g₀ g₁ : W → ℝ} (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
    (h₀ : IsPrimitiveOn θ g₀ (e '' T₀)) (h₁ : IsPrimitiveOn θ g₁ (e '' T₁)) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ v, IsStripSolution T₀ T₁ (fun z => J z.1) univ v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ Metric.closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨B, hB, C, hC, h⟩ := exists_isTamedStrip he hθ hJ hK hpos hg₀ hg₁ h₀ h₁
  obtain ⟨r, hr, hmain⟩ := exists_small_energy (W := W) hB hC hη
  refine ⟨r, hr, fun v hv hvK => ?_⟩
  obtain ⟨ht₀, ht₁, he₀, he₁⟩ := h v hv hvK
  exact hmain (hθ.sub (hg₀.fderiv_right (by norm_num))) (hθ.sub (hg₁.fderiv_right (by norm_num)))
    ht₀ ht₁ he₀ he₁

/-- **The energy is bounded by the actions of the ends**, uniformly in the solutions with values in
a compact set and with exact boundary conditions. -/
theorem exists_dirichletIntegral_le_of_solution [FiniteDimensional ℝ E]
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hθ : ContDiff ℝ 1 θ) {T₀ T₁ : Set X}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {K : Set X} (hK : IsCompact K)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
      0 < taming e θ (J s x) a) {g₀ g₁ : W → ℝ} (hg₀ : ContDiff ℝ 2 g₀) (hg₁ : ContDiff ℝ 2 g₁)
    (h₀ : IsPrimitiveOn θ g₀ (e '' T₀)) (h₁ : IsPrimitiveOn θ g₁ (e '' T₁)) :
    ∃ C > 0, ∀ v, IsStripSolution T₀ T₁ (fun z => J z.1) univ v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ K) →
      (∃ G, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G) → ∀ p q : W,
      (∀ ε > 0, ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (s, t))) p < ε) →
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, dist (e (v (s, t))) q < ε) →
      dirichletIntegral (e ∘ v) univ ≤
        ENNReal.ofReal (C * (g₁ q - g₀ q - (g₁ p - g₀ p))) := by
  obtain ⟨B, hB, C, hC, h⟩ := exists_isTamedStrip he hθ hJ hK hpos hg₀ hg₁ h₀ h₁
  refine ⟨2 * C, by positivity, fun v hv hvK ⟨G, hG⟩ p q hp hq => ?_⟩
  obtain ⟨ht₀, -, he₀, he₁⟩ := h v hv hvK
  refine ht₀.dirichletIntegral_le_of_ends (g := fun y => g₁ y - g₀ y) hC
    (hθ.sub (hg₀.fderiv_right (by norm_num)))
    ((hg₁.sub hg₀).differentiable two_ne_zero) he₀ (fun t => ?_)
    (G := G * ‖((1 : ℝ), (0 : ℝ))‖) (fun z hz => ?_) hp hq
  · rw [fderiv_fun_sub (hg₁.differentiable two_ne_zero _) (hg₀.differentiable two_ne_zero _)]
    have := he₁ t
    simp only [sub_apply, Function.comp_apply] at this ⊢
    linarith
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hG z hz) (norm_nonneg _))

end SeidelSmith

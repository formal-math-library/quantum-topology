/-
Compatible almost complex structures near a given one, in charts.
-/
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ConjugatedStructures
import Canon.Lemmas.FloerApplications.Taubes.Regularity.UniformDifferences

/-!
# Structures near a given one, in charts

The compatible almost complex structures near a given one, and their derivatives, are near it on
the compact subsets of a chart.  The structures conjugated by the exponentials of finitely many
fields of endomorphisms differ by the commutators with these fields, up to small errors.

## Main definitions

* `FarFloer.Taubes.chartEndomorphism J x₀`: a field of endomorphisms in the chart at `x₀`.

## Main results

* `FarFloer.Taubes.eventually_norm_chartEndomorphism_sub_le`: structures near a given one.
* `FarFloer.Taubes.exists_forall_norm_chartEndomorphism_sub_le`: conjugated structures.
-/

open EmbeddedContact Filter GaugeAnalysis.CompatibleStructure HeegaardFloer Metric Set
open FloerAnalysis
open FloerAnalysis.PathSpace (chartDomain coeffDeriv)
open HeegaardFloer.PathCoefficients (coefficients)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The endomorphisms `J` of the tangent spaces in the chart at `x₀`. -/
def chartEndomorphism (J : EndomorphismField (𝓡 3) M) (x₀ : M) (y : Space) : Space →L[ℝ] Space :=
  let x := (extChartAt (𝓡 3) x₀).symm y
  (tangentCoordChange (𝓡 3) x x₀ x).comp
    ((show Space →L[ℝ] Space from J x).comp (tangentCoordChange (𝓡 3) x₀ x x))

variable {x₀ : M} {K : Set Space} {ε : ℝ}

private theorem norm_apply_sub_le {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    {A B : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) G} (h : dist A B < ε) (m : Fin k → V) :
    ‖B m - A m‖ ≤ ε * ∏ i, ‖m i‖ := by
  rw [dist_comm, dist_eq_norm] at h
  exact ((B - A).le_opNorm m).trans
    (mul_le_mul_of_nonneg_right h.le (Finset.prod_nonneg fun _ _ => norm_nonneg _))

/-- **Structures near a given one** are near it in charts, with their derivatives. -/
theorem eventually_norm_chartEndomorphism_sub_le
    (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) (hε : 0 < ε) : ∀ᶠ J' in 𝓝 J, ∀ y ∈ K,
      ‖chartEndomorphism J'.1 x₀ y - chartEndomorphism J.1 x₀ y‖ ≤ ε ∧
      ‖fderiv ℝ (chartEndomorphism J'.1 x₀) y - fderiv ℝ (chartEndomorphism J.1 x₀) y‖ ≤ ε := by
  have h0 := PathSpace.tendsto_nhds_iff.1 ((continuous_subtype_val.comp
    isInducing_constPath.continuous).tendsto J) x₀
  have hK' : IsCompact ({(1 / 2 : ℝ)} ×ˢ K) := isCompact_singleton.prod hK
  have hKs : {(1 / 2 : ℝ)} ×ˢ K ⊆ chartDomain Space x₀ :=
    prod_mono (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩) hKt
  filter_upwards [PathSpace.tendstoUniformlyOn_deriv_iff.1 (h0 0 _ hK' hKs) ε hε,
    PathSpace.tendstoUniformlyOn_deriv_iff.1 (h0 1 _ hK' hKs) ε hε] with J' h1 h2 y hy
  have hp : ((1 / 2, y) : ℝ × Space) ∈ {(1 / 2 : ℝ)} ×ˢ K := ⟨rfl, hy⟩
  have hc (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :
      coefficients (fun _ => J.1) x₀ =ᶠ[𝓝 (1 / 2, y)] fun p => chartEndomorphism J.1 x₀ p.2 := by
    filter_upwards [((isOpen_extChartAt_target (I := 𝓡 3) x₀).preimage
      continuous_snd).mem_nhds (hKt hy)] with p hp using coefficients_const J.1 x₀ hp
  have hs : chartDomain Space x₀ ∈ 𝓝 ((1 / 2, y) : ℝ × Space) :=
    prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      ((isOpen_extChartAt_target x₀).mem_nhds (hKt hy))
  have hu : UniqueDiffWithinAt ℝ (chartDomain Space x₀) ((1 / 2, y) : ℝ × Space) :=
    uniqueDiffWithinAt_of_mem_nhds hs
  constructor
  · have h3 : ‖coefficients (fun _ => J'.1) x₀ (1 / 2, y) -
        coefficients (fun _ => J.1) x₀ (1 / 2, y)‖ ≤ ε * ∏ i : Fin 0, _ :=
      norm_apply_sub_le (h1 _ hp) ![]
    rwa [(hc _).self_of_nhds, (hc _).self_of_nhds, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one] at h3
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun a => ?_
    have h5 (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :
        coeffDeriv (fun _ => J.1) x₀ 1 (1 / 2, y) (fun _ => (0, a)) =
          fderiv ℝ (chartEndomorphism J.1 x₀) y a := by
      have h6 : DifferentiableAt ℝ (chartEndomorphism J.1 x₀) y :=
        ((J.2.1 x₀).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
          (hKt hy))).differentiableAt (by simp)
      refine (iteratedFDerivWithin_one_apply hu _).trans ?_
      rw [fderivWithin_of_mem_nhds hs, (hc J).fderiv_eq]
      exact congrArg (fun L => L (0, a)) (h6.hasFDerivAt.comp (f := Prod.snd)
        ((1 / 2, y) : ℝ × Space) hasFDerivAt_snd).fderiv
    have h3 := norm_apply_sub_le (h2 _ hp) fun _ => (0, a)
    refine (congrArg norm (congrArg₂ (· - ·) (h5 J') (h5 J)).symm).trans_le (h3.trans_eq ?_)
    simp

theorem chartEndomorphism_eq (J : EndomorphismField (𝓡 3) M) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    chartEndomorphism J x₀ y = coefficients (fun _ => J) x₀ (0, y) :=
  (coefficients_const J x₀ (p := ((0 : ℝ), y)) hy).symm

variable {q : ℕ}

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The derivative of the conjugation by exponentials. -/
theorem fderiv_expConj_apply (L N : E →L[ℝ] E) :
    fderiv ℝ (fun N => expConj N L) 0 N = N.comp L - L.comp N := by
  have h1 : HasFDerivAt (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) (1 : (E →L[ℝ] E) →L[ℝ] _) 0 :=
    hasFDerivAt_exp_zero
  have h2 : HasFDerivAt (fun N : E →L[ℝ] E => NormedSpace.exp (-N))
      (-ContinuousLinearMap.id ℝ (E →L[ℝ] E)) 0 := by
    rw [← neg_zero] at h1
    exact h1.comp 0 (hasFDerivAt_id 0).neg
  have h3 := h1.clm_comp ((hasFDerivAt_const L 0).clm_comp h2)
  refine (congrArg (fun D => D N) h3.fderiv).trans ?_
  simp [ContinuousLinearMap.one_def, sub_eq_neg_add]

/-- **Conjugates by exponentials** near the identity: the differences are nearly commutators. -/
theorem exists_forall_norm_expConj_sub_le {C : Set ((Fin q → E →L[ℝ] E) × (E →L[ℝ] E))}
    (hC : IsCompact C) (hε : 0 < ε) : ∃ r > 0, ∀ p ∈ C, ∀ L ∈ ball p.2 r,
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin q)) r, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin q)) r,
        ‖expConj (∑ i, y i • p.1 i) L - expConj (∑ i, x i • p.1 i) L -
          ∑ i, (y - x) i • ((p.1 i).comp p.2 - p.2.comp (p.1 i))‖ ≤ ε * ‖y - x‖ := by
  set f : EuclideanSpace ℝ (Fin q) × (Fin q → E →L[ℝ] E) × (E →L[ℝ] E) → E →L[ℝ] E :=
    fun z => expConj (∑ i, z.1 i • z.2.1 i) z.2.2
  have hs : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin q) × (Fin q → E →L[ℝ] E) × (E →L[ℝ] E) =>
      ∑ i, z.1 i • z.2.1 i := ContDiff.sum fun i _ => by fun_prop
  have hf : ContDiff ℝ ∞ f := contDiff_expConj.comp (hs.prodMk (by fun_prop))
  obtain ⟨r, hr, h⟩ := exists_forall_norm_sub_sub_fderiv_le isOpen_univ hf.contDiffOn
    ((isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin q)))).prod hC) (subset_univ _) hε
  refine ⟨r, hr, fun p hp L hL x hx y hy => ?_⟩
  have hb {x : EuclideanSpace ℝ (Fin q)} (hx : x ∈ ball 0 r) : (x, p.1, L) ∈
      ball ((0, p) : EuclideanSpace ℝ (Fin q) × (Fin q → E →L[ℝ] E) × (E →L[ℝ] E)) r := by
    rw [← ball_prod_same]
    refine ⟨hx, ?_⟩
    rw [← Prod.mk.eta (p := p), ← ball_prod_same]
    exact ⟨mem_ball_self hr, hL⟩
  have h1 := (h (0, p) ⟨rfl, hp⟩ _ (hb hx) _ (hb hy)).2
  have h2 : ((y, p.1, L) : EuclideanSpace ℝ (Fin q) × (Fin q → E →L[ℝ] E) × (E →L[ℝ] E)) -
      (x, p.1, L) = (y - x, 0) := by simp
  have h3 : ‖((y - x, 0) : EuclideanSpace ℝ (Fin q) × (Fin q → E →L[ℝ] E) × (E →L[ℝ] E))‖ =
      ‖y - x‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have h4 : fderiv ℝ f (0, p) (y - x, 0) =
      ∑ i, (y - x) i • ((p.1 i).comp p.2 - p.2.comp (p.1 i)) := by
    have h5 := ((hf.differentiable (by simp) (0, p)).hasFDerivAt.comp (f := fun x => (x, p)) 0
      (hasFDerivAt_prodMk_left (0 : EuclideanSpace ℝ (Fin q)) p)).fderiv
    let S : EuclideanSpace ℝ (Fin q) →L[ℝ] E →L[ℝ] E :=
      ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).smulRight (p.1 i)
    have hS (x : EuclideanSpace ℝ (Fin q)) : S x = ∑ i, x i • p.1 i := by
      simp [S]
    have h6 : HasFDerivAt (fun N => expConj N p.2) (fderiv ℝ (fun N => expConj N p.2) 0) (S 0) := by
      rw [map_zero]
      exact ((contDiff_expConj.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) 0).hasFDerivAt
    have h7 := h6.comp (0 : EuclideanSpace ℝ (Fin q)) S.hasFDerivAt
    have h8 : (fun N => expConj N p.2) ∘ S = f ∘ fun x => (x, p) :=
      funext fun x => congrArg (fun N => expConj N p.2) (hS x)
    rw [h8] at h7
    have h9 := congrArg (fun D => D (y - x)) (h5.symm.trans h7.fderiv)
    refine Eq.trans (by simp) (h9.trans ?_)
    change fderiv ℝ (fun N => expConj N p.2) 0 (S (y - x)) = _
    rw [fderiv_expConj_apply, hS]
    ext w
    simp [Finset.sum_sub_distrib, smul_sub, map_sum]
  rwa [h2, h3, h4] at h1

end Conjugation

variable {B : Fin q → EndomorphismField (𝓡 3) M}

/-- Conjugated structures in a chart. -/
theorem chartEndomorphism_expConj (x : Fin q → ℝ) {J J' : M → Space →L[ℝ] Space}
    {B : Fin q → M → Space →L[ℝ] Space}
    (h : ∀ z, J' z = expConj (∑ i, x i • B i z) (J z)) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) : chartEndomorphism J' x₀ y =
      expConj (∑ i, x i • chartEndomorphism (B i) x₀ y) (chartEndomorphism J x₀ y) := by
  have h1 := coefficients_expConj (B := B) x J x₀ (p := ((0 : ℝ), y)) hy
  rw [← funext h] at h1
  refine (chartEndomorphism_eq J' hy).trans (h1.trans ?_)
  rw [chartEndomorphism_eq J hy]
  refine congrArg (fun N => expConj N (coefficients (fun _ => J) x₀ (0, y)))
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [chartEndomorphism_eq (B i) hy]

/-- **Conjugated structures in a chart**: the differences are nearly commutators. -/
theorem exists_forall_norm_chartEndomorphism_sub_le (hB : ∀ i, IsStructureField α (B i))
    (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) (hε : 0 < ε) : ∃ r > 0,
      ∀ J₁ J' J'' : M → Space →L[ℝ] Space, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin q)) r,
      ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin q)) r,
      (∀ z, J' z = expConj (∑ i, x i • (show Space →L[ℝ] Space from B i z)) (J₁ z)) →
      (∀ z, J'' z = expConj (∑ i, x' i • (show Space →L[ℝ] Space from B i z)) (J₁ z)) → ∀ y ∈ K,
      ‖chartEndomorphism J₁ x₀ y - chartEndomorphism J.1 x₀ y‖ < r →
        ‖chartEndomorphism J'' x₀ y - chartEndomorphism J' x₀ y - ∑ i, (x' - x) i •
          ((chartEndomorphism (B i) x₀ y).comp (chartEndomorphism J.1 x₀ y) -
            (chartEndomorphism J.1 x₀ y).comp (chartEndomorphism (B i) x₀ y))‖ ≤ ε * ‖x' - x‖ := by
  have hc : ContinuousOn (fun y => ((fun i => chartEndomorphism (B i) x₀ y),
      chartEndomorphism J.1 x₀ y)) K :=
    (continuousOn_pi.2 fun i => ((hB i).contDiffOn x₀).continuousOn.mono hKt).prodMk
      ((J.2.1 x₀).continuousOn.mono hKt)
  obtain ⟨r, hr, h⟩ := exists_forall_norm_expConj_sub_le (hK.image_of_continuousOn hc) hε
  refine ⟨r, hr, fun J₁ J' J'' x hx x' hx' h1 h2 y hy h3 => ?_⟩
  rw [chartEndomorphism_expConj x h1 (hKt hy), chartEndomorphism_expConj x' h2 (hKt hy)]
  exact h _ (mem_image_of_mem _ hy) _ (mem_ball_iff_norm.2 h3) x hx x' hx'

/-- In a chart the endomorphisms are conjugated by the derivative of the chart. -/
theorem exists_chartEndomorphism_eq {y : Space} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ u : (Space →L[ℝ] Space)ˣ, ∀ L : M → Space →L[ℝ] Space,
      chartEndomorphism L x₀ y = u * L ((extChartAt (𝓡 3) x₀).symm y) * ↑u⁻¹ := by
  obtain ⟨u, hu⟩ := exists_coefficients_eq x₀ (p := ((0 : ℝ), y)) hy
  exact ⟨u, fun L => (chartEndomorphism_eq L hy).trans (hu L)⟩

/-- The structures of the symplectisation differ by endomorphisms of the tangent spaces of the
manifold. -/
theorem structureInChart_sub_apply (J J' : M → Space →L[ℝ] Space) (x₀ : M) (y : Space)
    (w : ℝ × Space) : structureInChart α J' x₀ y w - structureInChart α J x₀ y w =
      (0, chartEndomorphism J' x₀ y w.2 - chartEndomorphism J x₀ y w.2) := by
  simp [structureInChart, complexStructure, chartEndomorphism]

/-- Endomorphisms that kill the Reeb vectors are determined on the contact planes. -/
theorem apply_complex_complex {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α)
    {J : M → Space →L[ℝ] Space} (hJ : IsCompatibleStructure α J) {x : M} {L : Space →L[ℝ] Space}
    (hL : ∀ w, Manifold3.IsReebVector α x w → L w = 0) (w : Space) : L (J x (J x w)) = -L w := by
  obtain ⟨R, hR⟩ : ∃ R : Space, Manifold3.IsReebVector α x R := ⟨_, isReebVector_reebVector hα x⟩
  have h1 : contactCovector α x R = 1 := (contactCovector_apply x R).trans hR.1
  set a := contactCovector α x w
  have h2 : J x (J x (w - a • R)) = -(w - a • R) :=
    (hJ.2.2.2 x (w - a • R) ((contactCovector_apply x _).symm.trans (by
      rw [map_sub, map_smul, h1]
      simp [a]))).1
  have h3 : J x R = 0 := hJ.2.1 x R hR
  rw [map_sub, map_smul, h3, smul_zero, sub_zero] at h2
  rw [h2, map_neg, map_sub, map_smul, hL R hR, smul_zero, sub_zero]

theorem chartEndomorphism_complex_complex {o : Manifold.Orientation (𝓡 3) M}
    (hα : Manifold3.IsContactForm o α) {J L : M → Space →L[ℝ] Space}
    (hJ : IsCompatibleStructure α J) (hL : ∀ x w, Manifold3.IsReebVector α x w → L x w = 0)
    {y : Space} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) (w : Space) : chartEndomorphism L x₀ y
      (chartEndomorphism J x₀ y (chartEndomorphism J x₀ y w)) = -chartEndomorphism L x₀ y w := by
  obtain ⟨u, hu⟩ := exists_chartEndomorphism_eq hy
  have h1 (w : Space) : (u⁻¹ : (Space →L[ℝ] Space)ˣ).1 (u.1 w) = w :=
    DFunLike.congr_fun u.inv_mul w
  rw [hu, hu]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, h1]
  rw [apply_complex_complex hα hJ (hL _), map_neg]

end FarFloer.Taubes

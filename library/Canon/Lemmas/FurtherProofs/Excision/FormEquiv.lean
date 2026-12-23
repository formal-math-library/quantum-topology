/-
Forms over a bifold under isomorphisms of bundles, as linear equivalences.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ExtendForms
import Canon.Lemmas.FurtherProofs.Excision.ExtendedRotations
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConjugatedForms

/-!
# Isomorphisms of bundles as linear equivalences

An isomorphism of bundles, extended by the identity outside the domains of the charts, acts on all
functions on the charts.  So it is a linear equivalence of forms, and it carries the extensions of
operators of first order to such.

## Main definitions

* `FarTopology.Excision.oneFormEquiv`, `FarTopology.Excision.valueEquiv`: the linear equivalences.

## Main results

* `FarTopology.Excision.selfDual_conj`: self-dual parts.
* `FarTopology.Excision.extendForms_oneFormEquiv`: extensions of operators.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

noncomputable section

namespace FarTopology.Excision

section Extension

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A}

/-- An isomorphism of bundles as a linear equivalence of one-forms. -/
def oneFormEquiv (hτ : P.IsBundleIso Q τ) : FrameOneForm A ≃ₗ[ℝ] FrameOneForm A where
  toFun := conjForm (extendByOne τ)
  map_add' u v := by
    funext i x μ
    simp only [conjForm, Pi.add_apply, mul_add, add_mul]
  map_smul' r u := by
    funext i x μ
    simp only [conjForm, Pi.smul_apply, mul_smul_end3, smul_mul_end3, RingHom.id_apply]
  invFun := conjForm (extendByOne fun i x => star (τ i x))
  left_inv u := funext fun i => funext fun x => funext fun _ => star_extendByOne_conj hτ i x _
  right_inv u := funext fun i => funext fun x => funext fun _ => extendByOne_conj_star hτ i x _

/-- An isomorphism of bundles as a linear equivalence of pairs of a section and a two-form. -/
def valueEquiv (hτ : P.IsBundleIso Q τ) :
    (FrameZeroForm A × FrameTwoForm A) ≃ₗ[ℝ] FrameZeroForm A × FrameTwoForm A where
  toFun v := (conjSection (extendByOne τ) v.1, conjTwoForm (extendByOne τ) v.2)
  map_add' u v := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => ?_) <;>
    simp only [conjSection, conjTwoForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul]
  map_smul' r u := by
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => funext fun ν => ?_) <;>
    simp only [conjSection, conjTwoForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      mul_smul_end3, smul_mul_end3, RingHom.id_apply]
  invFun v := (conjSection (extendByOne fun i x => star (τ i x)) v.1,
    conjTwoForm (extendByOne fun i x => star (τ i x)) v.2)
  left_inv v := Prod.ext (funext fun i => funext fun x => star_extendByOne_conj hτ i x _)
    (funext fun i => funext fun x => funext fun _ => funext fun _ => star_extendByOne_conj hτ i x _)
  right_inv v := Prod.ext (funext fun i => funext fun x => extendByOne_conj_star hτ i x _)
    (funext fun i => funext fun x => funext fun _ => funext fun _ => extendByOne_conj_star hτ i x _)

end Extension

open Classical in
/-- A value which is determined by a property is carried along a bijection. -/
theorem dite_choose_eq {V V' : Type*} [Zero V] [Zero V'] (e : V ≃ V') (h0 : e 0 = 0)
    {R : V → Prop} {R' : V' → Prop} (h : ∀ v, R' (e v) ↔ R v) :
    (if h : ∃! v, R' v then h.choose else 0) = e (if h : ∃! v, R v then h.choose else 0) := by
  have h2 : (∃! v, R v) ↔ ∃! v, R' v := e.existsUnique_congr fun v => (h v).symm
  by_cases h1 : ∃! v, R v
  · rw [dif_pos h1, dif_pos (h2.1 h1)]
    exact (h2.1 h1).unique (h2.1 h1).choose_spec.1 ((h _).2 h1.choose_spec.1)
  · rw [dif_neg h1, dif_neg (mt h2.2 h1), h0]

/-! ### Conjugations as continuous linear maps -/

set_option maxSynthPendingDepth 3 in
/-- A conjugation of endomorphisms. -/
private def conjMap (T : End3) : End3 →L[ℝ] End3 :=
  (ContinuousLinearMap.mul ℝ End3 T).comp ((ContinuousLinearMap.mul ℝ End3).flip (star T))

private theorem conjMap_apply (T x : End3) : conjMap T x = T * x * star T :=
  (mul_assoc T x (star T)).symm

set_option maxSynthPendingDepth 3 in
private theorem contDiff_conjMap : ContDiff ℝ ∞ conjMap :=
  (ContinuousLinearMap.mul ℝ End3).contDiff.clm_comp
    ((ContinuousLinearMap.mul ℝ End3).flip.contDiff.comp BifoldConnection.contDiff_star)

/-- A linear map acting on each component. -/
private def onComponents {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : F →L[ℝ] F) :
    (Fin 4 → F) →L[ℝ] Fin 4 → F :=
  .pi fun μ => L.comp (.proj μ)

private theorem contDiff_onComponents {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : End3 → F →L[ℝ] F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun T => onComponents (f T) :=
  contDiff_clm_apply_iff.2 fun _ => contDiff_pi.2 fun _ => hf.clm_apply contDiff_const

/-- A conjugation of the components of a one-form. -/
def conjFormMap (T : End3) : (Fin 4 → End3) →L[ℝ] Fin 4 → End3 :=
  onComponents (conjMap T)

theorem contDiff_conjFormMap : ContDiff ℝ ∞ conjFormMap :=
  contDiff_onComponents contDiff_conjMap

/-- A conjugation of the components of a pair of a section and a two-form. -/
def conjValueMap (T : End3) :
    End3 × (Fin 4 → Fin 4 → End3) →L[ℝ] End3 × (Fin 4 → Fin 4 → End3) :=
  (conjMap T).prodMap (onComponents (onComponents (conjMap T)))

theorem contDiff_conjValueMap : ContDiff ℝ ∞ conjValueMap :=
  contDiff_clm_apply_iff.2 fun _ => (contDiff_conjMap.clm_apply contDiff_const).prodMk
    ((contDiff_onComponents (contDiff_onComponents contDiff_conjMap)).clm_apply contDiff_const)

/-! ### Operators of first order -/

/-- Functions which differ at most by multiples converge uniformly, too. -/
private theorem tendstoUniformlyOn_of_le {X F G : Type*} [SeminormedAddCommGroup F]
    [SeminormedAddCommGroup G] {C : Set X} {K : ℝ} {f : ℕ → X → F} {f₀ : X → F} {g : ℕ → X → G}
    {g₀ : X → G} (h : TendstoUniformlyOn f f₀ atTop C)
    (hg : ∀ n, ∀ x ∈ C, ‖g₀ x - g n x‖ ≤ K * ‖f₀ x - f n x‖) :
    TendstoUniformlyOn g g₀ atTop C := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hK : 0 < |K| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h _ (div_pos hε hK)] with n hn x hx
  have h1 := hn x hx
  rw [dist_eq_norm, lt_div_iff₀' hK] at h1
  rw [dist_eq_norm]
  refine ((hg n x hx).trans ?_).trans_lt h1
  gcongr
  linarith [le_abs_self K]

/-- Uniform limits with derivatives under smooth families of linear maps. -/
private theorem tendstoUniformlyOn_fderiv {V F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {U C : Set V}
    (hU : IsOpen U) (hC : C ⊆ U) (hc : IsCompact C) {L : V → F →L[ℝ] G} (hL : ContDiffOn ℝ ∞ L U)
    {f : ℕ → V → F} {f₀ : V → F} (hf : ∀ n, ∀ x ∈ C, DifferentiableAt ℝ (f n) x)
    (hf₀ : ∀ x ∈ C, DifferentiableAt ℝ f₀ x) (h : TendstoUniformlyOn f f₀ atTop C)
    (h' : TendstoUniformlyOn (fun n => fderiv ℝ (f n)) (fderiv ℝ f₀) atTop C) :
    TendstoUniformlyOn (fun n x => L x (f n x)) (fun x => L x (f₀ x)) atTop C ∧
      TendstoUniformlyOn (fun n => fderiv ℝ fun x => L x (f n x)) (fderiv ℝ fun x => L x (f₀ x))
        atTop C := by
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn (hL.continuousOn.mono hC)
  obtain ⟨K', hK'⟩ := hc.exists_bound_of_continuousOn
    ((hL.continuousOn_fderiv_of_isOpen hU (by simp)).mono hC)
  have hd {v : V → F} {x : V} (hx : x ∈ C) (hv : DifferentiableAt ℝ v x) :
      fderiv ℝ (fun x => L x (v x)) x = (L x).comp (fderiv ℝ v x) + (fderiv ℝ L x).flip (v x) :=
    (((hL.contDiffAt (hU.mem_nhds (hC hx))).differentiableAt
      (by simp)).hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv
  have h1 : TendstoUniformlyOn (fun n x => (L x).comp (fderiv ℝ (f n) x))
      (fun x => (L x).comp (fderiv ℝ f₀ x)) atTop C :=
    tendstoUniformlyOn_of_le h' (K := K) fun n x hx => by
      rw [← ContinuousLinearMap.comp_sub]
      exact ((L x).opNorm_comp_le _).trans (by gcongr; exact hK x hx)
  have h2 : TendstoUniformlyOn (fun n x => (fderiv ℝ L x).flip (f n x))
      (fun x => (fderiv ℝ L x).flip (f₀ x)) atTop C :=
    tendstoUniformlyOn_of_le h (K := K') fun n x hx => by
      rw [← map_sub]
      refine ((fderiv ℝ L x).flip.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      gcongr
      exact hK' x hx
  refine ⟨tendstoUniformlyOn_of_le h (K := K) fun n x hx => ?_,
    ((h1.add h2).congr (.of_forall fun n x hx =>
      (hd hx (hf n x hx)).symm)).congr_right fun x hx => (hd hx (hf₀ x hx)).symm⟩
  rw [← map_sub]
  exact ((L x).le_opNorm _).trans (by gcongr; exact hK x hx)

section Operators

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {P Q : BifoldBundle A} {τ : FrameZeroForm A}
  {D D' : FrameOneForm A → FrameZeroForm A × FrameTwoForm A}

/-- **The self-dual part** of a conjugated two-form. -/
theorem selfDual_conj (g : BifoldMetric A) {β β' : FrameTwoForm A} {i : A.Index} {z : Coord 4}
    {T : End3} (h : ∀ μ ν, β' i z μ ν = T * β i z μ ν * star T) (μ ν : Fin 4) :
    selfDual g β' i z μ ν = T * selfDual g β i z μ ν * star T := by
  simp only [selfDual, h, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3, mul_add,
    add_mul]

/-- The components of a one-form under an isomorphism. -/
theorem oneFormEquiv_apply (hτ : P.IsBundleIso Q τ) (u : FrameOneForm A) (i : A.Index) :
    oneFormEquiv hτ u i = fun z => conjFormMap (extendByOne τ i z) (u i z) :=
  funext fun _ => funext fun _ => (conjMap_apply _ _).symm

/-- The components of a pair under an isomorphism. -/
theorem valueAt_valueEquiv (hτ : P.IsBundleIso Q τ) (v : FrameZeroForm A × FrameTwoForm A)
    (i : A.Index) (z : Coord 4) :
    valueAt (valueEquiv hτ v) i z = conjValueMap (extendByOne τ i z) (valueAt v i z) :=
  Prod.ext (conjMap_apply _ _).symm (funext fun _ => funext fun _ => (conjMap_apply _ _).symm)

private theorem isLimitImage_oneFormEquiv (hτ : P.IsBundleIso Q τ)
    (hD : ∀ u, P.IsOneForm u → D' (oneFormEquiv hτ u) = valueEquiv hτ (D u)) {u : FrameOneForm A}
    {v : FrameZeroForm A × FrameTwoForm A} (h : IsLimitImage P D u v) :
    IsLimitImage Q D' (oneFormEquiv hτ u) (valueEquiv hτ v) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := h
  have h3 := isBundleIso_extendByOne hτ
  refine ⟨fun n => oneFormEquiv hτ (ψ n), fun n => isOneForm_conjForm h3 (hψ n),
    fun i C hC hc => ?_, fun i z => ?_⟩
  · simp only [oneFormEquiv_apply]
    exact tendstoUniformlyOn_fderiv (A.isOpen_domain i) hC hc
      (contDiff_conjFormMap.comp_contDiffOn (h3.1 i))
      (fun n z hz => ((contDiffOn_of_isOneForm (hψ n) i).contDiffAt
        ((A.isOpen_domain i).mem_nhds (hC hz))).differentiableAt (by simp))
      (fun z hz => TendsToC1.differentiableAt hψ h1 (hC hz)) (h1 i C hC hc).1 (h1 i C hC hc).2
  · simp only [hD _ (hψ _), valueAt_valueEquiv]
    exact ((conjValueMap _).continuous.tendsto _).comp (h2 i z)

/-- **The extensions of operators** which correspond on smooth one-forms. -/
theorem extendForms_oneFormEquiv (hτ : P.IsBundleIso Q τ)
    (hD : ∀ u, P.IsOneForm u → D' (oneFormEquiv hτ u) = valueEquiv hτ (D u)) (u : FrameOneForm A) :
    extendForms Q D' (oneFormEquiv hτ u) = valueEquiv hτ (extendForms P D u) := by
  have h1 := isBundleIso_star hτ
  have hm : Q.IsOneForm (oneFormEquiv hτ u) ↔ P.IsOneForm u :=
    ⟨fun hu => (oneFormEquiv hτ).symm_apply_apply u ▸
      isOneForm_conjForm (isBundleIso_extendByOne h1) hu,
      isOneForm_conjForm (isBundleIso_extendByOne hτ)⟩
  have hD' (u) (hu : Q.IsOneForm u) : D (oneFormEquiv h1 u) = valueEquiv h1 (D' u) := by
    have h2 := hD _ (isOneForm_conjForm (isBundleIso_extendByOne h1) hu)
    rw [show oneFormEquiv hτ (conjForm _ u) = u from (oneFormEquiv hτ).apply_symm_apply u] at h2
    rw [h2]
    exact ((valueEquiv hτ).symm_apply_apply _).symm
  by_cases hu : P.IsOneForm u
  · rw [extendForms, extendForms, if_pos hu, if_pos (hm.2 hu)]
    exact hD u hu
  · rw [extendForms, extendForms, if_neg hu, if_neg (mt hm.1 hu)]
    exact dite_choose_eq (valueEquiv hτ).toEquiv (valueEquiv hτ).map_zero fun v =>
      ⟨fun hv => (valueEquiv hτ).symm_apply_apply v ▸ (oneFormEquiv hτ).symm_apply_apply u ▸
        isLimitImage_oneFormEquiv h1 hD' hv, isLimitImage_oneFormEquiv hτ hD⟩

end Operators

end FarTopology.Excision

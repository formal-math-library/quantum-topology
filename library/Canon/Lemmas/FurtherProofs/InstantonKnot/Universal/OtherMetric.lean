/-
The forms of points and surfaces for two metrics of a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ClosedTransfer

/-!
# Points and surfaces for two metrics

The four-form of a point and the two-form of a surface on the irreducible connections of a closed
four-manifold come from the horizontal vectors, which depend on the metric.  For two metrics these
forms differ by the derivatives of basic forms, so their integrals over closed spaces of solutions
are the same.

The connections are given by their components along the frames of the metrics, so the forms for the
second metric are carried back by the change `L` of the components.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.AreHomologous G β β'`: bivectors for two
  metrics which are dual to the same class.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic.comap_stretch`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.isExtDeriv_comap_stretch`: forms for the second
  metric which are basic, and their derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_pointClassForm_stretch_sub`: the
  form of a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_surfaceForm_stretch_sub`: the
  form of a surface.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- For the metric of the frames and for the metric `G` the fields `β` and `β'` are dual to
homologous surfaces. -/
structure MetricFrame.Stretch.AreHomologous [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] (G : T.Stretch)
    (β β' : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) : Prop where
  /-- The integrals are the same, up to those of a divergence. -/
  exists_isTrivector : ∃ ζ, IsTrivector T ζ ∧
    ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
      ∫ x, ∑ i, ∑ k, β' x i k * ∑ p, ∑ q, G.toFun x i p * G.toFun x k q * c x p q
          ∂(T.stretch G).volume =
        ∫ x, ∑ i, ∑ k, β x i k * c x i k ∂T.volume + ∫ x, ∑ i, ∑ k,
          (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i k * c x i k ∂T.volume

namespace QuaternionBundle

variable {F : QuaternionBundle T} {G : T.Stretch}

omit [FiniteDimensional ℝ E] in
/-- **Irreducible connections** do not depend on the metric. -/
private theorem IsIrreducible.components {A : M → FormSpace} (h : F.IsIrreducible A) :
    (F.stretch G).IsIrreducible (G.components A) := fun f hf hre h0 => h f hf hre <| by
  rw [covForm_components] at h0
  exact funext fun x => (G.componentEquiv ℍ[ℝ] x).map_eq_zero_iff.1 (congrFun h0 x)

variable {L : (M → FormSpace) →ₗ[ℝ] M → FormSpace} (hL : ∀ a, L a = G.components a)
include hL

/-- **Smooth families of one-forms** do not depend on the metric. -/
private theorem isSmoothFamily_stretch {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {B : P → M → FormSpace} (hB : F.forms.IsSmoothFamily U B) :
    (F.stretch G).forms.IsSmoothFamily U fun p => L (B p) := fun k => by
  have := FiniteDimensional.complete ℝ E
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.comp_contMDiffOn (contMDiffOn_pi_space.2
    fun i => contMDiffOn_finsetSum (t := Finset.univ) fun j _ =>
      ((G.contMDiffOn_turned k i j).comp contMDiffOn_snd fun z hz => hz.2).smul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j).contMDiff.comp_contMDiffOn
          (hB k)))).congr fun z _ => PiLp.ext fun i => ?_
  exact (congrArg (fun a => (F.stretch G).forms.read k a z.2 i) (hL _)).trans
    (F.read_components G k (B z.1) z.2 i)

omit [FiniteDimensional ℝ E] in
/-- The variations of a family for another metric. -/
private theorem variation_stretch {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (B : P → M → FormSpace) (p : P) :
    variation (fun q => L (B q)) p = L ∘ₗ variation B p := by
  refine LinearMap.ext fun v => funext fun x => ?_
  have h1 : (fun q => L (B q) x) = G.componentEquiv ℍ[ℝ] x ∘ fun q => B q x :=
    funext fun q => (congrFun (hL _) x).trans (G.componentEquiv_apply (B q) x).symm
  rw [variation_apply, h1, (G.componentEquiv ℍ[ℝ] x).comp_fderiv, LinearMap.comp_apply, hL]
  exact G.componentEquiv_apply (variation B p v) x

omit [FiniteDimensional ℝ E] in
/-- Conjugates for another metric. -/
private theorem map_conjForm (u : M → ℍ[ℝ]) (a : M → FormSpace) :
    L (conjForm u a) = conjForm u (L a) := by
  rw [hL, hL]
  funext x
  ext i : 1
  simp only [conjForm, G.components_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

omit [FiniteDimensional ℝ E] in
private theorem map_gaugeTransform (u : M → ℍ[ℝ]) (A : M → FormSpace) :
    L (F.gaugeTransform u A) = (F.stretch G).gaugeTransform u (L A) := by
  rw [hL, hL, gaugeTransform_components]

omit [FiniteDimensional ℝ E] in
private theorem map_covForm (A : M → FormSpace) (ξ : M → ℍ[ℝ]) :
    L (F.covForm A ξ) = (F.stretch G).covForm (L A) ξ := by
  rw [hL, hL, covForm_components]

private theorem isConnection_map {A : M → FormSpace} (hA : F.IsConnection A) :
    (F.stretch G).IsConnection (L A) :=
  have := FiniteDimensional.complete ℝ E
  hL A ▸ (F.isConnection_components G).2 hA

omit [FiniteDimensional ℝ E] in
/-- Products of the components along other frames. -/
private theorem inner_map (b c : M → FormSpace) (x : M) (i k : Fin 4) :
    ⟪L b x i, L c x k⟫ = ∑ p, ∑ q, G.toFun x i p * G.toFun x k q * ⟪b x p, c x q⟫ := by
  rw [hL, hL, G.components_apply, G.components_apply, sum_inner]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [real_inner_smul_right, mul_assoc]

/-- **Irreducible connections** are irreducible for another metric. -/
theorem irreducibles_subset_stretch :
    F.irreducibles ⊆ {A | L A ∈ (F.stretch G).irreducibles} := fun A hA =>
  ⟨isConnection_map hL hA.1, hL A ▸ hA.2.components⟩

variable {k : ℕ} {𝒟 : Set (M → FormSpace)} {Ω : SectionForm M FormSpace k}

/-- **Exterior derivatives** for another metric. -/
theorem isExtDeriv_comap_stretch {Ω' : SectionForm M FormSpace (k + 1)}
    (h : (F.stretch G).forms.IsExtDeriv 𝒟 Ω Ω') :
    F.forms.IsExtDeriv {A | L A ∈ 𝒟} (Ω.comap L) (Ω'.comap L) :=
  h.comap (𝒟 := {A | L A ∈ 𝒟}) fun _ hB hB' =>
    ⟨isSmoothFamily_stretch hL hB, hB', fun p _ => variation_stretch hL _ p⟩

/-- **Basic forms** for another metric. -/
theorem IsBasic.comap_stretch (h : (F.stretch G).IsBasic 𝒟 Ω) :
    F.IsBasic {A | L A ∈ 𝒟} (Ω.comap L) where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    have h1 := h.apply_gaugeTransform hA (isConnection_map hL hA') hu
      fun i => isConnection_map hL (ha i)
    simp only [← map_gaugeTransform hL, ← map_conjForm hL] at h1
    exact h1
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha :=
    h.apply_eq_zero (i := i) hA (isConnection_map hL hA') hξ hξ'
      ((congrArg L ha).trans (map_covForm hL A ξ))

/-- Connections at a point for another metric. -/
private def PointConnection.comapStretch {x : M} (θ : (F.stretch G).PointConnection 𝒟 x) :
    F.PointConnection {A | L A ∈ 𝒟} x :=
  have key {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (B : P → M → FormSpace) : parameterForm (fun A => θ.form (L A) ∘ₗ L) B =
        parameterForm θ.form fun p => L (B p) := funext fun p => by
    rw [parameterForm, parameterForm, variation_stretch hL]
    rfl
  have hE {A A' : M → FormSpace} (hA : EqOn A A' θ.support) : EqOn (L A) (L A') θ.support :=
    fun x hx => by
      rw [hL, hL, ← G.componentEquiv_apply, ← G.componentEquiv_apply, hA hx]
  { form A := θ.form (L A) ∘ₗ L
    curvature A := (θ.curvature (L A)).compLinearMap L
    support := θ.support
    contDiffOn {P _ _ _ U B} hU hB h𝒟 := by
      rw [key]
      exact θ.contDiffOn hU (isSmoothFamily_stretch hL hB) h𝒟
    curvature_eq {P _ _ _ U B} hU hB h𝒟 p hp v := by
      have h1 := θ.curvature_eq hU (isSmoothFamily_stretch hL hB) h𝒟 p hp v
      rw [variation_stretch hL, ← key] at h1
      exact h1
    form_gaugeTransform hA hA' hu hb := by
      have h1 := θ.form_gaugeTransform hA (isConnection_map hL hA') hu (isConnection_map hL hb)
      rw [← map_gaugeTransform hL, ← map_conjForm hL] at h1
      exact h1
    curvature_gaugeTransform hA hA' hu hb := by
      have h1 := θ.curvature_gaugeTransform hA (isConnection_map hL hA') hu
        fun i => isConnection_map hL (hb i)
      simp only [← map_gaugeTransform hL, ← map_conjForm hL] at h1
      exact h1
    form_covForm {A ξ} hA hA' hξ hξ' := (congrArg (θ.form (L A)) (map_covForm hL A ξ)).trans
      (θ.form_covForm hA (isConnection_map hL hA') hξ hξ')
    curvature_eq_zero {A ξ b i} hA hA' hξ hξ' hb :=
      θ.curvature_eq_zero (i := i) hA (isConnection_map hL hA') hξ hξ'
        ((congrArg L hb).trans (map_covForm hL A ξ))
    form_congr hA hb := θ.form_congr (hE hA) (hE hb)
    curvature_congr hA hb := θ.curvature_congr (hE hA) fun i => hE (hb i) }

private theorem PointConnection.fourForm_comapStretch {x : M}
    (θ : (F.stretch G).PointConnection 𝒟 x) :
    (θ.comapStretch hL).fourForm = θ.fourForm.comap L := by
  refine funext fun A => AlternatingMap.ext fun b => ?_
  have h1 (a b : M → FormSpace) :
      (θ.comapStretch hL).curvature A ![a, b] = θ.curvature (L A) ![L a, L b] :=
    congrArg (θ.curvature _) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine Eq.trans ?_ (θ.fourForm_apply (L A) fun i => L (b i)).symm
  simp only [fourForm_apply, h1]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- **The form of a point** for two metrics. -/
theorem exists_isExtDeriv_pointClassForm_stretch_sub [ConnectedSpace M] :
    ∃ γ : SectionForm M FormSpace 3, F.forms.IsExtDeriv F.irreducibles γ
      (((T.stretch G).volume.real univ)⁻¹ • (F.stretch G).pointClassForm.comap L -
        (T.volume.real univ)⁻¹ • F.pointClassForm) ∧ F.IsBasic F.irreducibles γ := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨γ₁, h1, h1'⟩ := exists_isExtDeriv_pointClassForm_sub (F := F) x
  obtain ⟨γ₂, h2, h2'⟩ := exists_isExtDeriv_pointClassForm_sub (F := F.stretch G) x
  have h𝒟 := irreducibles_subset_stretch (F := F) hL
  have h3 := (isExtDeriv_comap_stretch hL h2).mono h𝒟
  have hV (S : MetricFrame I M 4) : S.volume.real univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have h6 (Ω Ω' : SectionForm M FormSpace 4) (c : ℝ) :
      (Ω - c • Ω').comap L = Ω.comap L - c • Ω'.comap L := rfl
  rw [h6, ← PointConnection.fourForm_comapStretch hL] at h3
  exact (F.horizontalConnection x).exists_isExtDeriv_smul_sub
    ((((F.stretch G).horizontalConnection x).comapStretch hL).mono h𝒟) (hV T) (hV _) h1 h1' h3
      ((h2'.comap_stretch hL).mono h𝒟)

/-- **The form of a surface** for two metrics, if the duals of the surface for these metrics are
homologous. -/
theorem exists_isExtDeriv_surfaceForm_stretch_sub
    {β β' : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    (hβ' : IsClosedBivector (T.stretch G) β') (h : G.AreHomologous β β') :
    ∃ γ : SectionForm M FormSpace 1, F.forms.IsExtDeriv F.irreducibles γ
      (((F.stretch G).surfaceForm β').comap L - F.surfaceForm β) ∧ F.IsBasic F.irreducibles γ := by
  obtain ⟨ζ, hζ, hβζ⟩ := h.exists_isTrivector
  have := FiniteDimensional.complete ℝ E
  have h𝒟 := irreducibles_subset_stretch (F := F) hL
  have h1 : F.IsSurfacePrimitive F.irreducibles (fun c => ∫ x, ∑ i, ∑ k, β' x i k * ∑ p, ∑ q,
      G.toFun x i p * G.toFun x k q * c x p q ∂(T.stretch G).volume)
      (((F.stretch G).surfaceForm β').comap L) (((F.stretch G).gaugePrimitive β').comap L) := by
    have h2 := (isExtDeriv_comap_stretch hL (isExtDeriv_gaugePrimitive (F := F.stretch G) hβ')).mono
      h𝒟
    have h3 (Ω Ω' : SectionForm M FormSpace 2) (c : ℝ) :
      (Ω + c • Ω').comap L = Ω.comap L + c • Ω'.comap L := rfl
    rw [h3] at h2
    refine ⟨⟨_, h2, fun A b c hb hc => ?_⟩, fun {A u a} hA hA' hu ha => ?_,
      fun {A ξ a} hA hA' hξ hξ' ha => ?_⟩
    · have h4 := pairForm_apply (F := F.stretch G) (b := L b) (c := L c) hβ'
        (hL b ▸ (F.toMetricBundle.isSmooth_components G).2 hb)
        (hL c ▸ (F.toMetricBundle.isSmooth_components G).2 hc) (L A)
      simp only [inner_map hL] at h4
      exact (congrArg (pairForm (T.stretch G) β' (L A))
        (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).trans h4
    · have h4 := gaugePrimitive_gaugeTransform (F := F.stretch G) (A := L A)
        (b := fun i => L (a i)) hβ' (h𝒟 hA) hu (isConnection_map hL (ha 0))
      simp only [← map_gaugeTransform hL, ← map_conjForm hL] at h4
      exact h4
    · have h4 := gaugePrimitive_covForm (F := F.stretch G) (A := L A) (b := fun i => L (a i)) hβ'
        (h𝒟 hA) hξ hξ' ((congrArg L ha).trans (map_covForm hL A ξ))
      have h5 (i j : Fin 4) (x : M) : (F.stretch G).curvature (L A) i j x =
          ∑ p, ∑ q, (G.toFun x i p * G.toFun x j q) • F.curvature A p q x :=
        hL A ▸ F.curvature_stretch G (hA'.1.isSmoothAt x) i j
      simp only [h5, inner_sum, real_inner_smul_right] at h4
      exact h4
  exact ⟨_, (isSurfacePrimitive_gaugePrimitive hβ).isExtDeriv_sub h1 hζ hβζ⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot

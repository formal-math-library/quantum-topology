/-
The forms of points and surfaces on a closed four-manifold and those of its slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ClosedPoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceInstances

/-!
# Points and surfaces in the slices of a closed four-manifold

Let a part of a closed four-manifold be a cylinder over a closed three-manifold.  The four-form of a
point on the connections over the four-manifold is that of a point of one slice, up to an exact
form.  If a surface is homologous to one in the slices, the same is true for its two-form.  So the
integrals of these forms over closed spaces of solutions may be found on the slices.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_pointClassForm_slice_sub`: the
  form of a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_surfaceForm_slice_sub`: the form
  of a surface.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isExtDeriv_wedge_sub`: products of closed
  two-forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Forms of degree two commute. -/
theorem SectionForm.wedge_comm {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω Ω' : SectionForm M V 2) : Ω.wedge Ω' = Ω'.wedge Ω := by
  let τ : Equiv.Perm (Fin (2 + 2)) := Equiv.swap 0 2 * Equiv.swap 1 3
  have h1 : Equiv.Perm.sign τ = 1 := by decide
  funext A
  ext a
  rw [wedge_apply, wedge_apply]
  refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_)
  rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, h1, mul_one]
  refine congrArg _ ((mul_comm _ _).trans (congrArg₂ (fun b c => Ω' A b * Ω A c)
    (funext fun i => ?_) (funext fun i => ?_)))
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Forms of surfaces on fewer connections. -/
theorem IsSurfacePrimitive.mono {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
    {τ : (M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) → ℝ}
    {Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2}
    {γ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1} (h : F.IsSurfacePrimitive 𝒟 τ Ω γ)
    (h𝒟 : 𝒟' ⊆ 𝒟) : F.IsSurfacePrimitive 𝒟' τ Ω γ where
  exists_isExtDeriv := h.exists_isExtDeriv.imp fun _ h => ⟨h.1.mono h𝒟, h.2⟩
  apply_gaugeTransform hA := h.apply_gaugeTransform (h𝒟 hA)
  apply_covForm hA := h.apply_covForm (h𝒟 hA)

/-- **Products of closed two-forms** which differ by derivatives of basic forms. -/
theorem exists_isExtDeriv_wedge_sub {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
    {Ω Ω₁ Ω₂ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2}
    {γ₁ γ₂ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1} (hΩ : F.forms.IsExtDeriv 𝒟 Ω 0)
    (hΩ' : F.IsBasic 𝒟 Ω) (hΩ₁ : F.IsBasic 𝒟 Ω₁) (h₁ : F.forms.IsExtDeriv 𝒟 γ₁ (Ω₁ - Ω))
    (h₁' : F.IsBasic 𝒟 γ₁) (h₂ : F.forms.IsExtDeriv 𝒟 γ₂ (Ω₂ - Ω)) (h₂' : F.IsBasic 𝒟 γ₂) :
    ∃ γ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3,
      F.forms.IsExtDeriv 𝒟 γ (Ω₁.wedge Ω₂ - Ω.wedge Ω) ∧ F.IsBasic 𝒟 γ := by
  have h3 : F.forms.IsExtDeriv 𝒟 Ω₁ 0 := by
    have h := h₁.closed.add hΩ
    rwa [sub_add_cancel, add_zero] at h
  refine ⟨Ω₁.wedge γ₂ + Ω.wedge γ₁, ?_, (hΩ₁.wedge h₂').add (hΩ'.wedge h₁')⟩
  refine (congrArg (F.forms.IsExtDeriv 𝒟 _) ?_).mp ((h3.wedge h₂).add (hΩ.wedge h₁))
  have h4 (Ω Ω' Ω'' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2) :
      Ω.wedge (Ω' - Ω'') = Ω.wedge Ω' - Ω.wedge Ω'' := by
    refine funext fun A => AlternatingMap.ext fun a => ?_
    have h5 (a : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
        (Ω' - Ω'') A a = Ω' A a - Ω'' A a := rfl
    refine Eq.trans ?_ (congrArg₂ (· - ·) (Ω.wedge_apply Ω' A a) (Ω.wedge_apply Ω'' A a)).symm
    simp only [SectionForm.wedge_apply, WedgeAlgebra.altSum, h5, mul_sub, Finset.sum_sub_distrib]
  rw [h4, h4, Ω.wedge_comm Ω₁]
  module

/-- **Two forms which are multiples of the four-form of one point**, up to exact forms. -/
theorem PointConnection.exists_isExtDeriv_smul_sub {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {x : M}
    (θ θ' : F.PointConnection 𝒟 x) {Ω Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 4}
    {γ γ' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3} {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (h : F.forms.IsExtDeriv 𝒟 γ (Ω - c • θ.fourForm)) (hγ : F.IsBasic 𝒟 γ)
    (h' : F.forms.IsExtDeriv 𝒟 γ' (Ω' - c' • θ'.fourForm)) (hγ' : F.IsBasic 𝒟 γ') :
    ∃ δ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 3,
      F.forms.IsExtDeriv 𝒟 δ (c'⁻¹ • Ω' - c⁻¹ • Ω) ∧ F.IsBasic 𝒟 δ := by
  have h1 := ((h'.const_smul c'⁻¹).add (isExtDeriv_transgression θ θ')).add (h.const_smul (-c⁻¹))
  refine ⟨_, (congrArg (F.forms.IsExtDeriv 𝒟 _) ?_).mp h1,
    ((hγ'.const_smul _).add (isBasic_transgression θ θ')).add (hγ.const_smul _)⟩
  rw [smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc', neg_mul, inv_mul_cancel₀ hc]
  module

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {T : MetricFrame I M 4} {S : MetricFrame I' N 3} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {s : ℝ}
  (h : G.cylinder.IsIdentification F.toMetricBundle j)
include h

/-- **The form of a point** on a closed four-manifold is that of a point of a slice, up to an exact
form. -/
theorem exists_isExtDeriv_pointClassForm_slice_sub [ConnectedSpace M] [ConnectedSpace N]
    (hs : ∀ y, (s, y) ∈ j.source) : ∃ γ : SectionForm M FormSpace 3,
      F.forms.IsExtDeriv (F.irreducibles ∩ {A | sliceForm j s A ∈ G.irreducibles}) γ
        ((S.volume.real univ)⁻¹ • G.pointClassForm.comap (sliceForm j s) -
          (T.volume.real univ)⁻¹ • F.pointClassForm) ∧
      F.IsBasic (F.irreducibles ∩ {A | sliceForm j s A ∈ G.irreducibles}) γ := by
  obtain ⟨y⟩ := (inferInstance : Nonempty N)
  obtain ⟨γ₁, h1, h1'⟩ := exists_isExtDeriv_pointClassForm_sub (F := F) (j (s, y))
  obtain ⟨γ₂, h2, h2'⟩ := exists_isExtDeriv_pointClassForm_sub (F := G) y
  set 𝒟 := F.irreducibles ∩ {A | sliceForm j s A ∈ G.irreducibles}
  have h3 := h2.comap (F := F.forms) (𝒟 := 𝒟) (L := sliceForm j s) fun hU hB hB' =>
    ⟨(isSmoothFamily_sliceForm h hs hU hB).1, fun p hp => (hB' hp).2,
      (isSmoothFamily_sliceForm h hs hU hB).2⟩
  have h4 (Ω Ω' : SectionForm N (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) 4) (c : ℝ) :
      (Ω - c • Ω').comap (sliceForm j s) =
        Ω.comap (sliceForm j s) - c • Ω'.comap (sliceForm j s) := rfl
  rw [h4, ← PointConnection.fourForm_comapSlice _ h hs rfl] at h3
  exact ((F.horizontalConnection (j (s, y))).mono inter_subset_left).exists_isExtDeriv_smul_sub
    (((G.horizontalConnection y).comapSlice h hs rfl).mono inter_subset_right)
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨j (s, y), trivial⟩).ne'
      (measure_ne_top _ _)).ne'
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
    (h1.mono inter_subset_left) (h1'.mono inter_subset_left) h3
    ((h2'.comap_slice h hs).mono inter_subset_right)

/-- **The form of a surface** on a closed four-manifold is that of a surface of a slice, up to an
exact form, if the surface is homologous to the mean of those in the slices. -/
theorem exists_isExtDeriv_surfaceForm_slice_sub {J : Set ℝ} (hj : J ×ˢ univ ⊆ j.source)
    (hJ : IsOpen J) (hJ' : Convex ℝ J) (hs : s ∈ J) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ' : HasCompactSupport ρ) (hρJ : tsupport ρ ⊆ J) (hρ1 : ∫ t, ρ t = 1)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    {β₀ : N → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ} (hβ₀ : IsClosedBivector S β₀)
    {ζ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hζ : IsTrivector T ζ) (hβζ : ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
      ∫ t, ρ t * ∫ y, ∑ i, ∑ k, β₀ y i k * c (j (t, y)) i.succ k.succ ∂S.volume =
        ∫ x, ∑ i, ∑ k, β x i k * c x i k ∂T.volume + ∫ x, ∑ i, ∑ k,
          (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i k * c x i k ∂T.volume) :
    ∃ γ : SectionForm M FormSpace 1,
      F.forms.IsExtDeriv (F.irreducibles ∩ {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}) γ
        ((G.surfaceForm β₀).comap (sliceForm j s) - F.surfaceForm β) ∧
      F.IsBasic (F.irreducibles ∩ {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}) γ := by
  have h1 := (isSurfacePrimitive_gaugePrimitive (F := F) hβ).mono
    (𝒟' := F.irreducibles ∩ {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}) inter_subset_left
  have h2 := (isSurfacePrimitive_endPrimitive h hj hJ hJ' hρ hρ' hρJ hβ₀ hρ1 hs).mono
    (𝒟' := F.irreducibles ∩ {A | ∀ t ∈ J, sliceForm j t A ∈ G.irreducibles}) inter_subset_right
  exact ⟨_, h1.isExtDeriv_sub h2 hζ hβζ⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot

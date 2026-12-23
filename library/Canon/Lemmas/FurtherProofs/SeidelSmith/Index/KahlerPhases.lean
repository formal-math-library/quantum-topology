/-
Phases and degrees of graded Lagrangian submanifolds of Kähler submanifolds, read on the manifold.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Frames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.PuncturedPlane
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerForm

/-!
# Graded Lagrangian submanifolds of a Kähler submanifold

The complex volume forms of a Kähler submanifold of a Hermitian vector space, read on the manifold,
and the gradings of two Lagrangian submanifolds are phases in the sense of the index of strips.  At
a common point the angles of the two tangent spaces give a complex basis there, and the Maslov
degree is the degree by these phases.

## Main definitions and results

* `SeidelSmith.pullbackVolume`: the volume forms on the manifold.
* `SeidelSmith.isPhasedPair_pullbackVolume`: the phases.
* `SeidelSmith.exists_isEndBasis_of_angles`: the basis at a common point.
* `SeidelSmith.exists_maslovDegree`: the degrees of the common points.
* `SeidelSmith.hasIndices_of_isRegularPath`: the indices of holomorphic discs.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation EmbeddedKahler
open FurtherTheory.SymplecticKhovanov
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- On tuples in a plane with the squared phase `exp (2πi a)` a volume form is a real multiple of
`exp (πi a)`. -/
theorem exists_eq_mul_exp_of_hasSquaredPhase {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {Λ : Submodule ℝ E} {a : ℝ}
    (h : HasSquaredPhase η Λ (Circle.exp (2 * Real.pi * a))) {v : Fin d → E} (hv : ∀ i, v i ∈ Λ) :
    ∃ c : ℝ, η v = c * Complex.exp ((Real.pi * a : ℝ) * Complex.I) := by
  obtain ⟨b, hb, hz⟩ := h
  let ηr : E [⋀^Fin d]→ₗ[ℝ] ℂ :=
    { η.toMultilinearMap.restrictScalars ℝ with map_eq_zero_of_eq' := η.map_eq_zero_of_eq' }
  let f := ηr.compLinearMap Λ.subtype
  have hf : ∀ v, f v = η fun i => (v i : E) := fun _ => rfl
  let w : Fin d → Λ := fun i => ⟨v i, hv i⟩
  have key : η v = (b.det w : ℂ) * η fun i => (b i : E) := by
    have hg (g : ℂ →ₗ[ℝ] ℝ) : g (f w) = g (f ⇑b) * b.det w := by
      simpa using DFunLike.congr_fun ((g.compAlternatingMap f).eq_smul_basis_det b) w
    rw [hf, hf] at hg
    refine Complex.ext ?_ ?_
    · simpa [mul_comm] using hg Complex.reLm
    · simpa [mul_comm] using hg Complex.imLm
  set x := η fun i => (b i : E) with hx
  set u := Complex.exp ((Real.pi * a : ℝ) * Complex.I) with hu
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have h2 : x ^ 2 = (‖x‖ * u) ^ 2 := by
    have h3 : (Circle.exp (2 * Real.pi * a) : ℂ) = u ^ 2 := by
      rw [Circle.coe_exp, hu, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h3, eq_div_iff (pow_ne_zero 2 hn)] at hz
    rw [mul_pow, ← hz, mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact ⟨b.det w * ‖x‖, by rw [key, Complex.ofReal_mul, mul_assoc, ← h]⟩
  · exact ⟨-(b.det w * ‖x‖), by
      rw [key, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul, mul_assoc, ← mul_neg, ← h]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L L₀ L₁ : Set E} {z : M}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ}

/-- The differential of a Kähler embedding as a complex linear map. -/
def complexDifferential (hι : IsKahlerEmbedding (d := d) ι) (z : M) : (Fin d → ℂ) →ₗ[ℂ] E where
  toFun := differentialAt ι z
  map_add' := map_add _
  map_smul' c v := by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    conv_rhs => rw [RingHom.id_apply, ← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul,
      Complex.coe_smul]
    rw [map_add, map_smul, map_smul, hι.2.2]

/-- The complex volume forms `η` read on the manifold. -/
def pullbackVolume (hι : IsKahlerEmbedding (d := d) ι) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (z : M) :
    (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ :=
  (η (ι z)).compLinearMap (complexDifferential hι z)

/-- The differential of the embedding by its derivative in a chart. -/
theorem differentialAt_eq_fderiv (hι : IsKahlerEmbedding (d := d) ι) {z₀ z : M}
    (hz : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀).source) :
    differentialAt ι z = (fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ z)).comp (chartDeriv z₀ z) := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ with he
  have hz' : z ∈ (chartAt (Fin d → ℂ) z₀).source := by
    rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
  have h1 : DifferentiableAt ℝ (ι ∘ e.symm) (e z) :=
    ((contDiffOn_comp_extChartAt_symm hι z₀).1.contDiffAt
      ((isOpen_extChartAt_target z₀).mem_nhds (e.map_source hz))).differentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e z :=
    mdifferentiableAt_extChartAt hz'
  have h3 : ι =ᶠ[𝓝 z] (ι ∘ e.symm) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source z₀).mem_nhds hz] with q hq
    rw [comp_apply, comp_apply, e.left_inv hq]
  have h4 := mfderiv_comp z h1.mdifferentiableAt h2
  rw [mfderiv_eq_fderiv] at h4
  exact h3.mfderiv_eq.trans h4

/-- The derivative of the embedding in a chart has its values in the tangent spaces. -/
theorem fderiv_mem_tangent_range (hι : IsKahlerEmbedding (d := d) ι) {z₀ : M} {a : Fin d → ℂ}
    (ha : a ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀).target) (v : Fin d → ℂ) :
    fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z₀).symm) a v ∈
      tangent (range ι) (ι ((extChartAt 𝓘(ℝ, Fin d → ℂ) z₀).symm a)) := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ with he
  have h1 : DifferentiableAt ℝ (ι ∘ e.symm) a :=
    ((contDiffOn_comp_extChartAt_symm hι z₀).1.contDiffAt
      ((isOpen_extChartAt_target z₀).mem_nhds ha)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (ι ∘ e.symm) (a + t • v)) (fderiv ℝ (ι ∘ e.symm) a v) 0 := by
    have h3 : HasFDerivAt (ι ∘ e.symm) (fderiv ℝ (ι ∘ e.symm) a) (a + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact h1.hasFDerivAt
    simpa [comp_def] using
      h3.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a)
  have h3 := mem_tangentConeAt_of_hasDerivAt h2 (L := range ι)
    (Eventually.of_forall fun t => mem_range_self _)
  rw [zero_smul, add_zero] at h3
  exact Submodule.subset_span h3

/-- The tangent spaces of the image are the images of the differential. -/
theorem mem_tangent_range_iff [FiniteDimensional ℝ E] (hι : IsKahlerEmbedding (d := d) ι) {w : E} :
    w ∈ tangent (range ι) (ι z) ↔ ∃ v : Fin d → ℂ, differentialAt ι z v = w := by
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z with he
  have hD : differentialAt ι z = fderiv ℝ (ι ∘ e.symm) (e z) := by
    rw [differentialAt_eq_fderiv hι (mem_extChartAt_source z), show chartDeriv z z =
      (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) from mfderiv_extChartAt_self]
    rfl
  constructor
  · -- near the point the submanifold is fixed by a map that factors through the chart
    obtain ⟨ρ, W, hW, hzW, hρ, hρι⟩ := exists_chart_leftInverse hι.1.contMDiff
      (injective_mfderiv_of_isKahlerEmbedding hι) z
    have hev := hρι.and ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z).mem_nhds
      (mem_extChartAt_source z))
    rw [hι.1.isEmbedding.isInducing.nhds_eq_comap, eventually_comap] at hev
    have hρz : ρ (ι z) = e z := hρι.self_of_nhds.2
    have hρd : HasFDerivAt ρ (fderiv ℝ ρ (ι z)) (ι z) :=
      ((hρ.contDiffAt (hW.mem_nhds hzW)).differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (ι ∘ e.symm) (differentialAt ι z) (ρ (ι z)) := by
      rw [hρz, hD]
      exact (((contDiffOn_comp_extChartAt_symm hι z).1.contDiffAt
        ((isOpen_extChartAt_target z).mem_nhds (mem_extChartAt_target z))).differentiableAt
        (by simp)).hasFDerivAt
    suffices h : tangent (range ι) (ι z) ≤
        LinearMap.range (differentialAt (d := d) ι z).toLinearMap from fun hw => h hw
    refine Submodule.span_le.2 fun w hw => ⟨fderiv ℝ ρ (ι z) w, ?_⟩
    rw [← tangentConeAt_inter_nhds hev] at hw
    have h1 := apply_eq_zero_of_mem_tangentConeAt ((hasFDerivAt_id (ι z)).sub (hd.comp (ι z) hρd))
      (fun y hy => ?_) hw
    · exact (sub_eq_zero.1 h1).symm
    · obtain ⟨⟨q, rfl⟩, hq⟩ := hy
      obtain ⟨⟨-, h2⟩, h3⟩ := hq q rfl
      have h4 : ∀ p ∈ e.source, ρ (ι p) = e p → ι p - (ι ∘ e.symm) (ρ (ι p)) = 0 := fun p hp h => by
        rw [h, comp_apply, e.left_inv hp, sub_self]
      exact (h4 q h3 h2).trans (h4 z (mem_extChartAt_source z) hρz).symm
  · rintro ⟨v, rfl⟩
    have h := fderiv_mem_tangent_range hι (mem_extChartAt_target z) v
    rwa [extChartAt_to_inv, ← he, ← hD] at h

/-- **The phases.** The volume forms of a Kähler submanifold and the gradings of two subsets, read
on the manifold. -/
theorem isPhasedPair_pullbackVolume [FiniteDimensional ℝ E] (hι : IsKahlerEmbedding (d := d) ι)
    (hη : IsVolumeFormOn (range ι) η) (h₀ : IsGrading η L₀ θ₀) (h₁ : IsGrading η L₁ θ₁) :
    StripIndex.IsPhasedPair (pullbackVolume hι η) (ι ⁻¹' L₀) (ι ⁻¹' L₁) (θ₀ ∘ ι) (θ₁ ∘ ι) := by
  have hc : Continuous ι := hι.1.contMDiff.continuous
  have hphase : ∀ {L : Set E} {θ : E → ℝ}, IsGrading η L θ → ∀ z ∈ ι ⁻¹' L,
      ∀ v : Fin d → Fin d → ℂ, (∀ i, v i ∈ tangentVectors (ι ⁻¹' L) z) →
        ∃ c : ℝ, pullbackVolume hι η z v =
          c * Complex.exp ((Real.pi * (θ ∘ ι) z : ℝ) * Complex.I) := fun h z hz v hv =>
    exists_eq_mul_exp_of_hasSquaredPhase (h.2 _ hz) fun i => differentialAt_mem_tangent hι (hv i)
  refine ⟨fun z₀ => ?_, fun z h => ?_, h₀.1.comp hc.continuousOn fun _ h => h,
    h₁.1.comp hc.continuousOn fun _ h => h, hphase h₀, hphase h₁⟩
  · set e := extChartAt 𝓘(ℝ, Fin d → ℂ) z₀ with he
    obtain ⟨hs, -⟩ := contDiffOn_comp_extChartAt_symm hι z₀
    have hd : ContinuousOn (fderiv ℝ (ι ∘ e.symm)) e.target :=
      hs.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target z₀) (by simp)
    refine (hη.1.comp (f := fun a : (Fin d → ℂ) × (Fin d → Fin d → ℂ) =>
      (ι (e.symm a.1), fun i => fderiv ℝ (ι ∘ e.symm) a.1 (a.2 i))) (s := e.target ×ˢ univ)
      ?_ fun a ha => ⟨mem_range_self _, fun i => fderiv_mem_tangent_range hι ha.1 _⟩).congr
      fun a ha => ?_
    · refine (hs.continuousOn.comp continuousOn_fst fun a ha => ha.1).prodMk
        (continuousOn_pi.2 fun i => (hd.comp continuousOn_fst fun a ha => ha.1).clm_apply ?_)
      exact ((continuous_apply i).comp continuous_snd).continuousOn
    · have hs' := e.map_target ha.1
      rw [StripIndex.volumeInChart]
      refine congrArg (η (ι (e.symm a.1))) (funext fun i => ?_)
      show differentialAt ι (e.symm a.1) _ = _
      rw [differentialAt_eq_fderiv hι hs', ← he, e.right_inv ha.1]
      exact congrArg _ (DFunLike.congr_fun
        (Ring.mul_inverse_cancel _ (isUnit_chartDeriv (d := d) hs')) (a.2 i))
  · obtain ⟨w, hw, hw0⟩ := hη.2 _ (mem_range_self z)
    choose v hv using fun i => (mem_tangent_range_iff hι).1 (hw i)
    refine hw0 ?_
    rw [← funext hv]
    exact DFunLike.congr_fun h v

section Submanifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : M → E} {L L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}

/-- The tangent spaces of a submanifold of dimension `d` have dimension `d`. -/
theorem finrank_tangent_of_isSubmanifold (hL : HigherBord.IsSubmanifold d L) {y : E} (hy : y ∈ L) :
    Module.finrank ℝ (tangent L y) = d := by
  obtain ⟨v, -, hv⟩ := exists_frame_tangent hL ⟨y, hy⟩
  obtain ⟨hli, hs⟩ := hv.self_of_nhds
  rw [← hs, finrank_span_eq_card hli, Fintype.card_fin]

/-- The tangent vectors of a submanifold of half the dimension, read on the manifold, are the
velocities of curves in it. -/
theorem mem_tangentVectors_of_differentialAt_mem (hι : IsKahlerEmbedding (d := d) ι)
    (hL : HigherBord.IsSubmanifold d L) (hLι : L ⊆ range ι) (hz : ι z ∈ L) {v : Fin d → ℂ}
    (hv : differentialAt ι z v ∈ tangent L (ι z)) : v ∈ tangentVectors (ι ⁻¹' L) z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hinj := injective_mfderiv_of_isKahlerEmbedding hι
  obtain ⟨P, A, hP, -⟩ :=
    exists_isParametrised_preimage hι.1.isEmbedding hι.1.contMDiff hinj hL hLι hz
  obtain ⟨χ, hχ, hzχ, h0, hT⟩ := hP.exists_chart
  obtain ⟨hs, hs'⟩ := contDiffOn_chartChange hχ z
  obtain ⟨hmem, -, -, -⟩ := chartChange_centre (d := d) hzχ h0
  set G := fderiv ℝ (chartChange z χ) 0 with hG
  have hGinj : Injective G := fun v w h => by
    rw [← TorusChart.fderiv_symm_apply_fderiv hs hs' hmem v, ← hG, h, hG,
      TorusChart.fderiv_symm_apply_fderiv hs hs' hmem w]
  have hR : Injective (ofRealPi (d := d)) := fun v w h => funext fun k =>
    Complex.ofReal_injective (congrFun h k)
  have hreal : ∀ u, G (ofRealPi u) ∈ tangentVectors (ι ⁻¹' L) z := fun u =>
    fderiv_chartChange_mem_tangentVectors hχ hzχ h0
      (fun q hq => (hT q hq).trans TorusChart.coordIm_eq_zero_iff.symm)
      (TorusChart.coordIm_eq_zero_iff.2 fun k => by simp [ofRealPi])
  let F : (Fin d → ℝ) →ₗ[ℝ] E :=
    (differentialAt (d := d) ι z).toLinearMap ∘ₗ G.toLinearMap ∘ₗ (ofRealPi (d := d)).toLinearMap
  have hF : LinearMap.range F = tangent L (ι z) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact differentialAt_mem_tangent hι (hreal u)
    · rw [finrank_tangent_of_isSubmanifold hL hz,
        LinearMap.finrank_range_of_inj (f := F) ((hinj z).comp (hGinj.comp hR))]
      simp
  rw [← hF] at hv
  obtain ⟨u, hu⟩ := hv
  exact hinj z hu ▸ hreal u

/-- **The basis at a common point.** Angles of the tangent spaces of two submanifolds at a common
point give a complex basis there, with the degree by the phases. -/
theorem exists_isEndBasis_of_angles (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : HigherBord.IsSubmanifold d L₀) (h₁ : HigherBord.IsSubmanifold d L₁)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι) (hz : z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) {d' : ℕ}
    {e : Fin d' → E} {α : Fin d' → ℝ} (he : LinearIndependent ℂ e)
    (hs : (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent (range ι) (ι z))
    (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) (hΛ₀ : tangent L₀ (ι z) = Submodule.span ℝ (range e))
    (hΛ₁ : tangent L₁ (ι z) =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j)) {k : ℤ}
    (hk : (k : ℝ) = θ₁ (ι z) - θ₀ (ι z) + d' - ∑ j, α j) :
    ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      StripIndex.IsEndBasis (ι ⁻¹' L₀) (ι ⁻¹' L₁) z B θ ∧
        StripIndex.degree (θ₀ ∘ ι) (θ₁ ∘ ι) θ z = k := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain rfl : d' = d := by
    have h1 := finrank_tangent_of_isSubmanifold h₀ hz.1
    rwa [hΛ₀, finrank_span_eq_card (he.restrict_scalars' ℝ), Fintype.card_fin] at h1
  -- the basis, read on the manifold
  have hmem : ∀ j, ∃ v : Fin d' → ℂ, differentialAt ι z v = e j := fun j =>
    (mem_tangent_range_iff hι).1 (hs ▸ Submodule.subset_span (mem_range_self j))
  choose f hf using hmem
  have hfe : LinearIndependent ℂ f := LinearIndependent.of_comp (complexDifferential hι z) (by
    rw [show complexDifferential hι z ∘ f = e from funext hf]
    exact he)
  have hc : ∀ (c : ℂ) (v : Fin d' → ℂ), differentialAt ι z (c • v) = c • differentialAt ι z v :=
    (complexDifferential hι z).map_smul
  have hexp : ∀ j, Complex.exp ((-(Real.pi * α j) : ℝ) * Complex.I) •
      ((Circle.exp (Real.pi * α j) : ℂ) • f j) = f j := fun j => by
    rw [smul_smul, Circle.coe_exp, ← Complex.exp_add]
    simp
  refine ⟨_, fun j => -(Real.pi * α j), StripIndex.isEndBasis_of_basis
    (e := fun j => (Circle.exp (Real.pi * α j) : ℂ) • f j) ?_ (fun j n h => ?_)
    (P₀ := (tangent L₁ (ι z)).comap (differentialAt (d := d') ι z).toLinearMap)
    (P₁ := (tangent L₀ (ι z)).comap (differentialAt (d := d') ι z).toLinearMap)
    (fun j => ?_) (fun j => ?_)
    (fun v hv => mem_tangentVectors_of_differentialAt_mem hι h₁ hL₁ hz.2 hv)
    (fun v hv => mem_tangentVectors_of_differentialAt_mem hι h₀ hL₀ hz.1 hv), ?_⟩
  · exact linearIndependent_smul hfe fun j => Circle.coe_ne_zero _
  · have h1 : α j = -n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    obtain ⟨h2, h3⟩ := hα j
    rw [h1] at h2 h3
    norm_cast at h2 h3
    omega
  · refine Submodule.mem_comap.2 (?_ : differentialAt (d := d') ι z _ ∈ tangent L₁ (ι z))
    rw [hc, hf, hΛ₁]
    exact Submodule.subset_span ⟨j, rfl⟩
  · refine Submodule.mem_comap.2 (?_ : differentialAt (d := d') ι z _ ∈ tangent L₀ (ι z))
    rw [hexp, hf, hΛ₀]
    exact Submodule.subset_span ⟨j, rfl⟩
  · have h1 : ∀ j, Int.fract (-(Real.pi * α j) / Real.pi) = 1 - α j := fun j => by
      have h2 : Int.fract (α j) = α j := Int.fract_eq_self.2 ⟨(hα j).1.le, (hα j).2⟩
      rw [neg_div, mul_div_cancel_left₀ _ Real.pi_ne_zero,
        Int.fract_neg (h2.trans_ne (hα j).1.ne'), h2]
    rw [StripIndex.degree, Finset.sum_congr rfl fun j _ => h1 j, hk]
    simp
    ring

/-- The Maslov degree of a common point is the degree by the phases, for the basis of its
angles. -/
theorem exists_isEndBasis_of_hasMaslovDegree (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : HigherBord.IsSubmanifold d L₀) (h₁ : HigherBord.IsSubmanifold d L₁)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι) (hz : z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁) {k : ℤ}
    (h : HasMaslovDegree (range ι) (ι z) (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z))
      (θ₁ (ι z)) k) :
    ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
      StripIndex.IsEndBasis (ι ⁻¹' L₀) (ι ⁻¹' L₁) z B θ ∧
        StripIndex.degree (θ₀ ∘ ι) (θ₁ ∘ ι) θ z = k := by
  obtain ⟨d', e, α, he, hs, hα, hΛ₀, hΛ₁, hk⟩ := h
  exact exists_isEndBasis_of_angles hι h₀ h₁ hL₀ hL₁ hz he.linearIndependent hs hα hΛ₀ hΛ₁ hk

/-- **The degrees of the common points.** Two transverse graded Lagrangian submanifolds have Maslov
degrees at their common points, which are the degrees by the phases. -/
theorem exists_maslovDegree {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ deg : M → ℤ, ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁,
      HasMaslovDegree (range ι) (ι z) (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z))
        (deg z) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h : ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, ∃ k : ℤ, HasMaslovDegree (range ι) (ι z)
      (tangent L₀ (ι z)) (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z)) k := fun z hz => by
    refine exists_hasMaslovDegree (T := LinearMap.range (complexDifferential hι z)) (d := d)
      ?_ ?_ (Submodule.span_mono (tangentConeAt_mono h₀.1))
      (Submodule.span_mono (tangentConeAt_mono h₁.1)) (h₀.2.2.1 _ hz.1) (h₁.2.2.1 _ hz.2)
      (ht _ hz) (h₀.2.2.2.2.2 _ hz.1) (h₁.2.2.2.2.2 _ hz.2)
    · rw [LinearMap.finrank_range_of_inj (f := complexDifferential hι z)
        (injective_mfderiv_of_isKahlerEmbedding hι z)]
      simp
    · ext w
      exact (mem_tangent_range_iff hι).symm
  choose! deg hdeg using h
  exact ⟨deg, hdeg⟩

/-- **The indices of a regular path.** The holomorphic discs of a regular path between two graded
Lagrangian submanifolds have the differences of the Maslov degrees as indices. -/
theorem hasIndices_of_isRegularPath {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hι : @IsKahlerEmbedding E _ _ d M _ _ ι) (hη : IsVolumeFormOn (range ι) η)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsRegularPath ι J L₀ L₁) {deg : M → ℤ}
    (hdeg : ∀ z ∈ ι ⁻¹' L₀ ∩ ι ⁻¹' L₁, HasMaslovDegree (range ι) (ι z) (tangent L₀ (ι z))
      (θ₀ (ι z)) (tangent L₁ (ι z)) (θ₁ (ι z)) (deg z)) :
    HasIndices J (ι ⁻¹' L₀) (ι ⁻¹' L₁) deg := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  exact (isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hJ.2.1).hasIndices
    (isTamedPath_of_isFloerPath hι hJ.1 h₀.2.2.1 h₁.2.2.1)
    (isAlmostComplexPath_complexStructurePath hι)
    (isPhasedPair_pullbackVolume hι hη h₀.2.2.2.2 h₁.2.2.2.2)
    (fun z hz => exists_isEndBasis_of_hasMaslovDegree hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 hz (hdeg z hz))
    hJ.2.2

end Submanifold

end SeidelSmith

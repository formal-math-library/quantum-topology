/-
Polyhomogeneity of fields near a boundary point.
-/
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.FurtherNotions.NahmPole.ComposedExpansion
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.ChartTransfer
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.KernelTransfer

/-!
# Polyhomogeneity near a point

A function on the half space `y ≥ 0` is polyhomogeneous near a point when it is on the half of an
open neighbourhood.  For the fields of a bundle this depends neither on the gauge, as long as that
is smooth up to `y = 0`, nor on the chart or the trivialisation.

## Main definitions

* `FurtherNotions.NahmPole.IsPolyhomogeneousAt`: functions polyhomogeneous near a point.
* `FurtherNotions.NahmPole.IsPolyhomogeneousNear`: fields polyhomogeneous near a point.

## Main results

* `FurtherNotions.NahmPole.IsPolyhomogeneousAt.comp`: smooth functions of decaying functions.
* `FurtherNotions.NahmPole.isPolyhomogeneousAt_gauge`: changes of gauge.
* `FurtherNotions.NahmPole.IsPolyhomogeneousNear.change`: changes of chart and trivialisation.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherNotions.NahmPole

section Functions

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {V : Set Coord} {z₀ : Coord}

/-- The function `f` is polyhomogeneous near the point `z`. -/
def IsPolyhomogeneousAt (f : Coord → E) (z : Coord) : Prop :=
  ∃ V, IsOpen V ∧ z ∈ V ∧ IsPolyhomogeneousOn (V ∩ closedUpperPart) f

variable [FiniteDimensional ℝ E] {f f' : Coord → E}

/-- Polyhomogeneity near a point in terms of expansions. -/
theorem isPolyhomogeneousAt_iff : IsPolyhomogeneousAt f z₀ ↔
    ∃ V, IsOpen V ∧ z₀ ∈ V ∧ ContDiffOn ℝ ∞ f (V ∩ upperPart) ∧ HasFullExpansion V f :=
  exists_congr fun _ => and_congr_right fun hV => and_congr_right fun _ =>
    ⟨fun h => ⟨h.2.1.mono fun _ hz => ⟨⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩,
      .of_isPolyhomogeneousOn hV h⟩, fun h => isPolyhomogeneousOn_of_hasExpansionTo hV h.1 h.2⟩

namespace IsPolyhomogeneousAt

/-- Functions smooth up to the boundary are polyhomogeneous. -/
theorem of_contDiffOn (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (hf : ContDiffOn ℝ ∞ f (V ∩ closedUpperPart)) : IsPolyhomogeneousAt f z₀ :=
  isPolyhomogeneousAt_iff.2 ⟨V, hV, hz₀, hf.mono (inter_subset_inter_right _ upperPart_subset),
    hasFullExpansion_of_contDiffOn hV hf⟩

/-- Only the values for `y > 0` near the point matter. -/
theorem congr (hf : IsPolyhomogeneousAt f z₀) (hV : IsOpen V) (hz₀ : z₀ ∈ V)
    (he : EqOn f f' (V ∩ upperPart)) : IsPolyhomogeneousAt f' z₀ := by
  obtain ⟨V', hV', hz₀', hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  exact isPolyhomogeneousAt_iff.2 ⟨V ∩ V', hV.inter hV', ⟨hz₀, hz₀'⟩,
    (hs.mono fun z hz => ⟨hz.1.2, hz.2⟩).congr fun z hz => (he ⟨hz.1.1, hz.2⟩).symm,
    (hf.mono_set inter_subset_right).congr fun z hz => he ⟨hz.1.1.1, hz.2⟩⟩

/-- Sums. -/
theorem add (hf : IsPolyhomogeneousAt f z₀) (hf' : IsPolyhomogeneousAt f' z₀) :
    IsPolyhomogeneousAt (fun z => f z + f' z) z₀ := by
  obtain ⟨V, hV, hz, hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  obtain ⟨V', hV', hz', hs', hf'⟩ := isPolyhomogeneousAt_iff.1 hf'
  exact isPolyhomogeneousAt_iff.2 ⟨V ∩ V', hV.inter hV', ⟨hz, hz'⟩,
    (hs.mono fun z hz => ⟨hz.1.1, hz.2⟩).add (hs'.mono fun z hz => ⟨hz.1.2, hz.2⟩),
    (hf.mono_set inter_subset_left).add (hf'.mono_set inter_subset_right)⟩

/-- Linear images. -/
theorem clm [FiniteDimensional ℝ F] (L : E →L[ℝ] F) (hf : IsPolyhomogeneousAt f z₀) :
    IsPolyhomogeneousAt (fun z => L (f z)) z₀ := by
  obtain ⟨V, hV, hz, hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  exact isPolyhomogeneousAt_iff.2 ⟨V, hV, hz, L.contDiff.comp_contDiffOn hs, hf.clm L⟩

/-- Bilinear operations. -/
theorem bilinear [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] (B : E →L[ℝ] F →L[ℝ] H)
    {g : Coord → F} (hf : IsPolyhomogeneousAt f z₀) (hg : IsPolyhomogeneousAt g z₀) :
    IsPolyhomogeneousAt (fun z => B (f z) (g z)) z₀ := by
  obtain ⟨V, hV, hz, hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  obtain ⟨V', hV', hz', hs', hg⟩ := isPolyhomogeneousAt_iff.1 hg
  exact isPolyhomogeneousAt_iff.2 ⟨V ∩ V', hV.inter hV', ⟨hz, hz'⟩,
    (B.contDiff.comp_contDiffOn (hs.mono fun z hz => ⟨hz.1.1, hz.2⟩)).clm_apply
      (hs'.mono fun z hz => ⟨hz.1.2, hz.2⟩),
    (hf.mono_set inter_subset_left).bilinear (hV.inter hV') B (hg.mono_set inter_subset_right)⟩

/-- Derivatives. -/
theorem fderiv (hf : IsPolyhomogeneousAt f z₀) (μ : Fin 4) :
    IsPolyhomogeneousAt (fun z => _root_.fderiv ℝ f z (Pi.single μ 1)) z₀ := by
  obtain ⟨V, hV, hz, hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  exact isPolyhomogeneousAt_iff.2 ⟨V, hV, hz, (hs.fderiv_of_isOpen (hV.inter isOpen_upperPart)
    le_rfl).clm_apply contDiffOn_const, hasFullExpansion_fderiv hV hs hf μ⟩

/-- Functions with polyhomogeneous components. -/
theorem pi {g : Coord → Fin 4 → E} (hg : ∀ μ, IsPolyhomogeneousAt (fun z => g z μ) z₀) :
    IsPolyhomogeneousAt g z₀ := by
  choose V hV hz hs hf using fun μ => isPolyhomogeneousAt_iff.1 (hg μ)
  refine isPolyhomogeneousAt_iff.2 ⟨⋂ μ, V μ, isOpen_iInter_of_finite hV, mem_iInter.2 hz,
    contDiffOn_pi.2 fun μ => (hs μ).mono (inter_subset_inter_left _ (iInter_subset V μ)),
    fun L N => ?_⟩
  have h := HasExpansionTo.sum Finset.univ fun μ _ =>
    (hf μ).mono_set (iInter_subset V μ) (L.comp (.single ℝ (fun _ => E) μ)) N
  refine h.congr fun z _ => ?_
  simp only [ContinuousLinearMap.comp_apply, ← Complex.ofReal_sum, ← map_sum]
  exact congrArg (fun x => ((L x : ℝ) : ℂ)) (Finset.univ_sum_single (g z))

/-- **Smooth functions** of polyhomogeneous functions that decay. -/
theorem comp (h0 : z₀ 3 = 0) (hf : IsPolyhomogeneousAt f z₀) (hV : IsOpen V) (hz₀ : z₀ ∈ V) {a : ℝ}
    (ha : 0 < a) (hb : ∀ K, IsCompact K → K ⊆ V → ∃ C, ∀ z ∈ K ∩ upperPart, ‖f z‖ ≤ C * z 3 ^ a)
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hm : MapsTo f (V ∩ upperPart) K₀) [FiniteDimensional ℝ F] {g : E → F}
    (hg : ContDiffOn ℝ ∞ g U) : IsPolyhomogeneousAt (fun z => g (f z)) z₀ := by
  obtain ⟨V', hV', hz₀', hs, hf⟩ := isPolyhomogeneousAt_iff.1 hf
  have hx₀ : Fin.init z₀ ∈ boundaryPart (V ∩ V') := by
    show (Fin.snoc (Fin.init z₀) 0 : Coord) ∈ V ∩ V'
    rw [← h0, show (Fin.snoc (Fin.init z₀) (z₀ 3) : Coord) = z₀ from Fin.snoc_init_self z₀]
    exact ⟨hz₀, hz₀'⟩
  obtain ⟨T, Y, hT, hY, hxT, hTV⟩ := exists_boundaryBox_subset (hV.inter hV') hx₀
  have hB := isOpen_boundaryBox hT Y
  obtain ⟨σ, hσ⟩ := hf.exists_isConormalNear hV'
  have hc := hσ T Y hT hY (hTV.trans inter_subset_right)
  have hc' : IsConormal (a - a / 2) (boundaryBox T Y) f := hc.of_bound hB
    ⟨(hc 0).1, fun l hl K hK hKB => by
      obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
      exact hb K hK (hKB.trans (hTV.trans inter_subset_left))⟩ (half_pos ha)
  have hm' : MapsTo f (boundaryBox T Y ∩ upperPart) K₀ := fun z hz => hm ⟨(hTV hz.1).1, hz.2⟩
  refine isPolyhomogeneousAt_iff.2 ⟨boundaryBox T Y, hB, ⟨hxT, by rwa [h0, abs_zero]⟩,
    hg.comp (hs.mono fun z hz => ⟨(hTV hz.1).2, hz.2⟩) fun z hz => hKU (hm' hz),
    hasFullExpansion_comp hB hU hK₀ hKU (by linarith) hc'
      (hf.mono_set (hTV.trans inter_subset_right)) hm' hg⟩

/-- Affine images, smooth up to the boundary. -/
theorem affine [FiniteDimensional ℝ F] {f' : Coord → F} (hf : IsPolyhomogeneousAt f z₀)
    (hV : IsOpen V) (hz₀ : z₀ ∈ V) {J : Coord → E →L[ℝ] F} {R : Coord → F}
    (hJ : ContDiffOn ℝ ∞ J (V ∩ closedUpperPart)) (hR : ContDiffOn ℝ ∞ R (V ∩ closedUpperPart))
    (he : ∀ z ∈ V ∩ upperPart, f' z = J z (f z) + R z) : IsPolyhomogeneousAt f' z₀ :=
  (((of_contDiffOn hV hz₀ hJ).bilinear (.id ℝ (E →L[ℝ] F)) hf).add
    (of_contDiffOn hV hz₀ hR)).congr hV hz₀ fun z hz => (he z hz).symm

end IsPolyhomogeneousAt

end Functions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The change `X ↦ a (M X) b` of the components of a one-form. -/
def formMap (a b : 𝔸) (M : Fin 4 → Coord) : (Fin 4 → 𝔸) →L[ℝ] Fin 4 → 𝔸 :=
  ContinuousLinearMap.pi fun μ => ∑ ν, M μ ν •
    ((ContinuousLinearMap.mul ℝ 𝔸 a).comp ((ContinuousLinearMap.mul ℝ 𝔸).flip b)).comp
      (ContinuousLinearMap.proj ν)

/-- The components of the changed form. -/
theorem formMap_apply (a b : 𝔸) (M : Fin 4 → Coord) (X : Fin 4 → 𝔸) (μ : Fin 4) :
    formMap a b M X μ = a * (∑ ν, M μ ν • X ν) * b := by
  simp [formMap, Finset.mul_sum, Finset.sum_mul, mul_assoc]

variable [FiniteDimensional ℝ 𝔸]

/-- The change depends smoothly on its data. -/
theorem contDiffOn_formMap {S : Set Coord} {a b : Coord → 𝔸} {M : Coord → Fin 4 → Coord}
    (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S)
    (hM : ∀ μ, ContDiffOn ℝ ∞ (fun z => M z μ) S) :
    ContDiffOn ℝ ∞ (fun z => formMap (a z) (b z) (M z)) S :=
  contDiffOn_clm_apply.2 fun X => contDiffOn_pi.2 fun μ => by
    simp only [formMap_apply]
    exact (ha.mul (ContDiffOn.sum fun ν _ =>
      (contDiffOn_pi.1 (hM μ) ν).smul contDiffOn_const)).mul hb

/-- **Gauges smooth up to the boundary** preserve the polyhomogeneity of fields near a point. -/
theorem isPolyhomogeneousAt_gauge {V : Set Coord} (hV : IsOpen V) {z₀ : Coord} (hz₀ : z₀ ∈ V)
    {u v : Coord → 𝔸} (hu : ContDiffOn ℝ ∞ u (V ∩ closedUpperPart))
    (hv : ContDiffOn ℝ ∞ v (V ∩ closedUpperPart)) {A Φ : Coord → Fin 4 → 𝔸}
    (hA : IsPolyhomogeneousAt A z₀) (hΦ : IsPolyhomogeneousAt Φ z₀) :
    IsPolyhomogeneousAt (fun z μ => v z * A z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)) z₀ ∧
      IsPolyhomogeneousAt (fun z μ => v z * Φ z μ * u z) z₀ := by
  have hJ := contDiffOn_formMap hv hu (M := fun _ μ => Pi.single μ 1) fun _ => contDiffOn_const
  refine ⟨hA.affine hV hz₀ hJ (R := fun z μ => v z * halfDeriv V μ u z)
    (contDiffOn_pi.2 fun μ => hv.mul (contDiffOn_halfDeriv hV hu μ)) fun z hz => funext fun μ => ?_,
    hΦ.affine hV hz₀ hJ (contDiffOn_const (c := 0)) fun z _ => funext fun μ => ?_⟩
  · simp [formMap_apply, halfDeriv_eq hV hz, Pi.single_apply]
  · simp [formMap_apply, Pi.single_apply]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

omit [FiniteDimensional ℝ 𝔸] in
/-- In the chart `φ` and the trivialisation `i` the fields are polyhomogeneous near the point
`x`. -/
def IsPolyhomogeneousNear (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (i : P.ι) (x : W) : Prop :=
  IsPolyhomogeneousAt (F.connectionIn φ i) (coords φ x) ∧
    IsPolyhomogeneousAt (F.higgsIn φ i) (coords φ x)

/-- **Polyhomogeneity of fields does not depend on the chart and the trivialisation.** -/
theorem IsPolyhomogeneousNear.change {F : Fields P} {i j : P.ι} {x : W}
    (h : IsPolyhomogeneousNear F φ i x) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hφi : φ.source ⊆ P.baseSet i)
    (hψj : ψ.source ⊆ P.baseSet j) (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    IsPolyhomogeneousNear F ψ j x := by
  obtain ⟨⟨V₁, hV₁, hx₁, hA⟩, V₂, hV₂, hx₂, hΦ⟩ := h
  set D := domain ψ ∩ param ψ ⁻¹' φ.source
  have key : ∀ (V' : Set Coord), IsOpen V' → coords φ x ∈ V' → ∃ V, IsOpen V ∧ coords ψ x ∈ V ∧
      V ∩ closedUpperPart ⊆ D ∧ IsBoundaryMap V V' (coords φ ∘ param ψ) := by
    intro V' hV' hx'
    have hN : IsOpen (φ.source ∩ coords φ ⁻¹' V') :=
      (contMDiffOn_coords hφ).continuousOn.isOpen_inter_preimage φ.open_source hV'
    have htr := openExtension_inter_eq_preimage (contMDiffOn_param hψ).continuousOn hN
    refine ⟨_, isOpen_openExtension _, (htr.ge ⟨coords_mem_domain hxψ, ?_⟩).1, fun z hz => ?_,
      isBoundaryMap_coordsParam hψ hφ hN inter_subset_left hV' fun y hy => hy.2⟩
    · rw [mem_preimage, param_coords hxψ]; exact ⟨hxφ, hx'⟩
    · exact ⟨(htr.le hz).1, (htr.le hz).2.1⟩
  have hVi : ∀ z ∈ D, param ψ z ∈ P.baseSet j ∩ P.baseSet i := fun z hz =>
    ⟨hψj (param_mem_source hz.1), hφi hz.2⟩
  have hσ : ContDiffOn ℝ ∞ (fun z => P.transition j i (param ψ z)) D :=
    (contDiffOn_transition_param hψ j i).mono fun z hz => ⟨hz.1, hVi z hz⟩
  have hτ : ContDiffOn ℝ ∞ (fun z => P.transition i j (param ψ z)) D :=
    (contDiffOn_transition_param hψ i j).mono fun z hz => ⟨hz.1, (hVi z hz).2, (hVi z hz).1⟩
  have hJ : ∀ μ, ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (coords φ ∘ param ψ) D z
      (Pi.single μ 1)) D := fun μ => ((contDiffOn_coords_param hψ hφ).fderivWithin
    (uniqueDiffOn_overlap hψ φ) le_rfl).clm_apply contDiffOn_const
  have hcs : ∀ (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸), ∀ z ∈ D,
      0 < z 3 → ∀ μ, component ψ η z μ = ∑ ν, fderivWithin ℝ (coords φ ∘ param ψ) D z
        (Pi.single μ 1) ν • component φ η ((coords φ ∘ param ψ) z) ν := fun η z hz hpos μ =>
    component_eq_sum η hψ hφ hz.1 hpos hz.2 μ
  refine ⟨?_, ?_⟩
  · obtain ⟨V, hV, hxV, hVD, hT⟩ := key V₁ hV₁ hx₁
    refine ⟨V, hV, hxV, isPolyhomogeneousOn_congr_upperPart hV (isPolyhomogeneousOn_affineChange hT
      ((contDiffOn_formMap hσ hτ hJ).mono hVD)
      (R := fun z μ => P.transition j i (param ψ z) *
        halfDeriv V μ (fun w => P.transition i j (param ψ w)) z)
      (contDiffOn_pi.2 fun μ => (hσ.mono hVD).mul (contDiffOn_halfDeriv hV (hτ.mono hVD) μ)) hA)
      fun z hz => funext fun μ => ?_⟩
    have hzD := hVD ⟨hz.1, upperPart_subset hz.2⟩
    have hn : V ∩ closedUpperPart ∈ 𝓝 z := mem_of_superset ((hV.inter isOpen_upperPart).mem_nhds hz)
      (inter_subset_inter_right _ upperPart_subset)
    have hs : domain ψ ∩ param ψ ⁻¹' (P.baseSet i ∩ P.baseSet j) ∈ 𝓝 z :=
      mem_of_superset hn fun w hw => ⟨(hVD hw).1, (hVi w (hVD hw)).2, (hVi w (hVD hw)).1⟩
    have hAi : F.connectionIn ψ i z μ = ∑ ν, fderivWithin ℝ (coords φ ∘ param ψ) D z
        (Pi.single μ 1) ν • F.connectionIn φ i ((coords φ ∘ param ψ) z) ν := hcs _ z hzD hz.2 μ
    rw [connectionIn_change F hψ hzD.1 hz.2 (hVi z hzD).1 (hVi z hzD).2 μ, hAi, Pi.add_apply,
      formMap_apply, halfDeriv_eq hV hz, fderivWithin_of_mem_nhds hs]
  · obtain ⟨V, hV, hxV, hVD, hT⟩ := key V₂ hV₂ hx₂
    refine ⟨V, hV, hxV, isPolyhomogeneousOn_congr_upperPart hV (isPolyhomogeneousOn_affineChange hT
      ((contDiffOn_formMap hσ hτ hJ).mono hVD) (contDiffOn_const (c := 0)) hΦ)
      fun z hz => funext fun μ => ?_⟩
    have hzD := hVD ⟨hz.1, upperPart_subset hz.2⟩
    have hΦi : F.higgsIn ψ i z μ = ∑ ν, fderivWithin ℝ (coords φ ∘ param ψ) D z
        (Pi.single μ 1) ν • F.higgsIn φ i ((coords φ ∘ param ψ) z) ν := hcs _ z hzD hz.2 μ
    rw [higgsIn_change F hψ hzD.1 hz.2 (hVi z hzD).1 (hVi z hzD).2 μ, hΦi, add_zero, formMap_apply]

end FurtherNotions.NahmPole

end

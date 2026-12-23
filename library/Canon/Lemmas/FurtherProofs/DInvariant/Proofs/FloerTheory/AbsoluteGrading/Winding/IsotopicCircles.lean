import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.WindingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy

/-!
# The turns of homotopic circles

The turns of a regular closed curve against a section are unchanged by regular homotopies off the
zeros, and a change of parameter multiplies them by its degree.  So two embedded circles that are
homotopic off a closed set containing the zeros have, up to orientation, the same turns when one
of them does not separate.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.circleTurning_eq_of_regular`: regular
  homotopies.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.circleTurning_comp_eq_degree_mul`: changes
  of parameter.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_circleTurning_eq_degree_mul`:
  homotopic circles. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ : S → ℂ}

/-- The ratios of a smooth family of curves are continuous in both variables. -/
theorem continuous_velocityRatio_family
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {G : ℝ × Circle → S} (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) 1 G) {K : Set ℝ}
    (h0 : ∀ s ∈ K, ∀ t, σ (G (s, t)) ≠ 0) :
    ContinuousOn (fun p : ℝ × Circle => velocityRatio σ (fun t => G (p.1, t)) p.2)
      (K ×ˢ univ) := by
  set R : ℝ × Circle → ℂ := fun p => velocityRatio σ (fun t => G (p.1, t)) p.2
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 fun q : ℝ × ℝ => G (q.1, Circle.exp q.2) :=
    hG.comp ((contDiff_fst.contMDiff).prodMk
      (contMDiff_circleExp.comp contDiff_snd.contMDiff))
  have hslice : ∀ s, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => G (s, Circle.exp θ) := fun s =>
    hE.comp (contDiff_const.prodMk contDiff_id).contMDiff
  rintro ⟨s, t⟩ ⟨hs, -⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  set x := G (s, Circle.exp θ)
  set χ := chartAt ℂ x
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
  set O : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => G (q.1, Circle.exp q.2)) ⁻¹' χ.source with hO'
  have hO : IsOpen O := χ.open_source.preimage hE.continuous
  have hF : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => χ (G (q.1, Circle.exp q.2))) O := fun q hq =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas x) hq).comp q (hE q))).contDiffWithinAt
  have hv : ∀ q ∈ O, component (fun _ => velocity (fun t => G (q.1, t)) (Circle.exp q.2)) χ
      (G (q.1, Circle.exp q.2)) =
        fderiv ℝ (fun q : ℝ × ℝ => χ (G (q.1, Circle.exp q.2))) q (0, 1) := fun q hq => by
    rw [← coordVelocity_eq (c := fun t => G (q.1, t)) (hslice q.1) hq]
    refine (hasDerivAt_coordVelocity (c := fun t => G (q.1, t)) (hslice q.1) hq).unique ?_
    exact ((hF.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hq)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
  have hd : ∀ p ∈ χ.source, deriv (χ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hm (mem_chart_source ℂ _) hp
  have hxs : (s, θ) ∈ O := mem_chart_source ℂ x
  have hc : ContinuousAt (fun q : ℝ × ℝ => R (q.1, Circle.exp q.2)) (s, θ) := by
    refine (((((hF.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt
      (hO.mem_nhds hxs)).clm_apply (continuousAt_const (y := ((0 : ℝ), (1 : ℝ))))).pow 4).div
      (((hσ _ hm).continuousAt (χ.open_source.mem_nhds hxs)).comp (f := fun q : ℝ × ℝ =>
        G (q.1, Circle.exp q.2)) hE.continuous.continuousAt) ?_).congr ?_
    · exact mul_ne_zero (pow_ne_zero _ (hd x hxs)) (h0 s hs _)
    · filter_upwards [hO.mem_nhds hxs] with q hq
      simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply, R, velocityRatio,
        quarticComponent, ← hv q hq, component, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hd _ hq))
  have hq : IsOpenMap fun q : ℝ × ℝ => (q.1, Circle.exp q.2) :=
    IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  refine ContinuousAt.continuousWithinAt ?_
  intro U hU
  rw [Filter.mem_map]
  exact Filter.mem_of_superset (hq.image_mem_nhds (hc.preimage_mem_nhds hU))
    (by rintro _ ⟨q, hq, rfl⟩; exact hq)

/-- **Regular homotopies keep the turns.** -/
theorem circleTurning_eq_of_regular
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {G : ℝ × Circle → S} (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) 1 G)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, velocity (fun t => G (s, t)) t ≠ 0)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, σ (G (s, t)) ≠ 0) :
    circleTurning σ (fun t => G (0, t)) = circleTurning σ fun t => G (1, t) :=
  loopTurns_eq_of_homotopy (H := fun p : ℝ × Circle => velocityRatio σ (fun t => G (p.1, t)) p.2)
    (continuous_velocityRatio_family hσ hG h0)
    fun s hs t => velocityRatio_ne_zero (c := fun t => G (s, t)) (hv s hs) (h0 s hs) t

/-- **A change of parameter** multiplies the turns of an embedded circle by its degree. -/
theorem circleTurning_comp_eq_degree_mul
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {c c' : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hinj : Function.Injective c) (hv : ∀ t, velocity c t ≠ 0) (h0 : ∀ t, σ (c t) ≠ 0)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ))
    (hv' : ∀ t, velocity c' t ≠ 0) {δ : C(Circle, Circle)} (hδ : ∀ t, c (δ t) = c' t) :
    circleTurning σ c' = Circle.degree δ * circleTurning σ c := by
  have hr : range c' ⊆ range c := range_subset_iff.2 fun t => ⟨δ t, hδ t⟩
  have hpar : ∀ t, ∃ r : ℝ, velocity c' t = (r : ℂ) * velocity c (δ t) := fun t => by
    obtain ⟨γ, h₀, hγ, h₁, h₂⟩ := isTangentVector_range_real_mul hc' t 1
    rw [Complex.ofReal_one, one_mul] at h₂
    refine (isTangentVector_range_iff hc hinj hv).1 ?_
    rw [hδ t]
    exact ⟨γ, h₀, fun u => hr (hγ u), h₁, h₂⟩
  choose r hr' using hpar
  have hr0 : ∀ t, r t ≠ 0 := fun t e => hv' t (by simp [hr' t, e])
  have h0' : ∀ t, σ (c' t) ≠ 0 := fun t => hδ t ▸ h0 _
  set f : C(Circle, ℂ) := ⟨velocityRatio σ c, continuous_velocityRatio hσ hc h0⟩
  set f' : C(Circle, ℂ) := ⟨velocityRatio σ c', continuous_velocityRatio hσ hc' h0'⟩
  have hf0 : ∀ t, f t ≠ 0 := velocityRatio_ne_zero hv h0
  have hf0' : ∀ t, f' t ≠ 0 := velocityRatio_ne_zero hv' h0'
  have e : Surface.Disc.directionFrom 0 f' hf0' =
      (Surface.Disc.directionFrom 0 f hf0).comp δ := by
    refine ContinuousMap.ext fun t => Circle.ext ?_
    have hpos : 0 < r t ^ 4 :=
      lt_of_lt_of_eq (pow_pos (mul_self_pos.2 (hr0 t)) 2) (by ring)
    have ef : f' t = ((r t ^ 4 : ℝ) : ℂ) * f (δ t) := by
      show velocityRatio σ c' t = _ * velocityRatio σ c (δ t)
      rw [velocityRatio, velocityRatio, hr' t, hδ t]
      push_cast
      ring
    rw [ContinuousMap.comp_apply, Surface.Disc.coe_directionFrom, Surface.Disc.coe_directionFrom,
      sub_zero, sub_zero, ef, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hpos.ne')]
  rw [circleTurning, circleTurning, show velocityRatio σ c' = ⇑f' from rfl,
    show velocityRatio σ c = ⇑f from rfl, loopTurns_eq_degree hf0', loopTurns_eq_degree hf0, e,
    Circle.degree_comp, mul_comm]

/-- A smoothly embedded circle is regular. -/
theorem velocity_ne_zero_of_isSmoothEmbedding {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (t : Circle) : velocity c t ≠ 0 :=
  (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c) (fun _ => hc)
    fun i j h => absurd (Subsingleton.elim i j) h).velocity_ne_zero 0 t

/-- **Homotopic circles.**  An embedded circle that is homotopic, off a closed set that holds the
zeros, to an embedded circle that does not separate is up to a homotopy a change of parameter of
it, and has its turns times the degree of this change. -/
theorem exists_circleTurning_eq_degree_mul [CompactSpace S]
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {W : Set S} (hW : IsClosed W) (hWne : W.Nonempty) (hzero : ∀ p, σ p = 0 → p ∈ W)
    {c c' : C(Circle, (Wᶜ : Set S))}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (c t : S))
    (hc' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun t => (c' t : S))
    (hsep : IsPreconnected (range fun t => (c t : S))ᶜ) (H : c.Homotopic c') :
    ∃ δ : C(Circle, Circle), Function.Injective δ ∧ (c.comp δ).Homotopic c ∧
      circleTurning σ (fun t => (c' t : S)) =
        Circle.degree δ * circleTurning σ fun t => (c t : S) := by
  obtain ⟨F⟩ := H
  obtain ⟨L, hL, hLW, A, hA⟩ := exists_ambientIsotopy_of_homotopic hW hWne hc hc' hsep
    (F := fun p => (F p : S)) (continuous_subtype_val.comp F.continuous)
    (by simpa using hc.isEmbedding.injective) (by simpa using hc'.isEmbedding.injective)
    (by simp) (by simp) fun p => (F p).2
  have hfix : ∀ s, ∀ p ∈ W, A.map s p = p := fun s p hp =>
    A.map_eq_self s p fun h => disjoint_left.1 hLW h hp
  have hoff : ∀ s p, p ∉ W → A.map s p ∉ W := fun s p hp h =>
    hp (((A.map s).injective (hfix s _ h)) ▸ h)
  have hemb : ∀ s, Function.Injective fun t => A.map s (c t : S) := fun s =>
    (A.map s).injective.comp hc.isEmbedding.injective
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × Circle => A.map p.1 (c p.2 : S) :=
    A.contMDiff_map.comp (contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd))
  have hv : ∀ s t, velocity (fun t => A.map s (c t : S)) t ≠ 0 := fun s t => by
    rw [show (fun t => A.map s (c t : S)) = A.map s ∘ fun t => (c t : S) from rfl,
      MOV.velocity_comp hc.contMDiff (A.map s).contMDiff]
    exact fun e => velocity_ne_zero_of_isSmoothEmbedding hc t
      (MOV.injective_mfderiv (A.map s) _ (e.trans (map_zero _).symm))
  have h0 : ∀ s t, σ (A.map s (c t : S)) ≠ 0 := fun s t e => hoff s _ (c t).2 (hzero _ e)
  have e₁ := circleTurning_eq_of_regular hσ (hG.of_le (by simp)) (fun s _ => hv s)
    fun s _ => h0 s
  simp only [A.map_zero] at e₁
  set c₁ : C(Circle, S) := ⟨fun t => A.map 1 (c t : S),
    (A.map 1).continuous.comp hc.contMDiff.continuous⟩
  have hex : ∀ t, ∃ u, c₁ u = (c' t : S) := fun t => by
    show (c' t : S) ∈ range c₁
    rw [show range c₁ = range fun t => (c' t : S) by
      rw [← hA, ← range_comp]
      rfl]
    exact mem_range_self t
  choose d hd using hex
  obtain ⟨δ, hδ'⟩ : ∃ δ : C(Circle, Circle), ∀ t, A.map 1 (c (δ t) : S) = (c' t : S) :=
    ⟨⟨d, (c₁.continuous.isClosedEmbedding (hemb 1)).isEmbedding.isInducing.continuous_iff.2
      (hc'.contMDiff.continuous.congr fun t => (hd t).symm)⟩, hd⟩
  refine ⟨δ, fun u v e => hc'.isEmbedding.injective ?_, ?_, ?_⟩
  · show (c' u : S) = c' v
    rw [← hδ', ← hδ', e]
  · have K : (c.comp δ).Homotopic c' := ⟨{
      toFun := fun q => ⟨A.map (q.1 : ℝ) (c (δ q.2) : S), hoff _ _ (c _).2⟩
      continuous_toFun := (A.contMDiff_map.continuous.comp
        (((continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (c.continuous.comp
            (δ.continuous.comp continuous_snd))))).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp [A.map_zero])
      map_one_left := fun t => Subtype.ext (by simp [hδ']) }⟩
    exact K.trans (ContinuousMap.Homotopic.symm ⟨F⟩)
  · rw [e₁, circleTurning_comp_eq_degree_mul hσ (c := fun t => A.map 1 (c t : S))
      (((A.map 1).contMDiff.comp hc.contMDiff).comp contMDiff_circleExp |>.of_le (by simp))
      (hemb 1) (hv 1) (h0 1) ((hc'.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (velocity_ne_zero_of_isSmoothEmbedding hc') hδ']

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

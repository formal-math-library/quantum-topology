/-
A quartic section with prescribed windings along a dual pair and zeros near a point.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.WindingShift
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.EulerType

/-!
# A section with prescribed windings

A closed surface of genus `n` has a quartic section with finitely many simple zeros, `4 (2 - 2 n)`
with signs.  A diffeomorphism isotopic to the identity carries the zeros to points off two dual
systems of circles, as near as wished to a point off both.  A product with a map to the circle
keeps the zeros and their signs, and lowers the turns along the circles by its degrees, which
along a dual pair are any integers.

## Main results

* `FloerTheory.AbsoluteGrading.exists_hasFDerivAt_moveSection`: moved simple zeros keep their signs.
* `FloerTheory.AbsoluteGrading.exists_windingSection`: the section.
-/

noncomputable section

open Set Filter Function Bruschlinsky FloerAnalysis FloerAnalysis.IND HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open FloerTheory.GradingAgreement (IsDualPair)
open scoped Manifold ContDiff Topology

namespace FloerTheory.AbsoluteGrading

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

/-- A moved simple zero of a section keeps its sign. -/
theorem exists_hasFDerivAt_moveSection (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det)
    (hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm p : ℂ →L[ℝ] ℂ).det)
    {σ : S → ℂ} {q : S} (h0 : σ q = 0) {s : ℝ} {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
      (chartAt ℂ q q)) (hs : 0 < s * L.det) :
    ∃ L' : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => quarticComponent (moveSection φ σ)
      (chartAt ℂ (φ q)) ((chartAt ℂ (φ q)).symm z)) L' (chartAt ℂ (φ q) (φ q)) ∧
        0 < s * L'.det := by
  set c := chartAt ℂ q with hc
  set c' := chartAt ℂ (φ q) with hc'
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  have hm' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (φ q)
  set g : ℂ → ℂ := c ∘ φ.symm ∘ c'.symm with hg
  set D : ℂ →L[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ q) : ℂ →L[ℝ] ℂ) with hD
  have hx : c'.symm (c' (φ q)) = φ q := c'.left_inv (mem_chart_source ℂ _)
  have hgx : g (c' (φ q)) = c q := by
    simp only [hg, Function.comp_apply, hx, φ.symm_apply_apply]
  have hgD : HasFDerivAt g D (c' (φ q)) := by
    have h := hasFDerivAt_inCharts (φ.symm.mdifferentiable (by simp) (φ q))
    rw [φ.symm_apply_apply] at h
    exact h
  have hy : ContinuousAt (fun z => φ.symm (c'.symm z)) (c' (φ q)) :=
    φ.symm.continuous.continuousAt.comp (c'.continuousAt_symm (mem_chart_target ℂ _))
  set M : ℂ → ℂ := fun z =>
    clmHol (fderiv ℝ (c' ∘ φ ∘ c.symm) (c (φ.symm (c'.symm z)))) ^ 4 with hM
  have hcM : ContinuousAt M (c' (φ q)) :=
    ((continuousAt_clmHol_readIn φ.contMDiff hm' (mem_chart_source ℂ (φ q))).comp_of_eq hy
      (by rw [hx, φ.symm_apply_apply])).pow 4
  have hM0 : M (c' (φ q)) = holFactor φ q ^ 4 := by
    simp only [hM, hx, φ.symm_apply_apply]
    have key : ∀ {f : ℂ → ℂ} {K : ℂ →L[ℝ] ℂ} {x : ℂ}, HasFDerivAt f K x → fderiv ℝ f x = K :=
      fun h => h.fderiv
    rw [key (hasFDerivAt_inCharts (φ.mdifferentiable (by simp) q))]
    rfl
  have hG := (hgx ▸ hL :
    HasFDerivAt (fun z => quarticComponent σ c (c.symm z)) L (g (c' (φ q)))).comp _ hgD
  have hG0 : quarticComponent σ c (c.symm (g (c' (φ q)))) = 0 := by
    rw [hgx, c.left_inv (mem_chart_source ℂ q), quarticComponent, h0, mul_zero]
  refine ⟨M (c' (φ q)) • L.comp D,
    (RegionIndex.hasFDerivAt_mul_of_eq_zero hcM hG hG0).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [c'.open_target.mem_nhds (mem_chart_target ℂ (φ q)),
      hy.preimage_mem_nhds (c.open_source.mem_nhds
        (by rw [hx, φ.symm_apply_apply]; exact mem_chart_source ℂ q))] with z hz hzs
    have e := clmHol_fderiv_readIn φ.contMDiff hm hm' hzs
      (by rw [φ.apply_symm_apply]; exact c'.map_target hz)
    rw [φ.apply_symm_apply] at e
    simp only [hM, hg, Function.comp_apply, quarticComponent, moveSection, ← mul_assoc, ← mul_pow]
    rw [c.left_inv hzs, e]
  · have hdc : (L.comp D).det = L.det * D.det :=
      LinearMap.det_comp (L : ℂ →ₗ[ℝ] ℂ) (D : ℂ →ₗ[ℝ] ℂ)
    rw [clm_det_smul, hdc, hM0]
    have h1 := Complex.normSq_pos.2 (pow_ne_zero 4 (holFactor_ne_zero (hdet q)))
    have h2 : 0 < D.det := hdet' (φ q)
    calc (0 : ℝ) < Complex.normSq (holFactor φ q ^ 4) * D.det * (s * L.det) := by positivity
      _ = _ := by ring

variable {σ : S → ℂ} (u : C(S, Circle))

omit [RiemannSurface S] in
/-- The component of a section times a map to the circle. -/
theorem quarticComponent_smul (σ : S → ℂ) (χ : OpenPartialHomeomorph S ℂ) (p : S) :
    quarticComponent (fun x => (u x : ℂ) * σ x) χ p = (u p : ℂ) * quarticComponent σ χ p := by
  simp only [quarticComponent]
  ring

/-- A map to the circle lowers the turns of a curve against a section by its degree along it. -/
theorem circleTurning_smul
    (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
    {c : C(Circle, S)} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hv : ∀ t, velocity c t ≠ 0)
    (hσ0 : ∀ t, σ (c t) ≠ 0) :
    circleTurning (fun x => (u x : ℂ) * σ x) c =
      circleTurning σ c - Bruschlinsky.degree c (cls u) := by
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) :=
    (hc.comp contMDiff_circleExp).of_le (by simp)
  have hσ' : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent (fun x => (u x : ℂ) * σ x) χ) χ.source := fun χ hχ => by
    simp only [funext (quarticComponent_smul u σ χ)]
    exact (continuous_subtype_val.comp u.continuous).continuousOn.mul (hσ χ hχ)
  have e := circleTurning_sub hσ hσ' hc1 hv hσ0
    fun t => mul_ne_zero (Circle.coe_ne_zero _) (hσ0 t)
  have hq : (fun t => (u (c t) : ℂ) * σ (c t) / σ (c t)) =
      (⟨fun t => ((u (c t) : Circle) : ℂ), by fun_prop⟩ : C(Circle, ℂ)) :=
    funext fun t => mul_div_cancel_right₀ _ (hσ0 t)
  have hd : Surface.Disc.directionFrom 0
      (⟨fun t => ((u (c t) : Circle) : ℂ), by fun_prop⟩ : C(Circle, ℂ))
      (fun t => Circle.coe_ne_zero _) = u.comp c :=
    ContinuousMap.ext fun t =>
      Circle.ext (by simp [Surface.Disc.coe_directionFrom, Circle.norm_coe])
  rw [hq, loopTurns_eq_degree fun t => Circle.coe_ne_zero _, hd, ← degree_cls] at e
  omega

/-- **A section with prescribed windings.**  A closed surface of genus `n` with a dual pair off
`z` has a quartic section with simple zeros in any neighbourhood of `z`, other than `z` and off
the circles, `4 (2 - 2 n)` with signs, against which the circles turn by any given numbers. -/
theorem exists_windingSection {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n : ℕ} {a b : Fin n → Circle → S} {z : S}
    (hS : Surface.IsOfType S n 0 0) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsDualPair a b) (k l : Fin n → ℤ) {U : Set S} (hU : U ∈ 𝓝 z) :
    ∃ (σ : S → ℂ) (zeros : Finset S) (sign : S → ℤ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (quarticComponent σ φ) φ.source) ∧
      (∀ p, σ p = 0 ↔ p ∈ zeros) ∧
      (∀ q ∈ zeros, q ∈ interior U ∧ q ≠ z ∧
        q ∉ Manifold3.circleSet a ∧ q ∉ Manifold3.circleSet b) ∧
      (∀ q ∈ zeros, (sign q = 1 ∨ sign q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
          (chartAt ℂ q q) ∧ 0 < sign q * L.det) ∧
      ∑ q ∈ zeros, sign q = 4 * (2 - 2 * (n : ℤ)) ∧
      (∀ i, circleTurning σ (a i) = k i) ∧ ∀ i, circleTurning σ (b i) = l i := by
  classical
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  set e : Fin 0 → Circle → S := fun j => j.elim0
  -- a section with simple zeros
  obtain ⟨σ₀, Z, sgn, -, hσ₀, hZ, hsgn, -⟩ :=
    RegionIndex.exists_quarticSection (a := e) (b := e)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  -- room for its zeros
  set V : Set S := interior U ∩ (Manifold3.circleSet a ∪ Manifold3.circleSet b)ᶜ with hV
  have hcl : IsClosed (Manifold3.circleSet a ∪ Manifold3.circleSet b) :=
    (isClosed_iUnion_of_finite fun i => (isCompact_range
      (ha.1 i).isEmbedding.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun i => (isCompact_range
        (hb.1 i).isEmbedding.continuous).isClosed)
  have hVz : V ∈ 𝓝 z := inter_mem (interior_mem_nhds.2 hU)
    (hcl.isOpen_compl.mem_nhds (not_or.2 ⟨ha.2.2.2, hb.2.2.2⟩))
  have hVinf : (V \ {z}).Infinite := by
    refine Set.Infinite.sdiff ?_ (finite_singleton z)
    set c := chartAt ℂ z
    have h : c.target ∩ c.symm ⁻¹' V ∈ 𝓝 (c z) := inter_mem
      (c.open_target.mem_nhds (mem_chart_target ℂ z))
      ((c.continuousAt_symm (mem_chart_target ℂ z)).preimage_mem_nhds
        (by rwa [c.left_inv (mem_chart_source ℂ z)]))
    exact ((infinite_of_mem_nhds (c z) h).image
      (c.symm.injOn.mono inter_subset_left)).mono (image_subset_iff.2 inter_subset_right)
  set y : Z → S := fun q => hVinf.natEmbedding _ (Fintype.equivFin Z q).val
  have hy : Injective y := fun p q h => (Fintype.equivFin Z).injective
    (Fin.ext ((hVinf.natEmbedding _).injective (Subtype.ext h)))
  obtain ⟨φ, hφy, -, hφi⟩ := Manifold.exists_diffeomorph_forall_apply_eq
    (I := 𝓘(ℝ, ℂ)) (M := S) (by simp [Complex.finrank_real_complex])
    (fun x => BoundarylessManifold.isInteriorPoint) Subtype.val_injective hy
  have hpos : ∀ ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl ψ →
      ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ).det := fun ψ hψ p => by
    obtain ⟨Ψ, hΨ, h0, h1⟩ := hψ.exists_family
    have h := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Ψ hΨ h0 1 p (mem_univ p)
    rwa [show (⇑(Ψ 1) : S → S) = ψ from funext h1] at h
  have hdet := hpos φ hφi
  -- the moved section
  set σ₁ := moveSection φ σ₀ with hσ₁def
  have hσ₁ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ₁ χ) χ.source := fun χ hχ =>
    continuousOn_quarticComponent_moveSection φ hσ₀ hχ
  have hmem : ∀ p, p ∈ Z.image φ ↔ φ.symm p ∈ Z := fun p => by
    constructor
    · intro h
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h
      rwa [φ.symm_apply_apply]
    · exact fun h => Finset.mem_image.2 ⟨_, h, φ.apply_symm_apply p⟩
  have hzero : ∀ p, σ₁ p = 0 ↔ p ∈ Z.image φ := fun p => by
    conv_lhs => rw [hσ₁def, ← φ.apply_symm_apply p, moveSection_eq_zero_iff φ hdet, hZ]
    exact (hmem p).symm
  have hnear : ∀ p ∈ Z.image φ, p ∈ V \ {z} := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    rw [show φ q = y ⟨q, hq⟩ from hφy ⟨q, hq⟩]
    exact (hVinf.natEmbedding _ (Fintype.equivFin Z ⟨q, hq⟩).val).2
  have hoff : ∀ p ∈ Manifold3.circleSet a ∪ Manifold3.circleSet b, σ₁ p ≠ 0 := fun p hp h =>
    (hnear p ((hzero p).1 h)).1.2 hp
  -- the map to the circle
  set A : Fin n → C(Circle, S) := fun i => ⟨a i, (ha.1 i).isEmbedding.continuous⟩ with hA
  set B : Fin n → C(Circle, S) := fun i => ⟨b i, (hb.1 i).isEmbedding.continuous⟩ with hB
  obtain ⟨v, hva, hvb⟩ := hab.exists_dual_classes ha hb
  obtain ⟨w, hwb, hwa⟩ := hab.symm.exists_dual_classes hb ha
  obtain ⟨u, hu⟩ := cls_surjective (X := S) ((∑ j, (circleTurning σ₁ (a j) - k j) • v j) +
    ∑ j, (circleTurning σ₁ (b j) - l j) • w j)
  have hdega : ∀ i, degree (A i) (cls u) = circleTurning σ₁ (a i) - k i := fun i => by
    simp [hu, hA, map_sum, hva, hwa]
  have hdegb : ∀ i, degree (B i) (cls u) = circleTurning σ₁ (b i) - l i := fun i => by
    simp [hu, hB, map_sum, hvb, hwb]
  refine ⟨fun x => (u x : ℂ) * σ₁ x, Z.image φ, sgn ∘ φ.symm, fun χ hχ => ?_, fun p => ?_,
    fun q hq => ?_, fun q hq => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · simp only [funext (quarticComponent_smul u σ₁ χ)]
    exact (continuous_subtype_val.comp u.continuous).continuousOn.mul (hσ₁ χ hχ)
  · rw [mul_eq_zero, or_iff_right (Circle.coe_ne_zero _), hzero]
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hnear q hq
    exact ⟨h1, h3, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hs, L, hL, hLs⟩ := hsgn p hp
    obtain ⟨L', hL', hLs'⟩ := exists_hasFDerivAt_moveSection φ hdet (hpos φ.symm hφi.symm)
      ((hZ p).2 hp) hL hLs
    refine ⟨by simpa using hs, ((u (φ p) : Circle) : ℂ) • L', ?_, ?_⟩
    · set c := chartAt ℂ (φ p)
      have hcx : c.symm (c (φ p)) = φ p := c.left_inv (mem_chart_source ℂ _)
      have hcont : ContinuousAt (fun w => ((u (c.symm w) : Circle) : ℂ)) (c (φ p)) :=
        (continuous_subtype_val.comp u.continuous).continuousAt.comp
          (c.continuousAt_symm (mem_chart_target ℂ _))
      have h := RegionIndex.hasFDerivAt_mul_of_eq_zero hcont hL'
        (by rw [hcx, quarticComponent, ← hσ₁def, (hzero (φ p)).2 hq, mul_zero])
      rw [hcx] at h
      simp only [quarticComponent_smul]
      exact h
    · rw [clm_det_smul, Circle.normSq_coe, one_mul]
      simpa using hLs'
  · rw [Finset.sum_image (g := φ) fun p _ q _ h => φ.injective h]
    simp only [Function.comp_apply, φ.symm_apply_apply]
    rw [sum_sgn_eq_four_mul_eulerCharacteristic hσ₀ hZ hsgn,
      hS.eulerCharacteristic_eq_of_punctured]
    simp
  · have e := circleTurning_smul u hσ₁ (c := A i) (ha.1 i).contMDiff
      (fun t => ha.isCurveFamily.velocity_ne_zero i t)
      fun t => hoff _ (Or.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))
    rw [hdega i] at e
    simpa [hA] using e
  · have e := circleTurning_smul u hσ₁ (c := B i) (hb.1 i).contMDiff
      (fun t => hb.isCurveFamily.velocity_ne_zero i t)
      fun t => hoff _ (Or.inr (mem_iUnion.2 ⟨i, mem_range_self t⟩))
    rw [hdegb i] at e
    simpa [hB] using e

end FloerTheory.AbsoluteGrading

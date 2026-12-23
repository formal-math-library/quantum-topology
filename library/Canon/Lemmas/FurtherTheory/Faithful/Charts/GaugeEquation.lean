/-
Coordinates of connection forms that do not change under gauge transformations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.JetSystem
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Multiplier

/-!
# Gauge invariant coordinates of connection forms

Equivariant operators `∂ - ν ∂̄ + b` on the half-plane, close to `∂`, have up to a finite
dimensional space of holomorphic perturbations a kernel vector close to the unit.  The perturbation
is a holomorphic function of the coefficients `ν` and `b`, constant along gauge transformations.

## Main definitions

* `FurtherTheory.Faithful.IsSchurProduct`: an equivariant product with scalar invariants.

## Main results

* `FurtherTheory.Faithful.IsCutoff.exists_gaugeCoordinates`: the coordinates.
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff ENNReal NNReal MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {χ : ℂ → ℝ}

/-- An associative product with unit, preserved by a representation, for which only the multiples of
the unit are invariant. -/
structure IsSchurProduct (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (μ : V →L[ℂ] V →L[ℂ] V) (e : V) : Prop where
  assoc : ∀ x y z, μ (μ x y) z = μ x (μ y z)
  one_mul : ∀ x, μ e x = x
  mul_one : ∀ x, μ x e = x
  map_mul : ∀ γ x y, R γ (μ x y) = μ (R γ x) (R γ y)
  map_one : ∀ γ, R γ e = e
  exists_eq_smul : ∀ v, (∀ γ, R γ v = v) → ∃ c : ℂ, v = c • e
  one_ne_zero : e ≠ 0

/-- The coefficients of an equivariant operator `∂ - ν ∂̄ + b`. -/
structure IsConnectionForm (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (ν : ℂ → ℂ) (b : ℂ → V) :
    Prop where
  contDiffOn : ContDiffOn ℝ ∞ ν upperHalfPlaneSet
  map_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z * ν (moebius (ι γ) z) =
    conj (deriv (moebius (ι γ)) z) * ν z
  mem : b ∈ equivariantForms ι R

variable {μ : V →L[ℂ] V →L[ℂ] V} {e : V}

omit [Group Γ] in
/-- The derivatives of a product. -/
theorem dz_product (μ : V →L[ℂ] V →L[ℂ] V) {φ ψ : ℂ → V} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) :
    dz (fun w => μ (φ w) (ψ w)) z = μ (dz φ z) (ψ z) + μ (φ z) (dz ψ z) ∧
      dzbar (fun w => μ (φ w) (ψ w)) z = μ (dzbar φ z) (ψ z) + μ (φ z) (dzbar ψ z) := by
  have h := ((μ.isBoundedBilinearMap.hasFDerivAt (φ z, ψ z)).restrictScalars ℝ).comp z
    (hφ.hasFDerivAt.prodMk hψ.hasFDerivAt)
  refine dz_eq_of_hasFDerivAt h fun v => ?_
  simp [fderiv_apply_eq_dz]
  abel

/-- The product of smooth functions is smooth. -/
theorem contDiffOn_product (μ : V →L[ℂ] V →L[ℂ] V) {φ ψ : ℂ → V} {U : Set ℂ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiffOn ℝ ∞ (fun w => μ (φ w) (ψ w)) U :=
  (μ.isBoundedBilinearMap.contDiff.restrict_scalars ℝ).comp_contDiffOn (hφ.prodMk hψ)

/-- The product of equivariant maps is equivariant. -/
theorem IsSchurProduct.product_mem (hμ : IsSchurProduct R μ e) {φ ψ : ℂ → V}
    (hφ : φ ∈ equivariantMaps ι R) (hψ : ψ ∈ equivariantMaps ι R) :
    (fun z => μ (φ z) (ψ z)) ∈ equivariantMaps ι R :=
  ⟨fun γ z hz => by
    beta_reduce
    rw [hφ.1 γ z hz, hψ.1 γ z hz]
    simp [hμ.map_mul], contDiffOn_product μ hφ.2 hψ.2⟩

/-- An equivariant operator maps equivariant maps to equivariant forms. -/
theorem IsConnectionForm.map_mem (hμ : IsSchurProduct R μ e) {ν : ℂ → ℂ} {b : ℂ → V}
    (h : IsConnectionForm ι R ν b) {φ : ℂ → V} (hφ : φ ∈ equivariantMaps ι R) :
    (fun z => dz φ z - ν z • dzbar φ z + μ (b z) (φ z)) ∈ equivariantForms ι R := by
  have hd := contDiffOn_dz hφ.2
  refine ⟨fun γ z hz => ?_, (hd.1.sub (h.contDiffOn.smul hd.2)).add
    (contDiffOn_product μ h.mem.2 hφ.2)⟩
  have h1 := hφ.1.dz_moebius (hφ.2.of_le (by norm_num)) γ hz
  have h2 := h.mem.1 γ z hz
  have h3 : φ (moebius (ι γ) z) = R γ (φ z) := by
    simpa using hφ.1 γ z hz
  have h4 : deriv (moebius (ι γ)) z • μ (b (moebius (ι γ) z)) (R γ (φ z)) =
      R γ (μ (b z) (φ z)) := by
    rw [hμ.map_mul, ← h2, map_smul]
    rfl
  beta_reduce
  rw [smul_add, smul_sub, h1.1, smul_smul, h.map_moebius γ z hz, mul_comm, mul_smul, h1.2, h3, h4,
    map_add, map_sub, map_smul]

section Operators

variable [CompactSpace (tsupport χ)]

/-- An equivariant operator maps the space of equivariant maps to that of forms. -/
theorem IsConnectionForm.jetOperator_mem (hχ : IsCutoff ι χ) (hμ : IsSchurProduct R μ e)
    {ν : ℂ → ℂ} {b : ℂ → V} (h : IsConnectionForm ι R ν b)
    {p : C(tsupport χ, V →L[ℂ] V) × C(tsupport χ, V →L[ℂ] V)}
    (hp : ∀ z, p.1 z = ν z • (1 : V →L[ℂ] V) ∧ p.2 z = μ (b z))
    {X : Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)}
    (hX : X ∈ hχ.sobolevSpace R) : jetOperator hχ.mulL p X ∈ hχ.formSpace R := by
  have hY : IsClosed (hχ.formSpace R : Set (Lp V 2 (cutoffMeasure χ))) :=
    Submodule.isClosed_topologicalClosure _
  have hc : Continuous (jetOperator hχ.mulL p) := ContinuousLinearMap.continuous _
  refine hχ.sobolevSpace_induction (p := fun X => jetOperator hχ.mulL p X ∈ hχ.formSpace R)
    (hY.preimage hc) (fun φ => Submodule.le_topologicalClosure _ ⟨⟨_, h.map_mem hμ φ.2⟩, ?_⟩) hX
  have hd := contDiffOn_dz φ.2.2
  have h1 := hχ.mulL_toLp (F := fun z => ν z • (1 : V →L[ℂ] V)) (A := p.1)
    (h.contDiffOn.continuousOn.smul continuousOn_const) (fun z => (hp z).1) hd.2.continuousOn
  have h2 := hχ.mulL_toLp (F := fun z => μ (b z)) (A := p.2)
    (μ.continuous.comp_continuousOn h.mem.2.continuousOn) (fun z => (hp z).2) φ.2.2.continuousOn
  rw [jetOperator_apply]
  refine Eq.trans ?_ (congrArg₂ (fun x y => (hχ.memLp hd.1.continuousOn).toLp _ - x + y) h1 h2).symm
  rw [← MemLp.toLp_sub, ← MemLp.toLp_add]
  exact MemLp.toLp_congr (hχ.memLp (h.map_mem hμ φ.2).2.continuousOn) _
    (Eventually.of_forall fun z => rfl)

/-- The product of equivariant maps with a smooth one, with the derivatives. -/
theorem IsCutoff.product_mem_sobolevSpace (hχ : IsCutoff ι χ) (hμ : IsSchurProduct R μ e)
    {Z : ℂ → V} (hZ : Z ∈ equivariantMaps ι R) {A A₁ A₂ : C(tsupport χ, V →L[ℂ] V)}
    (hA : ∀ z, A z = μ (Z z) ∧ A₁ z = μ (dz Z z) ∧ A₂ z = μ (dzbar Z z))
    {X : Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)}
    (hX : X ∈ hχ.sobolevSpace R) :
    jetProduct hχ.mulL A A₁ A₂ X ∈ hχ.sobolevSpace R := by
  refine hχ.sobolevSpace_induction (p := fun X => jetProduct hχ.mulL A A₁ A₂ X ∈ hχ.sobolevSpace R)
    ((Submodule.isClosed_topologicalClosure _).preimage (by unfold jetProduct; fun_prop))
    (fun φ => Submodule.le_topologicalClosure _ ⟨⟨_, hμ.product_mem hZ φ.2⟩, ?_⟩) hX
  have hd := contDiffOn_dz φ.2.2
  have hdZ := contDiffOn_dz hZ.2
  have hm : ∀ {G : ℂ → V}, ContDiffOn ℝ ∞ G upperHalfPlaneSet →
      ContinuousOn (fun z => μ (G z)) upperHalfPlaneSet := fun hG =>
    μ.continuous.comp_continuousOn hG.continuousOn
  have hdiff : ∀ {G : ℂ → V}, ContDiffOn ℝ ∞ G upperHalfPlaneSet → ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℝ G z := fun hG z hz => (hG.differentiableOn (by simp)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h1 := hχ.mulL_toLp (hm hZ.2) (fun z => (hA z).1) φ.2.2.continuousOn
  have h2 := hχ.mulL_toLp (hm hZ.2) (fun z => (hA z).1) hd.1.continuousOn
  have h3 := hχ.mulL_toLp (hm hZ.2) (fun z => (hA z).1) hd.2.continuousOn
  have h4 := hχ.mulL_toLp (hm hdZ.1) (fun z => (hA z).2.1) φ.2.2.continuousOn
  have h5 := hχ.mulL_toLp (hm hdZ.2) (fun z => (hA z).2.2) φ.2.2.continuousOn
  have hP := hμ.product_mem hZ φ.2
  have hdP := contDiffOn_dz hP.2
  have e := fun z (hz : z ∈ tsupport χ) => dz_product μ (hdiff hZ.2 z (hχ.tsupport_subset hz))
    (hdiff φ.2.2 z (hχ.tsupport_subset hz))
  have e1 := (congrArg₂ (· + ·) h4 h2).trans (MemLp.toLp_add _ _).symm
  have e2 := (congrArg₂ (· + ·) h5 h3).trans (MemLp.toLp_add _ _).symm
  exact Prod.ext h1.symm (Prod.ext
    ((MemLp.toLp_congr (hχ.memLp hdP.1.continuousOn) _ (hχ.ae_cutoffMeasure
      (Eventually.of_forall fun z hz => (e z hz).1))).trans e1.symm)
    ((MemLp.toLp_congr (hχ.memLp hdP.2.continuousOn) _ (hχ.ae_cutoffMeasure
      (Eventually.of_forall fun z hz => (e z hz).2))).trans e2.symm))

/-- The product of equivariant maps with an equivariant form on the right. -/
theorem IsCutoff.mulRight_mem_formSpace (hχ : IsCutoff ι χ) (hμ : IsSchurProduct R μ e) {f : ℂ → V}
    (hf : f ∈ equivariantForms ι R) {r : C(tsupport χ, V →L[ℂ] V)} (hr : ∀ z, r z = μ.flip (f z))
    {X : Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ) × Lp V 2 (cutoffMeasure χ)}
    (hX : X ∈ hχ.sobolevSpace R) : hχ.mulL r X.1 ∈ hχ.formSpace R := by
  refine hχ.sobolevSpace_induction (p := fun X => hχ.mulL r X.1 ∈ hχ.formSpace R)
    ((Submodule.isClosed_topologicalClosure _).preimage (by fun_prop))
    (fun φ => Submodule.le_topologicalClosure _ ⟨⟨fun z => μ (φ.1 z) (f z), fun γ z hz => ?_,
      contDiffOn_product μ φ.2.2 hf.2⟩, ?_⟩) hX
  · beta_reduce
    rw [hμ.map_mul, ← hf.1 γ z hz, map_smul, φ.2.1 γ z hz, Pi.zero_apply, zero_add]
  · exact (hχ.mulL_toLp (μ.flip.continuous.comp_continuousOn hf.2.continuousOn) hr
      φ.2.2.continuousOn).symm

end Operators

/-- A function continuous on the half-plane that is zero in square mean over the cut-off vanishes
where the cut-off does not. -/
theorem IsCutoff.eq_zero_of_toLp_eq_zero (hχ : IsCutoff ι χ) {F : ℂ → V}
    (hF : ContinuousOn F upperHalfPlaneSet) (h0 : (hχ.memLp hF).toLp F = 0) {z : ℂ}
    (hz : χ z ≠ 0) : F z = 0 := by
  have h1 : ∀ᵐ z ∂cutoffMeasure χ, F z = 0 := by
    filter_upwards [(hχ.memLp hF).coeFn_toLp, Lp.coeFn_zero V 2 (cutoffMeasure χ)] with z h1 h2
    rw [← h1, h0, h2, Pi.zero_apply]
  rw [cutoffMeasure, ae_withDensity_iff hχ.contDiff.continuous.measurable.ennreal_ofReal] at h1
  have hc : Continuous fun z => χ z • F z := ContinuousOn.continuous_of_tsupport_subset
    (hχ.contDiff.continuous.continuousOn.smul hF) isOpen_upperHalfPlaneSet
    ((tsupport_smul_subset_left χ F).trans hχ.tsupport_subset)
  have h2 : (fun z => χ z • F z) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [h1] with z h1
    by_cases h : χ z = 0
    · rw [h, zero_smul]
    · rw [h1 (ENNReal.ofReal_pos.2 ((hχ.nonneg z).lt_of_ne' h)).ne', smul_zero]
  exact (smul_eq_zero.1 (congrFun ((hc.ae_eq_iff_eq _ continuous_const).1 h2) z)).resolve_left hz

/-- The translates of the support of the cut-off cover the half-plane. -/
theorem IsCutoff.exists_ne_zero (hχ : IsCutoff ι χ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ γ, χ (moebius (ι γ) z) ≠ 0 := by
  by_contra! hn
  have h := hχ.periodize_eq z hz
  simp [periodize, hn] at h

/-- The equivariant maps over the cut-off have a Hodge decomposition, with the constant map at the
unit. -/
theorem IsCutoff.exists_isJetSystem [FiniteDimensional ℂ V] (hχ : IsCutoff ι χ)
    (h : IsProperCocompact ι) (hΓ : Group.FG Γ) (hμ : IsSchurProduct R μ e) :
    ∃ E, E.1 = (hχ.memLp continuousOn_const).toLp (fun _ => e) ∧ IsJetSystem (hχ.sobolevSpace R)
      (hχ.formSpace R) (LinearMap.range (hχ.holomorphicClass R)) E := by
  let eₘ : equivariantMaps ι R :=
    ⟨fun _ => e, fun γ z _ => by simp [hμ.map_one γ], contDiffOn_const⟩
  set E := hχ.jet R eₘ with hE
  have hE1 : E.1 = (hχ.memLp continuousOn_const).toLp fun _ => e := rfl
  have hE0 : E.1 ≠ 0 := fun h0 => by
    obtain ⟨γ, hγ⟩ := hχ.exists_ne_zero (z := I) (by simp [upperHalfPlaneSet])
    exact hμ.one_ne_zero (hχ.eq_zero_of_toLp_eq_zero continuousOn_const (hE1 ▸ h0) hγ)
  have hconst : ∀ x, inner ℂ E.1 x = 0 ↔ x ∈ (hχ.constants R)ᗮ := fun x => by
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h0 => ?_, fun h0 => h0 _ ⟨e, hμ.map_one, hE1⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := hμ.exists_eq_smul v hv
    have h2 : (hχ.memLp continuousOn_const).toLp (fun _ => c • e) = c • E.1 :=
      MemLp.toLp_const_smul c (hχ.memLp continuousOn_const)
    rw [h2, inner_smul_left, h0, mul_zero]
  obtain ⟨C, hC⟩ := hχ.exists_norm_le h R
  exact ⟨E, hE1,
    { isClosed_jets := Submodule.isClosed_topologicalClosure _
      isClosed_forms := Submodule.isClosed_topologicalClosure _
      finiteDimensional := hχ.finiteDimensional_holomorphic h hΓ
      derivative_mem := fun x hx => hχ.dz_mem_formSpace hx
      holomorphic_le := by
        rintro _ ⟨f, rfl⟩
        exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
      inner_eq_zero := by
        rintro _ ⟨f, rfl⟩ x hx
        exact hχ.inner_holomorphicClass h f hx
      unit_mem := Submodule.le_topologicalClosure _ ⟨eₘ, rfl⟩
      unit_ne_zero := hE0
      derivative_unit := by
        refine (MemLp.toLp_congr (hχ.memLp (contDiffOn_dz eₘ.2.2).1.continuousOn) (MemLp.zero')
          (Eventually.of_forall fun z => ?_)).trans (MemLp.toLp_zero _)
        simp [dz, eₘ]
      eq_zero := fun x hx h0 h1 => by
        have h2 := hC x hx ((hconst _).1 h0)
        rw [h1, norm_zero, mul_zero] at h2
        exact norm_le_zero_iff.1 h2
      exists_eq_add := fun y hy => by
        obtain ⟨x, hx, hx0, f, hf⟩ := hχ.exists_eq_add_holomorphicClass h hy
        exact ⟨x, hx, (hconst _).2 hx0, _, ⟨f, rfl⟩, hf⟩ }⟩

/-- Gauge invariant coordinates as functions of the multiplication operators. -/
theorem IsCutoff.exists_operatorCoordinates [FiniteDimensional ℂ V] [CompactSpace (tsupport χ)]
    (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) (hΓ : Group.FG Γ) (hμ : IsSchurProduct R μ e) :
    ∃ (N : ℕ) (ζ : C(tsupport χ, V →L[ℂ] V) × C(tsupport χ, V →L[ℂ] V) → Fin N → ℂ),
      (∀ᶠ p in 𝓝 0, ContDiffAt ℂ ∞ ζ p ∧ ∀ ν b, IsConnectionForm ι R ν b →
        (∀ z, p.1 z = ν z • (1 : V →L[ℂ] V) ∧ p.2 z = μ (b z)) → ∀ Z ∈ equivariantMaps ι R,
          ∀ β : C(tsupport χ, V →L[ℂ] V),
            (∀ z, β z = μ (dz Z z - ν z • dzbar Z z + μ (b z) (Z z) - μ (Z z) (b z))) →
              fderiv ℂ ζ p (0, β) = 0) ∧
      ∀ f ∈ holomorphicForms ι R, ∀ β : C(tsupport χ, V →L[ℂ] V), (∀ z, β z = μ (f z)) →
        fderiv ℂ ζ 0 (0, β) = 0 → ∀ z ∈ upperHalfPlaneSet, f z = 0 := by
  obtain ⟨E, hE, hJ⟩ := hχ.exists_isJetSystem h hΓ hμ
  set S := LinearMap.range (hχ.holomorphicClass R) with hS
  have hFD := hJ.finiteDimensional
  obtain ⟨σ, hσ⟩ := (hχ.holomorphicClass R).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  have hσ' : ∀ s : S, hχ.holomorphicClass R (σ s) = s := fun s =>
    congrArg Subtype.val (LinearMap.congr_fun hσ s)
  let r : S →ₗ[ℂ] C(tsupport χ, V →L[ℂ] V) :=
    { toFun := fun s => ⟨fun z => μ.flip ((σ s).1 z), μ.flip.continuous.comp
        (((σ s).2.2.continuousOn.mono hχ.tsupport_subset).domRestrict)⟩
      map_add' := fun s t => by ext; simp
      map_smul' := fun c s => by ext; simp }
  have hr1 : ∀ s : S, hχ.mulL (r s) E.1 = s := fun s => by
    rw [hE, ← hσ' s]
    refine (hχ.mulL_toLp (μ.flip.continuous.comp_continuousOn (σ s).2.2.continuousOn)
      (fun _ => rfl) continuousOn_const).trans ?_
    exact MemLp.toLp_congr _ (hχ.memLp (σ s).2.2.continuousOn)
      (Eventually.of_forall fun z => hμ.one_mul _)
  have hr2 : ∀ s : S, ∀ x ∈ hχ.sobolevSpace R, hχ.mulL (r s) x.1 ∈ hχ.formSpace R := fun s x hx =>
    hχ.mulRight_mem_formSpace hμ (holomorphicForms_le (σ s).2) (fun _ => rfl) hx
  have hx := @IsJetSystem.exists_coordinates (Lp V 2 (cutoffMeasure χ)) C(tsupport χ, V →L[ℂ] V)
    _ _ _ _ hχ.mulL _ _ S E _ _ _ hJ
  obtain ⟨N, ζ, h1, h2⟩ := hx hχ.mulL_mul r hr1 hr2
  refine ⟨N, ζ, ?_, fun f hf β hβ h0 => ?_⟩
  · filter_upwards [h1] with p ⟨hp, hg⟩
    refine ⟨hp, fun ν b hν hνb Z hZ β hβ => ?_⟩
    have hd := contDiffOn_dz hZ.2
    have hm : ∀ {G : ℂ → V}, ContDiffOn ℝ ∞ G upperHalfPlaneSet →
        ContinuousOn (fun z => μ (G z)) upperHalfPlaneSet := fun hG =>
      μ.continuous.comp_continuousOn hG.continuousOn
    obtain ⟨A, hA⟩ := hχ.exists_continuousMap (hm hZ.2)
    obtain ⟨A₁, hA₁⟩ := hχ.exists_continuousMap (hm hd.1)
    obtain ⟨A₂, hA₂⟩ := hχ.exists_continuousMap (hm hd.2)
    have h3 := hg (fun x hx => hν.jetOperator_mem hχ hμ hνb hx) A A₁ A₂
      (fun x hx => hχ.product_mem_sobolevSpace hμ hZ (fun z => ⟨hA z, hA₁ z, hA₂ z⟩) hx)
      (ContinuousMap.ext fun z => ContinuousLinearMap.ext fun v => by simp [hνb z, hA z])
      (fun s => ContinuousMap.ext fun z => ContinuousLinearMap.ext fun v => by
        simp [r, hA z, hμ.assoc])
    have h4 : β = A₁ - p.1 * A₂ + p.2 * A - A * p.2 :=
      ContinuousMap.ext fun z => ContinuousLinearMap.ext fun v => by
        simp [hβ z, hνb z, hA z, hA₁ z, hA₂ z, hμ.assoc]
    rw [h4, h3]
  · have h3 : hχ.mulL β E.1 = hχ.holomorphicClass R ⟨f, hf⟩ := by
      rw [hE]
      refine (hχ.mulL_toLp (μ.continuous.comp_continuousOn hf.2.continuousOn) hβ
        continuousOn_const).trans ?_
      exact MemLp.toLp_congr _ (hχ.memLp hf.2.continuousOn)
        (Eventually.of_forall fun z => hμ.mul_one _)
    have h4 := h2 β (h3 ▸ ⟨_, rfl⟩) h0
    intro z hz
    obtain ⟨γ, hγ⟩ := hχ.exists_ne_zero hz
    have h5 := hf.1 γ z hz
    rw [hχ.eq_zero_of_toLp_eq_zero hf.2.continuousOn (h3.symm.trans h4) hγ, smul_zero] at h5
    exact (map_eq_zero_iff _ (R γ).injective).1 h5.symm

section Product

variable {A₁ A₂ B₁ B₂ F : Type*} [NormedAddCommGroup A₁] [NormedSpace ℂ A₁] [NormedAddCommGroup A₂]
  [NormedSpace ℂ A₂] [NormedAddCommGroup B₁] [NormedSpace ℂ B₁] [NormedAddCommGroup B₂]
  [NormedSpace ℂ B₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A function of two linear functions. -/
theorem contDiffAt_comp_prodMap {ζ : B₁ × B₂ → F} (L₁ : A₁ →L[ℂ] B₁) (L₂ : A₂ →L[ℂ] B₂)
    {p : A₁ × A₂} (h : ContDiffAt ℂ ∞ ζ (L₁ p.1, L₂ p.2)) :
    ContDiffAt ℂ ∞ (fun p : A₁ × A₂ => ζ (L₁ p.1, L₂ p.2)) p ∧
      ∀ β, fderiv ℂ (fun p : A₁ × A₂ => ζ (L₁ p.1, L₂ p.2)) p (0, β) =
        fderiv ℂ ζ (L₁ p.1, L₂ p.2) (0, L₂ β) := by
  refine ⟨h.comp p (L₁.prodMap L₂).contDiff.contDiffAt, fun β => ?_⟩
  have h1 := ((h.differentiableAt (by simp)).hasFDerivAt.comp p (L₁.prodMap L₂).hasFDerivAt).fderiv
  exact (congrArg (fun T : A₁ × A₂ →L[ℂ] F => T (0, β)) h1).trans (by simp)

end Product

/-- **Gauge invariant coordinates of connection forms**: holomorphic functions of the coefficients
of equivariant operators `∂ - ν ∂̄ + b` close to `∂`, constant along gauge transformations, with
injective derivative on the holomorphic forms. -/
theorem IsCutoff.exists_gaugeCoordinates [FiniteDimensional ℂ V] [CompactSpace (tsupport χ)]
    (hχ : IsCutoff ι χ) (h : IsProperCocompact ι) (hΓ : Group.FG Γ) (hμ : IsSchurProduct R μ e) :
    ∃ (N : ℕ) (ζ : C(tsupport χ, ℂ) × C(tsupport χ, V) → Fin N → ℂ),
      (∀ᶠ p in 𝓝 0, ContDiffAt ℂ ∞ ζ p ∧ ∀ ν b, IsConnectionForm ι R ν b →
        (∀ z, p.1 z = ν z ∧ p.2 z = b z) → ∀ Z ∈ equivariantMaps ι R, ∀ β : C(tsupport χ, V),
          (∀ z, β z = dz Z z - ν z • dzbar Z z + μ (b z) (Z z) - μ (Z z) (b z)) →
            fderiv ℂ ζ p (0, β) = 0) ∧
      ∀ f ∈ holomorphicForms ι R, ∀ β : C(tsupport χ, V), (∀ z, β z = f z) →
        fderiv ℂ ζ 0 (0, β) = 0 → ∀ z ∈ upperHalfPlaneSet, f z = 0 := by
  obtain ⟨N, ζ, h1, h2⟩ := hχ.exists_operatorCoordinates h hΓ hμ
  let L₁ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (1 : V →L[ℂ] V)).compLeftContinuous ℂ (tsupport χ)
  let L₂ := μ.compLeftContinuous ℂ (tsupport χ)
  have hL := @contDiffAt_comp_prodMap C(tsupport χ, ℂ) C(tsupport χ, V) C(tsupport χ, V →L[ℂ] V)
    C(tsupport χ, V →L[ℂ] V) (Fin N → ℂ) _ _ _ _ _ _ _ _ _ _ ζ L₁ L₂
  have h0 : (L₁ 0, L₂ 0) = 0 := Prod.ext (map_zero L₁) (map_zero L₂)
  have h3 : Tendsto (fun p : C(tsupport χ, ℂ) × C(tsupport χ, V) => (L₁ p.1, L₂ p.2)) (𝓝 0) (𝓝 0) :=
    (((L₁.continuous.comp continuous_fst).prodMk (L₂.continuous.comp continuous_snd)).tendsto'
      0 0 h0)
  refine ⟨N, fun p => ζ (L₁ p.1, L₂ p.2), ?_, fun f hf β hβ hβ0 => ?_⟩
  · filter_upwards [h3.eventually h1] with p ⟨hp, hg⟩
    refine ⟨(hL hp).1, fun ν b hν hνb Z hZ β hβ => ?_⟩
    rw [(hL hp).2]
    exact hg ν b hν (fun z => ⟨congrArg (· • (1 : V →L[ℂ] V)) (hνb z).1, congrArg μ (hνb z).2⟩) Z
      hZ _ fun z => congrArg μ (hβ z)
  · have h4 := (hL (p := 0) (by rw [Prod.fst_zero, Prod.snd_zero, h0]; exact h1.self_of_nhds.1)).2 β
    rw [Prod.fst_zero, Prod.snd_zero, h0, hβ0] at h4
    exact h2 f hf _ (fun z => congrArg μ (hβ z)) h4.symm

end FurtherTheory.Faithful

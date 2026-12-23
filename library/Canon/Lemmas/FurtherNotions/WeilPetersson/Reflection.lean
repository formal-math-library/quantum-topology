/-
Quadratic differentials and deformations read in the opposite orientation.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Transport
import Canon.Lemmas.Teichmuller.Penner.MirrorMetric

/-!
# Dual quadratic differentials in the opposite orientation

The reflection `z ↦ -z̄` of the hyperbolic plane is an isometry, so it carries a covering of a
metric to another one, which reads the surface in the opposite orientation.  Quadratic
differentials are carried to their conjugates, and so is the co-metric.

## Main results

* `FurtherNotions.WeilPetersson.IsDeformation.reflect`: the deformations.
* `FurtherNotions.WeilPetersson.coMetric_mirror`: the co-metric.
* `FurtherNotions.WeilPetersson.IsDual.reflect`: the dual quadratic differentials.
-/

open UpperHalfPlane MeasureTheory Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate Pointwise

namespace FurtherNotions.WeilPetersson

/-- The reflection of a point. -/
theorem coe_mirror (z : ℍ) : (mirror z : ℂ) = -conj (z : ℂ) :=
  Complex.ext (by simp [mirror]) (by simp [mirror])

/-- The reflection in the plane. -/
theorem mirror_ofComplex {w : ℂ} (hw : 0 < w.im) : mirror (ofComplex w) = ofComplex (-conj w) := by
  rw [← ofComplex_apply (mirror (ofComplex w)), coe_mirror, ofComplex_apply_of_im_pos hw]

/-- The reflection fixes the imaginary axis. -/
theorem mirror_axis (r : {r : ℝ // 0 < r}) : mirror (r • I) = r • I :=
  UpperHalfPlane.ext (Complex.ext (by simp [mirror]) (by simp [mirror]))

/-- Conjugated functions in another coordinate. -/
theorem slash_conj_mirror (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℝ)) (z : ℍ) :
    ((fun z => conj (f (mirror z))) ∣[k] (γ : GL (Fin 2) ℝ)) z =
      conj ((f ∣[k] (mirrorConj γ : GL (Fin 2) ℝ)) (mirror z)) := by
  have h : denom γ z = conj (denom (mirrorConj γ) (mirror z)) := by
    have h1 : denom (mirrorConj γ) (mirror z) = ((-γ 1 0 : ℝ) : ℂ) * mirror z + (γ 1 1 : ℝ) := rfl
    have h2 : denom γ z = (γ 1 0 : ℂ) * z + γ 1 1 := rfl
    rw [h1, h2, coe_mirror]
    simp
  rw [slash_coe_apply, slash_coe_apply, mirror_smul, map_mul, map_zpow₀, h]

section Field

variable {W : ℍ → ℂ}

/-- A reflected vector field in another coordinate. -/
theorem slash_reflect (γ : SL(2, ℝ)) (z : ℍ) :
    ((fun z => -conj (W (mirror z))) ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z =
      -conj ((W ∣[(-2 : ℤ)] (mirrorConj γ : GL (Fin 2) ℝ)) (mirror z)) := by
  rw [← slash_conj_mirror]
  exact congrFun (SlashAction.neg_slash _ _ _) z

/-- The Beltrami differential of a reflected vector field. -/
theorem beltrami_reflect {z : ℍ} (hW : DifferentiableAt ℝ (W ∘ ofComplex) (mirror z)) :
    beltrami (fun z => -conj (W (mirror z))) z = conj (beltrami W (mirror z)) := by
  let L : ℂ →L[ℝ] ℂ := -Complex.conjCLE
  have h : HasFDerivAt ((fun z => -conj (W (mirror z))) ∘ ofComplex)
      (L.comp ((fderiv ℝ (W ∘ ofComplex) (mirror z)).comp L)) z := by
    have h1 : HasFDerivAt (W ∘ ofComplex) (fderiv ℝ (W ∘ ofComplex) (mirror z)) (L z) := by
      change HasFDerivAt _ _ (-conj (z : ℂ))
      rw [← coe_mirror]
      exact hW.hasFDerivAt
    refine (L.hasFDerivAt.comp (z : ℂ) (h1.comp (z : ℂ) L.hasFDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp [L, mirror_ofComplex hw]
  rw [beltrami, h.fderiv, beltrami]
  simp [L, map_ofNat]

end Field

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v : V}

omit [TopologicalSpace S] in
/-- The deck transformations of the reflected covering. -/
theorem mirrorConj_mem_deckGroup_iff {γ : SL(2, ℝ)} :
    mirrorConj γ ∈ deckGroup p ↔ γ ∈ deckGroup (p ∘ mirror) := by
  refine ⟨fun h z => ?_, fun h z => ?_⟩
  · simpa only [Function.comp_apply, mirror_smul] using h (mirror z)
  · simpa only [Function.comp_apply, mirror_smul, mirror_mirror] using h (mirror z)

/-- **A reflected deformation** has the velocity of the same family. -/
theorem IsDeformation.reflect {W : ℍ → ℂ} (hW : IsDeformation X y v p W) :
    IsDeformation X y v (p ∘ mirror) fun z => -conj (W (mirror z)) := by
  obtain ⟨hd, ⟨C, hC⟩, hi, hl⟩ := id hW
  refine ⟨?_, ⟨C, fun z => ?_⟩, fun γ hγ => ?_, fun c g L hL hc => ?_⟩
  · refine ((Complex.conjCLE.contDiff.comp_contDiffOn (hd.comp
      (Complex.conjCLE.contDiff.neg.contDiffOn (s := {z | 0 < z.im})) fun w hw => ?_)).neg).congr
        fun w hw => ?_
    · simpa using hw
    · simp [mirror_ofComplex hw]
  · have h := hC (mirror z)
    rw [beltrami_reflect (hW.differentiableAt _), Complex.norm_conj, norm_neg, Complex.norm_conj]
    rwa [coe_mirror, norm_neg, Complex.norm_conj] at h
  · obtain ⟨a, b, c, h⟩ := hi _ (mirrorConj_mem_deckGroup_iff.2 hγ)
    refine ⟨-a, b, -c, fun z => ?_⟩
    have h1 := congrArg (fun w => -conj w) (h (mirror z))
    simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, coe_mirror, map_neg,
      Complex.conj_conj] at h1
    rw [slash_reflect]
    push_cast
    linear_combination h1
  · have h1 := hl c (mirrorConj g) L hL fun s => by
      rw [hc, Function.comp_apply, mirror_smul, mirror_axis]
    simpa [alongGeodesic, slash_reflect, mirror_axis] using h1

/-- The integral of a function on the surface through the reflected covering. -/
theorem setIntegral_sheet_mirror (hp : IsFiniteAreaUniformization p) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ deckGroup p, ∀ z, F (γ • z) = F z) :
    ∫ z in sheet (p ∘ mirror), F (mirror z) = ∫ z in sheet p, F z := by
  obtain ⟨Δ, hu⟩ := hp.comp_mirror.1
  obtain ⟨hD, hDb⟩ := sheet_spec hu
  have hm : MeasurableEmbedding mirror := mirrorHomeomorph.measurableEmbedding
  have hv : MeasurePreserving mirror := by
    rw [funext mirror_eq_J]
    exact measurePreserving_smul J volume
  rw [setIntegral_sheet hp (hm.measurableSet_image.2 hD) ⟨fun _ _ => Set.mem_univ _,
    hDb.injOn.image_of_comp, by rw [Set.SurjOn, Set.image_image]; exact hDb.surjOn⟩ hF,
    hv.setIntegral_image_emb hm]

omit [TopologicalSpace S] in
/-- A quadratic differential on the reflected covering. -/
theorem exists_quadraticDifferential_mirror {q : ℍ → S} (hq : q = p ∘ mirror)
    (φ : QuadraticDifferential p) :
    ∃ φ' : QuadraticDifferential q, ∀ z, φ' z = conj (φ (mirror z)) := by
  subst hq
  have hJ (γ : SL(2, ℝ)) : J⁻¹ * (γ : GL (Fin 2) ℝ) * J = (mirrorConj γ : GL (Fin 2) ℝ) := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    have h1 : (mirrorConj γ : GL (Fin 2) ℝ).val = !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] := rfl
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, h1]
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hΓ : ConjAct.toConjAct J⁻¹ • (deckGroup p).map Matrix.SpecialLinearGroup.toGL =
      (deckGroup (p ∘ mirror)).map Matrix.SpecialLinearGroup.toGL := by
    refine Subgroup.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
      refine ⟨mirrorConj δ, mirrorConj_mem_deckGroup_iff.1 ?_, ?_⟩
      · rwa [mirrorConj_mirrorConj]
      · simp [ConjAct.smul_def, ← hJ]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨_, ⟨mirrorConj γ, mirrorConj_mem_deckGroup_iff.2 hγ, rfl⟩, ?_⟩
      have h := hJ (mirrorConj γ)
      rw [mirrorConj_mirrorConj] at h
      simp [ConjAct.smul_def, ← h]
  have key {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (e : Γ = Γ') (f : CuspForm Γ 4) :
      ∃ f' : CuspForm Γ' 4, ⇑f' = ⇑f := by
    subst e
    exact ⟨f, rfl⟩
  obtain ⟨φ', h⟩ := key hΓ (CuspForm.translate φ J)
  refine ⟨φ', fun z => ?_⟩
  rw [h, mirror_eq_J]
  change (⇑φ ∣[(4 : ℤ)] J) z = _
  simp [ModularForm.slash_apply]

/-- **The co-metric** of reflected quadratic differentials is conjugate. -/
theorem coMetric_mirror (hp : IsFiniteAreaUniformization p) {φ ψ : QuadraticDifferential p}
    {φ' ψ' : QuadraticDifferential (p ∘ mirror)} (hφ : ∀ z, φ' z = conj (φ (mirror z)))
    (hψ : ∀ z, ψ' z = conj (ψ (mirror z))) :
    coMetric (p ∘ mirror) φ' ψ' = conj (coMetric p φ ψ) := by
  rw [coMetric_eq, coMetric_eq, ← setIntegral_sheet_mirror hp fun γ hγ z => petersson_smul φ ψ hγ z,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [petersson, hφ, hψ, mirror_im]

omit [TopologicalSpace S] in
/-- The co-metric with the negative of a quadratic differential. -/
theorem coMetric_neg (φ ψ : QuadraticDifferential p) : coMetric p φ (-ψ) = -coMetric p φ ψ := by
  rw [coMetric_eq, coMetric_eq, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [petersson]

/-- The value of a reflected quadratic differential on a reflected deformation is conjugate, with
the other sign: the reflection changes the orientation. -/
theorem IsDeformation.pairing_mirror (hp : IsFiniteAreaUniformization p) {W : ℍ → ℂ}
    (hW : IsDeformation X y v p W) {φ : QuadraticDifferential p}
    {φ' : QuadraticDifferential (p ∘ mirror)} (hφ : ∀ z, φ' z = conj (φ (mirror z))) :
    pairing (p ∘ mirror) (fun z => -conj (W (mirror z))) φ' = -conj (pairing p W φ) := by
  have h : conj (-2 * Complex.I) = 2 * Complex.I := by simp [map_ofNat]
  rw [pairing_eq, pairing_eq,
    ← setIntegral_sheet_mirror hp fun γ hγ z => hW.beltrami_mul_smul φ hγ z, map_mul, h,
    ← integral_conj, ← neg_mul, ← neg_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
  simp [hφ, mirror_im, beltrami_reflect (hW.differentiableAt _)]

/-- **The dual quadratic differentials** of the reflected covering are the reflected ones, with the
other sign. -/
theorem IsDual.reflect (hp : IsFiniteAreaUniformization p) {ψ : QuadraticDifferential p}
    {ψ' : QuadraticDifferential (p ∘ mirror)} (hψ : IsDual X y v p ψ)
    (hψ' : ∀ z, ψ' z = conj (ψ (mirror z))) : IsDual X y v (p ∘ mirror) (-ψ') := by
  obtain ⟨W, ⟨⟨_, hX⟩, hW⟩, hpair⟩ := hψ
  refine ⟨_, ⟨⟨_, (FiniteAreaSpace.mk_comp_mirror hp).trans hX⟩, hW.reflect⟩, fun φ' => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_quadraticDifferential_mirror (p := p ∘ mirror) (q := p)
    (funext fun z => congrArg p (mirror_mirror z).symm) φ'
  have hφ' : ∀ z, φ' z = conj (φ (mirror z)) := fun z => by
    rw [hφ, mirror_mirror, Complex.conj_conj]
  rw [coMetric_neg, coMetric_mirror hp hφ' hψ', ← hpair, hW.pairing_mirror hp hφ']

end FurtherNotions.WeilPetersson

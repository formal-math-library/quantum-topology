/-
Bordered operators at small scales.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Affine
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TestMaps

/-!
# Bordered operators at small scales

The bounds of a bordered operator and of its inverse are invariant under real affine maps of the
half plane and under multiples of the weight.

## Main results

* `ScaledHalfPlane.scale_le_mul_scale`: the scales for two sets of marked points.
* `ScaledHalfPlane.eLpNorm_comp_affine`: norms of functions.
* `ScaledHalfPlane.exists_mulEquiv`: multiples of the weight.
* `ScaledHalfPlane.BorderedOperator.IsAdmissible.placed`,
  `ScaledHalfPlane.BorderedOperator.IsInvertible.placed`: operators at another scale.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField GLUA.pointwiseOperator GLUA.coeFn_pointwiseOperator)

noncomputable section

namespace ScaledHalfPlane

/-- The scale of `X'` is at most a multiple of that of `X` where the points of `X'` are as near as
those of `X`, up to a factor. -/
theorem scale_le_mul_scale {X X' : Finset ℂ} {z : ℂ} {c : ℝ} (hX : X.Nonempty) (hz : z ∉ X)
    (hz' : z ∉ X') (hc : 0 ≤ c) (h : ∀ a ∈ X, ∃ b ∈ X', ‖z - b‖ ≤ c * ‖z - a‖) :
    scale X' z ≤ c * √X.card * scale X z := by
  obtain ⟨a, ha, hza⟩ := exists_norm_sub_le hX hz
  obtain ⟨b, hb, hzb⟩ := h a ha
  rw [mul_assoc]
  exact (scale_le hb (ne_of_mem_of_not_mem hb hz').symm).trans
    (hzb.trans (mul_le_mul_of_nonneg_left hza hc))

variable {d : ℕ} {X : Finset ℂ} {C m r : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

private theorem area_mul (m : ℝ) (X : Finset ℂ) (w : ℂ → ℝ) :
    area X (fun z => m * w z) = ENNReal.ofReal (m ^ 4) • area X w := by
  rw [area, area, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

private theorem ae_area_mul (hm : 0 < m) (X : Finset ℂ) (w : ℂ → ℝ) :
    ae (area X fun z => m⁻¹ * w z) = ae (area X w) := by
  rw [area_mul, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.2 (by positivity)).ne']

private theorem eLpNorm_mul (hm : 0 < m) (X : Finset ℂ) (w : ℂ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    eLpNorm (m • f) 4 (area X fun z => m⁻¹ * w z) = eLpNorm f 4 (area X w) := by
  have h : (1 / 4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ)⁻¹ := by simp
  rw [area_mul, eLpNorm_smul_measure_of_ne_top (by simp), eLpNorm_const_smul, h,
    ENNReal.ofReal_pow (inv_pos.2 hm).le, ENNReal.pow_rpow_inv_natCast (by simp),
    Real.enorm_of_nonneg hm.le, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hm).le,
    inv_mul_cancel₀ hm.ne', ENNReal.ofReal_one, one_mul]

/-- The norm of a function is invariant under real affine maps and multiples of the weight. -/
theorem eLpNorm_comp_affine (hr : 0 < r) (hm : 0 < m) (x : ℝ) (X : Finset ℂ) (w : ℂ → ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) :
    eLpNorm (fun z => m • f ((z - x) / r)) 4
      (area (X.image fun a => r * a + x) fun z => m⁻¹ * w ((z - x) / r)) = eLpNorm f 4 (area X w) := by
  refine (eLpNorm_mul hm (X.image fun a => r * a + x) (fun z => w ((z - x) / r))
    fun z => f ((z - x) / r)).trans ?_
  rw [← (measurePreserving_affineEquiv hr x X w).map_eq,
    (affineEquiv hr x).measurableEmbedding.eLpNorm_map_measure]
  rfl

/-- The multiplication of functions by `m` where the weight is divided by `m`. -/
private theorem exists_lpEquiv (hm : 0 < m) (X : Finset ℂ) (w : ℂ → ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ L : Lp E 4 (area X w) ≃ₗᵢ[ℝ] Lp E 4 (area X fun z => m⁻¹ * w z),
      ∀ f, L f =ᵐ[area X w] m • ⇑f := by
  have hae := ae_area_mul hm X w
  have hf (f : Lp E 4 (area X w)) : MemLp (m • ⇑f) 4 (area X fun z => m⁻¹ * w z) := by
    rw [area_mul]
    exact ((Lp.memLp f).const_smul m).smul_measure ENNReal.ofReal_ne_top
  have hg (g : Lp E 4 (area X fun z => m⁻¹ * w z)) : MemLp (m⁻¹ • ⇑g) 4 (area X w) := by
    refine ⟨((Lp.aestronglyMeasurable g).mono_ac
      (Measure.ae_le_iff_absolutelyContinuous.1 hae.ge)).const_smul _, ?_⟩
    rw [← eLpNorm_mul hm, smul_inv_smul₀ hm.ne']
    exact Lp.eLpNorm_lt_top g
  let L : Lp E 4 (area X w) →ₗᵢ[ℝ] Lp E 4 (area X fun z => m⁻¹ * w z) :=
    { toFun f := (hf f).toLp
      map_add' f g := by
        refine Lp.ext ((hf _).coeFn_toLp.trans (.trans ?_ (Lp.coeFn_add _ _).symm))
        filter_upwards [(hf f).coeFn_toLp, (hf g).coeFn_toLp, hae ▸ Lp.coeFn_add f g] with z h h' e
        rw [Pi.smul_apply, e, Pi.add_apply, Pi.add_apply, h, h', smul_add]
        rfl
      map_smul' c f := by
        refine Lp.ext ((hf _).coeFn_toLp.trans (.trans ?_ (Lp.coeFn_smul _ _).symm))
        filter_upwards [(hf f).coeFn_toLp, hae ▸ Lp.coeFn_smul c f] with z h e
        simp [h, e, smul_comm m]
      norm_map' f := by
        change ‖(hf f).toLp‖ = _
        rw [Lp.norm_toLp, eLpNorm_mul hm, Lp.norm_def] }
  refine ⟨.ofSurjective L fun g => ⟨(hg g).toLp, Lp.ext ((hf _).coeFn_toLp.trans ?_)⟩,
    fun f => hae ▸ (hf f).coeFn_toLp⟩
  filter_upwards [hae ▸ (hg g).coeFn_toLp] with z h
  simp [h, hm.ne']

/-- Multiples of the weight carry the spaces and operators to each other isometrically. -/
theorem exists_mulEquiv (hm : 0 < m) (X : Finset ℂ) (w : ℂ → ℝ)
    (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ (M : sections X w F ≃ₗᵢ[ℝ] sections X (fun z => m⁻¹ * w z) F)
      (N : Lp (Fin d → ℂ) 4 (area X w) ≃ₗᵢ[ℝ] Lp (Fin d → ℂ) 4 (area X fun z => m⁻¹ * w z)),
      (∀ ξ, ((M ξ).1 : ℂ → _) =ᵐ[area X w] m • ξ.1) ∧ (∀ f, N f =ᵐ[area X w] m • ⇑f) ∧
      ∀ B ξ, N (operator X w F B ξ) = operator X (fun z => m⁻¹ * w z) F B (M ξ) := by
  have hae := ae_area_mul hm X w
  obtain ⟨L, hL⟩ := exists_lpEquiv hm X w ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
  obtain ⟨N, hN⟩ := exists_lpEquiv hm X w (Fin d → ℂ)
  have hS : L '' {ξ | ∃ v, IsTest X F v ∧ ξ =ᵐ[area X w] jet X v} =
      {ξ : Lp _ 4 (area X fun z => m⁻¹ * w z) |
        ∃ v, IsTest X F v ∧ ξ =ᵐ[area X fun z => m⁻¹ * w z] jet X v} := by
    refine Subset.antisymm ?_ fun η ⟨v, hv, h⟩ =>
      ⟨L.symm η, ⟨m⁻¹ • v, hv.smul _, ?_⟩, L.apply_symm_apply η⟩
    · rintro _ ⟨ξ, ⟨v, hv, h⟩, rfl⟩
      refine ⟨m • v, hv.smul m, ?_⟩
      rw [Filter.EventuallyEq, hae]
      filter_upwards [hL ξ, h, ae_mem_area X w] with z h₁ h₂ hz
      rw [h₁, Pi.smul_apply, h₂, jet_smul hv.contDiffOn m hz.1]
    · rw [Filter.EventuallyEq, hae] at h
      filter_upwards [hL (L.symm η), h, ae_mem_area X w] with z h₁ h₂ hz
      rw [jet_smul hv.contDiffOn _ hz.1, ← h₂, ← L.apply_symm_apply η, h₁, L.apply_symm_apply,
        Pi.smul_apply, inv_smul_smul₀ hm.ne']
  have hS : (sections X w F).map (L.toLinearEquiv : _ →ₗ[ℝ] _) =
      sections X (fun z => m⁻¹ * w z) F := by
    rw [sections, sections, ← hS]
    exact SetLike.coe_injective ((L.toHomeomorph.image_closure _).trans (congrArg closure
      (congrArg SetLike.coe (Submodule.map_span L.toLinearEquiv.toLinearMap _))))
  refine ⟨(L.submoduleMap _).trans (.ofEq _ _ hS), N, fun ξ => hL ξ.1, hN, fun B ξ => ?_⟩
  have hB : GLUA.IsBoundedField (area X fun z => m⁻¹ * w z) (symbol X B) ↔
      GLUA.IsBoundedField (area X w) (symbol X B) :=
    and_congr ⟨fun h => h.mono_ac (Measure.ae_le_iff_absolutelyContinuous.1 hae.ge),
      fun h => h.mono_ac (Measure.ae_le_iff_absolutelyContinuous.1 hae.le)⟩
      (exists_congr fun c => by rw [hae])
  by_cases h : GLUA.IsBoundedField (area X w) (symbol X B)
  · rw [operator, operator, dif_pos h, dif_pos (hB.2 h)]
    refine Lp.ext (.trans ?_ (GLUA.coeFn_pointwiseOperator _ (hB.2 h) (L ξ.1)).symm)
    rw [Filter.EventuallyEq, hae]
    filter_upwards [hN (GLUA.pointwiseOperator _ h ξ.1), GLUA.coeFn_pointwiseOperator _ h ξ.1,
      hL ξ.1] with z h₁ h₂ h₃
    rw [h₃, Pi.smul_apply, map_smul, ← h₂]
    exact h₁
  · rw [operator, operator, dif_neg h, dif_neg fun h' => h (hB.1 h')]
    simp

private theorem affine_mem (hr : 0 < r) (x : ℝ) {z : ℂ}
    (hz : z ∈ upperHalf \ (X.image fun a => r * a + x : Finset ℂ)) :
    (z - x) / r ∈ upperHalf \ X :=
  ⟨mapsTo_affine hr x hz.1, fun h => hz.2 (Finset.mem_image.2 ⟨_, h, mul_sub_div_add hr x z⟩)⟩

private theorem continuousOn_comp {E : Type*} [TopologicalSpace E] {f : ℂ → E}
    (hf : ContinuousOn f (upperHalf \ X)) (hr : 0 < r) (x : ℝ) :
    ContinuousOn (fun z => f ((z - x) / r))
      (upperHalf \ (X.image fun a => r * a + x : Finset ℂ)) :=
  hf.comp (f := fun z : ℂ => (z - x) / r) (by fun_prop) fun _ => affine_mem hr x

theorem IsWeight.const_mul (hw : IsWeight X C w) (hm : 0 < m) :
    IsWeight X C fun z => m * w z where
  contDiffOn := contDiffOn_const.mul hw.contDiffOn
  pos z hz := mul_pos hm (hw.pos z hz)
  slope z hz := by
    rw [((hw.hasFDerivWithinAt hz).const_mul m).fderivWithin (uniqueDiffOn_upperHalf z hz.1),
      norm_smul, Real.norm_of_nonneg hm.le, mul_left_comm, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hw.slope z hz) hm.le

theorem IsWeight.comp_affine (hw : IsWeight X C w) (hr : 0 < r) (x : ℝ) :
    IsWeight (X.image fun a => r * a + x) C fun z => w ((z - x) / r) where
  contDiffOn := hw.contDiffOn.comp (f := fun z : ℂ => (z - x) / r) (by fun_prop)
    fun _ => affine_mem hr x
  pos z hz := hw.pos _ (affine_mem hr x hz)
  slope z hz := by
    have h := (hw.hasFDerivWithinAt (affine_mem hr x hz)).comp z
      (hasFDerivWithinAt_affine r x upperHalf z) (mapsTo_affine hr x)
    have h' := h.fderivWithin (uniqueDiffOn_upperHalf z hz.1)
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h'
    rw [← Function.comp_def w, h', scale_image_eq hr, norm_smul, norm_inv,
      Real.norm_of_nonneg hr.le, mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', one_mul]
    exact hw.slope _ (affine_mem hr x hz)

namespace BorderedOperator

variable {U Q : Type*} {P : BorderedOperator d U Q} {N : ℕ} {M : ℝ}

private theorem injective_affine (hr : 0 < r) (x : ℝ) :
    Function.Injective fun a : ℂ => r * a + x :=
  (affineEquiv hr x).symm.injective

private theorem scale_smul_vector (P : BorderedOperator d U Q) (x : ℝ) (hr : 0 < r) (m : ℝ) (j : U)
    (z : ℂ) : scale (P.placed x r m).marks z • (P.placed x r m).vector j z =
      m • scale P.marks ((z - x) / r) • P.vector j ((z - x) / r) := by
  simp only [BorderedOperator.placed, scale_image_eq hr, smul_smul]
  congr 1
  field_simp

/-- The bounds of a bordered operator are invariant under real affine maps and multiples of the
weight. -/
theorem IsAdmissible.placed (hP : P.IsAdmissible N C) (x : ℝ) (hr : 0 < r) (hm : 0 < m) :
    (P.placed x r m).IsAdmissible N C where
  isMarking := by
    refine ⟨hP.isMarking.1.image _, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    simpa using mul_nonpos_of_nonneg_of_nonpos hr.le (hP.isMarking.2 b hb)
  card_le := Finset.card_image_le.trans hP.card_le
  isWeight := (hP.isWeight.comp_affine hr x).const_mul (inv_pos.2 hm)
  continuousOn_term := (continuousOn_comp hP.continuousOn_term hr x).const_smul (r : ℂ)⁻¹
  norm_term_le z hz := by
    refine le_of_eq_of_le ?_ (hP.norm_term_le _ (affine_mem hr x hz))
    simp only [BorderedOperator.placed, scale_image_eq hr, norm_smul, norm_inv,
      Complex.norm_of_nonneg hr.le]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', one_mul]
  continuousOn_vector j :=
    (continuousOn_comp (hP.continuousOn_vector j) hr x).const_smul (m * r⁻¹)
  eLpNorm_vector_le j := by
    refine le_of_eq_of_le ?_ (hP.eLpNorm_vector_le j)
    simp only [scale_smul_vector P x hr m j]
    exact eLpNorm_comp_affine hr hm x P.marks P.weight fun z => scale P.marks z • P.vector j z
  form_mem i z hz := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.support_smul hz))
    have h := hP.form_mem i a ha
    refine ⟨by simpa [upperHalf] using mul_nonneg hr.le h.1, fun h' => h.2 ?_⟩
    exact ((injective_affine hr x).mem_finset_image).1 h'
  sum_form_le i := by
    refine le_of_eq_of_le ?_ (hP.sum_form_le i)
    simp only [BorderedOperator.placed]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_mapDomain_index_inj (injective_affine hr x)]
    refine Finsupp.sum_congr fun a _ => ?_
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hm.le, add_sub_cancel_right,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'),
      mul_div_mul_left _ _ (inv_ne_zero hm.ne')]

/-- So is the bound of the inverse. -/
theorem IsInvertible.placed [Fintype U] [Fintype Q] (hP : P.IsAdmissible N C)
    (h : P.IsInvertible M) (x : ℝ) (hr : 0 < r) (hm : 0 < m) :
    (P.placed x r m).IsInvertible M := by
  obtain ⟨e, he, h₁, h₂⟩ := h
  obtain ⟨A, A', hA, hA', hO⟩ := exists_mulEquiv hm P.marks P.weight P.boundary
  obtain ⟨B, B', hB, hB', hO'⟩ := exists_affineEquiv (F := P.boundary) hP.isMarking
    (hP.isWeight.const_mul (inv_pos.2 hm)) hr x
  let L : sections P.marks P.weight P.boundary ≃ₗᵢ[ℝ]
    sections (P.placed x r m).marks (P.placed x r m).weight (P.placed x r m).boundary := A.trans B
  let L' : Lp (Fin d → ℂ) 4 (area P.marks P.weight) ≃ₗᵢ[ℝ]
    Lp (Fin d → ℂ) 4 (area (P.placed x r m).marks (P.placed x r m).weight) := A'.trans B'
  have hae {p : ℂ → Prop} (hp : ∀ᵐ z ∂area P.marks P.weight, p z) :
      ∀ᵐ z ∂area (P.placed x r m).marks (P.placed x r m).weight, p ((z - x) / r) := by
    have := (ae_comp_iff _ (measurePreserving_affineEquiv hr x P.marks P.weight)).2 hp
    rwa [← ae_area_mul hm] at this
  have hL (ξ) : ((L ξ).1 : ℂ → _) =ᵐ[area (P.placed x r m).marks (P.placed x r m).weight]
      fun z => m • ξ.1 ((z - x) / r) := by
    filter_upwards [(area_absolutelyContinuous _ _).ae_le (hB (A ξ)), hae (hA ξ)] with z h h'
    exact h.trans h'
  have hL' (f) : L' f =ᵐ[area (P.placed x r m).marks (P.placed x r m).weight]
      fun z => m • f ((z - x) / r) := by
    filter_upwards [(area_absolutelyContinuous _ _).ae_le (hB' (A' f)), hae (hA' f)] with z h h'
    exact h.trans h'
  have hLO (ξ) : L' (operator P.marks P.weight P.boundary P.term ξ) = operator
      (P.placed x r m).marks (P.placed x r m).weight (P.placed x r m).boundary
      (P.placed x r m).term (L ξ) :=
    (congrArg B' (hO _ _)).trans (hO' _ _)
  refine ⟨(L.toContinuousLinearEquiv.prodCongr (.refl ℝ (U → ℝ))).symm.trans
    (e.trans (L'.toContinuousLinearEquiv.prodCongr (.refl ℝ (Q → ℝ)))), ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ ((ContinuousLinearMap.opNorm_nonneg _).trans he)
      fun y => ?_
    have h := ContinuousLinearMap.le_of_opNorm_le _ he (L'.symm y.1, y.2)
    exact le_of_eq_of_le (congrArg₂ max (L.norm_map _) rfl)
      (h.trans_eq (congrArg (M * ·) (congrArg₂ max (L'.symm.norm_map _) rfl)))
  · intro v
    filter_upwards [hL' (e (L.symm v.1, v.2)).1, hae (h₁ (L.symm v.1, v.2)),
      hL' (operator P.marks P.weight P.boundary P.term (L.symm v.1))] with z h h' h''
    rw [hLO, L.apply_symm_apply] at h''
    refine h.trans ?_
    rw [h', h'', smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_comm (scale _ z), scale_smul_vector P x hr, smul_comm (scale _ _), smul_comm m]
  · intro v hv ξ hξ y i
    have hv₀ : IsTest P.marks P.boundary fun z => v (r * z + x) :=
      hv.comp_affine hr x (fun z hz => Finset.mem_image_of_mem _ hz) fun s =>
        (congrArg P.boundary (by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hr.ne'])).le
    refine (h₂ (m⁻¹ • fun z => v (r * z + x)) (hv₀.smul _) (L.symm ξ) ?_ y i).trans ?_
    · refine (ae_comp_iff _ (measurePreserving_affineEquiv hr x P.marks P.weight)).1 ?_
      rw [← ae_area_mul hm]
      filter_upwards [hL (L.symm ξ), hξ, ae_mem_area _ _] with z h h' hz
      have hj := jet_comp_affine hr x hv₀ hz.1
      simp only [mul_sub_div_add hr x] at hj
      rw [L.apply_symm_apply, h'] at h
      refine .trans ?_ (jet_smul hv₀.contDiffOn _ (mapsTo_affine hr x hz.1)).symm
      rw [← hj]
      exact (inv_smul_eq_iff₀ hm.ne').2 h |>.symm
    · simp only [BorderedOperator.placed]
      rw [Finsupp.sum_smul_index' (by simp),
        Finsupp.sum_mapDomain_index_inj (injective_affine hr x)]
      exact Finsupp.sum_congr fun a _ => by simp

end BorderedOperator

end ScaledHalfPlane

end

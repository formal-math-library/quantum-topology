/-
Real affine maps of the half plane with marked points.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Area
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Real affine maps

Real affine maps of the half plane carry the sections and operators for one set of marked points to
those for its image, isometrically.

## Main definitions

* `ScaledHalfPlane.affineEquiv`: the affine maps.

## Main results

* `ScaledHalfPlane.measurePreserving_affineEquiv`, `ScaledHalfPlane.jet_comp_affine`: the measures
  and jets correspond.
* `ScaledHalfPlane.exists_affineEquiv`: the isometries.
-/

open MeasureTheory Set
open scoped ENNReal
open KnotContact (upperHalf)
open FloerAnalysis (GLUA.IsBoundedField GLUA.coeFn_pointwiseOperator)

noncomputable section

namespace ScaledHalfPlane

/-- Composition with a measure preserving equivalence. -/
private theorem exists_lpEquiv {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β)
    (he : MeasurePreserving e μ ν) :
    ∃ L : Lp E 4 ν ≃ₗᵢ[ℝ] Lp E 4 μ, ∀ f, L f =ᵐ[μ] f ∘ e := by
  refine ⟨.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) fun g =>
    ⟨Lp.compMeasurePreserving e.symm he.symm g, ?_⟩,
    fun f => Lp.coeFn_compMeasurePreserving f he⟩
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ he).trans ?_)
  have h := he.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g he.symm)
  refine h.trans (.of_forall fun x => ?_)
  simp

theorem ae_comp_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) {P : β → Prop} :
    (∀ᵐ x ∂μ, P (e x)) ↔ ∀ᵐ y ∂ν, P y := by
  rw [← he.map_eq, e.measurableEmbedding.ae_map_iff]

private theorem isBoundedField_comp {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {P : β → E →L[ℝ] F} :
    GLUA.IsBoundedField μ (fun x => P (e x)) ↔ GLUA.IsBoundedField ν P :=
  and_congr (he.aestronglyMeasurable_comp_iff e.measurableEmbedding)
    (exists_congr fun c => ae_comp_iff e he (P := fun y => ‖P y‖ ≤ c))

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure α) (f : β → ℝ≥0∞) :
    (μ.withDensity fun x => f (e x)).map e = (μ.map e).withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs, e.restrict_map,
    lintegral_map_equiv]

/-- The inverse of the affine map `z ↦ a z + b`. -/
def affineEquiv {a : ℝ} (ha : 0 < a) (b : ℝ) : ℂ ≃ᵐ ℂ where
  toFun z := (z - b) / a
  invFun z := a * z + b
  left_inv z := by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    field_simp
    ring
  right_inv z := by
    have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    field_simp
    ring
  measurable_toFun := by
    simp only [Equiv.coe_fn_mk]
    fun_prop
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    fun_prop

variable {d : ℕ} {X : Finset ℂ} {C a : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

private theorem map_affineEquiv (ha : 0 < a) (b : ℝ) :
    (volume.restrict upperHalf).map (affineEquiv ha b) =
      ENNReal.ofReal (a ^ 2) • volume.restrict upperHalf := by
  have h : (volume : Measure ℂ).map (affineEquiv ha b) = ENNReal.ofReal (a ^ 2) • volume := by
    have h1 : (affineEquiv ha b : ℂ → ℂ) = (fun z : ℂ => a⁻¹ • z) ∘ fun z : ℂ => z - b := by
      ext z
      simp [affineEquiv, div_eq_inv_mul]
    rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop), map_sub_right_eq_self,
      Measure.map_addHaar_smul _ (inv_ne_zero ha.ne'), Complex.finrank_real_complex, inv_pow,
      inv_inv, abs_of_pos (by positivity)]
  have h2 : affineEquiv ha b ⁻¹' upperHalf = upperHalf := by
    ext z
    simp [affineEquiv, upperHalf, Complex.div_ofReal_im, div_nonneg_iff, ha.le, ha.not_ge]
  rw [← Measure.restrict_smul, ← h, (affineEquiv ha b).restrict_map, h2]

theorem mul_sub_div_add (ha : 0 < a) (b : ℝ) (z : ℂ) : a * ((z - b) / a) + b = z :=
  (affineEquiv ha b).symm_apply_apply z

theorem scale_image_eq (ha : 0 < a) (b : ℝ) (z : ℂ) :
    scale (X.image fun x => a * x + b) z = a * scale X ((z - b) / a) := by
  nth_rw 1 [← mul_sub_div_add ha b z]
  exact scale_image ha b _

theorem measurePreserving_affineEquiv (ha : 0 < a) (b : ℝ) (X : Finset ℂ) (w : ℂ → ℝ) :
    MeasurePreserving (affineEquiv ha b)
      (area (X.image fun x => a * x + b) fun z => w ((z - b) / a)) (area X w) := by
  refine ⟨(affineEquiv ha b).measurable, ?_⟩
  have h : (fun z : ℂ => ENNReal.ofReal (w ((z - b) / a) ^ 4 *
      density (X.image fun x => a * x + b) z)) = fun z =>
      (ENNReal.ofReal (a ^ 2)⁻¹ • fun z => ENNReal.ofReal (w z ^ 4 * density X z))
        (affineEquiv ha b z) := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    nth_rw 2 [← mul_sub_div_add ha b z]
    rw [density_image ha.ne']
    congr 1
    change _ = (a ^ 2)⁻¹ * (w ((z - b) / a) ^ 4 * density X ((z - b) / a))
    ring
  rw [area, h, map_withDensity_comp, map_affineEquiv, withDensity_smul_measure,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul, area]

/-- The composition of a test map with an affine map. -/
theorem IsTest.comp_affine {Y : Finset ℂ} {G : ℝ → Submodule ℝ (Fin d → ℂ)}
    {v : ℂ → Fin d → ℂ} (hv : IsTest Y G v) (ha : 0 < a) (b : ℝ)
    (hX : ∀ z ∈ X, (a * z + b : ℂ) ∈ Y) (hF : ∀ s, G (a * s + b) ≤ F s) :
    IsTest X F fun z => v (a * z + b) where
  contDiffOn := by
    refine hv.contDiffOn.comp (f := fun z : ℂ => (a * z + b : ℂ)) (by fun_prop) fun z hz => ?_
    simpa [upperHalf] using mul_nonneg ha.le hz
  boundary s := by
    refine hF s ?_
    simpa using hv.boundary (a * s + b)
  support := by
    obtain ⟨K, hK, hKX, h0⟩ := hv.support
    refine ⟨affineEquiv ha b '' K, hK.image (by unfold affineEquiv; simp; fun_prop), ?_,
      fun z hz hzK => h0 _ ?_ fun h => hzK ⟨_, h, (affineEquiv ha b).apply_symm_apply z⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : a * affineEquiv ha b z + b = z := (affineEquiv ha b).symm_apply_apply z
      refine ⟨?_, fun h => (hKX hz).2 (h1 ▸ hX _ h)⟩
      have := (hKX hz).1
      simp [affineEquiv, upperHalf, Complex.div_ofReal_im] at this ⊢
      positivity
    · simpa [upperHalf] using mul_nonneg ha.le hz

theorem mapsTo_affine (ha : 0 < a) (b : ℝ) :
    MapsTo (fun z : ℂ => (z - b) / a) upperHalf upperHalf := fun z hz => by
  simpa [upperHalf, Complex.div_ofReal_im] using div_nonneg hz ha.le

theorem hasFDerivWithinAt_affine (a b : ℝ) (s : Set ℂ) (z : ℂ) :
    HasFDerivWithinAt (fun z : ℂ => (z - b) / a) (a⁻¹ • .id ℝ ℂ) s z := by
  have h := ((hasFDerivWithinAt_id (𝕜 := ℝ) z s).sub_const (b : ℂ)).const_smul a⁻¹
  exact h.congr_of_eventuallyEq (.of_forall fun y => by simp [div_eq_inv_mul])
    (by simp [div_eq_inv_mul])

/-- The scaled jet of the composition with an affine map. -/
theorem jet_comp_affine (ha : 0 < a) (b : ℝ) {v : ℂ → Fin d → ℂ} (hv : IsTest X F v) {z : ℂ}
    (hz : z ∈ upperHalf) :
    jet (X.image fun x => a * x + b) (fun z => v ((z - b) / a)) z = jet X v ((z - b) / a) := by
  have hm := mapsTo_affine ha b
  have h2 : HasFDerivWithinAt (fun z => v ((z - b) / a)) _ upperHalf z :=
    ((hv.contDiffOn _ (hm hz)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp z
      (hasFDerivWithinAt_affine a b _ z) hm
  have h3 (x : Fin d → ℂ) : (a * scale X ((z - b) / a)) • a⁻¹ • x = scale X ((z - b) / a) • x := by
    rw [smul_smul]
    congr 1
    field_simp
  simp only [jet, h2.fderivWithin (uniqueDiffOn_upperHalf z hz), scale_image_eq ha b]
  simp [h3]

private theorem map_sections (ha : 0 < a) (b : ℝ)
    (L : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w) ≃ₗᵢ[ℝ]
      Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
        (area (X.image fun x => a * x + b) fun z => w ((z - b) / a)))
    (hL : ∀ f, L f =ᵐ[area (X.image fun x => a * x + b) fun z => w ((z - b) / a)]
      f ∘ affineEquiv ha b) :
    (sections X w F).map (L.toLinearEquiv : _ →ₗ[ℝ] _) =
      sections (X.image fun x => a * x + b) (fun z => w ((z - b) / a))
        fun s => F ((s - b) / a) := by
  have hS : L '' {ξ | ∃ v, IsTest X F v ∧ ξ =ᵐ[area X w] jet X v} =
      {ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
        (area (X.image fun x => a * x + b) fun z => w ((z - b) / a)) |
      ∃ v, IsTest (X.image fun x => a * x + b) (fun s => F ((s - b) / a)) v ∧
        ξ =ᵐ[area (X.image fun x => a * x + b) fun z => w ((z - b) / a)]
          jet (X.image fun x => a * x + b) v} := by
    have hjet {v : ℂ → Fin d → ℂ} (hv : IsTest X F v) :
        jet (X.image fun x => a * x + b) (fun z => v ((z - b) / a))
          =ᵐ[area (X.image fun x => a * x + b) fun z => w ((z - b) / a)]
          jet X v ∘ affineEquiv ha b :=
      (withDensity_absolutelyContinuous _ _).ae_le
        ((ae_restrict_mem measurableSet_upperHalf).mono fun z hz => jet_comp_affine ha b hv hz)
    have hφ := measurePreserving_affineEquiv ha b X w
    refine Subset.antisymm ?_ fun ξ => ?_
    · rintro _ ⟨ξ, ⟨v, hv, h⟩, rfl⟩
      refine ⟨fun z => v ((z - b) / a), ?_, (hL ξ).trans
        ((hφ.quasiMeasurePreserving.ae_eq_comp h).trans (hjet hv).symm)⟩
      convert hv.comp_affine (X := X.image fun x => a * x + b) (F := fun s => F ((s - b) / a))
        (inv_pos.2 ha) (-b / a) ?_ ?_ using 3 with z
      · push_cast
        ring
      · intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        convert hx using 1
        have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
        push_cast
        field_simp
        ring
      · intro s
        exact (congrArg F (by ring)).le
    · rintro ⟨v, hv, h⟩
      have hv' : IsTest X F fun z => v (a * z + b) := by
        refine hv.comp_affine ha b (fun z hz => Finset.mem_image_of_mem _ hz) fun s => ?_
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
      refine ⟨L.symm ξ, ⟨_, hv', ?_⟩, L.apply_symm_apply ξ⟩
      have h1 := hjet hv'
      simp only [mul_sub_div_add ha b] at h1
      have h2 := hL (L.symm ξ)
      rw [L.apply_symm_apply] at h2
      exact (ae_comp_iff _ hφ).1 (h2.symm.trans (h.trans h1))
  rw [sections, sections, ← hS]
  refine SetLike.coe_injective ((L.toHomeomorph.image_closure _).trans ?_)
  refine congrArg closure ?_
  exact congrArg SetLike.coe (Submodule.map_span L.toLinearEquiv.toLinearMap _)

private theorem ae_area_image_iff (ha : 0 < a) (b : ℝ) (hX : IsMarking X) (hw : IsWeight X C w)
    {P : ℂ → Prop} :
    (∀ᵐ z ∂area (X.image fun x => a * x + b) fun z => w ((z - b) / a), P z) ↔
      ∀ᵐ z ∂volume.restrict upperHalf, P z := by
  have h := ae_area_iff hX hw (P := fun z => P (a * z + b))
  have h' : (∀ᵐ z ∂volume.restrict upperHalf, P (a * z + b)) ↔
      ∀ᵐ z ∂(volume.restrict upperHalf).map (affineEquiv ha b), P (a * z + b) := by
    rw [map_affineEquiv, Measure.ae_ennreal_smul_measure_iff (by simpa using ha.ne')]
  rw [h', ← ae_comp_iff _ (measurePreserving_affineEquiv ha b X w),
    (affineEquiv ha b).measurableEmbedding.ae_map_iff] at h
  simpa only [affineEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_sub_div_add ha b] using h

/-- Real affine maps carry the spaces and operators to each other isometrically. -/
theorem exists_affineEquiv (hX : IsMarking X) (hw : IsWeight X C w) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ (M : sections X w F ≃ₗᵢ[ℝ] sections (X.image fun x => a * x + b)
          (fun z => w ((z - b) / a)) fun s => F ((s - b) / a))
      (N : Lp (Fin d → ℂ) 4 (area X w) ≃ₗᵢ[ℝ] Lp (Fin d → ℂ) 4
          (area (X.image fun x => a * x + b) fun z => w ((z - b) / a))),
      (∀ ξ, ((M ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z => ξ.1 ((z - b) / a)) ∧
      (∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z => f ((z - b) / a)) ∧
      ∀ B ξ, N (operator X w F B ξ) = operator (X.image fun x => a * x + b)
        (fun z => w ((z - b) / a)) (fun s => F ((s - b) / a))
        (fun z => (a : ℂ)⁻¹ • B ((z - b) / a)) (M ξ) := by
  obtain ⟨L, hL⟩ := exists_lpEquiv (E := (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
    (affineEquiv ha b) (measurePreserving_affineEquiv ha b X w)
  obtain ⟨N, hN⟩ := exists_lpEquiv (E := Fin d → ℂ)
    (affineEquiv ha b) (measurePreserving_affineEquiv ha b X w)
  refine ⟨(L.submoduleMap _).trans (.ofEq _ _ (map_sections ha b L hL)), N,
    fun ξ => (ae_area_image_iff ha b hX hw).1 (hL ξ.1),
    fun f => (ae_area_image_iff ha b hX hw).1 (hN f), fun B ξ => ?_⟩
  have hsymbol (z : ℂ) : symbol (X.image fun x => a * x + b)
      (fun z => (a : ℂ)⁻¹ • B ((z - b) / a)) z = symbol X B (affineEquiv ha b z) := by
    have h : (a * scale X ((z - b) / a)) • (a : ℂ)⁻¹ • B ((z - b) / a) =
        scale X ((z - b) / a) • B ((z - b) / a) := by
      have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      ext x i
      simp only [_root_.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      field_simp
    rw [symbol, scale_image_eq ha b, h]
    rfl
  have hbdd : GLUA.IsBoundedField (area (X.image fun x => a * x + b) fun z => w ((z - b) / a))
      (symbol (X.image fun x => a * x + b) fun z => (a : ℂ)⁻¹ • B ((z - b) / a)) ↔
      GLUA.IsBoundedField (area X w) (symbol X B) := by
    rw [funext hsymbol]
    exact isBoundedField_comp _ (measurePreserving_affineEquiv ha b X w)
  by_cases h : GLUA.IsBoundedField (area X w) (symbol X B)
  · rw [operator, operator, dif_pos h, dif_pos (hbdd.2 h)]
    have h1 := (measurePreserving_affineEquiv ha b X w).quasiMeasurePreserving.ae_eq_comp
      (GLUA.coeFn_pointwiseOperator (symbol X B) h ξ.1)
    refine Lp.ext ((hN _).trans (h1.trans ?_))
    filter_upwards [GLUA.coeFn_pointwiseOperator _ (hbdd.2 h) (L ξ.1), hL ξ.1] with z h2 h3
    refine .trans ?_ h2.symm
    rw [hsymbol, h3]
    rfl
  · rw [operator, operator, dif_neg h, dif_neg fun h' => h (hbdd.1 h')]
    simp

end ScaledHalfPlane

end

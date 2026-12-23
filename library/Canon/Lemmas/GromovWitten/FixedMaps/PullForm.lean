/-
The pull-back of differentials along open embeddings.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormMap

/-!
# The pull-back of differentials

Differentials of a Riemann surface are pulled back along holomorphic maps.  If a surface is the
disjoint union of parts, then a differential is given by its pull-backs to the parts.

## Main definitions

* `RiemannSurface.pullForm`: the pull-back of a differential.

## Main results

* `RiemannSurface.pullForm_mem_formsOn`, `RiemannSurface.HasSimpleResidue.pullForm`.
* `RiemannSurface.exists_pullForm_eq`: every differential of a part is a pull-back.
-/

open Filter Set Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {i : X → Y} {U : Set Y} {θ θ' : atlas ℂ Y → ℂ → ℂ} {x : X}

/-- The **pull-back** of a differential along the map `i`. -/
def pullForm (i : X → Y) : (atlas ℂ Y → ℂ → ℂ) →ₗ[ℂ] atlas ℂ X → ℂ → ℂ where
  toFun θ e := e.1.target.indicator (tensorAlong 1 (i ∘ e.1.symm) θ)
  map_add' θ θ' := by
    funext e z
    by_cases hz : z ∈ e.1.target
    · simp only [Pi.add_apply, indicator_of_mem hz, tensorAlong, add_mul]
    · simp only [Pi.add_apply, indicator_of_notMem hz, add_zero]
  map_smul' c θ := by
    funext e z
    by_cases hz : z ∈ e.1.target
    · simp only [Pi.smul_apply, smul_eq_mul, indicator_of_mem hz, tensorAlong, mul_assoc,
        RingHom.id_apply]
    · simp only [Pi.smul_apply, indicator_of_notMem hz, smul_zero]

theorem pullForm_apply (e : atlas ℂ X) :
    pullForm i θ e = e.1.target.indicator (tensorAlong 1 (i ∘ e.1.symm) θ) :=
  rfl

/-- A coefficient of the pull-back depends only on the differential at one point. -/
theorem pullForm_congr {e : atlas ℂ X} {z : ℂ} (h : ∀ e' : atlas ℂ Y,
    i (e.1.symm z) ∈ e'.1.source → θ e' (e'.1 (i (e.1.symm z))) = θ' e' (e'.1 (i (e.1.symm z)))) :
    pullForm i θ e z = pullForm i θ' e z := by
  by_cases hz : z ∈ e.1.target
  · rw [pullForm_apply, pullForm_apply, indicator_of_mem hz, indicator_of_mem hz]
    exact congrArg (· * _) (h ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_source ℂ _))
  · rw [pullForm_apply, pullForm_apply, indicator_of_notMem hz, indicator_of_notMem hz]

/-- The pull-back along the identity. -/
theorem pullForm_id (h : θ ∈ formsOn U) : pullForm id θ = θ := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · rw [pullForm_apply, indicator_of_mem hz, (h ⟨_, chart_mem_atlas ℂ (e.1.symm z)⟩ e).2.2 z
      ⟨hz, mem_chart_source ℂ (e.1.symm z)⟩]
    exact congrArg (_ * ·) (zpow_one _)
  · rw [pullForm_apply, indicator_of_notMem hz, (h e e).2.1 fun h => hz h.1]
    rfl

/-- A differential that is zero on one part has the pull-back zero to this part. -/
theorem pullForm_eq_zero {R : Set Y} (hR : ∀ x, i x ∉ R)
    (h : ∀ e : atlas ℂ Y, ∀ z, e.1.symm z ∉ R → θ e z = 0) : pullForm i θ = 0 := by
  funext e z
  refine (pullForm_congr (θ' := 0) fun e' he' => h e' _ ?_).trans
    (congrFun (congrFun (map_zero (pullForm i)) e) z)
  rw [e'.1.left_inv he']
  exact hR _

theorem pullForm_eq_tensorMap [Nonempty X] (hi : IsOpenEmbedding i) :
    pullForm i θ = tensorMap 1 (hi.toOpenPartialHomeomorph i).symm θ := by
  funext e
  rw [pullForm_apply, tensorMap]
  congr 1
  simp

/-- **The pull-back along a composite.** -/
theorem pullForm_comp {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface X]
    [RiemannSurface Y] [RiemannSurface Z] {h : Z → X} (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hθ : θ ∈ formsOn U) :
    pullForm (i ∘ h) θ = pullForm h (pullForm i θ) := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · rw [pullForm_apply, pullForm_apply, indicator_of_mem hz, indicator_of_mem hz]
    set y := h (e.1.symm z)
    set E : atlas ℂ X := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
    have hy : y ∈ E.1.source := mem_chart_source ℂ y
    have hJ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h ∘ e.1.symm) z :=
      (hh _).comp z (mdifferentiableAt_atlas_symm e.2 hz)
    refine (tensorAlong_comp (J := i ∘ E.1.symm) (h := E.1 ∘ h ∘ e.1.symm)
      (isTensorAt_of_mem_formsOn hθ _) ((hi _).comp _ (mdifferentiableAt_atlas_symm E.2
        (E.1.map_source hy))) (differentiableAt_chart_comp hJ hy) ?_).trans ?_
    · filter_upwards [hJ.continuousAt.preimage_mem_nhds (E.1.open_source.mem_nhds hy)] with w hw
      exact congrArg i (E.1.left_inv hw).symm
    · exact congrArg (· * _) (indicator_of_mem (E.1.map_source hy) _).symm
  · rw [pullForm_apply, pullForm_apply, indicator_of_notMem hz, indicator_of_notMem hz]

variable [RiemannSurface X] [RiemannSurface Y] [Nonempty X]

/-- **The pull-back of a differential** is a differential. -/
theorem pullForm_mem_formsOn (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (hU : IsOpen U) (h : θ ∈ formsOn U) : pullForm i θ ∈ formsOn (i ⁻¹' U) := by
  rw [pullForm_eq_tensorMap hi]
  exact tensorMap_mem_formsOn hd.mdifferentiableOn isClosed_univ hU h fun _ _ => Iff.rfl

/-- **The pull-back has the same residues.** -/
theorem HasSimpleResidue.pullForm (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (ht : θ ∈ formsOn U) {r : ℂ} (hr : HasSimpleResidue θ (i x) r) :
    HasSimpleResidue (pullForm i θ) x r := by
  have h := hr.tensorMap (E := (hi.toOpenPartialHomeomorph i).symm) hd.mdifferentiableOn
    (isTensorAt_of_mem_formsOn ht) ((hi.toOpenPartialHomeomorph i).map_source (mem_univ x))
  rw [pullForm_eq_tensorMap hi]
  rwa [(hi.toOpenPartialHomeomorph i).left_inv (mem_univ x)] at h

omit [Nonempty X] in
/-- The coefficients of a pull-back are multiples of those of the differential. -/
theorem exists_pullForm_apply (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    {e : atlas ℂ X} {e' : atlas ℂ Y} (hx : x ∈ e.1.source) (hx' : i x ∈ e'.1.source) :
    ∃ D : ℂ, D ≠ 0 ∧ ∀ {U : Set Y} {θ}, θ ∈ formsOn U →
      pullForm i θ e (e.1 x) = θ e' (e'.1 (i x)) * D := by
  have hJ : ∀ w ∈ e.1.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (i ∘ e.1.symm) w := fun w hw =>
    (hd _).comp w (mdifferentiableAt_atlas_symm e.2 hw)
  have hz := e.1.map_source hx
  have hxe : (i ∘ e.1.symm) (e.1 x) = i x := congrArg i (e.1.left_inv hx)
  have hx'' : (i ∘ e.1.symm) (e.1 x) ∈ e'.1.source := hxe ▸ hx'
  refine ⟨deriv (e'.1 ∘ i ∘ e.1.symm) (e.1 x), deriv_chart_comp_ne_zero e.1.open_target hz hJ
    (fun w hw w' hw' h => e.1.symm.injOn hw hw' (hi.injective h)) hx'', fun {U θ} h => ?_⟩
  rw [pullForm_apply, indicator_of_mem hz, tensorAlong_eq (isTensorAt_of_mem_formsOn h _) (hJ _ hz)
    hx'', hxe, zpow_one]

omit [Nonempty X] in
/-- A differential is determined by its pull-back where this is defined. -/
theorem apply_eq_of_pullForm_eq (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    {U' : Set Y} (h : θ ∈ formsOn U) (h' : θ' ∈ formsOn U') (he : pullForm i θ = pullForm i θ')
    {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target) (hzi : e.1.symm z ∈ range i) :
    θ e z = θ' e z := by
  obtain ⟨x, hx⟩ := hzi
  obtain ⟨D, hD, h1⟩ := exists_pullForm_apply hi hd (e := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩)
    (e' := e) (mem_chart_source ℂ x) (hx ▸ e.1.map_target hz)
  have h2 := (h1 h).symm.trans ((congrFun (congrFun he _) _).trans (h1 h'))
  rw [hx, e.1.right_inv hz] at h2
  exact mul_right_cancel₀ hD h2

/-- **Every differential of a part is a pull-back**, of a differential that is zero on the other
parts. -/
theorem exists_pullForm_eq (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i)
    (hc : IsClosed (range i)) {η : atlas ℂ X → ℂ → ℂ} {V : Set X} (hV : IsOpen V)
    (hη : η ∈ formsOn V) (hU : i ⁻¹' U = V) :
    ∃ θ ∈ formsOn U, pullForm i θ = η ∧
      (∀ e : atlas ℂ Y, ∀ z, e.1.symm z ∉ range i → θ e z = 0) ∧
      ∀ x r, HasSimpleResidue η x r → HasSimpleResidue θ (i x) r := by
  set E := hi.toOpenPartialHomeomorph i
  have hE : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) E E.source := hd.mdifferentiableOn
  have hE' := mdifferentiableOn_symm_of_holomorphic hE
  have hEt : E.target = range i := hi.toOpenPartialHomeomorph_target
  refine ⟨tensorMap 1 E η, tensorMap_mem_formsOn hE' (hEt ▸ hc) hV hη ?_, ?_, fun e z hz => ?_,
    fun x r hr => hr.tensorMap hE' (isTensorAt_of_mem_formsOn hη) (mem_univ x)⟩
  · rw [hEt, ← hU]
    rintro _ ⟨x, rfl⟩
    rw [mem_preimage, hi.toOpenPartialHomeomorph_left_inv]
  · rw [pullForm_eq_tensorMap hi]
    exact tensorMap_symm_tensorMap_of_mem_formsOn hE hE' rfl hη
  · exact indicator_of_notMem (fun h => hz (hEt ▸ h.2)) _

end RiemannSurface

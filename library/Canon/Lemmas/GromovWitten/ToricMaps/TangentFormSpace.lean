/-
The space of the differentials with values in the cotangent bundle of a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormParts
import Canon.Lemmas.GromovWitten.ToricMaps.TangentFrames

/-!
# The space of the differentials with values in the cotangent bundle

Let `f` be a map of a compact nodal curve to the toric threefold `X` of a triangulation.  The
regular differentials of the curve with values in `f^*T^*X` form a space of finite dimension, and
such a differential is zero if it is so near one point of every component.

## Main definitions

* `GromovWitten.ToricTriangulation.frameForms`: the coefficients of a differential in one frame.

## Main results

* `GromovWitten.ToricTriangulation.finite_tangentForms`: finite dimension.
* `GromovWitten.ToricTriangulation.eq_zero_of_eventually_eq_zero`: unique continuation.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {f : Y → X.ComplexPoints}
  {σ : Y → Fin X.numTriangles} {A : Finset Y}
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

variable (σ A) in
/-- The coefficients of a differential in the frame of the triangle `σ`, off a finite set. -/
def frameForms : (Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) →ₗ[ℂ]
    Fin 3 → atlas ℂ Y → ℂ → ℂ where
  toFun θ i e := (e.1.symm ⁻¹' (A : Set Y)ᶜ).indicator fun z => θ (σ (e.1.symm z)) i e z
  map_add' _ _ := funext₂ fun _ _ => indicator_add ..
  map_smul' c _ := funext₂ fun _ _ => indicator_const_smul _ c _

theorem frameForms_apply {i : Fin 3} {e : atlas ℂ Y} {z : ℂ} (hz : e.1.symm z ∉ A) :
    frameForms σ A θ i e z = θ (σ (e.1.symm z)) i e z :=
  indicator_of_mem (s := e.1.symm ⁻¹' (A : Set Y)ᶜ) hz _

variable [RiemannSurface Y] [Finite κ]

/-- A regular differential is zero if its coefficients in one frame are. -/
theorem eq_zero_of_frameForms_eq_zero (hf : Continuous f)
    (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A) (hθ : θ ∈ tangentForms node f)
    (h : frameForms σ A θ = 0) : θ = 0 := by
  refine eq_zero_of_mem_tangentForms hθ hf A.finite_toSet fun ρ l e z hz hzA => ?_
  by_cases hρ : f (e.1.symm z) ∈ (chart ρ).source
  · rw [eq_sum_changeOfFrame hθ.1.2.1 hz hρ (not_not.1 fun h => hzA (hA h)) l]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ?_ _
    exact (frameForms_apply hzA).symm.trans (congrFun (congrFun (congrFun h j) e) z)
  · exact (hθ.1.1 ρ l e e).2.1 fun h => hρ h.2.1

variable (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)

include hf

omit [Finite κ] in
/-- The coefficients in one frame next to a point, by those in the frame at the point. -/
theorem eventually_frameForms_eq_sum (hσ : IsGenericTriangle f σ) (hθ : θ ∈ tangentForms node f)
    (i : Fin 3) (x : Y) : frameForms σ A θ i (chartMem x) =ᶠ[𝓝[≠] chartAt ℂ x x] fun z =>
      ∑ j, θ (triangleAt (f x)) j (chartMem x) z *
        changeOfFrame (σ x) (triangleAt (f x)) (f ((chartAt ℂ x).symm z)) (Pi.single i 1) j := by
  filter_upwards [eventually_mem_source_inter hf hσ x,
    eventually_chartAt_symm_notMem A.finite_toSet x,
    ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
      (hσ.eventually_eq x), mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z h1 h2 h3 h4
  refine (frameForms_apply (e := chartMem x) h2).trans ?_
  rw [show σ ((chartMem x).1.symm z) = σ x from h3]
  exact eq_sum_changeOfFrame hθ.1.2.1 (e := chartMem x) h4 h1.2 h1.1 i

/-- The coefficients of a regular differential in one frame are meromorphic differentials. -/
theorem frameForms_mem (hσ : IsGenericTriangle f σ) (hA : {y | f y ∉ (chart (σ y)).source} ⊆ A)
    (hnA : branches node ⊆ A) (hθ : θ ∈ tangentForms node f) (i : Fin 3) :
    frameForms σ A θ i ∈ meromorphicForms A := by
  have hV : ∀ ρ, IsOpen (f ⁻¹' (chart ρ).source \ branches node) :=
    isOpen_preimage_source_diff hf.continuous
  refine ⟨indicator_mem_formsOn_of_differentiableAt A.finite_toSet.isClosed.isOpen_compl
    (fun e z hz hzA => ?_) (fun e z hz => (hθ.1.1 _ i e e).2.1 fun h => hz h.1)
      fun e e' z hz => ?_, fun x hxA => ?_⟩
  · refine ((hθ.1.1 (σ (e.1.symm z)) i e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
      (hV _)).mem_nhds ⟨hz, not_not.1 fun h => hzA (hA h), fun h => hzA
        (hnA h)⟩)).congr_of_eventuallyEq ?_
    filter_upwards [(e.1.continuousAt_symm hz).eventually (hσ.eventually_eq _)] with w hw
    rw [hw]
  · rw [symm_transition e e' hz]
    exact (hθ.1.1 _ i e e').2.2 z hz
  · have hm : ∀ j, _root_.MeromorphicAt (θ (triangleAt (f x)) j (chartMem x)) (chartAt ℂ x x) :=
      fun j => by
      obtain ⟨r, hr, -⟩ := exists_hasSimpleResidue_of_mem_tangentForms hθ hf.continuous
        (mem_source_triangleAt (f x)) j
      obtain ⟨G, hG, -, h⟩ := exists_eq_div_of_tendsto (by
        filter_upwards [eventually_mem_source_inter hf hσ x,
          eventually_chartAt_symm_notMem A.finite_toSet x, mem_nhdsWithin_of_mem_nhds
            ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))] with z h1 h2 h3
        exact (hθ.1.1 (triangleAt (f x)) j (chartMem x) (chartMem x)).1.differentiableAt
          (((chartMem x).1.isOpen_inter_preimage_symm (hV _)).mem_nhds
            ⟨h3, h1.1, fun h => h2 (hnA h)⟩)) hr
      exact (hG.meromorphicAt.div (by fun_prop)).congr h.symm
    exact (MeromorphicAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hm j).mul
      (meromorphicAt_changeNear_symm hf hσ (w := fun l _ => (Pi.single i 1 : Fin 3 → ℂ) l)
        (fun l => MeromorphicAt.const _ _) j)).congr
          (eventually_frameForms_eq_sum hf hσ hθ i x).symm

variable [CompactSpace Y]

/-- **A regular differential that is zero near one point of every component is zero.** -/
theorem eq_zero_of_eventually_eq_zero {T : Finset Y}
    (hT : ∀ x : Y, ∃ t ∈ T, t ∈ connectedComponent x) (hθ : θ ∈ tangentForms node f)
    (h : ∀ t ∈ T, ∀ i, θ (triangleAt (f t)) i (chartMem t) =ᶠ[𝓝[≠] chartAt ℂ t t] 0) : θ = 0 := by
  obtain ⟨σ, hσ, A, hA, hnA⟩ := exists_isGenericTriangle_finset hf
    ((finite_range _).union (finite_range _) : (branches node).Finite)
  refine eq_zero_of_frameForms_eq_zero hf.continuous hA hθ (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := frameForms_mem hf hσ hA hnA hθ i
  refine eq_zero_of_formOrder_eq_top hT h1 h2 fun t ht => meromorphicOrderAt_eq_top_iff.2 ?_
  filter_upwards [eventually_frameForms_eq_sum (A := A) hf hσ hθ i t, eventually_all.2 (h t ht)]
    with z h3 h4
  rw [h3]
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (h4 j) _

/-- **The regular differentials have finite dimension.** -/
theorem finite_tangentForms : Module.Finite ℂ (tangentForms node f) := by
  obtain ⟨σ, hσ, A, hA, hnA⟩ := exists_isGenericTriangle_finset hf
    ((finite_range _).union (finite_range _) : (branches node).Finite)
  obtain ⟨N, hN⟩ := exists_tendsto_pow_mul_changeOfFrame A hf hσ
  have hmem : ∀ (θ : tangentForms node f) i, frameForms σ A θ.1 i ∈ boundedForms A (N + 1) :=
    fun θ i => by
    refine ⟨frameForms_mem hf hσ hA hnA θ.2 i, fun x hxA => ?_⟩
    choose r hr _ using fun j => exists_hasSimpleResidue_of_mem_tangentForms θ.2 hf.continuous
      (mem_source_triangleAt (f x)) j
    refine ⟨_, (tendsto_finsetSum Finset.univ fun j _ => (hr j).mul (hN x hxA i j)).congr' ?_⟩
    filter_upwards [eventually_frameForms_eq_sum (A := A) hf hσ θ.2 i x] with z hz
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * θ.1 (triangleAt (f x)) j (chartMem x) z * _ = _
    ring
  let Φ : tangentForms node f →ₗ[ℂ] Fin 3 → boundedForms A (N + 1) :=
    LinearMap.pi fun i => (LinearMap.proj i ∘ₗ frameForms σ A ∘ₗ Submodule.subtype _).codRestrict _
      fun θ => hmem θ i
  refine FiniteDimensional.of_injective Φ ((injective_iff_map_eq_zero Φ).2 fun θ hθ =>
    Subtype.ext (eq_zero_of_frameForms_eq_zero hf.continuous hA θ.2 (funext fun i => ?_)))
  exact congrArg Subtype.val (congrFun hθ i)

end GromovWitten.ToricTriangulation

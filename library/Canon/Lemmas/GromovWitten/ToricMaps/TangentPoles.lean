/-
Differentials with values in the pulled back cotangent bundle on the parts of a curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PullForm
import Canon.Lemmas.GromovWitten.ToricSpace.TangentSections

/-!
# Differentials with values in the cotangent bundle on the parts of a curve

Let `f` be a map of a Riemann surface to the toric threefold `X` of a triangulation.  If the surface
is the disjoint union of parts, then a differential with values in `f^*T^*X` and with simple poles
is given by such differentials on the parts.

## Main results

* `GromovWitten.ToricTriangulation.pullForm_mem_tangentPoleForms`: the pull-back to a part.
* `GromovWitten.ToricTriangulation.exists_tangentPoleForms_pullForm_eq`: the extension by zero.
* `GromovWitten.ToricTriangulation.exists_mem_tangentForms`: regular differentials of a nodal curve.
* `GromovWitten.ToricTriangulation.exists_mem_tangentPoleForms`: more points are poles.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Z Y κ : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
  [TopologicalSpace Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints} {S : Set Y} {i : Z → Y}

/-- The frame of a triangle does not change. -/
theorem changeOfFrame_self (σ : Fin X.numTriangles) (x : X.ComplexPoints) :
    changeOfFrame σ σ x = .id ℂ _ := by
  have h : chart σ ∘ X.chartMap σ = id := funext fun u => chart_chartMap σ u
  rw [changeOfFrame, h, fderiv_id]

/-- The set where a frame is defined is open. -/
theorem isOpen_preimage_source (hf : Continuous f) (σ : Fin X.numTriangles) :
    IsOpen (f ⁻¹' (chart σ).source) :=
  (chart σ).open_source.preimage hf

variable [ChartedSpace ℂ Y] [RiemannSurface Z] [RiemannSurface Y]
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

/-- **The pull-back to a part.** -/
theorem pullForm_mem_tangentPoleForms [Nonempty Z] (h : θ ∈ tangentPoleForms S f) (hS : IsClosed S)
    (hf : Continuous f) (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) :
    (fun σ l => pullForm i (θ σ l)) ∈ tangentPoleForms (i ⁻¹' S) (f ∘ i) := by
  refine ⟨fun σ l => pullForm_mem_formsOn hi hd ((isOpen_preimage_source hf σ).sdiff hS) (h.1 σ l),
    fun σ τ e z hz h1 h2 w => ?_,
    fun σ l x hx hσ => (h.2.2 σ l (i x) hx hσ).imp fun r hr => hr.pullForm hi hd (h.1 σ l)⟩
  obtain ⟨D, -, hD⟩ := exists_pullForm_apply hi hd (e := e) (e' := ⟨_, chart_mem_atlas ℂ _⟩)
    (e.1.map_target hz) (mem_chart_source ℂ (i (e.1.symm z)))
  have hx := (chartAt ℂ (i (e.1.symm z))).left_inv (mem_chart_source ℂ _)
  have h3 := h.2.1 σ τ ⟨_, chart_mem_atlas ℂ (i (e.1.symm z))⟩ _ (mem_chart_target ℂ _)
    (by rwa [hx]) (by rwa [hx]) w
  have h4 (σ l) : pullForm i (θ σ l) e z = _ :=
    (congrArg _ (e.1.right_inv hz).symm).trans (hD (h.1 σ l))
  rw [hx] at h3
  simp only [h4, mul_right_comm _ D, ← Finset.sum_mul]
  exact congrArg (· * D) h3

/-- **The extension by zero** of a differential on a part. -/
theorem exists_tangentPoleForms_pullForm_eq [Nonempty Z]
    {η : Fin X.numTriangles → Fin 3 → atlas ℂ Z → ℂ → ℂ}
    (h : η ∈ tangentPoleForms (i ⁻¹' S) (f ∘ i)) (hS : IsClosed S) (hf : Continuous f)
    (hi : IsOpenEmbedding i) (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hc : IsClosed (range i)) :
    ∃ θ ∈ tangentPoleForms S f, (∀ σ l, pullForm i (θ σ l) = η σ l) ∧
      (∀ σ l (e : atlas ℂ Y) z, e.1.symm z ∉ range i → θ σ l e z = 0) ∧
      ∀ σ l x r, HasSimpleResidue (η σ l) x r → HasSimpleResidue (θ σ l) (i x) r := by
  choose θ hθ hη h0 hr using fun σ l => RiemannSurface.exists_pullForm_eq hi hd hc
    (((isOpen_preimage_source hf σ).sdiff hS).preimage hi.continuous) (h.1 σ l)
    (U := f ⁻¹' (chart σ).source \ S) rfl
  refine ⟨θ, ⟨hθ, fun σ τ e z hz h1 h2 w => ?_, fun σ l y hy hσ => ?_⟩, hη, h0, hr⟩
  · by_cases hzi : e.1.symm z ∈ range i
    · obtain ⟨x, hx⟩ := hzi
      obtain ⟨D, hD, hDθ⟩ := exists_pullForm_apply hi hd (e := ⟨_, chart_mem_atlas ℂ x⟩) (e' := e)
        (mem_chart_source ℂ x) (hx ▸ e.1.map_target hz)
      have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      have h3 := h.2.1 σ τ ⟨_, chart_mem_atlas ℂ x⟩ _ (mem_chart_target ℂ x)
        (by rwa [hxx, Function.comp_apply, hx]) (by rwa [hxx, Function.comp_apply, hx]) w
      have h4 (σ l) := hDθ (hθ σ l)
      simp only [hη, hx, e.1.right_inv hz] at h4
      rw [hxx, Function.comp_apply, hx] at h3
      refine mul_right_cancel₀ hD ?_
      simp only [Finset.sum_mul, mul_right_comm _ _ D, ← h4]
      exact h3
    · simp only [h0 _ _ _ _ hzi, zero_mul]
  · by_cases hyi : y ∈ range i
    · obtain ⟨x, rfl⟩ := hyi
      exact (h.2.2 σ l x hy hσ).imp fun r => hr σ l x r
    · refine ⟨0, (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (((chartAt ℂ y).continuousAt_symm
        (mem_chart_target ℂ y)).preimage_mem_nhds (hc.isOpen_compl.mem_nhds (by
          rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])))] with z hz
      rw [h0 σ l ⟨_, chart_mem_atlas ℂ y⟩ z hz, mul_zero]

variable (hS : S.Finite) (hbr : branches node ⊆ S)
  (hS' : ∀ x ∈ S, ∀ σ τ, f x ∈ (chart σ).source → f x ∈ (chart τ).source → σ = τ)

include hS hbr hS'

/-- **The regular differentials of a nodal curve** are those with opposite residues at the branches
of the nodes and without residues at the other poles. -/
theorem exists_mem_tangentForms (h : θ ∈ tangentPoleForms S f) (hf : Continuous f)
    (hres : ∀ σ l k, f (node k).1 ∈ (chart σ).source → ∃ r,
      HasSimpleResidue (θ σ l) (node k).1 r ∧ HasSimpleResidue (θ σ l) (node k).2 (-r))
    (hfree : ∀ σ l, ∀ x ∈ S \ branches node, f x ∈ (chart σ).source →
      HasSimpleResidue (θ σ l) x 0) :
    ∃ θ' ∈ tangentForms node f, ∀ σ l (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S →
      θ' σ l e z = θ σ l e z := by
  have hU := isOpen_preimage_source hf
  choose θ' hθ' heq using fun σ l => exists_mem_formsOn ((hU σ).sdiff hS.isClosed)
    ((hU σ).sdiff (hS.subset hbr).isClosed)
    (hS.subset fun x hx => by_contra fun h => hx.2 ⟨hx.1.1, h⟩) (h.1 σ l) fun x hx =>
      hfree σ l x ⟨by_contra fun h => hx.2 ⟨hx.1.1, h⟩, hx.1.2⟩ hx.1.1
  have hval : ∀ σ l (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S →
      θ' σ l e z = θ σ l e z := fun σ l e z hz hzS => by
    by_cases hσ : f (e.1.symm z) ∈ (chart σ).source
    · exact heq σ l e z hz ⟨hσ, hzS⟩ ⟨hσ, fun h => hzS (hbr h)⟩
    · rw [(hθ' σ l e e).2.1 fun h => hσ h.2.1, (h.1 σ l e e).2.1 fun h => hσ h.2.1]
  refine ⟨θ', ⟨⟨hθ', fun σ τ e z hz h1 h2 w => ?_, fun σ l x hx hσ => ?_⟩,
    fun σ l k hk => ?_⟩, hval⟩
  · by_cases hzS : e.1.symm z ∈ S
    · obtain rfl := hS' _ hzS σ τ h1 h2
      rw [changeOfFrame_self]
      rfl
    · simp only [hval _ _ _ _ hz hzS]
      exact h.2.1 σ τ e z hz h1 h2 w
  · exact (h.2.2 σ l x (hbr hx) hσ).imp fun r => hasSimpleResidue_congr hS (hval σ l)
  · exact (hres σ l k hk).imp fun r h => ⟨hasSimpleResidue_congr hS (hval σ l) h.1,
      hasSimpleResidue_congr hS (hval σ l) h.2⟩

/-- A regular differential of a nodal curve, set to zero at more points. -/
theorem exists_mem_tangentPoleForms (hθ : θ ∈ tangentForms node f)
    (ha : ∀ σ l, ∀ x ∈ S, f x ∈ (chart σ).source → ∃ r, HasSimpleResidue (θ σ l) x r) :
    ∃ θ' ∈ tangentPoleForms S f, ∀ σ l (e : atlas ℂ Y) z, e.1.symm z ∉ S →
      θ' σ l e z = θ σ l e z := by
  have hval : ∀ σ l (e : atlas ℂ Y) (z : ℂ), e.1.symm z ∉ S →
      (e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator (θ σ l e) z = θ σ l e z :=
    fun σ l e z hzS => by
    by_cases hσ : f (e.1.symm z) ∈ (chart σ).source
    · exact indicator_of_mem (s := e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)) ⟨hσ, hzS⟩ _
    · exact (indicator_of_notMem (s := e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S))
        (fun h => hσ h.1) _).trans ((hθ.1.1 σ l e e).2.1 fun h => hσ h.2.1).symm
  refine ⟨fun σ l e => (e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator (θ σ l e),
    ⟨fun σ l => indicator_mem_formsOn (hθ.1.1 σ l) (sdiff_subset_sdiff_right hbr),
      fun σ τ e z hz h1 h2 w => ?_, fun σ l x hx hσ => (ha σ l x hx hσ).imp fun r =>
        hasSimpleResidue_congr hS fun e z _ => hval σ l e z⟩, hval⟩
  by_cases hzS : e.1.symm z ∈ S
  · obtain rfl := hS' _ hzS σ τ h1 h2
    rw [changeOfFrame_self]
    rfl
  · simp only [hval _ _ _ _ hzS]
    exact hθ.1.2.1 σ τ e z hz h1 h2 w

end GromovWitten.ToricTriangulation

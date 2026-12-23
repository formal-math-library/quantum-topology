/-
Regular differentials with values in the pulled back cotangent bundle among those with simple poles.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormParts
import Canon.Lemmas.GromovWitten.ToricSpace.TangentExtension

/-!
# Regular differentials among those with simple poles

Let `f` be a map of a Riemann surface to the toric threefold `X` of a triangulation.  A differential
with values in `f^*T^*X` and with simple poles in a finite set extends to a regular differential if
its residues are zero.

## Main definition

* `GromovWitten.ToricTriangulation.toPoleForms`: the regular differentials, as differentials with
  simple poles.

## Main results

* `GromovWitten.ToricTriangulation.mem_range_toPoleForms`: they are those without residues.
* `GromovWitten.ToricTriangulation.tangentPoleAction_toPoleForms`: the torus.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] [IsEmpty κ] {node : κ → Y × Y} {f : Y → X.ComplexPoints} {S : Set Y}

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] in
theorem branches_eq_empty : branches node = ∅ := by
  rw [branches, range_eq_empty, range_eq_empty, union_empty]

/-- The **regular differentials as differentials with simple poles** in a finite set `S`.  Their
values at the points of `S` are replaced by zero. -/
def toPoleForms (node : κ → Y × Y) (hf : Continuous f) (hS : S.Finite) :
    tangentForms node f →ₗ[ℂ] tangentPoleForms S f where
  toFun θ := ⟨fun σ i e => (e.1.symm ⁻¹' Sᶜ).indicator (θ.1 σ i e), by
    classical
    refine ⟨fun σ i => ?_, fun σ τ e z hz h1 h2 w => ?_, fun σ i x hx hσ => ?_⟩
    · have h1 : (fun e : atlas ℂ Y => (e.1.symm ⁻¹' Sᶜ).indicator (θ.1 σ i e)) = fun e =>
          (e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)).indicator (θ.1 σ i e) := funext₂ fun e z => by
        by_cases h : f (e.1.symm z) ∈ (chart σ).source
        · exact if_congr (and_iff_right h).symm rfl rfl
        · simp only [indicator, (θ.2.1.1 σ i e e).2.1 fun h' => h h'.2.1, Pi.zero_apply, ite_self]
      exact (congrArg (· ∈ formsOn _) h1).mpr (indicator_mem_formsOn (θ.2.1.1 σ i)
        (sdiff_subset_sdiff_right (branches_eq_empty.trans_subset (empty_subset S))))
    · by_cases hzS : e.1.symm z ∈ S
      · simp [indicator, hzS]
      · simpa [indicator, hzS] using θ.2.1.2.1 σ τ e z hz h1 h2 w
    · obtain ⟨r, hr, -⟩ := exists_hasSimpleResidue_of_mem_tangentForms θ.2 hf hσ i
      exact ⟨r, hasSimpleResidue_congr hS (fun e z _ hz =>
        indicator_of_mem (s := e.1.symm ⁻¹' Sᶜ) hz _) hr⟩⟩
  map_add' θ η := Subtype.ext <| funext₃ fun σ i e => indicator_add _ _ _
  map_smul' c θ := Subtype.ext <| funext₃ fun σ i e =>
    indicator_const_smul (e.1.symm ⁻¹' Sᶜ) c (θ.1 σ i e)

theorem toPoleForms_apply (hf : Continuous f) (hS : S.Finite) (θ : tangentForms node f)
    (σ : Fin X.numTriangles) (i : Fin 3) {e : atlas ℂ Y} {z : ℂ} (hz : e.1.symm z ∉ S) :
    (toPoleForms node hf hS θ).1 σ i e z = θ.1 σ i e z :=
  indicator_of_mem (s := e.1.symm ⁻¹' Sᶜ) hz _

theorem toPoleForms_injective (hf : Continuous f) (hS : S.Finite) :
    Function.Injective (toPoleForms node hf hS) := by
  refine (injective_iff_map_eq_zero _).2 fun θ h => Subtype.ext ?_
  refine eq_zero_of_mem_tangentForms θ.2 hf hS fun σ i e z hz hzS => ?_
  rw [← toPoleForms_apply hf hS θ σ i hzS, h]
  rfl

/-- The regular differentials are those without residues. -/
theorem mem_range_toPoleForms (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hS : S.Finite)
    {θ : tangentPoleForms S f} : θ ∈ LinearMap.range (toPoleForms node hf.continuous hS) ↔
      ∀ x ∈ S, ∀ σ, f x ∈ (chart σ).source → ∀ i, HasSimpleResidue (θ.1 σ i) x 0 := by
  constructor
  · rintro ⟨θ, rfl⟩ x hx σ hσ i
    obtain ⟨r, hr, h0⟩ := exists_hasSimpleResidue_of_mem_tangentForms θ.2 hf.continuous hσ i
    obtain rfl := h0 (by rw [branches_eq_empty]; exact notMem_empty x)
    exact hasSimpleResidue_congr hS (fun e z _ hz => toPoleForms_apply hf.continuous hS θ σ i hz) hr
  · intro h
    choose τ hτ using fun x => exists_mem_piece (f x)
    simp only [← chart_source] at hτ
    obtain ⟨η, hη, heq⟩ := exists_mem_tangentForms_of_residues (node := node) hf θ.2.2.1 hS
      (branches_eq_empty.trans_subset (empty_subset S)) θ.2.1 hτ isEmptyElim
      (fun x hx => h x hx.1 _ (hτ x)) isEmptyElim
    refine ⟨⟨η, hη⟩, Subtype.ext (funext₃ fun σ i e => funext fun z => ?_)⟩
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)
    · exact (toPoleForms_apply hf.continuous hS ⟨η, hη⟩ σ i hz.2.2).trans (heq σ i e z hz.1 hz.2.2)
    · rw [((toPoleForms node hf.continuous hS ⟨η, hη⟩).2.1 σ i e e).2.1 hz,
        (θ.2.1 σ i e e).2.1 hz]

variable [Finite κ] {u : Fin 3 → ℂ} {ξ : atlas ℂ Y → ℂ → ℂ}

/-- **The torus** on the regular differentials is that on the differentials with simple poles. -/
theorem tangentPoleAction_toPoleForms (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hS : S.Finite) (hn : ∀ k, f (node k).1 = f (node k).2) (hξ : IsTorusField node f u ξ)
    (h0 : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∈ S → ξ e z = 0)
    (θ : tangentForms node f) :
    tangentPoleAction hS hf hξ h0 (toPoleForms node hf.continuous hS θ) =
      toPoleForms node hf.continuous hS (tangentFormAction hf hn hξ θ) := by
  refine Subtype.ext (funext₃ fun σ i e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ S)
  · have h1 : (toPoleForms node hf.continuous hS θ).1 σ i e =ᶠ[𝓝 z] θ.1 σ i e := by
      filter_upwards [(e.1.continuousAt_symm hz.1).preimage_mem_nhds
        (hS.isClosed.isOpen_compl.mem_nhds hz.2.2)] with w hw using toPoleForms_apply _ _ _ _ _ hw
    have h2 : e.1.symm z ∉ branches node := by
      rw [branches_eq_empty]
      exact notMem_empty _
    rw [tangentPoleAction_apply hS hf hξ h0 _ i hz, toPoleForms_apply _ hS
      (tangentFormAction hf hn hξ θ) σ i hz.2.2, tangentFormAction_apply hf hn hξ θ i
        ⟨hz.1, hz.2.1, h2⟩, lieDerivative, lieDerivative, h1.deriv_eq, h1.self_of_nhds]
  · rw [((tangentPoleAction hS hf hξ h0 _).2.1 σ i e e).2.1 hz,
      ((toPoleForms node hf.continuous hS _).2.1 σ i e e).2.1 hz]

end GromovWitten.ToricTriangulation

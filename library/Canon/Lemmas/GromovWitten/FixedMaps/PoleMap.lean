/-
Differentials with poles at marks under isomorphisms of curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PoleForms
import Canon.Lemmas.GromovWitten.FixedMaps.PullForm
import Canon.Lemmas.GromovWitten.Hodge.Map

/-!
# Differentials with poles at marks and isomorphisms

An isomorphism of stable curves carries the regular differentials with simple poles at given marks
over to those of the other curve.

## Main definitions

* `RiemannSurface.poleMap`: the isomorphism of the spaces of differentials.

## Main results

* `RiemannSurface.coe_regularMap`: the image of a regular differential is a pull-back.
-/

open Filter Set Topology StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The pull-back of a differential that is set to `0` off a set. -/
theorem pullForm_indicator {i : Y → X} {U : Set X} (θ : atlas ℂ X → ℂ → ℂ) :
    pullForm i (fun e => (e.1.symm ⁻¹' U).indicator (θ e)) =
      fun e => (e.1.symm ⁻¹' (i ⁻¹' U)).indicator (pullForm i θ e) := by
  funext e z
  set x := (i ∘ e.1.symm) z
  have hx : (chartAt ℂ x).symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  by_cases hz : z ∈ e.1.target
  · rw [pullForm_apply, indicator_of_mem hz, tensorAlong]
    by_cases hU : x ∈ U
    · rw [indicator_of_mem (show z ∈ e.1.symm ⁻¹' (i ⁻¹' U) from hU), pullForm_apply,
        indicator_of_mem hz, indicator_of_mem (by rwa [mem_preimage, hx])]
      rfl
    · rw [indicator_of_notMem (show z ∉ e.1.symm ⁻¹' (i ⁻¹' U) from hU),
        indicator_of_notMem (by rwa [mem_preimage, hx]), zero_mul]
  · rw [pullForm_apply, indicator_of_notMem hz, pullForm_apply]
    exact (indicator_apply_eq_zero.2 fun _ => indicator_of_notMem hz _).symm

/-- A coefficient of a differential that is set to `0` off a set. -/
theorem coefficient_indicator {U : Set X} (θ : atlas ℂ X → ℂ → ℂ) {x : X} (hx : x ∈ U)
    (φ : OpenPartialHomeomorph X ℂ) :
    coefficient φ x (fun e => (e.1.symm ⁻¹' U).indicator (θ e)) = coefficient φ x θ := by
  rw [coefficient_apply, coefficient_apply, indicator_of_mem]
  rwa [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

section Curves

variable {g n : ℕ} {C D E : StableNodalCurve g n} {S : Set (Fin n)}

/-- An isomorphism of curves respects the branches of the nodes and the marks. -/
theorem _root_.StableMappingClass.Moduli.IsNodalIso.preimage_poles
    {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e) :
    e.toEquiv ⁻¹' (branches D.node ∪ D.mark '' S)ᶜ = (branches C.node ∪ C.mark '' S)ᶜ := by
  rw [preimage_compl, preimage_union]
  congr 2
  · ext x
    refine ⟨fun h => ?_, he.mem_branches⟩
    simpa [biholSymm] using he.symm.mem_branches h
  · ext x
    simp only [mem_preimage, mem_image, he.2, e.toEquiv.injective.eq_iff]

/-- The pull-back of a differential with poles at marks along an isomorphism of curves. -/
theorem pullForm_mem_poleForms {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {θ : atlas ℂ D.carrier → ℂ → ℂ} (hθ : θ ∈ poleForms D.node (D.mark '' S)) :
    pullForm e.toEquiv θ ∈ poleForms C.node (C.mark '' S) := by
  have hi := (biholHomeomorph e).isOpenEmbedding
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.toEquiv := e.mdifferentiable_toFun
  have := nonempty_carrier C
  have hfin : (branches D.node ∪ D.mark '' S).Finite :=
    ((finite_range _).union (finite_range _)).union ((Set.toFinite S).image _)
  have hr : ∀ {x r}, HasSimpleResidue θ (e.toEquiv x) r → HasSimpleResidue (pullForm e.toEquiv θ)
      x r := fun h => h.pullForm hi hd hθ.1
  refine ⟨he.preimage_poles ▸ pullForm_mem_formsOn hi hd hfin.isClosed.isOpen_compl hθ.1,
    fun k => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := he.exists_equiv
    obtain ⟨r, h1, h2⟩ := hθ.2.1 (σ k)
    rcases hσ k with h | h <;> rw [h] at h1 h2
    · exact ⟨r, hr h1, hr h2⟩
    · exact ⟨-r, hr h2, by rw [neg_neg]; exact hr h1⟩
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨r, h⟩ := hθ.2.2 (D.mark i) ⟨i, hi, rfl⟩
    exact ⟨r, hr (by rwa [← he.2])⟩

/-- The image of a regular differential is its pull-back along the inverse. -/
theorem coe_regularMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : regularOneForms C.node) : (regularMap e he θ : atlas ℂ D.carrier → ℂ → ℂ) =
      pullForm e.toEquiv.symm (θ : atlas ℂ C.carrier → ℂ → ℂ) := by
  funext f w
  change mapForm e D.node θ f w = _
  by_cases hw : w ∈ f.1.target
  · rw [mapForm, pullForm_apply, indicator_of_mem hw]
    have h1 : comapCoordinate e f.1 (e.toEquiv.symm (f.1.symm w)) = w :=
      (congrArg f.1 (e.toEquiv.apply_symm_apply _)).trans (f.1.right_inv hw)
    by_cases hb : f.1.symm w ∈ branches D.node
    · rw [indicator_of_notMem fun h => h.2 hb]
      set x := (e.toEquiv.symm ∘ f.1.symm) w
      have h2 : x ∈ branches C.node := he.symm.mem_branches hb
      have h3 : (θ : atlas ℂ C.carrier → ℂ → ℂ) ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
          (chartAt ℂ x x) = 0 := (θ.2.1 _ ⟨_, chart_mem_atlas ℂ x⟩).2.1 fun h => h.2 (by
        rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
      exact ((congrArg (· * _) h3).trans (zero_mul _)).symm
    · rw [indicator_of_mem (show w ∈ f.1.target ∩ f.1.symm ⁻¹' (branches D.node)ᶜ from ⟨hw, hb⟩),
        coefficient_apply, h1, tensorAlong, zpow_one]
      rfl
  · rw [mapForm, pullForm_apply, indicator_of_notMem hw, indicator_of_notMem fun h => hw h.1]

/-- There and back. -/
private theorem pullForm_symm_pullForm {e : Biholomorph C.carrier D.carrier}
    {θ : atlas ℂ D.carrier → ℂ → ℂ} {U : Set D.carrier} (hθ : θ ∈ formsOn U) :
    pullForm e.toEquiv.symm (pullForm e.toEquiv θ) = θ :=
  (pullForm_comp e.mdifferentiable_invFun e.mdifferentiable_toFun hθ).symm.trans
    ((congrArg (pullForm · θ) e.toEquiv.self_comp_symm).trans (pullForm_id hθ))

variable (S) in
/-- The isomorphism of the differentials with poles at marks given by an isomorphism of curves. -/
def poleMap (e : Biholomorph C.carrier D.carrier) (he : IsNodalIso C D e) :
    poleForms C.node (C.mark '' S) ≃ₗ[ℂ] poleForms D.node (D.mark '' S) :=
  .ofLinearMap ((pullForm e.toEquiv.symm).restrict fun _ => pullForm_mem_poleForms he.symm)
    ((pullForm e.toEquiv).restrict fun _ => pullForm_mem_poleForms he)
    (LinearMap.ext fun θ => Subtype.ext (pullForm_symm_pullForm θ.2.1))
    (LinearMap.ext fun θ => Subtype.ext (pullForm_symm_pullForm (e := biholSymm e) θ.2.1))

theorem coe_poleMap {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    (θ : poleForms C.node (C.mark '' S)) : (poleMap S e he θ : atlas ℂ D.carrier → ℂ → ℂ) =
      pullForm e.toEquiv.symm (θ : atlas ℂ C.carrier → ℂ → ℂ) :=
  rfl

/-- A composite of isomorphisms carries the differentials over as the isomorphisms do. -/
theorem poleMap_trans {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {e' : Biholomorph D.carrier E.carrier} (he' : IsNodalIso D E e')
    (θ : poleForms C.node (C.mark '' S)) :
    poleMap S (biholTrans e e') (he.trans he') θ = poleMap S e' he' (poleMap S e he θ) :=
  Subtype.ext (pullForm_comp e'.mdifferentiable_invFun e.mdifferentiable_invFun θ.2.1)

end Curves

end RiemannSurface

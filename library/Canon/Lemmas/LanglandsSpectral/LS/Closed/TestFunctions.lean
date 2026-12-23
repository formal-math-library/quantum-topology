import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual

/-!
# Functions on the singularities from deformations over a ring

Let `x` be a smooth point of a prestack, `π` a map of its `H₀` to a ring `T` that extends to the
singularity ring, and `σ` the point over `T`.  A deformation of `σ` over `T ⊕ T[1]` is the test
of a combination of classes of degree two, so it gives an element of `T`.  At a point of `T` with
values in a field this element is the pairing of the restricted deformation with each section
whose pairings with the classes are the values there.

## Main results

* `LanglandsSpectral.exists_testFunction`: the element of `T`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  [IsNoetherianRing (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)] {n : ℕ}
  {c : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y).app _ x)).1}
  (hc : Function.Surjective (Presentation.classMap c)) (hexact : Amplitude.IsExactAfterTensor G)
  (hfin : Amplitude.IsFiniteDegreeOne G)

-- Unifying the maps into split extensions over a general ring is slow.
set_option maxHeartbeats 800000 in
include hc hexact hfin in
/-- **A deformation over `T ⊕ T[1]` gives an element of `T`**: at a point of `T` with values in
`K` it is the pairing of the restricted deformation with every section whose pairings with the
classes of degree two are their values at that point. -/
theorem exists_testFunction (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hx : IsSmoothPoint Y x.1.1) {T : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌}
    {h : hoObj x.1.1 ⟶ hoObj σ}
    {π : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] T}
    (hh : dgPoints.IsEvaluationAlong h π)
    (φ : SingularityRing (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+* T)
    (d : ShiftDeformation T (Fin 1 → T) σ) :
    ∃ g : T, ∀ {K : CommAlgCat.{u} k} (γ : T →ₐ[k] K) {σ' : Y.points _⦋0⦌}
      (m : hoObj σ ⟶ hoObj σ'),
      dgPoints.IsEvaluationAlong (h ≫ m) (γ.comp π) →
      ∀ {S : Type u} [AddCommGroup S] [Module K S]
      {β : ∀ j : ℕ, ShiftDeformation K (Fin j → K) σ' → S →ₗ[K] (Fin j → K)},
      IsDeformationPairing β → ∀ (d' : ShiftDeformation K (Fin 1 → K) σ'),
      d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ m)
        (resolutionProj _ ≫ shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) →
      ∀ s : S, (∀ f (d₁ : ShiftDeformation K (Fin 1 → K) σ'),
        d₁.IsPushforward (h ≫ m)
          (G.shiftMap (γ.comp π) (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
            β 1 d₁ s 0 = γ (φ (SymmetricAlgebra.ι _ _ (homClass f)))) →
      β 1 d' s 0 = γ g := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨F, hF⟩ := exists_isPushforward_of_isSmoothPoint hT hx h d
  have hFπ : shiftBase F = π := eq_of_isEvaluationAlong hF.isEvaluationAlong hh
  have hfst := fst_eq_pointEval G π hFπ
  obtain ⟨l, f, v, h₁, hh₁, he⟩ := exists_combinedValue_add_null G π hc hexact hfin
    (isDerivationInto_sndPart G π hfst) fun a => sndPart_d F a
  obtain ⟨H, hH₀, hH₁⟩ := exists_pathHom_of_null G π (fst_shiftMap G π f v) hfst hh₁
    fun a => by rw [sndPart_shiftMap, he]
  refine ⟨∑ r, φ (SymmetricAlgebra.ι _ _ (homClass (f r))) * v r 0,
    fun {K} γ {σ'} m hm {S} _ _ {β} hβ d' hd' s hs => ?_⟩
  let ψ := shiftNat (k := k) γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1
  have hvψ := shiftMap_shiftNat G π γ (coordinatewiseMap γ)
    (coordinatewiseMap_smul γ) f v
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hm f fun r => coordinatewiseMap γ (v r)
  have hD' : D.IsPushforward (h ≫ m) (G.shiftMap π f v ≫ ψ) := hvψ.symm ▸ hD
  have hrel : D.Rel d' := rel_of_path hD' (isPushforward_trans hF m hd')
    (H ≫ PathForms.map ψ)
    (by rw [← hH₀]; exact hom_ext_apply fun a => PathForms.eval_map _ _ _)
    (by rw [← hH₁]; exact hom_ext_apply fun a => PathForms.eval_map _ _ _)
  obtain ⟨val, hval⟩ := hβ.exists_val G hm
  rw [← hβ.apply_eq_of_rel hrel, hβ.apply_shiftMap G hm hval f _ hD s, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨d₁, hd₁⟩ := exists_isPushforward_shiftMap G hm (fun _ : Fin 1 => f r)
    (fun _ => (1 : Fin 1 → K))
  have e₁ := (hval (f r) d₁ hd₁ s).symm.trans (hs (f r) d₁ hd₁)
  exact (congrArg (· * γ (v r 0)) e₁).trans (map_mul γ _ _).symm

end LanglandsSpectral

end

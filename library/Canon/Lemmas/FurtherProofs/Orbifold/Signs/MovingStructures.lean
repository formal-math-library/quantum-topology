/-
Complex signs of operators if the complex structures move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses

/-!
# Complex signs for moving complex structures

The sign of an invertible operator which is complex linear up to limits of operators of finite rank
does not jump if the operator and the complex structures move with a parameter.

## Main results

* `FurtherProofs.InstantonKnot.IsMoving.orientsMoving_complexSigns_of_continuous`: **the complex
  signs orient** classes of operators which move with the complex structures.
* `FurtherProofs.InstantonKnot.IsOperatorClass.isMultiple_complexSigns_of_continuous`: the signs
  of operators which do not move.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A complex linear map from the complex structure `J` to `K`. -/
private def change (J K : E →L[ℝ] E) : E →L[ℝ] E := (2⁻¹ : ℝ) • (.id ℝ E - K ∘L J)

private theorem change_comp {J K : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E) (hK : K ∘L K = -.id ℝ E) :
    change J K ∘L J = K ∘L change J K := by
  ext u
  have h1 := DFunLike.congr_fun hJ u
  have h2 := DFunLike.congr_fun hK (J u)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply] at h1 h2
  simp [change, h1, h2, add_comm]

variable {Z : Type*} [TopologicalSpace Z]

private theorem continuous_change {J K : Z → E →L[ℝ] E} (hJ : Continuous J) (hK : Continuous K) :
    Continuous fun z => change (J z) (K z) := by
  unfold change
  fun_prop

private theorem change_self {J : E →L[ℝ] E} (hJ : J ∘L J = -.id ℝ E) :
    change J J = .id ℝ E := by
  rw [change, hJ, sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

private theorem eventually_isInvertible_change [CompleteSpace E] {J K : Z → E →L[ℝ] E}
    (hJ : Continuous J) (hK : Continuous K) {z : Z} (h : K z = J z)
    (h' : J z ∘L J z = -.id ℝ E) : ∀ᶠ z' in 𝓝 z, (change (J z') (K z')).IsInvertible := by
  have h1 : (change (J z) (K z)).IsInvertible := by
    rw [h, change_self h']
    exact ⟨.refl ℝ E, rfl⟩
  exact (continuous_change hJ hK).continuousAt.eventually h1.eventually_nhds

variable [CompleteSpace E] [CompleteSpace F] {J : Z → E →L[ℝ] E} {J' : Z → F →L[ℝ] F}
  (hJ : ∀ z, J z ∘L J z = -.id ℝ E) (hJ' : ∀ z, J' z ∘L J' z = -.id ℝ F) (hc : Continuous J)
  (hc' : Continuous J')
include hJ hJ' hc hc'

/-- The sign does not jump. -/
private theorem eventually_complexSign_eq_of_continuous {S : Z → E →L[ℝ] F} (hS : Continuous S)
    {z : Z} (hi : (S z).IsInvertible) (h : IsAlmostComplex (J z) (J' z) (S z)) :
    ∀ᶠ z' in 𝓝 z, IsAlmostComplex (J z') (J' z') (S z') →
      complexSign (J z') (J' z') (S z') = complexSign (J z) (J' z) (S z) := by
  have h1 : Continuous fun z' => change (J' z') (J' z) ∘L S z' ∘L change (J z) (J z') :=
    (continuous_change hc' continuous_const).clm_comp
      (hS.clm_comp (continuous_change continuous_const hc))
  have h2 := h1.tendsto z
  rw [change_self (hJ z), change_self (hJ' z), ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp] at h2
  filter_upwards [eventually_isInvertible_change continuous_const hc rfl (hJ z),
    eventually_isInvertible_change hc' continuous_const rfl (hJ' z),
    hS.continuousAt.eventually hi.eventually_nhds,
    h2.eventually (eventually_complexSign_eq (hJ z) (hJ' z) hi h)] with z' i1 i2 i3 h4 h5
  have h6 := change_comp (hJ z) (hJ z')
  have h7 := change_comp (hJ' z') (hJ' z)
  exact (complexSign_comp (hJ z') (hJ' z') ⟨i2, h7⟩ ⟨i1, h6⟩ i3 h5).symm.trans
    (h4 ((h5.comp_right h6).comp_left h7))

/-- **The complex signs orient** classes of operators which move with the complex structures. -/
theorem IsMoving.orientsMoving_complexSigns_of_continuous {D : Z → E →L[ℝ] F}
    {𝒟 : Z → Set (E →L[ℝ] F)} (h𝒟 : IsMoving D 𝒟)
    (h : ∀ z, ∀ T ∈ 𝒟 z, IsAlmostComplex (J z) (J' z) T) :
    OrientsMoving D 𝒟 fun z => complexSigns (J z) (J' z) := by
  refine ⟨h𝒟, fun z => (h𝒟.isOperatorClass z).orients_complexSigns (hJ z) (hJ' z) (h z),
    fun {z p q S} hS i => ?_⟩
  have h1 := continuous_moved h𝒟.continuous z S
  have h2 := eventually_complexSign_eq_of_continuous
    (fun z => prodMap_comp_self (hJ z) Tail.I_comp_I)
    (fun z => prodMap_comp_self (hJ' z) Tail.I_comp_I)
    (hc.prod_mapL ℝ continuous_const) (hc'.prod_mapL ℝ continuous_const)
    (continuous_padded.comp h1) (z := z)
  rw [Function.comp_apply, moved_self] at h2
  filter_upwards [h1.continuousAt.eventually ((moved_self D z S).symm ▸ i.eventually_nhds),
    h2 (isInvertible_padded i) (isAlmostComplex_padded (hJ z) (hJ' z) i (h z _ hS))] with z' i' h3
  exact h3 (isAlmostComplex_padded (hJ z') (hJ' z') i' (h z' _ (h𝒟.corner_moved_mem hS z')))

/-- **The complex signs of operators** are the same for all complex structures of a family. -/
theorem IsOperatorClass.isMultiple_complexSigns_of_continuous [PreconnectedSpace Z]
    {𝒟 : Set (E →L[ℝ] F)} (h𝒟 : IsOperatorClass 𝒟)
    (h : ∀ z, ∀ T ∈ 𝒟, IsAlmostComplex (J z) (J' z) T) (z z' : Z) :
    IsMultiple 1 𝒟 (complexSigns (J z) (J' z)) (complexSigns (J z') (J' z')) := by
  have h1 : IsMoving (fun _ : Z => (0 : E →L[ℝ] F)) fun _ => 𝒟 :=
    ⟨continuous_const, fun _ => h𝒟, fun hT _ => by simpa using hT⟩
  have h2 := h1.orientsMoving_complexSigns_of_continuous hJ hJ' hc hc' h
  exact fun p q S hS i => (h2.eq_of_continuous continuous_const (fun _ => hS) (fun _ => i) z'
    z).trans (one_mul _).symm

end FurtherProofs.InstantonKnot

/-
The rotations between the frame of a four-manifold and that of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndFunction

/-!
# The rotation of the frame on a product end

On a product end the frame of the manifold turns against that of the product.  The rotations do not
depend on the time and are invariant under the group of a twist.  They act by isometries on the
forms and on the values of the deformation operator.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.isTurnField`: the action on forms.
* `FurtherProofs.PropertyP.IsProductEnd.isTurnField_value`: the action on the values.
-/

open scoped Manifold ContDiff Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The adjoint of a matrix acting on forms. -/
theorem adjoint_formTurn (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ContinuousLinearMap.adjoint (formTurn A) = formTurn Aᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun a b => ?_).symm
  simp only [PiLp.inner_apply, formTurn_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Matrices acting on forms commute with maps of the values. -/
theorem formTurn_mapForm (A : Matrix (Fin 4) (Fin 4) ℝ) (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : FormSpace) :
    formTurn A (mapForm T a) = mapForm T (formTurn A a) := by
  ext i : 1
  simp only [formTurn_apply, mapForm_apply, map_sum, map_smul]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- Smooth matrices give smooth maps of forms. -/
theorem contMDiff_formTurn (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k) :
    ContMDiff J 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ fun y => formTurn (A y) := by
  let L : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] FormSpace →L[ℝ] FormSpace :=
    { toFun := fun B => formTurn (Matrix.of B)
      map_add' := fun B C => by
        ext a i : 2
        simp [formTurn_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B => by
        ext a i : 2
        simp [formTurn_apply, mul_smul, Finset.smul_sum] }
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Fin 4 → Fin 4 → ℝ)
    (F := FormSpace →L[ℝ] FormSpace) (n := ∞) L.toContinuousLinearMap
  exact hL.comp_contMDiff (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun k => hA i k)

/-- Invariant rotations as a field of isometries. -/
private theorem isTurnField_formTurn (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hn : ∀ y a, ‖formTurn (A y) a‖ = ‖a‖) (hG : ∀ (g : G) y, A (g • y) = A y) :
    IsTurnField J (fun y => formTurn (A y)ᵀ) (twistForm q) imaginaryForms ∧
      (∀ y a, formTurn (A y) (formTurn (A y)ᵀ a) = a) ∧
        ∀ y a, formTurn (A y)ᵀ (formTurn (A y) a) = a := by
  have h0 : ∀ y a, formTurn (A y)ᵀ (formTurn (A y) a) = a := fun y a => by
    have h1 := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (formTurn (A y))).1 (hn y)
    rw [adjoint_formTurn] at h1
    exact DFunLike.congr_fun h1 a
  have h2 : ∀ y a, formTurn (A y) (formTurn (A y)ᵀ a) = a := fun y a => by
    have h2 : Function.Injective (formTurn (A y)).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun w hw => by
        rw [← norm_eq_zero, ← hn y]
        exact norm_eq_zero.2 hw
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 h2 a
    exact congrArg (formTurn (A y)) (h0 y w)
  refine ⟨⟨contMDiff_formTurn fun i k => hA k i, fun y a => by rw [← hn y, h2], ⟨fun y a ha i => ?_,
    fun g y a => ?_⟩⟩, h2, h0⟩
  · rw [formTurn_apply]
    simp [Fin.sum_univ_four, mem_imaginaryForms.1 ha]
  · rw [hG]
    exact formTurn_mapForm _ _ _

/-- The rotation of the values is smooth. -/
theorem contMDiff_valueTurn (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k) (i k : Fin 4) :
    ContMDiff J 𝓘(ℝ) ∞ fun y => valueTurn (A y) i k := by
  have h1 : ∀ i k a b, ContMDiff J 𝓘(ℝ) ∞ fun y => minor (A y i) (A y k) a b := fun i k a b =>
    ((hA i a).mul (hA k b)).sub ((hA i b).mul (hA k a))
  refine Fin.cases contMDiff_const (fun i => ?_) i
  refine Fin.cases contMDiff_const (fun k => ?_) k
  exact (h1 _ _ _ _).add (h1 _ _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
  (ht' : IsTwist f q)
include h he ht ht'

/-- The rotation of forms. -/
theorem isTurnField : IsTurnField J (fun y => formTurn (R y)ᵀ) (twistForm q) imaginaryForms ∧
    (∀ y a, formTurn (R y) (formTurn (R y)ᵀ a) = a) ∧
      ∀ y a, formTurn (R y)ᵀ (formTurn (R y) a) = a :=
  isTurnField_formTurn h.contMDiff_turn
    (fun y => norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1)
    (h.turn_smul he ht ht')

/-- The rotation of the values of the deformation operator. -/
theorem isTurnField_value :
    IsTurnField J (fun y => formTurn (valueTurn (R y))ᵀ) (twistForm q) imaginaryForms ∧
      (∀ y a, formTurn (valueTurn (R y)) (formTurn (valueTurn (R y))ᵀ a) = a) ∧
        ∀ y a, formTurn (valueTurn (R y))ᵀ (formTurn (valueTurn (R y)) a) = a :=
  isTurnField_formTurn (contMDiff_valueTurn h.contMDiff_turn)
    (fun y => norm_formTurn_valueTurn (h.turn_mem y)) fun g y => by rw [h.turn_smul he ht ht']

end IsProductEnd

end FurtherProofs.PropertyP

/-
The deformation operator in a frame which is turned on an open set.
-/
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TurnedAdjoint
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator

/-!
# The deformation operator in a frame which is turned on an open set

Two frames of a manifold may differ by rotations on an open set alone.  On this set the deformation
operators are still the same.

## Main results

* `FurtherProofs.PropertyP.deformationAt_comp`: identifications of framed manifolds.
* `FurtherProofs.PropertyP.deformationAt_formIn_of_mem`: frames which are turned on an open set.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {hf : IsLocalFrameOn I E ∞ f univ} {A : Fin 4 → M → ℍ[ℝ]} {u : M → FormSpace} {x : M}

/-- The deformation operators agree under an identification. -/
theorem deformationAt_comp {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {e' : Fin 4 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
    {j : OpenPartialHomeomorph N M} (hj : IsFrameIdentification e' e j) {y : N} (hy : y ∈ j.source)
    (hu : MDifferentiableAt I 𝓘(ℝ, FormSpace) u (j y)) :
    deformationAt he' (fun i z => A i (j z)) (u ∘ j) y = deformationAt he A u (j y) := by
  simp only [deformationAt, hj.frameDeriv_comp hy _ hu,
    deformationPotential_comp (he := he) (he' := he') (A := A) (B := fun i z => A i (j z)) hj hy
      fun _ => rfl,
    Function.comp_apply]

/-- **The deformation operator in a frame which is turned** on an open set. -/
theorem deformationAt_formIn_of_mem {O : Set M} (hO : IsOpen O)
    (hR : ∀ x ∈ O, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hx : x ∈ O)
    (hu : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ u x) :
    deformationAt hf (formIn he f A) (fun y => formTurn (frameMatrix he f y) (u y)) x =
      formTurn (valueTurn (frameMatrix he f x)) (deformationAt he A u x) := by
  have := FiniteDimensional.complete ℝ E
  let U : Opens M := ⟨O, hO⟩
  let y : U := ⟨x, hx⟩
  have : Nonempty U := ⟨y⟩
  have hop : ∀ {g : Fin 4 → (x : M) → TangentSpace I x}, IsLocalFrameOn I E ∞ g univ →
      IsLocalFrameOn (V := fun x : U => TangentSpace I x) I E ∞ (fun i (x : U) => (g i x : E))
        univ := fun hg => by
    have h := isLocalFrameOn_opens (S := U) hg (a := fun _ _ => 1) (fun _ => contMDiff_const)
      fun _ _ => one_ne_zero
    simpa only [one_smul] using h
  obtain ⟨j, hj, hjs, -, hje⟩ := exists_identification_opens (S := U) (e := e)
    (e' := fun i (x : U) => (e i x : E)) hO subset_rfl fun _ _ _ => rfl
  obtain ⟨k, hk, hks, -, hkf⟩ := exists_identification_opens (S := U) (e := f)
    (e' := fun i (x : U) => (f i x : E)) hO subset_rfl fun _ _ _ => rfl
  have hm : ∀ z : U, frameMatrix (hop he) (fun i (x : U) => (f i x : E)) z =
      frameMatrix he f (z : M) := fun z =>
    frameMatrix_eq _ fun i => (sum_frameMatrix_smul he f i z).symm
  have hu' : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ (fun z : U => u (z : M)) y :=
    ContMDiffAt.comp (I' := I) y hu contMDiff_subtype_val.contMDiffAt
  have h1 := deformationAt_formIn (he := hop he) (hf := hop hf) (A := fun i z => A i (z : M))
    (x := y) (fun z => hm z ▸ hR _ z.2) hu'
  have hy : y ∈ j.source := hjs ▸ hx
  have hy' : y ∈ k.source := hks ▸ hx
  have h2 := deformationAt_comp (he := he) (he' := hop he) (A := A) (u := u) hje hy
    (by rw [hj]; exact hu.mdifferentiableAt (by simp))
  have h3 := deformationAt_comp (he := hf) (he' := hop hf) (A := formIn he f A)
    (u := fun y => formTurn (frameMatrix he f y) (u y)) hkf hy' (by
      rw [hk]
      exact (contMDiffAt_turned (fun i k => contMDiff_frameMatrix he hf i k x)
        hu).mdifferentiableAt (by simp))
  rw [hj] at h2
  rw [hk] at h3
  refine h3.symm.trans ((Eq.trans ?_ h1).trans ?_)
  · have h4 : formIn (hop he) (fun i (x : U) => (f i x : E)) (fun i z => A i (z : M)) =
        fun i (z : U) => formIn he f A i (z : M) := funext fun i => funext fun z => by
      simp only [formIn, hm]
    have h5 : (fun z : U => formTurn (frameMatrix (hop he) (fun i (x : U) => (f i x : E)) z)
        (u (z : M))) = fun z : U => formTurn (frameMatrix he f (z : M)) (u (z : M)) :=
      funext fun z => by rw [hm]
    rw [h4, h5]
    rfl
  · rw [hm]
    exact congrArg _ h2

end FurtherProofs.PropertyP

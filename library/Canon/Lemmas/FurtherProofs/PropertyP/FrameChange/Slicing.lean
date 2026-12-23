/-
Perturbations along slices for two frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.EqualFrames
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckImage

/-!
# Slicings for two frames

## Main result

* `FurtherProofs.PropertyP.IsSameTerm.exists_isSlicedBy`: if two frames are equal on the necks,
  then a perturbation along the slices for one of them is such a perturbation for the other.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {P' : Perturbation (I := I) f q} {τ τ' : M → ℝ} {r r' : ℝ} {S : Slicing G he τ r}

/-- **Perturbations along slices** for another frame which is the same on the necks, and for another
time. -/
theorem IsSameTerm.exists_isSlicedBy (h : IsSameTerm he P P') (hsupp : P'.support = P.support)
    (hf : IsLocalFrameOn I E ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hS : ∀ k, ∀ x ∈ S.neck k, ∀ i, e i x = f i x) (hτ : ∀ x, r' < τ' x → r < τ x)
    (hP : P.IsSlicedBy S) : ∃ S' : Slicing G hf τ' r', P'.IsSlicedBy S' := by
  let S' : Slicing G hf τ' r' :=
    { S with
      isNeckSystem := { S.isNeckSystem with
        isNeck := fun k => by
          have h1 := S.isNeckSystem.isNeck k
          simpa using h1.image (he := hf) (isFrameIdentification_ofSet h1.isOpen (hS k)) subset_rfl
            (.inl rfl) (u := S.time k) (c := 0) (by simp) (by simp) }
      mem_free := fun x hx => S.mem_free x (hτ x hx)
      notMem_neck := fun k x hx => S.notMem_neck k x (hτ x hx) }
  refine ⟨S', ⟨⟨fun {A a} hA ha h0 => ?_, fun {A a φ} hA ha hφ => ?_⟩,
    fun x hx => not_lt.1 fun h1 => (hP.2 x (hsupp ▸ hx)).not_gt (hτ x h1)⟩⟩
  · have hA' := hA.formIn ht' ht hf he
    have ha' := ha.formIn ht' ht hf he
    rw [← formIn_formIn he hf A, ← formIn_formIn he hf a, h.deriv_eq hA' ha']
    exact hP.1.deriv_eq_zero hA' ha' fun i x hx =>
      Finset.sum_eq_zero fun j _ => by rw [h0 j x hx, smul_zero]
  · have hA' := hA.formIn ht' ht hf he
    have ha' := ha.formIn ht' ht hf he
    have h1 : formIn he f (fun i x => φ x • formIn hf e a i x) = fun i x => φ x • a i x := by
      rw [← formIn_formIn he hf fun i x => φ x • a i x]
      congr 1
      funext i x
      simp only [formIn, Finset.smul_sum, smul_comm (φ x)]
    rw [← h1, ← formIn_formIn he hf A, h.deriv_eq hA' (ha'.fun_smul hφ.contMDiff hφ.smul),
      hP.1.deriv_smul hA' ha' hφ, ← h.deriv_eq hA' ha', formIn_formIn he hf a]

end FurtherProofs.PropertyP

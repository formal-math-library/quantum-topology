/-
The values of the cylinder over slices and of its join.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Cuts
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The values of the join

The cylinder over slices and its join are cut along the boundaries of the tubes.  The part outside
the tubes is the same bordism, so the values differ only in those of the parts in the tubes.

## Main result

* `FurtherProofs.InstantonKnot.SliceCrossing.TubeCut.exists_value_eq`: the values.
-/

open scoped Manifold ContDiff
open Set Manifold Function Module

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open InstantonKnot.Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}
  {J : C.Join}

/-- **The values of the join and of the cylinder**, with the same part outside the tubes. -/
theorem TubeCut.exists_value_eq (t : TubeCut J) (F : Values) [Fintype ι] {X₀ X : Bordism N N}
    {a₀ S₀ a S} (h₀ : X₀.IsLined t.frame (fun p => C.line p.2) univ C.early C.late a₀ S₀)
    (h : X.IsLined J.frame J.line univ (fun i p => J.left (C.early i p))
      (fun i p => J.left (C.late i p)) a S) :
    ∃ (R : Bordism (Sum.elim N fun _ : Bool => C.product) N)
      (L₀ L : Bordism noSlice fun _ : Bool => C.product) (a₁ : _) (a₂ : _) (S₁ : _) (S₂ : _)
      (σ₀ σ : (ι → ZMod 2) → (ι → ZMod 2) → (Bool → ZMod 2) → ℂ),
      R.IsLined t.frame (fun p => C.line p.2) t.outer
        (Sum.rec C.early fun k => earlyEnd (t.neck k)) C.late a₁ S₁ ∧
      L.IsLined J.frame J.line
        (J.right '' {p | Real.exp (-(4 * Real.pi)) < ‖p.2‖ ∧ ‖p.2‖ < Real.exp (4 * Real.pi)})
        (fun k => k.elim) (fun k => lateEnd ((t.neck k).trans J.left)) a₂ S₂ ∧
      (∀ p q d, σ₀ p q d ≠ 0 ∧ σ p q d ≠ 0) ∧
      ∀ {β : Type} [Fintype β] (b : Basis β ℂ C.product.homology) (d : β → ZMod 2),
        (∀ i, b i ∈ C.product.part (d i)) →
        (∀ i, ∀ v ∈ C.product.part (d i + 1), b.coord i v = 0) →
        ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
          F.value X₀ x ξ = ∑ i : Bool → β, σ₀ p q (fun k => d (i k)) *
            F.value L₀ (fun k => k.elim) (fun k => b.coord (i k)) *
            F.value R (Sum.rec x fun k => b (i k)) ξ ∧
          F.value X x ξ = ∑ i : Bool → β, σ p q (fun k => d (i k)) *
            F.value L (fun k => k.elim) (fun k => b.coord (i k)) *
            F.value R (Sum.rec x fun k => b (i k)) ξ := by
  refine by_contra fun hn => ?_
  have h1 : (fun i => ⇑(t.incoming (.inr i))) = C.early :=
    funext fun i => funext (t.incoming_apply i)
  have h2 : (fun i => ⇑(t.outgoing (.inr i))) = C.late :=
    funext fun i => funext (t.outgoing_apply i)
  have h1' : (fun i => ⇑(t.incoming' (.inr i))) = fun i p => J.left (C.early i p) :=
    funext fun i => funext (t.incoming_apply' i)
  have h2' : (fun i => ⇑(t.outgoing' (.inr i))) = fun i p => J.left (C.late i p) :=
    funext fun i => funext (t.outgoing_apply' i)
  obtain ⟨-, ⟨L₀, a₀', S₀', hL₀⟩, ⟨R, a₁, S₁, hR⟩, hval⟩ := t.isLineCut.exists_value_cap F
  obtain ⟨-, ⟨L, a₂, S₂, hL⟩, -, hval'⟩ := t.isLineCut_join.exists_value_cap F
  have hR' := hR.trans (t.isOriented.isPositive J.isOriented J.isCylinderJoin.contMDiffOn_left
    J.isCylinderJoin.contMDiffOn_symm_left J.isCylinderJoin.preservesAt_left) t.outer_subset
    fun p hp => J.line_left p (t.outer_subset hp)
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := hval (X := X₀) (by rw [h1, h2]; exact h₀) hL₀ hR
  obtain ⟨σ, hσ, hσ'⟩ := hval' (X := X) (R := R) (a₂ := a₁.trans J.left) (S₂ := S₁)
    (by rw [h1', h2']; exact h) hL ((congrArg₂ (fun e e' => R.IsLined J.frame J.line
      (J.left '' t.outer) e e' (a₁.trans J.left) S₁) (funext (Sum.rec (fun i => funext fun p =>
        (t.incoming_apply' i p).trans (congrArg J.left (t.incoming_apply i p)).symm) fun k => rfl))
          (funext fun i => funext fun p => (t.outgoing_apply' i p).trans
            (congrArg J.left (t.outgoing_apply i p)).symm)).mpr hR')
  refine hn ⟨R, L₀, L, a₁, a₂, S₁, S₂, σ₀, σ, by rw [← h1, ← h2]; exact hR, hL,
    fun p q d => ⟨hσ₀ p q d, hσ p q d⟩, fun {β} _ b d hb hb' x ξ p q hx hξ =>
      ⟨hσ₀' (fun _ => b) (fun _ => d) (fun _ => hb) (fun _ => hb') x ξ p q hx hξ,
        hσ' (fun _ => b) (fun _ => d) (fun _ => hb) (fun _ => hb') x ξ p q hx hξ⟩⟩

end FurtherProofs.InstantonKnot.SliceCrossing

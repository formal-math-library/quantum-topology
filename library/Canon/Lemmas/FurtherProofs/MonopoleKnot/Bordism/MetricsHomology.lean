/-
The maps of monopole Floer homology for two metrics of a bordism.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Metrics

/-!
# Maps for other metrics

A diffeomorphism of bordisms which is the identity far out on the ends carries the classes of spin-c
structures along.  The maps of homology groups stay the same, up to one sign.

## Main result

* `FurtherProofs.MonopoleKnot.Values.exists_classes_equiv`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **The maps for two metrics.** -/
theorem Values.exists_classes_equiv (V : Values) {m n : ℕ} {Y : Fin m → FramedSlice}
    {Y' : Fin n → FramedSlice} {X X' : Bordism Y Y'} {j : OpenPartialHomeomorph X.Space X'.Space}
    (h : X.IsDiffeomorphism X' j) : ∃ ε : ℤˣ, ∀ (N : ∀ i, (Y i).FloerData)
      (N' : ∀ i, (Y' i).FloerData), ∃ e : X'.Classes N N' ≃ X.Classes N N',
        ∀ t, V.onHomology (e t) = (ε : ℤ) • V.onHomology t := by
  obtain ⟨ε, hε⟩ := V.value_isDiffeomorphism h
  refine ⟨ε, fun N N' => ?_⟩
  obtain ⟨F, hF, hF1, hF2⟩ := h.exists_structure N N'
  refine ⟨.ofBijective (Quotient.map F fun S S' => (hF1 S S').2) ⟨?_, ?_⟩, Quotient.ind fun S => ?_⟩
  · exact Quotient.ind₂ fun S S' e => Quotient.sound ((hF1 S S').1 (Quotient.exact e))
  · refine Quotient.ind fun S => ?_
    obtain ⟨S', hS'⟩ := hF2 S
    exact ⟨⟦S'⟧, (Quotient.sound hS').symm⟩
  · obtain ⟨δ, hδ⟩ := V.boundary_comp_value X'
    have h1 : boundary N' ∘ₗ (ε • V.value S) = δ • (ε • V.value S) ∘ₗ boundary N :=
      LinearMap.ext fun a => by
        have h1 : boundary N' (V.value S a) = δ • V.value S (boundary N a) :=
          LinearMap.congr_fun (hδ S) a
        simp [Units.smul_def, h1, smul_comm (δ : ℤ) (ε : ℤ)]
    have h2 := (homologyMap_eq_iff ((V.boundary_comp_value X).imp fun _ h => h (F S))
      ⟨δ, h1⟩).2 (hε _ _ (hF S))
    refine (congrArg LinearMap.toAddMonoidHom h2).trans (AddMonoidHom.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

end FurtherProofs.MonopoleKnot

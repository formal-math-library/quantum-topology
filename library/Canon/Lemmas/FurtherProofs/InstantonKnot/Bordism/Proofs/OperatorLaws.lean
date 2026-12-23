/-
The laws of the operators on the instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OperatorLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# Laws of the operators on the instanton homology

Closed connected oriented three-manifolds have oriented frames.  So the laws of the operators of
surfaces and of a point hold on all of them.

## Main results

* `FurtherProofs.InstantonKnot.operatorLaws`: **the laws on the homology**.
-/

open InstantonWeb InstantonFloer.Admissible

namespace FurtherProofs.InstantonKnot

/-- **The laws of the operators** on the instanton homology. -/
theorem operatorLaws (hs : ∀ N : FloerSlice, ∃ (η : ℤ) (d : OrientationData N.data)
    (τ : N.data.CriticalClass → FrameZeroForm N.data.atlas) (o : N.datum.Signs),
      N.HasOfficialSigns η d o ∧ Official.IsCarried N.orientation d τ ∧ N.IsOfficial o) :
    OperatorLaws := by
  have hF (A : Marked) := SurgeryFrame.nonempty_orientedFrame A.orientation
  refine
    { exists_data := fun A => A.exists_orientationData (hF A)
      commute_mu := fun {A a} d θ θ' hθ hθ' => ?_
      commute_muPoint := fun {A a} d θ hθ => ?_
      isAdditive_mu := fun {A a} d => ?_
      exists_isParity := fun {A} _ d => d.exists_isParity A.isTransverseCurve
      isCompl_parityPart := fun {A} _ d _ hε => d.isCompl_parityPart A.isTransverseCurve hε
      mu_mem_parityPart := fun {A} _ d _ hε _ _ _ _ hx =>
        d.mu_mem_parityPart A.isTransverseCurve hε hx _
      muPoint_mem_parityPart := fun {A} _ d _ hε _ _ hx =>
        d.muPoint_mem_parityPart A.isTransverseCurve hε hx } <;>
    obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  · obtain ⟨η, d', τ, o, h1, h2, h3⟩ := hs (.ofData d hε (hF A))
    exact h1.commute_mu h2 h3 hθ hθ'
  · exact FloerSlice.commute_muPoint hs (.ofData d hε (hF A)) hθ
  · obtain ⟨η, d', τ, o, h1, h2, h3⟩ := hs (.ofData d hε (hF A))
    exact h1.isAdditive_mu h2 h3

end FurtherProofs.InstantonKnot

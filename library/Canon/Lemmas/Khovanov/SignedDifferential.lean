/-
The Khovanov complexes of two sign assignments are isomorphic.
-/
import Canon.Khovanov.AnnularComplex
import Canon.Lemmas.Khovanov.EdgeSigns

/-!
# The Khovanov differential of a sign assignment

## Main results

* `KhovanovB.exists_linearEquiv_signedDifferential`: signs of the generators take the Khovanov
  differential to that of any sign assignment.
-/

open Diagram

namespace KhovanovB

/-- **All sign assignments give the Khovanov complex.**  Signs of the generators are an isomorphism
of the Khovanov complex, with the signs `edgeSign`, with the complex of a sign assignment. -/
theorem exists_linearEquiv_signedDifferential (R : Type*) [CommRing R] (D : PD)
    {σ : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) :
    ∃ e : (EnhancedState D → R) ≃ₗ[R] (EnhancedState D → R),
      (∀ x, e (Pi.single x 1) = Pi.single x 1 ∨ e (Pi.single x 1) = -Pi.single x 1) ∧
        ∀ f, signedDifferential R D σ (e f) = e (differential R D f) := by
  obtain ⟨η, hη, h⟩ := exists_sign_mul_differential R D σ
    (fun s c => by rcases hσ.1 s c with h | h <;> simp [h]) hσ.2
  let u : EnhancedState D → Rˣ := fun x => Units.map (Int.castRingHom R).toMonoidHom
    ⟨η x.state, η x.state, hη _, hη _⟩
  let e : (EnhancedState D → R) ≃ₗ[R] (EnhancedState D → R) :=
    LinearEquiv.piCongrRight fun x => LinearEquiv.smulOfUnit (u x)
  refine ⟨e, fun x => ?_, fun f => funext (h f)⟩
  have h1 : ∀ r : R, (u x : R) = r → e (Pi.single x 1) = r • Pi.single x 1 := fun r hr => by
    ext y
    change (u y : R) * (Pi.single x 1 : EnhancedState D → R) y = r * _
    rcases eq_or_ne y x with rfl | hy
    · rw [hr]
    · simp [hy]
  rcases mul_self_eq_one_iff.1 (hη x.state) with h2 | h2
  · exact .inl ((h1 1 (by simp [u, h2])).trans (one_smul R _))
  · exact .inr ((h1 (-1) (by simp [u, h2])).trans (neg_one_smul R _))

end KhovanovB

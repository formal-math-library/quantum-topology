/-
The matrix of a bordism is a chain map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.DifferentialSquare
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.ChainMap

/-!
# The matrix of a bordism is a chain map

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.differentialRight_eq`: **the matrix of a bordism**
  commutes with the differentials.
-/

open Function Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ}
  {r' : κ → ℕ}

/-- **The matrix of a bordism commutes with the differentials** of the ends. -/
theorem IsMatrix.differentialRight_eq (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
    (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))
    {c : Entries N N'} (hc : IsMatrix o₀ X r r' c) :
    c.differentialRight r = c.differentialLeft r' := by
  obtain ⟨a, -, c₀, hc, rfl⟩ := hc
  obtain ⟨m, h⟩ := hc.exists_model
  obtain ⟨R, hR⟩ := h.exists_eq (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := m.ends.exists_isLate (R := max R 1) (by positivity)
  obtain ⟨σ⟩ := hσ m Q
  obtain ⟨P, hP, e, he⟩ := hR _ (le_max_left R 1) hQR hQl hQ' σ
  have h1 := (m.comparisonLaws ho₀ hQ σ).differentialRight_eq hc.1 hc.2.1
    (fun N => (ho₀ N).differential_mul_self) FloerSlice.parity_of_differential_ne_zero hP
  have h2 : a • c₀ = fun x y => a * (e : ℤ) * (σ.number hP.toIsOver univ (limits x y) : ℂ) :=
    funext₂ fun x y => (congrArg (a * ·) (he x y)).trans (mul_assoc _ _ _).symm
  funext x y
  have h3 := congrFun₂ h1 x y
  simp only [h2, Entries.differentialRight, Entries.differentialLeft, signedSum,
    mul_left_comm _ (a * (e : ℤ)), ← Finset.mul_sum] at h3 ⊢
  rw [h3]

end FurtherProofs.InstantonKnot.Bordism

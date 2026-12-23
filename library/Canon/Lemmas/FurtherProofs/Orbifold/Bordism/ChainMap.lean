/-
The numbers of solutions on a bordism over orbifolds are a chain map.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.DifferentialSquare
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Invariance
import Canon.Lemmas.FurtherProofs.Orbifold.Count.ChainMap

/-!
# The map of a bordism over orbifolds is a chain map

## Main result

* `FurtherProofs.Orbifold.Bordism.IsCount.differentialRight_eq`: **the numbers of solutions on a
  bordism** commute with the differentials.
-/

open Function Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {r : ι → ℕ} {r' : κ → ℕ}

/-- **The numbers of solutions on a bordism commute with the differentials** of the ends. -/
theorem IsCount.differentialRight_eq {c : Entries N N'} (hc : IsCount X r r' c) :
    c.differentialRight r = c.differentialLeft r' := by
  obtain ⟨m, h⟩ := hc.exists_model
  obtain ⟨R, hR⟩ := h.exists_eq (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := m.ends.exists_isLate (R := max R 1) (by positivity)
  obtain ⟨σ⟩ := nonempty_signSystem m.ends Q hc.1 hc.2.1
  obtain ⟨P, hP, e, he⟩ := hR _ (le_max_left R 1) hQR hQl hQ' σ
  have h1 := (m.comparisonLaws hQ σ).differentialRight_eq hc.1 hc.2.1
    FloerSlice.differential_mul_self FloerSlice.degree_of_differential_ne_zero hP
  funext x y
  have h2 := congrFun₂ h1 x y
  simp only [he, Entries.differentialRight, Entries.differentialLeft, signedSum,
    mul_left_comm _ (e : ℤ), ← Finset.mul_sum] at h2 ⊢
  rw [h2]

end FurtherProofs.Orbifold.Bordism

/-
The maps of instanton homology induced by bordisms respect the even and the odd part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.MatrixDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParityPart

/-!
# The degree of an induced map

The map of instanton homology which is induced by a bordism with a section of imaginary units takes
the even and the odd part to parts.  It exchanges them if the index of real one-forms is odd.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsInducedMap.mem_parityPart`: the degree.
-/

open scoped Quaternion
open Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {F : N.homology →ₗ[ℂ] N'.homology}

/-- **The degree of an induced map** for the canonical gradings is the index of real one-forms. -/
theorem IsInducedMap.mem_parityPart (hF : X.IsInducedMap F) {i : ℤ} (hi : X.HasFormIndex i)
    {s : X.Space → ℍ[ℝ]} (hs : X.bundle.IsUnitSection s) {p : ZMod 2} {x : N.homology}
    (hx : x ∈ N.orientation.parityPart p) : F x ∈ N'.orientation.parityPart (p + i) := by
  obtain ⟨o, r, r', c, -, hc, hF⟩ := hF
  obtain ⟨ε, hε⟩ := exists_isCanonicalParity N.orientation
  obtain ⟨ε', hε'⟩ := exists_isCanonicalParity N'.orientation
  rw [parityPart_eq_degreePart hε] at hx
  rw [parityPart_eq_degreePart hε']
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨z', h1, h2⟩ := hF z
  refine ⟨z', (Finsupp.mem_supported ℂ _).2 fun y hy => ?_, h2.symm⟩
  have hy : z'.1 y ≠ 0 := Finsupp.mem_support_iff.1 hy
  rw [h1] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h3 : ε x = p := (Finsupp.mem_supported ℂ _).1 hz
    (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hx))
  have hm : IsMatrix o X r r' c := ⟨1, one_ne_zero, c, hc, (one_smul _ _).symm⟩
  obtain ⟨m, P, R, hP, h4⟩ := hm.exists_model
  have h5 := hi.hasShiftFor hs (ε := Sum.rec (fun _ => ε) fun _ => ε')
    (Sum.rec (fun _ => hε) fun _ => hε')
  have h6 := h4 _ _ (right_ne_zero_of_mul hx) _ fun A C R' hA hb hC hR =>
    h5 m P A C (max R R') hA hb hC (limits (fun _ => x) fun _ => y)
      (fun e A hA t y ht => hP e A hA t y ((le_max_left _ _).trans_lt ht)) fun e =>
        (hR e).imp fun B hB => ⟨hB.1, fun t y ht => hB.2 t y ((le_max_right _ _).trans_lt ht)⟩
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique] at h6
  have h7 : ε x + ε' y + (i + (2 : ℕ)) = 0 :=
    (congrArg (· + ((i : ZMod 2) + (2 : ℕ))) (congrArg₂ (· + ·)
      (congrArg ε (N.classEquiv.apply_symm_apply x))
        (congrArg ε' (N'.classEquiv.apply_symm_apply y)))).symm.trans h6
  show ε' y = p + i
  rw [← h3]
  linear_combination h7 - (ε x + i + 1) * CharTwo.two_eq_zero (R := ZMod 2)

end FurtherProofs.InstantonKnot.Bordism

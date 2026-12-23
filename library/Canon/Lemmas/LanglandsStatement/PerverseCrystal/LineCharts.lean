import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SpaceCharts

/-!
# Charts of the line

A crystal on the line is coconnective for the perverse t-structure exactly when its module on the
line has no homology in degrees at least zero.

## Main results

* `MvPolynomial.exists_sub_C_mem_span`: values of polynomials in one variable.
* `LanglandsStatement.mem_perverseCoconnective_line_iff`: coconnective crystals on the line.
-/

universe u

open Simplicial DerivedGeometry

/-- A polynomial in one variable differs from its value at a point by a multiple of `X - a`. -/
theorem MvPolynomial.exists_sub_C_mem_span {k : Type*} [CommRing k] (a : k)
    (x : MvPolynomial (Fin 1) k) :
    ∃ c, x - C c ∈ Ideal.span {(X 0 - C a : MvPolynomial (Fin 1) k)} := by
  induction x using induction_on with
  | C c => exact ⟨c, by simp⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by simpa [add_sub_add_comm] using add_mem hc hd⟩
  | mul_X x i hx =>
    obtain ⟨c, hc⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨c * a, ?_⟩
    have h := add_mem (Ideal.mul_mem_right (X 0) _ hc)
      (Ideal.mul_mem_left _ (C c) (Ideal.mem_span_singleton_self (X 0 - C a)))
    convert h using 1
    rw [map_mul]
    ring

/-- **A crystal on the line is coconnective exactly when its module on the line has no homology in
degrees at least zero.** -/
theorem LanglandsStatement.mem_perverseCoconnective_line_iff {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {F : (Prestack.QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌} :
    F ∈ perverseCoconnective (affineSpacePrestack k 1) ↔
      ∀ m ≥ 0, ValueVanishes (affineSpacePrestack k 1) F (affineSpaceChart k 1) m :=
  mem_perverseCoconnective_affineSpace_iff.trans
    (forall_congr' fun _ => imp_congr_left (by omega))

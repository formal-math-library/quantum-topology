import Canon.Lemmas.FockGoncharov.PositiveProduct

/-!
# The real points of the projective linear group

`FockGoncharov.RealPGL m` is the group of invertible real matrices modulo scalars.  Here it is
identified with the group of real points of `PGL_m`, the points of `PGL_m(ℂ)` that complex
conjugation fixes.

## Main results

* `FockGoncharov.existsUnique_complexify_eq_iff`
-/

open Matrix ProjGenLinGroup
open scoped MatrixGroups ComplexConjugate

namespace FockGoncharov

/-- **The real points of `PGL_m`.**  Complex conjugation fixes a point of `PGL_m(ℂ)` if and only if
the point comes from `PGL_m(ℝ)`, and then it comes from one element only. -/
theorem existsUnique_complexify_eq_iff {m : ℕ} {P : PGL(m, ℂ)} :
    (∃! Q : RealPGL m, complexify Q = P) ↔ ProjGenLinGroup.map (starRingEnd ℂ) P = P := by
  constructor
  · rintro ⟨Q, rfl, -⟩
    induction Q using QuotientGroup.induction_on with
    | H A => exact congrArg mk (Units.ext (Matrix.ext fun i j => Complex.conj_ofReal _))
  · intro h
    suffices ∃ Q : RealPGL m, complexify Q = P from
      this.imp fun Q hQ => ⟨hQ, fun R hR => complexify_injective (hR.trans hQ.symm)⟩
    induction P using ProjGenLinGroup.induction_on with
    | mk A =>
      obtain ⟨u, hu⟩ := mk_eq_mk_iff.1 h
      have hA (i j : Fin m) : conj (A i j) * u = A i j := by
        simpa [scalar_apply, mul_diagonal] using congrArg (fun g : GL (Fin m) ℂ => g.1 i j) hu
      rcases isEmpty_or_nonempty (Fin m) with hm | hm
      · exact ⟨1, congrArg mk (Units.ext (Matrix.ext fun i => hm.elim i))⟩
      obtain ⟨i₀, j₀, ha⟩ : ∃ i j, A i j ≠ 0 := by
        by_contra! h0
        exact A.det_ne_zero ((congrArg det (Matrix.ext h0)).trans det_zero)
      set a := A i₀ j₀
      set B : Matrix (Fin m) (Fin m) ℝ := of fun i j => (A i j / a).re
      have hB : a • B.map Complex.ofRealHom = A := by
        ext i j
        have hre : (((A i j / a).re : ℝ) : ℂ) = A i j / a := by
          rw [← Complex.conj_eq_iff_re, map_div₀, ← mul_div_mul_right _ _ u.ne_zero, hA, hA]
        simpa [B, hre] using mul_div_cancel₀ (A i j) ha
      have hdet : B.det ≠ 0 := fun h0 => A.det_ne_zero <| by
        rw [← hB, det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, mul_zero]
      refine ⟨(GeneralLinearGroup.mkOfDetNeZero B hdet : GL (Fin m) ℝ), mk_eq_mk_iff.2
        ⟨Units.mk0 a ha, Units.ext ?_⟩⟩
      rw [← hB]
      ext i j
      simp [scalar_apply, mul_diagonal, mul_comm]

end FockGoncharov

/-
The core of a family of cusp charts is the official truncation at a system of horoballs.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.PinchedFilling.TruncationManifold

/-!
# The core of the filling data and the truncation

Let `S` be a complete hyperbolic structure on `X` with `k` cusps.  `FillingData.core D c` is the
part of `X` outside the parts of height greater than `c` of the charts of `D`.  The official
`Hyperbolic.CompleteStructure.truncation` is the part of `X` outside the horoball neighbourhoods
of all the cusps.  When `D` has one chart for every cusp, the two agree: the horoballs are those
of height `c` in the coordinates of the charts.

## Main results

* `Published3.Links.core_eq_truncation`: the core at every height `c ≥ 1`.
* `Published3.Links.exists_core_eq_truncation`: every truncation is such a core.
-/

open Set

noncomputable section

namespace Published3.Links

open Hyperbolic Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}

/-- The horoball of height `c` in the coordinate `g` is the horoball with coordinate `g` followed
by the dilation with factor `c`. -/
theorem horoball_mul_affineMatrix (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {c : ℝ} (hc : 0 < c) :
    horoball (g * affineMatrix (Real.log c) 0) =
      (fun P : UpperHalfSpace => g • P) '' {P | c < P.t} := by
  have ht : ∀ P : UpperHalfSpace, (affineMatrix (Real.log c) 0 • P).t = c * P.t := fun P => by
    rw [affineMatrix_smul_t, Complex.ofReal_re, Real.exp_log hc]
  ext x
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨affineMatrix (Real.log c) 0 • P, ?_, (mul_smul _ _ _).symm⟩
    rw [mem_ofPred_eq, ht]
    exact lt_mul_of_one_lt_right hc hP
  · rintro ⟨P, hP, rfl⟩
    refine ⟨(affineMatrix (Real.log c) 0)⁻¹ • P, ?_, ?_⟩
    · have h := ht ((affineMatrix (Real.log c) 0)⁻¹ • P)
      rw [smul_inv_smul] at h
      rw [mem_ofPred_eq] at hP ⊢
      rw [h] at hP
      exact (lt_mul_iff_one_lt_right hc).1 hP
    · exact (mul_smul _ _ _).trans (congrArg (g • ·) (smul_inv_smul _ _))

/-- **The core of the filling data is the official truncation.**  Let `D` have one chart for every
cusp and let `c ≥ 1`.  If the horoballs of height `c` in the coordinates of the charts form a
system of horoball neighbourhoods of the cusps, the core of `D` at height `c` is the truncation at
this system. -/
theorem core_eq_truncation (D : S.FillingData (Fin k)) {c : ℝ} (hc : 1 ≤ c)
    (hg : B.IsHoroballSystem fun i => (D.chart i).g * affineMatrix (Real.log c) 0) :
    D.core c = S.truncation hg := by
  have h : ∀ i, S.horoballNeighbourhood hg i = (D.chart i).E '' {q | c < (q.2.2 : ℝ)} := by
    intro i
    have h1 := (D.chart i).image_setOf_mem (Ioi c)
    have h2 : {P : UpperHalfSpace | 1 ≤ P.t ∧ P.t ∈ Ioi c} = {P | c < P.t} := by
      ext P
      exact ⟨fun h => h.2, fun h => ⟨hc.trans (le_of_lt h), h⟩⟩
    rw [h2] at h1
    rw [horoballNeighbourhood, horoball_mul_affineMatrix _ (one_pos.trans_le hc)]
    exact h1.symm
  rw [truncation, iUnion_congr h, compl_iUnion]
  ext x
  simp [FillingData.core]

/-- Every truncation at a system of horoball neighbourhoods of the cusps is the core at height one
of filling data with one chart for every cusp. -/
theorem exists_core_eq_truncation {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : B.IsHoroballSystem g) : ∃ D : S.FillingData (Fin k), D.core 1 = S.truncation hg := by
  obtain ⟨chart, h, hE⟩ := hg.exists_charts_forall
  have h1 : ∀ i, S.horoballNeighbourhood hg i = (chart i).E '' {q | 1 < (q.2.2 : ℝ)} :=
    S.proj_image_horoball hE
  refine ⟨⟨chart, h⟩, ?_⟩
  rw [truncation, iUnion_congr h1, compl_iUnion]
  ext x
  simp [FillingData.core]

end Published3.Links

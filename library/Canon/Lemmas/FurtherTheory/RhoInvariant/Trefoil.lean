/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature
import Canon.Lemmas.Knot.CassonGordon.TwistDiagram
import Canon.Lemmas.Knot.CassonGordon.TwistSeifert
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SeifertMatrixSurface
import Canon.Lemmas.Knot.TwistKnotSmall

/-!
# The rho invariant of the zero surgery on the trefoil over the infinite cyclic group

The right-handed trefoil has the Seifert matrix with rows `-1, -1` and `0, -1`.  Its signature at
`exp (i θ)` is `0` for `|θ| < π/3` and `-2` for `|θ| > π/3`, with mean `-4/3`.

## Main results

* `FurtherTheory.Rho.isSphereSeifertMatrix_rightTrefoil`: the Seifert matrix.
* `FurtherTheory.Rho.exists_isRhoInvariant_rightTrefoil`: the rho invariant is `-4/3`.
-/

open Real MeasureTheory Set Matrix TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Rho

/-- The right-handed trefoil is the edge of two plumbed bands with a negative full twist each. -/
theorem isotopicB_rightTrefoil_twistedKnot :
    Knot.rightTrefoil.toSphere.IsotopicB (Knot.TwistModel.twistedKnot (-1)).toSphere := by
  have h := (Knot.TwistModel.isDiagramOf_twistedKnot (n := -1)
    (P := Braid.closureDiagram (n := 3) [(0, true), (1, true), (0, true), (1, true)])
    (o := Braid.closureOrientation _)
    (slot := fun d => Fin.cast (by decide : 8 = Knot.TwistSlot.count (-1))
      (if d.2 = 1 ∨ d.2 = 3 then (![6, 1, 2, 5] : Fin 4 → Fin 8) d.1 else ![3, 4, 7, 0] d.1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).toSphere
  rcases Knot.isotopicB_or_reverse_of_closureDiagram_iso _ (by decide) (Diagram.PD.Iso.refl _) h
    Knot.isClosure_rightTrefoil_three_strands with h | h
  · exact h.symm
  · exact (h.trans Knot.rightTrefoil_isotopic_reverse.symm.toSphere).symm

/-- The right-handed trefoil has the Seifert matrix with rows `-1, -1` and `0, -1`. -/
theorem isSphereSeifertMatrix_rightTrefoil :
    Knot.IsSphereSeifertMatrix Knot.rightTrefoil.toSphere !![-1, -1; 0, -1] := by
  obtain ⟨F, ν, a, hF, hν, hunit, ho, hsm, hb, hS⟩ :=
    (Knot.TwistModel.isSeifertMatrix_twistedKnot (-1)).exists_curves one_pos
  exact ⟨_, F, ν, isotopicB_rightTrefoil_twistedKnot, ⟨hF, hν, hunit, ho⟩, a, _, 1, hsm, hb, hS,
    by simp, by simp⟩

/-- A hermitian matrix of size two has signature `0` if its determinant is negative, and `-2` if
its determinant is positive and its trace negative. -/
theorem hermitianSignature_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (A.det.re < 0 → A.hermitianSignature = 0) ∧
      (0 < A.det.re → A.trace.re < 0 → A.hermitianSignature = -2) := by
  have hd : A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    simp [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  have ht : A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    simp [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  have hr : A.charpoly.roots = {(hA.eigenvalues 0 : ℂ), (hA.eigenvalues 1 : ℂ)} := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [Fin.univ_succ]
  constructor
  · intro h
    rw [hd] at h
    rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [hermitianSignature, hr, Multiset.filter_singleton, h0, h1, h0.not_gt, h1.not_gt]
  · intro h h'
    rw [hd] at h
    rw [ht] at h'
    rcases mul_pos_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · linarith
    · simp [hermitianSignature, hr, Multiset.filter_singleton, h0, h1, h0.not_gt, h1.not_gt]

/-- The signatures of the right-handed trefoil on the unit circle are `0` near `1` and `-2` beyond
the primitive sixth roots of unity. -/
theorem hermitianSignature_trefoil {θ : ℝ} (hθ : θ ≠ 0) (h : |θ| ≤ π) :
    (|θ| < π / 3 → (levineTristramForm (Complex.exp (θ * Complex.I))
      (!![-1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature = 0) ∧
    (π / 3 < |θ| → (levineTristramForm (Complex.exp (θ * Complex.I))
      (!![-1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature = -2) := by
  set A := levineTristramForm (Complex.exp (θ * Complex.I))
    (!![-1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) with hAdef
  have hA : A.IsHermitian := by
    ext i j
    simp [hAdef, levineTristramForm, add_comm]
  have hcs : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
  have hdet : A.det.re = (2 - 2 * cos θ) * (1 - 2 * cos θ) := by
    simp [hAdef, levineTristramForm, det_fin_two, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination -hcs
  have htr : A.trace.re = -(2 * (2 - 2 * cos θ)) := by
    simp [hAdef, levineTristramForm, trace_fin_two, Complex.exp_ofReal_mul_I_re]
    ring
  have h1 : cos θ < 1 := by
    rw [← cos_abs, ← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h (abs_pos.2 hθ)
  have hp : 0 < 2 - 2 * cos θ := by linarith
  refine ⟨fun h2 => (hermitianSignature_two hA).1 ?_, fun h2 => (hermitianSignature_two hA).2 ?_ ?_⟩
  · have : 1 / 2 < cos θ := by
      rw [← cos_abs θ, ← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos]) h2
    rw [hdet]
    exact mul_neg_of_pos_of_neg hp (by linarith)
  · have : cos θ < 1 / 2 := by
      rw [← cos_abs θ, ← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) h h2
    rw [hdet]
    exact mul_pos hp (by linarith)
  · rw [htr]
    linarith

/-- The mean over the circle of the signatures of the right-handed trefoil is `-4/3`. -/
theorem integral_hermitianSignature_trefoil :
    (∫ θ in -π..π, ((levineTristramForm (Complex.exp (θ * Complex.I))
      (!![-1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature : ℝ)) / (2 * π) =
      -4 / 3 := by
  set f : ℝ → ℝ := fun θ => ((levineTristramForm (Complex.exp (θ * Complex.I))
    (!![-1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ)).hermitianSignature : ℝ)
  have key : ∀ {a b c : ℝ}, a ≤ b → (∀ θ ∈ Ioo a b, f θ = c) →
      IntervalIntegrable f volume a b ∧ ∫ θ in a..b, f θ = (b - a) * c := by
    intro a b c hab hc
    have hae : f =ᵐ[volume.restrict (uIoc a b)] fun _ => c := by
      rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall hc)
    refine ⟨(intervalIntegrable_const (c := c)).congr_ae hae.symm, ?_⟩
    rw [intervalIntegral.integral_congr_ae_restrict hae, intervalIntegral.integral_const,
      smul_eq_mul]
  have hpi := pi_pos
  obtain ⟨i1, e1⟩ := key (a := -π) (b := -(π / 3)) (c := -2) (by linarith) fun θ hθ => by
    have h : |θ| = -θ := abs_of_neg (by linarith [hθ.2])
    have := (hermitianSignature_trefoil (θ := θ) (by linarith [hθ.2] : θ < 0).ne
      (by rw [h]; linarith [hθ.1])).2 (by rw [h]; linarith [hθ.2])
    simp [f, this]
  obtain ⟨i2, e2⟩ := key (a := -(π / 3)) (b := 0) (c := 0) (by linarith) fun θ hθ => by
    have h : |θ| = -θ := abs_of_neg hθ.2
    have := (hermitianSignature_trefoil (θ := θ) hθ.2.ne
      (by rw [h]; linarith [hθ.1])).1 (by rw [h]; linarith [hθ.1])
    simp [f, this]
  obtain ⟨i3, e3⟩ := key (a := 0) (b := π / 3) (c := 0) (by linarith) fun θ hθ => by
    have h : |θ| = θ := abs_of_pos hθ.1
    have := (hermitianSignature_trefoil (θ := θ) hθ.1.ne'
      (by rw [h]; linarith [hθ.2])).1 (by rw [h]; exact hθ.2)
    simp [f, this]
  obtain ⟨i4, e4⟩ := key (a := π / 3) (b := π) (c := -2) (by linarith) fun θ hθ => by
    have h : |θ| = θ := abs_of_pos (by linarith [hθ.1])
    have := (hermitianSignature_trefoil (θ := θ) (by linarith [hθ.1] : 0 < θ).ne'
      (by rw [h]; linarith [hθ.2])).2 (by rw [h]; exact hθ.1)
    simp [f, this]
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans (i2.trans i3)) i4,
    ← intervalIntegral.integral_add_adjacent_intervals i1 (i2.trans i3),
    ← intervalIntegral.integral_add_adjacent_intervals i2 i3, e1, e2, e3, e4]
  field_simp
  ring

/-- **The rho invariant of the trefoil.**  The zero surgery on the right-handed trefoil has a
homomorphism of its fundamental group onto the infinite cyclic group, and for one of its
orientations the rho invariant of every such homomorphism is `-4/3` and no other number. -/
theorem exists_isRhoInvariant_rightTrefoil :
    ∃ (T : Knot.Tube Knot.rightTrefoil.toSphere) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M), T.IsZeroFramed ∧
      Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧ ∀ x : M,
        (∃ φ : FundamentalGroup M x →* Multiplicative ℤ, Function.Surjective φ) ∧
        ∀ φ : FundamentalGroup M x →* Multiplicative ℤ, Function.Surjective φ →
          ∀ ρ : ℝ, IsRhoInvariant o φ ρ ↔ ρ = -4 / 3 := by
  obtain ⟨T, hT⟩ := Knot.Tube.exists_isZeroFramed_sphere Knot.rightTrefoil.toSphere
  obtain ⟨o', M, _, _, _, o₀, -, ⟨g⟩⟩ :=
    T.isDehnSurgery_zeroSurgerySpace.exists_isOrientedDehnSurgery_knot
      (Manifold.sphereOrientation 3)
  have hM := T.isDehnSurgery_zeroSurgerySpace.of_homeomorph g
  obtain ⟨o, ho⟩ := exists_isRhoInvariant_iff_levine hT isSphereSeifertMatrix_rightTrefoil hM
  refine ⟨T, M, inferInstance, inferInstance, inferInstance, o, hT, hM, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨e⟩ := hM.nonempty_abelianization_mulEquiv_zmod
      (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) x
    exact ⟨e.toMonoidHom.comp Abelianization.of,
      e.surjective.comp QuotientGroup.mk_surjective⟩
  · intro φ hφ ρ
    rw [ho x φ hφ ρ, integral_hermitianSignature_trefoil]

end FurtherTheory.Rho

end

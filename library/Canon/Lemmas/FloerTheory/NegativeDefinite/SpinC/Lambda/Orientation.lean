/-
The normal coordinates of a complex line transverse to a field and its image.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.TraceModel
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Lambda.Turns

/-!
# The orientation of the complex line of a transverse vector

Let the tangent spaces of a four-manifold modulo a field `T` be read in `ℝ × ℂ` so that `T` and
the three axes make positive bases, and let `J` induce the orientation.  For a vector `Y` such that
`T`, `Y` are independent over `J`, the normal coordinates of the readings of `Y`, `J Y` against
the reading of `J T` are a positive basis of `ℂ`.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.OrbitReading.IsPositive R oX`: the reading is positive.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.OrbitReading.normal_ratio_im_pos`: the positive basis.
-/

open Module Set Function FloerAnalysis FloerAnalysis.SpinClass EulerVect PoleDegree
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The determinant of three vectors of `ℝ × ℂ`. -/
def det₃ (u v w : ℝ × ℂ) : ℝ :=
  u.1 * (v.2.re * w.2.im - v.2.im * w.2.re) - v.1 * (u.2.re * w.2.im - u.2.im * w.2.re) +
    w.1 * (u.2.re * v.2.im - u.2.im * v.2.re)

/-- The normal coordinates against a spinor see the determinant with its vector. -/
theorem im_conj_normal_mul_normal (s : ℂ × ℂ) (y y' : ℝ × ℂ) :
    (conj (normal s y) * normal s y').im =
      (Complex.normSq s.1 + Complex.normSq s.2) * det₃ (spinorRotation s (1, 0)) y y' := by
  simp [normal_eq, spinorRotation_apply, det₃, Complex.normSq_apply, Complex.mul_re,
    Complex.mul_im, pow_two]
  ring

/-- The determinant is linear in the first vector. -/
theorem det₃_smul (r : ℝ) (u v w : ℝ × ℂ) : det₃ (r • u) v w = r * det₃ u v w := by
  simp [det₃]
  ring

namespace SpinC.OrbitReading

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  (R : OrbitReading X Y T)

/-- The field and the axes, pushed along the orbits, are positive bases. -/
def IsPositive (oX : Manifold.Orientation (𝓡∂ 4) X) : Prop :=
  ∀ x ∈ R.domain, ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x), b 0 = T x →
    (∀ k : Fin 3, b k.succ = R.push x (coordBasis k)) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun x

variable {R} {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}

/-- **The positive basis of a transverse complex line.** -/
theorem normal_ratio_im_pos (hR : R.IsPositive oX) {x : X} (hx : x ∈ R.domain)
    (hxP : x ∉ S.punctures) {u : TangentSpace (𝓡∂ 4) x}
    (hli : LinearIndependent ℝ ![T x, S.J x (T x), u, S.J x u]) {s : ℂ × ℂ}
    (hs : IsSpinor (R.read x (S.J x (T x))) s) (hs0 : s ≠ 0) :
    0 < (normal s (R.read x (S.J x u)) / normal s (R.read x u)).im := by
  set v := S.J x (T x)
  set n := R.read x v with hn
  set y := R.read x u
  set y' := R.read x (S.J x u)
  -- the basis of the field and the axes
  have hT : T x ≠ 0 := hli.ne_zero 0
  have hli₀ : LinearIndependent ℝ
      ![T x, R.push x (coordBasis 0), R.push x (coordBasis 1), R.push x (coordBasis 2)] := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hc
    have h' := congrArg (R.read x) hc
    simp only [map_add, map_smul, R.read_T x hx, R.read_push x hx, smul_zero, zero_add,
      map_zero] at h'
    have h3 := Fintype.linearIndependent_iff.1 coordBasis.linearIndependent ![c 1, c 2, c 3]
      (by simpa [Fin.sum_univ_three] using h')
    have h1 : c 1 = 0 := h3 0
    have h2 : c 2 = 0 := h3 1
    have h3 : c 3 = 0 := h3 2
    rw [h1, h2, h3, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hc
    intro i
    fin_cases i
    exacts [(smul_eq_zero.1 hc).resolve_right hT, h1, h2, h3]
  set b₀ : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) :=
    basisOfLinearIndependentOfCardEqFinrank hli₀ finrank_euclideanSpace_fin.symm
  have hb₀ : ∀ i, b₀ i = ![T x, R.push x (coordBasis 0), R.push x (coordBasis 1),
      R.push x (coordBasis 2)] i := fun i => by
    rw [show ⇑b₀ = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  set b₁ : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) :=
    basisOfLinearIndependentOfCardEqFinrank hli finrank_euclideanSpace_fin.symm
  have hb₁ : ∀ i, b₁ i = ![T x, v, u, S.J x u] i := fun i => by
    rw [show ⇑b₁ = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  have ho₁ := (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hxP).2 b₁
    (by rw [hb₁, hb₁]; rfl) (by rw [hb₁, hb₁]; rfl)
  have ho₀ := hR x hx b₀ (hb₀ 0) fun k => by fin_cases k <;> exact hb₀ _
  -- their determinant
  have hdet : 0 < b₀.det b₁ := by
    have h := (Basis.orientation_eq_iff_det_pos _ _).1 (ho₀.trans ho₁.symm)
    rw [Basis.det_reindex] at h
    refine h.trans_eq (congrArg b₀.det (funext fun i => ?_))
    simp
  -- the coordinates of a vector
  have hrepr : ∀ w : TangentSpace (𝓡∂ 4) x, ∃ c : ℝ, ∀ i,
      b₀.repr w i = ![c, (R.read x w).1, (R.read x w).2.re, (R.read x w).2.im] i := fun w => by
    obtain ⟨c, hc⟩ := R.exists_eq_add x hx w
    refine ⟨c, fun i => ?_⟩
    have e : w = ∑ i, ![c, (R.read x w).1, (R.read x w).2.re, (R.read x w).2.im] i • b₀ i := by
      simp only [hb₀, Fin.sum_univ_four, Matrix.cons_val]
      conv_lhs => rw [hc]
      have hsum := coordBasis.sum_repr (R.read x w)
      conv_lhs => rw [← hsum, map_sum]
      simp only [Fin.sum_univ_three, map_smul, coordBasis, Basis.ofEquivFun_repr_apply]
      simp
      abel
    conv_lhs => rw [e]
    rw [Basis.repr_sum_self]
  have hrT : ∀ i, b₀.repr (T x) i = ![(1 : ℝ), 0, 0, 0] i := fun i => by
    rw [show T x = b₀ 0 from (hb₀ 0).symm, b₀.repr_self]
    fin_cases i <;> simp
  obtain ⟨cv, hv⟩ := hrepr v
  obtain ⟨cu, hu⟩ := hrepr u
  obtain ⟨cu', hu'⟩ := hrepr (S.J x u)
  have hd3 : b₀.det b₁ = det₃ n y y' := by
    rw [Basis.det_apply, Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Basis.toMatrix_apply, hb₁, hrT, hv, hu, hu', det₃,
      Matrix.det_fin_three, Fin.succAbove, hn, y, y']
    ring
  rw [hd3] at hdet
  -- the vector of the spinor
  have hn0 : n ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := R.exists_eq_add x hx v
    rw [← hn, e, map_zero, zero_add] at hc
    have h4 := Fintype.linearIndependent_iff.1 hli ![c, -1, 0, 0]
      (by simp [Fin.sum_univ_four, hc]) 1
    norm_num at h4
  have hN := normSq_add_pos hs0
  have hl := len_pos hn0
  have hQ : spinorRotation s (1, 0) = ((Complex.normSq s.1 + Complex.normSq s.2) / len n) • n := by
    have h1 := spinorRotation_north hs
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
  have him : 0 < (conj (normal s y) * normal s y').im := by
    rw [im_conj_normal_mul_normal, hQ, det₃_smul]
    positivity
  have hν : normal s y ≠ 0 := fun e => by simp [e] at him
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hν)
  simp [Complex.mul_im] at him
  linarith

end SpinC.OrbitReading

end FloerTheory.NegativeDefinite

end

/-
The trace form of the two-coloured Fuss–Catalan algebras at loop values at least two.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.GramExponent
import Canon.Lemmas.TemperleyLieb.GramPositive
import Mathlib.Analysis.Matrix.Order

/-!
# Positivity of the Fuss–Catalan trace form

The strings of one colour of a Fuss–Catalan diagram form a Temperley–Lieb diagram, and the two
parts determine the diagram.  Gluing two diagrams glues their parts, so the Gram matrix of the
Fuss–Catalan diagrams is a principal submatrix of the Kronecker product of two Gram matrices of
Temperley–Lieb diagrams.  Those are positive definite at real loop values at least two.

## Main results

* `FurtherTheorems.BischJones.posDef_gram`: the Gram matrix is positive definite.
* `FurtherTheorems.BischJones.eq_zero_of_markovTrace_mul_eq_zero`: the trace is non-degenerate.
-/

namespace FurtherTheorems.BischJones

open TemperleyLiebB Matrix
open scoped Kronecker

variable {n : ℕ}

/-- The number of closed curves formed by the arcs of one Temperley–Lieb diagram and those of the
mirror image of another one, closed around the right. -/
def gluedLoops (p q : Diagram n n) : ℕ :=
  p.loops q.flip + (p.comp q.flip).closureLoops

/-- The two-colourings compatible with both diagrams count the glued curves. -/
theorem two_pow_gluedLoops (p q : Diagram n n) :
    2 ^ gluedLoops p q = ∑ X, ∑ Z, colMatrix Bool p.1 X Z * colMatrix Bool q.1 X Z := by
  have h := congrArg Matrix.trace (colMatrix_mul (C := Bool) p.isPairing q.flip.isPairing)
  rw [Matrix.trace_smul, trace_colMatrix (isPairing_stack p.isPairing q.flip.isPairing),
    Fintype.card_bool, smul_eq_mul, ← pow_add, show q.flip.1 = flipPartner q.1 from rfl,
    colMatrix_flipPartner] at h
  refine h.symm.trans ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- In each colour the glued curves of two Fuss–Catalan diagrams are those of their parts. -/
theorem gramExponent_eq_gluedLoops (i : Fin 2)
    (x y : ColouredDiagram (FussCatalan.colour 2) (n * 2) (n * 2)) :
    FussCatalan.gramExponent i x y =
      gluedLoops (FussCatalan.part i x) (FussCatalan.part i y) := by
  have h := FussCatalan.two_pow_gramExponent i x y
  simp only [FussCatalan.mat_eq_colMatrix_part] at h
  rw [Finset.sum_comm] at h
  refine Nat.pow_right_injective le_rfl ?_
  show 2 ^ _ = 2 ^ _
  rw [two_pow_gluedLoops]
  exact_mod_cast h

/-- The trace form of the Temperley–Lieb algebras in the coefficients of two combinations. -/
theorem markovTrace_compose_flipLin {K : Type*} [CommRing K] (δ : K) (u v : Diagram n n →₀ K) :
    markovTrace K δ n (compose δ u (flipLin v)) =
      ∑ p, ∑ q, u p * v q * δ ^ gluedLoops p q := by
  let T : (Diagram n n →₀ K) →ₗ[K] K := markovTrace K δ n
  have hu : u = ∑ p, Finsupp.single p (u p) := (Finsupp.univ_sum_single u).symm
  have hv : v = ∑ q, Finsupp.single q (v q) := (Finsupp.univ_sum_single v).symm
  show T (compose δ u (flipLin v)) = _
  conv_lhs => rw [hu, hv]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [flipLin_single, compose_single_single]
  refine (markovTrace_single _ _).trans ?_
  rw [gluedLoops, pow_add, mul_assoc]

open scoped ComplexOrder

/-- The Gram matrix of the Temperley–Lieb diagrams on `n` strands is positive definite at a real
loop value at least two. -/
theorem posDef_gluedLoops {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    (Matrix.of fun p q : Diagram n n => (x : ℂ) ^ gluedLoops p q).PosDef := by
  have hsymm : ∀ p q : Diagram n n, gluedLoops p q = gluedLoops q p := fun p q => by
    refine Nat.pow_right_injective le_rfl ?_
    show 2 ^ _ = 2 ^ _
    simp only [two_pow_gluedLoops, mul_comm]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext p q
    simp [hsymm p q]
  · let u : Diagram n n →₀ ℂ := Finsupp.equivFunOnFinite.symm v
    obtain ⟨r, hr, e⟩ := markovTrace_compose_flipLin_conj_pos hx u fun h =>
      hv (funext fun p => DFunLike.congr_fun h p)
    have key : star v ⬝ᵥ (Matrix.of fun p q : Diagram n n => (x : ℂ) ^ gluedLoops p q) *ᵥ v =
        (r : ℂ) := by
      refine Eq.trans ?_ ((markovTrace_compose_flipLin (x : ℂ) u (conjLin u)).symm.trans e)
      simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [hsymm]
      simp only [u, conjLin, Finsupp.mapRange_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      ring
    rw [key]
    exact_mod_cast hr

/-- The two colour parts determine a Fuss–Catalan diagram. -/
theorem injective_part :
    Function.Injective fun D : ColouredDiagram (FussCatalan.colour 2) (n * 2) (n * 2) =>
      (FussCatalan.part 0 D, FussCatalan.part 1 D) := by
  intro D D' h
  refine (FussCatalan.ColourModel.eq_of_forall_mat (e := 0) (e' := 0) fun i => ?_).1
  have hi : FussCatalan.part i D = FussCatalan.part i D' := by
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  congr 1
  ext α β
  rw [FussCatalan.mat_eq_colMatrix_part, FussCatalan.mat_eq_colMatrix_part, hi]

/-- **The Gram matrix of the Fuss–Catalan diagrams is positive definite** at real loop values at
least two. -/
theorem posDef_gram {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    (FussCatalan.gram ![(b : ℂ), (a : ℂ)] n).PosDef := by
  have h := ((posDef_gluedLoops hb n).kronecker (posDef_gluedLoops ha n)).submatrix
    (injective_part (n := n))
  have e : FussCatalan.gram ![(b : ℂ), (a : ℂ)] n =
      ((Matrix.of fun p q : Diagram n n => (b : ℂ) ^ gluedLoops p q) ⊗ₖ
        Matrix.of fun p q : Diagram n n => (a : ℂ) ^ gluedLoops p q).submatrix
        (fun D => (FussCatalan.part 0 D, FussCatalan.part 1 D))
        fun D => (FussCatalan.part 0 D, FussCatalan.part 1 D) :=
    Matrix.ext fun x y => (FussCatalan.gram_apply _ x y).trans <|
      congrArg₂ (· * ·) (congrArg ((b : ℂ) ^ ·) (gramExponent_eq_gluedLoops 0 x y))
        (congrArg ((a : ℂ) ^ ·) (gramExponent_eq_gluedLoops 1 x y))
  rw [e]
  exact h

/-- **The Fuss–Catalan trace is non-degenerate** at real loop values at least two. -/
theorem eq_zero_of_markovTrace_mul_eq_zero {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) {n : ℕ}
    {x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n}
    (hx : ∀ y, FussCatalan.markovTrace ![(b : ℂ), (a : ℂ)] n (x * y) = 0) : x = 0 := by
  let B := FussCatalan.basis ℂ ![(b : ℂ), (a : ℂ)] n
  have hv : FussCatalan.gram ![(b : ℂ), (a : ℂ)] n *ᵥ (fun D => B.repr x D) = 0 := by
    funext D
    have h := hx (B (ColouredDiagram.flip D))
    rw [FussCatalan.markovTrace_mul_comm, ← B.sum_repr x, Finset.mul_sum, map_sum] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero (posDef_gram ha hb n).det_pos.ne' hv
  refine B.repr.map_eq_zero_iff.1 (Finsupp.ext fun D => ?_)
  exact congrFun h0 D

end FurtherTheorems.BischJones

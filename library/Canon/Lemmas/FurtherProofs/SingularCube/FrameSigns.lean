/-
Signs of isomorphisms and exterior products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoordinateSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FurtherParameter
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Orientations of bases

The orientations of two bases of a space are compared by the exterior products of their vectors.
This turns signs of isomorphisms between products of spaces into computations in an algebra.

## Main results

* `FurtherProofs.InstantonKnot.frameSign_eq_sign_mul`: two bases of a space.
* `FurtherProofs.InstantonKnot.exists_basis_basisSign_mul`: the sign of an isomorphism from the
  product of two spaces and the line.
-/

open Module ExteriorAlgebra

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {n m : ℕ}

/-- **Orientations of bases** are compared by their exterior products. -/
theorem frameSign_eq_sign_mul {b : Basis (Fin n) ℝ V} {c : Basis (Fin m) ℝ V} {r : ℝ}
    (h : ιMulti ℝ m c = r • ιMulti ℝ n b) : frameSign c = SignType.sign r * frameSign b := by
  obtain rfl : n = m := by
    simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c)
  have h1 : exteriorPower.ιMulti ℝ n c = r • exteriorPower.ιMulti ℝ n b := Subtype.ext h
  have h2 (ω : V [⋀^Fin n]→ₗ[ℝ] ℝ) : ω c = r * ω b := by
    rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, h1, map_smul,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, smul_eq_mul]
  rw [frameSign, frameSign, h2, sign_mul, SignType.coe_mul]

omit [FiniteDimensional ℝ V] in
/-- A vector moves through an exterior product. -/
theorem ιMulti_mul_ι (v : Fin n → V) (x : V) :
    ιMulti ℝ n v * ι ℝ x = (-1 : ℝ) ^ n • (ι ℝ x * ιMulti ℝ n v) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [ιMulti_succ_apply, mul_assoc, hn, mul_smul_comm, ← mul_assoc, ← mul_assoc,
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (v 0) x), pow_succ, mul_neg_one, neg_smul, neg_mul,
      smul_neg]

variable (V) in
theorem lastSign_mul_self : lastSign V * lastSign V = 1 := by
  rcases lastSign_eq V with h | h <;> simp [h]

/-- The basis of the space `V` and the line. -/
private def withLine (b : Basis (Fin n) ℝ V) : Basis (Fin (n + 1)) ℝ (V × ℝ) :=
  (b.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The last number of a sequence. -/
private def snoc (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).trans (append n 1)

omit [FiniteDimensional ℝ V] in
/-- The determinant by which `lastSign` is defined. -/
private theorem sign_det_snoc (b : Basis (Fin n) ℝ V) (c : Basis (Fin m) ℝ (V × ℝ))
    (h : m = n + 1) : (SignType.sign (LinearMap.det ((c.equivFunL.symm.trans
      ((b.equivFunL.prodCongr (.refl ℝ ℝ)).trans (h ▸ snoc n))).toLinearMap)) : ℤ) =
        SignType.sign ((c.reindex (finCongr h)).det (withLine b)) := by
  subst h
  have h1 : (b.equivFunL.prodCongr (.refl ℝ ℝ)).trans (snoc n) = (withLine b).equivFunL := by
    refine ContinuousLinearEquiv.ext (funext fun x => funext fun i => ?_)
    change Fin.append (b.equivFunL x.1) (fun _ => x.2) i = (withLine b).equivFun x i
    refine i.addCases (fun i => ?_) fun i => ?_
    · simp [withLine]
    · simp [withLine]
  have h2 : LinearMap.det ((c.equivFunL.symm.trans (withLine b).equivFunL).toLinearMap) =
      (withLine b).det c := by
    rw [← LinearMap.det_toMatrix', Basis.det_apply]
    congr 1
    ext i j
    have h1 : c.equivFunL.symm (Pi.single j 1) = c j := (c.equivFun_symm_apply _).trans (by simp)
    simp [LinearMap.toMatrix'_apply, Basis.toMatrix_apply, h1]
  have h3 : (withLine b).det c * c.det (withLine b) = 1 := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
      Matrix.det_one]
  change (SignType.sign (LinearMap.det ((c.equivFunL.symm.trans
    ((b.equivFunL.prodCongr (.refl ℝ ℝ)).trans (snoc n))).toLinearMap)) : ℤ) = _
  rw [h1, h2]
  have h4 := congrArg SignType.sign h3
  rw [sign_mul, sign_one] at h4
  have h5 (s t : SignType) (h : s * t = 1) : (s : ℤ) = t := by decide +revert
  exact (h5 _ _ h4).trans (by simp)

private theorem lastSign_eq_frameSign : lastSign V = frameSign (withLine (finBasis ℝ V)) :=
  sign_det_snoc (finBasis ℝ V) (finBasis ℝ (V × ℝ)) _

/-- **The sign of an isomorphism from the product of two spaces and the line** compares bases of the
two spaces, with the vector one of the line behind them, and of the third space. -/
theorem exists_basis_basisSign_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (f : ((V × W) × ℝ) ≃L[ℝ] X) (b : Basis (Fin n) ℝ V)
    (c : Basis (Fin m) ℝ W) : ∃ d : Basis (Fin (n + m + 1)) ℝ X,
      basisSign f * lastSign (V × W) * productSign V W =
        frameSign d * (frameSign b * frameSign c) ∧
      ⇑d = Fin.append (Fin.append (fun i => f ((b i, 0), 0)) fun i => f ((0, c i), 0))
        fun _ => f (0, 1) := by
  let j : Basis (Fin (n + m)) ℝ (V × W) := (b.prod c).reindex finSumFinEquiv
  let s : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  have h1 := basisSign_mul_productSign (b := j) (c := s) (d := (withLine j).map f.toLinearEquiv) f
    (fun i => by simp [withLine]) fun i => by simp [withLine, s]
  have h2 := basisSign_mul_productSign (b := b) (c := c) (d := j) (.refl ℝ (V × W))
    (fun i => by simp [j]) fun i => by simp [j]
  have h3 := basisSign_mul_productSign (b := finBasis ℝ (V × W)) (c := s)
    (d := withLine (finBasis ℝ (V × W))) (.refl ℝ ((V × W) × ℝ)) (fun i => by simp [withLine])
    fun i => by simp [withLine, s]
  have h4 : frameSign (finBasis ℝ (V × W)) = 1 := by simp [frameSign, Basis.det_self]
  rw [basisSign_refl, one_mul] at h2 h3
  refine ⟨(withLine j).map f.toLinearEquiv, ?_, funext fun i => ?_⟩
  · rw [lastSign_eq_frameSign, h2]
    rw [h3, h4] at h1
    have h5 := frameSign_mul_self s
    have h6 := frameSign_mul_self j
    generalize frameSign s = x at *
    generalize frameSign j = y at *
    linear_combination x * y * (frameSign b * frameSign c) * h1 +
      (frameSign ((withLine j).map f.toLinearEquiv) * (y * y) - basisSign f *
        frameSign (withLine (finBasis ℝ (V × W))) * y) * (frameSign b * frameSign c) * h5 +
      frameSign ((withLine j).map f.toLinearEquiv) * (frameSign b * frameSign c) * h6
  · refine i.addCases (fun i => i.addCases (fun i => ?_) fun i => ?_) fun i => ?_ <;>
      simp [withLine, j]

end FurtherProofs.InstantonKnot

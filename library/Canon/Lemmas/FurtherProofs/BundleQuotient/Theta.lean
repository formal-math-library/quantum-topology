/-
The determinants of the values of sections at marked points are multiplicative.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The determinants of values of sections

After a faithfully flat extension of the parameters the values of sections of a bundle at the
marked points are rows of functions.  The Gram matrix then factors, so that `theta l l'` is the
product of a determinant for `l`, the same determinant for `l'` and the sign of the pairing.

## Main statements

* `BundleQuotient.Setting.a_eq_mul`: the number of sections in a frame.
* `BundleQuotient.Setting.exists_map_theta_eq`: the factorisation.
* `BundleQuotient.Setting.theta_mul_theta`, `BundleQuotient.Setting.theta_comm`
* `BundleQuotient.Setting.theta_mul_mul`: the determinants for another frame.
-/

open TensorProduct
open scoped Kronecker
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Finitely many fibres of an affine torsor have points over one faithfully flat extension. -/
theorem HopfAlgebra.AffineTorsor.exists_forall_ringHom {k H B R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (P : AffineTorsor k H B) {m : ℕ} (x : Fin m → B →ₐ[k] R) :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : Algebra R Q), Module.FaithfullyFlat R Q ∧
      ∀ i, ∃ y : P →+* Q, ∀ b, y (algebraMap B P b) = algebraMap R Q (x i b) := by
  induction m with
  | zero => exact ⟨R, inferInstance, Algebra.id R, inferInstance, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨Q, _, _, hQ, hx⟩ := ih fun i ↦ x i.castSucc
    let P' := P.baseChange (x (Fin.last m))
    have : Module.FaithfullyFlat R P' := P'.isTorsor.faithfullyFlat
    refine ⟨Q ⊗[R] P', inferInstance, inferInstance, .trans R Q (Q ⊗[R] P'), fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last =>
      let f : P'.A →ₐ[R] Q ⊗[R] P'.A := Algebra.TensorProduct.includeRight
      exact ⟨f.toRingHom.comp (P.baseChangeHom (x (Fin.last m))).toAlgHom.toRingHom, fun b ↦
        (congrArg f ((P.baseChangeHom (x (Fin.last m))).map_algebraMap b)).trans (f.commutes _)⟩
    | cast i =>
      obtain ⟨y, hy⟩ := hx i
      exact ⟨(algebraMap Q (Q ⊗[R] P'.A)).comp y, fun b ↦
        (congrArg (algebraMap Q (Q ⊗[R] P'.A)) (hy b)).trans
          (IsScalarTower.algebraMap_apply R Q _ _).symm⟩

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H) {l l' : Fin (D.r * D.e) → Fin D.r → k}

/-- The number of sections in a frame. -/
theorem a_eq_mul : D.a = D.n * D.e := by
  have e : Fin D.a ≃ Fin D.n × Fin D.e :=
    (Equiv.sigmaFiberEquiv D.frameBlock).symm.trans <| (Equiv.sigmaCongrRight fun b ↦
      Fintype.equivOfCardEq (by
        rw [D.card_frameBlock, Fintype.card_prod, Fintype.card_fin])).trans <|
        (Equiv.sigmaProdDistrib _ _).symm.trans <|
          (Equiv.sigmaFiberEquiv D.block).prodCongr (Equiv.refl (Fin D.e))
  simpa using Fintype.card_congr e

variable {R : Type u} [CommRing R] [Algebra k R]

/-- `theta` in terms of Kronecker products. -/
theorem theta_eq_det (G : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)) :
    D.theta l l' G = (∑ i, (Matrix.of fun p p' ↦ algebraMap k R (l i p * l' i p')) ⊗ₖ
      G.map (D.eval i)).det := by
  refine congrArg Matrix.det (Matrix.ext fun p p' ↦ ?_)
  rw [Matrix.sum_apply]
  rfl

/-- A change of the frame. -/
theorem theta_mul_mul
    (G : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)) (M : Matrix (Fin D.a) (Fin D.a) R) :
    D.theta l l' (M.transpose.map (algebraMap R _) * G * M.map (algebraMap R _)) =
      M.det ^ (2 * D.r) * D.theta l l' G := by
  have h : ∀ (i) (M : Matrix (Fin D.a) (Fin D.a) R),
      (M.map (algebraMap R (R ⊗[k] C.A₀))).map (D.eval i) = M := fun i M ↦
    Matrix.ext fun _ _ ↦ (D.eval i).commutes _
  have h1 : ∀ i, (M.transpose.map (algebraMap R _) * G * M.map (algebraMap R _)).map (D.eval i) =
      M.transpose * G.map (D.eval i) * M := fun i ↦ by
    rw [Matrix.map_mul, Matrix.map_mul, h, h]
  have h2 : ∀ (A : Matrix (Fin D.r) (Fin D.r) R) (B : Matrix (Fin D.a) (Fin D.a) R),
      A ⊗ₖ (M.transpose * B * M) = (1 ⊗ₖ M.transpose) * (A ⊗ₖ B) * (1 ⊗ₖ M) := fun A B ↦ by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [theta_eq_det, theta_eq_det]
  simp only [h1, h2]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Matrix.det_mul, Matrix.det_mul, Matrix.det_kronecker,
    Matrix.det_kronecker]
  simp only [Matrix.det_one, one_pow, one_mul, Matrix.det_transpose, Fintype.card_fin]
  ring

/-- The values at the points `y i` of `r`-tuples of members of `w` for the covectors `l`. -/
def valueMatrix {T : TwoChartTorsor H C R} {Q : Type*} [CommRing Q] (f : R →+* Q)
    (y : Fin (D.r * D.e) → T.P₀ →+* Q) (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c)
    (l : Fin (D.r * D.e) → Fin D.r → k) :
    Matrix (Fin D.r × Fin D.a) (Fin (D.r * D.e) × Fin D.n) Q :=
  Matrix.of fun p q ↦ f (algebraMap k R (l q.1 p.1)) * y q.1 (((w p.2).1 : Fin D.n → T.P₀) q.2)

/-- The determinant factors if the torsor has points over the marked points. -/
theorem exists_map_theta_eq {T : TwoChartTorsor H C R}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) {Q : Type*}
    [CommRing Q] {f : R →+* Q} {y : Fin (D.r * D.e) → T.P₀ →+* Q}
    (hy : ∀ i b, y i (algebraMap (R ⊗[k] C.A₀) T.P₀ b) = f (D.eval i b)) :
    ∃ (ε : Fin D.r × Fin D.a ≃ Fin (D.r * D.e) × Fin D.n) (s : ℤˣ), ∀ l l',
      f (D.theta l l' G₀) = ((D.valueMatrix f y w l).submatrix id ε).det *
        ((D.valueMatrix f y w l').submatrix id ε).det * (s : ℤ) := by
  let ε : Fin D.r × Fin D.a ≃ Fin (D.r * D.e) × Fin D.n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fin, D.a_eq_mul]
    ring)
  let N : (Fin (D.r * D.e) → Fin D.r → k) → Matrix (Fin D.r × Fin D.a) (Fin D.r × Fin D.a) Q :=
    fun l ↦ (D.valueMatrix f y w l).submatrix id ε
  let τ : Equiv.Perm (Fin D.r × Fin D.a) :=
    ε.trans (((Equiv.refl _).prodCongr D.σ).trans ε.symm)
  refine ⟨ε, Equiv.Perm.sign τ, fun l l' ↦ ?_⟩
  have h : f.mapMatrix (Matrix.of fun p p' : Fin D.r × Fin D.a ↦
      ∑ i, algebraMap k R (l i p.1 * l' i p'.1) * D.eval i (G₀ p.2 p'.2)) =
      N l * ((N l').submatrix id τ).transpose := by
    ext p p'
    have h1 : ∀ i, f (D.eval i (G₀ p.2 p'.2)) =
        ∑ j, y i (((w p.2).1 : Fin D.n → T.P₀) j) * y i (((w p'.2).1 : Fin D.n → T.P₀) (D.σ j)) :=
      fun i ↦ by
        simp only [← map_mul, ← map_sum, ← hG.1]
        exact (hy i _).symm
    have h2 : ∀ z, ε (τ z) = ((ε z).1, D.σ (ε z).2) := fun z ↦ ε.apply_symm_apply _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id, N, valueMatrix,
      Matrix.of_apply, h2, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul, h1]
    rw [ε.sum_comp fun z ↦ f (algebraMap k R (l z.1 p.1)) *
      y z.1 (((w p.2).1 : Fin D.n → T.P₀) z.2) * (f (algebraMap k R (l' z.1 p'.1)) *
      y z.1 (((w p'.2).1 : Fin D.n → T.P₀) (D.σ z.2))), Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [theta, RingHom.map_det, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute']
  ring

/-- The determinant factors after a faithfully flat extension. -/
theorem exists_theta_eq {T : TwoChartTorsor H C R}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) :
    ∃ (Q : Type u) (_ : CommRing Q) (f : R →+* Q) (d : (Fin (D.r * D.e) → Fin D.r → k) → Q)
      (s : Q), Function.Injective f ∧ ∀ l l', f (D.theta l l' G₀) = d l * d l' * s := by
  obtain ⟨Q, _, _, _, hx⟩ := T.P₀.exists_forall_ringHom fun i ↦ (D.eval i).restrictScalars k
  choose y hy using hx
  obtain ⟨ε, s, h⟩ := D.exists_map_theta_eq hG hy
  exact ⟨Q, inferInstance, algebraMap R Q, _, _, FaithfulSMul.algebraMap_injective R Q, h⟩

/-- The determinants are multiplicative. -/
theorem theta_mul_theta {T : TwoChartTorsor H C R}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁)
    (l₁ l₂ l₃ l₄ : Fin (D.r * D.e) → Fin D.r → k) :
    D.theta l₁ l₂ G₀ * D.theta l₃ l₄ G₀ = D.theta l₁ l₄ G₀ * D.theta l₃ l₂ G₀ := by
  obtain ⟨Q, _, f, d, s, hf, hd⟩ := D.exists_theta_eq hG
  refine hf ?_
  simp only [map_mul, hd]
  ring

/-- The determinants are symmetric. -/
theorem theta_comm {T : TwoChartTorsor H C R}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) :
    D.theta l l' G₀ = D.theta l' l G₀ := by
  obtain ⟨Q, _, f, d, s, hf, hd⟩ := D.exists_theta_eq hG
  exact hf (by rw [hd, hd, mul_comm (d l)])

end BundleQuotient.Setting

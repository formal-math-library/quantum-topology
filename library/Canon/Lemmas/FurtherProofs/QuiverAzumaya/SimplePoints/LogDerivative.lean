/-
Logarithmic derivatives of the moment map of a quiver.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.MomentDeterminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-!
# Logarithmic derivatives of the moment map

If the trace pairing of a family of matrices with the logarithmic derivatives of the moment map at a
representation vanishes, then the family is an endomorphism of the representation.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver

/-- A homomorphism takes inverse matrices to inverse matrices. -/
theorem map_mul_map_inv {R : Type*} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {M : Matrix n n R} (hM : IsUnit M) : M.map f * M⁻¹.map f = 1 := by
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hM),
    Matrix.map_one f (map_zero f) (map_one f)]

section Derivative

variable {R : Type*} [CommRing R] [Algebra ℂ R] {f : R →ₐ[ℂ] ℂ} {δ : R →+ ℂ}
  (hδ : ∀ a b, δ (a * b) = f a * δ b + δ a * f b)

include hδ

/-- The derivative of a product of matrices. -/
theorem map_mul_derivative {l m n : Type*} [Fintype m] (M : Matrix l m R) (N : Matrix m n R) :
    (M * N).map δ = M.map f * N.map δ + M.map δ * N.map f := by
  ext i j
  simp [Matrix.mul_apply, hδ, Finset.sum_add_distrib]

/-- The derivative of the identity. -/
theorem map_one_derivative {n : Type*} [DecidableEq n] : (1 : Matrix n n R).map δ = 0 := by
  have h : δ 1 = 0 := by simpa using hδ 1 1
  ext i j
  rw [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp [h]

/-- The derivative of an inverse matrix. -/
theorem map_inv_derivative {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n R}
    (hM : IsUnit M) : M⁻¹.map δ = -(M⁻¹.map f * M.map δ * M⁻¹.map f) := by
  have h := map_mul_derivative hδ M M⁻¹
  have h' := mul_eq_one_comm.1 (map_mul_map_inv f hM)
  rw [Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).1 hM), map_one_derivative hδ] at h
  have h₂ := congrArg (M⁻¹.map f * ·) h
  simp only [Matrix.mul_zero, Matrix.mul_add, ← Matrix.mul_assoc, h', Matrix.one_mul] at h₂
  exact eq_neg_of_add_eq_zero_left h₂.symm

end Derivative

variable {Q : SourceTargetQuiver.{u, v}}

section Pairing

variable {R : Type*} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] ℂ) (δ : R →+ ℂ) {d : Q.I₀ → ℕ}
  [Fintype Q.I₀]

/-- The trace pairing of matrices `z` with the logarithmic derivatives of matrices `M`. -/
def logPairing (z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ)
    (M : ∀ v, Matrix (Fin (d v)) (Fin (d v)) R) : ℂ :=
  ∑ v, (z v * (M v)⁻¹.map f * (M v).map δ).trace

variable {f δ} (hδ : ∀ a b, δ (a * b) = f a * δ b + δ a * f b)

include hδ in
/-- The pairing with a product. -/
theorem logPairing_mul {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ}
    {M N : ∀ v, Matrix (Fin (d v)) (Fin (d v)) R} (hM : ∀ v, IsUnit (M v)) :
    logPairing f δ z (fun v => M v * N v) =
      logPairing f δ (fun v => (N v).map f * z v * (N v)⁻¹.map f) M + logPairing f δ z N := by
  simp only [logPairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h' := mul_eq_one_comm.1 (map_mul_map_inv f (hM v))
  rw [map_mul_derivative hδ, Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_add, Matrix.trace_add,
    add_comm]
  congr 1
  · rw [← Matrix.mul_assoc _ ((M v).map δ), Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((M v)⁻¹.map f), h', Matrix.one_mul]

end Pairing

section Algebra

/-- The trace of a product with a matrix unit in it. -/
theorem trace_mul_single_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (i : Fin m) (j : Fin n)
    (B : Matrix (Fin n) (Fin l) ℂ) : (A * Matrix.single i j (1 : ℂ) * B).trace = (B * A) j i := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_single]
  simp

/-- If two conditions on `z` and `w` hold for the pair `X`, `D`, they intertwine it. -/
theorem intertwines_of_factors {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ}
    {D : Matrix (Fin n) (Fin m) ℂ} {a a' z : Matrix (Fin m) (Fin m) ℂ}
    {b b' w : Matrix (Fin n) (Fin n) ℂ} (ha : a = 1 + X * D) (hb : b = 1 + D * X)
    (haa : a' * a = 1) (hbb : b' * b = 1) (h₁ : D * a' * z = w * b' * D)
    (h₂ : a' * z * X = X * w * b') : z * X = X * w ∧ w * D = D * z := by
  have haX : a * X = X * b := by
    rw [ha, hb, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hDa : D * a = b * D := by
    rw [ha, hb, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hX : a' * z * a * X = X * w := by
    rw [Matrix.mul_assoc _ a, haX, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc _ b', hbb,
      Matrix.mul_one]
  have hD : D * (a' * z * a) = w * D := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc _ D, hDa, Matrix.mul_assoc w,
      ← Matrix.mul_assoc b', hbb, Matrix.one_mul]
  have hz : z = a' * z * a := by
    have h : X * D * (a' * z * a) = a' * z * a * (X * D) := by
      rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, ← hX, Matrix.mul_assoc _ X]
    have h' : a * (a' * z * a) = a' * z * a * a := by
      conv_lhs => rw [ha, Matrix.add_mul, ← ha, h]
      conv_rhs => rw [ha, Matrix.mul_add, ← ha]
      rw [Matrix.one_mul, Matrix.mul_one]
    calc z = a * a' * z * (a * a') := by rw [mul_eq_one_comm.1 haa, Matrix.one_mul, Matrix.mul_one]
      _ = a * (a' * z * a) * a' := by simp only [Matrix.mul_assoc]
      _ = a' * z * a := by
        rw [h', Matrix.mul_assoc _ a a', mul_eq_one_comm.1 haa, Matrix.mul_one]
  rw [← hz] at hX hD
  exact ⟨hX, hD.symm⟩

/-- If two conditions on `z` hold for an invertible pair `A`, `D`, it commutes with both. -/
theorem commute_of_loop {B : Type*} [Ring B] {A A' D D' z : B} (hA : A * A' = 1) (hA' : A' * A = 1)
    (hD : D * D' = 1) (hD' : D' * D = 1) (h₁ : z * A' = A' * D' * A * z * A' * D)
    (h₂ : A' * D' * A * z * A' * D * A * D' = D' * A * z * A') : z * A = A * z ∧ z * D = D * z := by
  have h₃ : z * D' = D' * A * z * A' := by
    rw [← h₂, ← h₁, mul_assoc z, hA', mul_one]
  have h₄ : z * A' = A' * z := by
    calc z * A' = A' * (D' * A * z * A') * D := by rw [h₁]; noncomm_ring
      _ = A' * z * (D' * D) := by rw [← h₃]; noncomm_ring
      _ = A' * z := by rw [hD', mul_one]
  have h₅ : z * A = A * z := by
    calc z * A = A * (A' * z) * A := by rw [← mul_assoc, hA, one_mul]
      _ = A * z * (A' * A) := by rw [← h₄]; noncomm_ring
      _ = A * z := by rw [hA', mul_one]
  refine ⟨h₅, ?_⟩
  have h₆ : z * D' = D' * z := by
    rw [h₃, mul_assoc D', ← h₅, mul_assoc D', mul_assoc z, hA, mul_one]
  calc z * D = D * (D' * z) * D := by rw [← mul_assoc, hD, one_mul]
    _ = D * z * (D' * D) := by rw [← h₆]; noncomm_ring
    _ = D * z := by rw [hD', mul_one]

end Algebra

section Arrow

variable [DecidableEq Q.I₀] {R : Type*} [CommRing R] [Algebra ℂ R] {d : Q.I₀ → ℕ}

/-- The moment matrix of an arrow over a commutative ring. -/
def classicalMoment (G : Q.MatrixFamily d R) (e : Q.I₁) (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) R :=
  arrowMoment (1 : ℂ) G (fun e => (sourceFactor (1 : ℂ) G e)⁻¹)
    (fun e => (targetFactor (1 : ℂ) G e)⁻¹) v e

variable {G : Q.MatrixFamily d R} {f : R →ₐ[ℂ] ℂ} {δ : Q.Entry d → R →+ ℂ}
  (hδ : ∀ p a b, δ p (a * b) = f a * δ p b + δ p a * f b)
  {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ} {e : Q.I₁}
  (hs : IsUnit (sourceFactor (1 : ℂ) G e))

include hδ hs in
/-- The pairing for an arrow between different vertices. -/
theorem logPairing_edge [Fintype Q.I₀] (he : Q.s e ≠ Q.t e) (p : Q.Entry d) :
    logPairing f (δ p) z (classicalMoment G e) =
      (z (Q.t e) * (targetFactor (1 : ℂ) G e)⁻¹.map f *
          (targetFactor (1 : ℂ) G e).map (δ p)).trace -
        (z (Q.s e) * (sourceFactor (1 : ℂ) G e).map (δ p) *
          (sourceFactor (1 : ℂ) G e)⁻¹.map f).trace := by
  rw [logPairing, Fintype.sum_eq_add (Q.t e) (Q.s e) (Ne.symm he) fun v hv => ?_, sub_eq_add_neg]
  · have h₁ : classicalMoment G e (Q.t e) = targetFactor (1 : ℂ) G e := by
      rw [classicalMoment, arrowMoment, dif_neg he, dif_pos rfl]
      rfl
    have h₂ : classicalMoment G e (Q.s e) = (sourceFactor (1 : ℂ) G e)⁻¹ := by
      rw [classicalMoment, arrowMoment, dif_pos rfl, dif_neg (Ne.symm he)]
      rfl
    have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hs
    have h₃ := map_mul_map_inv f hs
    rw [h₁, h₂, Matrix.nonsing_inv_nonsing_inv _ hdet, map_inv_derivative (hδ p) hs,
      Matrix.mul_neg, Matrix.trace_neg]
    congr 3
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((sourceFactor (1 : ℂ) G e).map f), h₃, Matrix.one_mul]
  · have : classicalMoment G e v = 1 := by
      rw [classicalMoment, arrowMoment, dif_neg (Ne.symm hv.2), dif_neg (Ne.symm hv.1)]
    rw [this, map_one_derivative (hδ p), Matrix.mul_zero, Matrix.trace_zero]

end Arrow

section Generators

variable [DecidableEq Q.I₁] {R : Type*} [CommRing R] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d R}
  {δ : Q.Entry d → R →+ ℂ}
  (hgen : ∀ p x i j, δ p (G x i j) = (Pi.single p 1 : Q.Entry d → ℂ) ⟨x, (i, j)⟩)

include hgen

/-- The derivative of the matrix of an arrow along one of its entries. -/
theorem map_gen_same (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) : (G x).map (δ ⟨x, (i, j)⟩) = Matrix.single i j 1 := by
  ext k l
  rw [Matrix.map_apply, hgen, Pi.single_apply, Matrix.single_apply]
  exact if_congr (by simp [eq_comm]) rfl rfl

/-- The derivative of the matrix of an arrow along an entry of another one. -/
theorem map_gen_of_ne {x : Q.I₁ ⊕ Q.I₁} {p : Q.Entry d} (h : x ≠ p.1) : (G x).map (δ p) = 0 := by
  ext k l
  rw [Matrix.map_apply, hgen, Pi.single_apply, if_neg fun h' => h (congrArg Sigma.fst h'),
    Matrix.zero_apply]

end Generators

section Edge

variable [DecidableEq Q.I₀] [DecidableEq Q.I₁] [Fintype Q.I₀] {R : Type*} [CommRing R]
  [Algebra ℂ R] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d R} {f : R →ₐ[ℂ] ℂ} {δ : Q.Entry d → R →+ ℂ}
  (hδ : ∀ p a b, δ p (a * b) = f a * δ p b + δ p a * f b)
  (hgen : ∀ p x i j, δ p (G x i j) = (Pi.single p 1 : Q.Entry d → ℂ) ⟨x, (i, j)⟩)
  {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ} {e : Q.I₁}
  (hs : IsUnit (sourceFactor (1 : ℂ) G e)) (ht : IsUnit (targetFactor (1 : ℂ) G e))
  (h : ∀ p : Q.Entry d, Sum.elim id id p.1 = e →
    logPairing f (δ p) z (classicalMoment G e) = 0)

include hδ hgen hs ht h

/-- For an arrow between different vertices, if the pairing vanishes then `z` intertwines its
matrices. -/
theorem intertwines_of_edge (he : Q.s e ≠ Q.t e) :
    z (Q.doubledSource (.inl e)) * (G (.inl e)).map f =
        (G (.inl e)).map f * z (Q.doubledTarget (.inl e)) ∧
      z (Q.doubledSource (.inr e)) * (G (.inr e)).map f =
        (G (.inr e)).map f * z (Q.doubledTarget (.inr e)) := by
  obtain ⟨X, D, hX, hD, ha, hb⟩ := exists_factors (1 : ℂ) G he
  rw [one_smul] at ha hb
  have haa := mul_eq_one_comm.1 (map_mul_map_inv f hs)
  have hbb := mul_eq_one_comm.1 (map_mul_map_inv f ht)
  have hp : ∀ p : Q.Entry d, Sum.elim id id p.1 = e →
      (z (Q.t e) * (targetFactor (1 : ℂ) G e)⁻¹.map f *
        (D.map f * X.map (δ p) + D.map (δ p) * X.map f)).trace =
      (z (Q.s e) * (X.map f * D.map (δ p) + X.map (δ p) * D.map f) *
        (sourceFactor (1 : ℂ) G e)⁻¹.map f).trace := fun p hpe => by
    have h₁ := (logPairing_edge hδ hs he p).symm.trans (h p hpe)
    have h₂ : (sourceFactor (1 : ℂ) G e).map (δ p) =
        X.map f * D.map (δ p) + X.map (δ p) * D.map f := by
      rw [ha, Matrix.map_add (δ p) (map_add _), map_one_derivative (hδ p), zero_add,
        map_mul_derivative (hδ p)]
    have h₃ : (targetFactor (1 : ℂ) G e).map (δ p) =
        D.map f * X.map (δ p) + D.map (δ p) * X.map f := by
      rw [hb, Matrix.map_add (δ p) (map_add _), map_one_derivative (hδ p), zero_add,
        map_mul_derivative (hδ p)]
    rw [h₂, h₃] at h₁
    exact sub_eq_zero.1 h₁
  have := intertwines_of_factors (X := X.map f) (D := D.map f) (z := z (Q.s e)) (w := z (Q.t e))
    (a := (sourceFactor (1 : ℂ) G e).map f) (b := (targetFactor (1 : ℂ) G e).map f)
    (a' := (sourceFactor (1 : ℂ) G e)⁻¹.map f) (b' := (targetFactor (1 : ℂ) G e)⁻¹.map f)
    (by rw [ha, Matrix.map_add f (map_add _), Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_mul])
    (by rw [hb, Matrix.map_add f (map_add _), Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_mul]) haa hbb ?_ ?_
  · subst hX hD
    exact this
  · ext j i
    have h₁ := hp ⟨.inl e, (i, j)⟩ rfl
    have h₂ : X.map (δ ⟨.inl e, (i, j)⟩) = Matrix.single i j 1 :=
      hX ▸ map_gen_same hgen (.inl e) i j
    have h₃ : D.map (δ ⟨.inl e, (i, j)⟩) = 0 := hD ▸ map_gen_of_ne hgen (by simp)
    rw [h₂, h₃, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h₁
    have h₄ := trace_mul_single_mul (z (Q.t e) * (targetFactor (1 : ℂ) G e)⁻¹.map f * D.map f) i j 1
    have h₅ := trace_mul_single_mul (z (Q.s e)) i j (D.map f * (sourceFactor (1 : ℂ) G e)⁻¹.map f)
    rw [Matrix.mul_one, Matrix.one_mul] at h₄
    rw [← h₄, ← h₅]
    simpa only [Matrix.mul_assoc] using h₁.symm
  · ext j i
    have h₁ := hp ⟨.inr e, (i, j)⟩ rfl
    have h₂ : D.map (δ ⟨.inr e, (i, j)⟩) = Matrix.single i j 1 :=
      hD ▸ map_gen_same hgen (.inr e) i j
    have h₃ : X.map (δ ⟨.inr e, (i, j)⟩) = 0 := hX ▸ map_gen_of_ne hgen (by simp)
    rw [h₂, h₃, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h₁
    have h₄ := trace_mul_single_mul (z (Q.t e) * (targetFactor (1 : ℂ) G e)⁻¹.map f) i j (X.map f)
    have h₅ := trace_mul_single_mul (z (Q.s e) * X.map f) i j ((sourceFactor (1 : ℂ) G e)⁻¹.map f)
    rw [← Matrix.mul_assoc] at h₄ h₅
    rw [← h₄, ← h₅]
    simpa only [Matrix.mul_assoc] using h₁.symm

end Edge

section Loop

section Commutator

variable {R : Type*} [CommRing R] [Algebra ℂ R] {f : R →ₐ[ℂ] ℂ} {δ : R →+ ℂ}
  (hδ : ∀ a b, δ (a * b) = f a * δ b + δ a * f b) {n : ℕ} {A D : Matrix (Fin n) (Fin n) R}

include hδ in
/-- The logarithmic derivative of a commutator. -/
theorem inv_mul_map_commutator (hA : IsUnit A) (hD : IsUnit D) :
    (D * A⁻¹ * D⁻¹ * A)⁻¹.map f * (D * A⁻¹ * D⁻¹ * A).map δ =
      A⁻¹.map f * A.map δ -
        A⁻¹.map f * D.map f * A.map δ * A⁻¹.map f * D⁻¹.map f * A.map f +
      (A⁻¹.map f * D.map f * A.map f * D⁻¹.map f * D.map δ * A⁻¹.map f * D⁻¹.map f * A.map f -
        A⁻¹.map f * D.map δ * D⁻¹.map f * A.map f) := by
  have hA' := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have hD' := (Matrix.isUnit_iff_isUnit_det D).1 hD
  have h₁ : ∀ P, A.map f * (A⁻¹.map f * P) = P := fun P => by
    rw [← Matrix.mul_assoc, map_mul_map_inv f hA, Matrix.one_mul]
  have h₂ : ∀ P, D.map f * (D⁻¹.map f * P) = P := fun P => by
    rw [← Matrix.mul_assoc, map_mul_map_inv f hD, Matrix.one_mul]
  have h₃ : ∀ P, D⁻¹.map f * (D.map f * P) = P := fun P => by
    rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (map_mul_map_inv f hD), Matrix.one_mul]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hA', Matrix.nonsing_inv_nonsing_inv _ hD']
  simp only [map_mul_derivative hδ, map_inv_derivative hδ hA, map_inv_derivative hδ hD,
    Matrix.map_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, h₁, h₂, h₃]
  abel

/-- If the pairing of `z` with the logarithmic derivatives of a commutator vanishes, then `z`
commutes with both matrices. -/
theorem commute_of_trace_commutator {δ₁ δ₂ : Fin n → Fin n → R →+ ℂ}
    (hδ₁ : ∀ i j a b, δ₁ i j (a * b) = f a * δ₁ i j b + δ₁ i j a * f b)
    (hδ₂ : ∀ i j a b, δ₂ i j (a * b) = f a * δ₂ i j b + δ₂ i j a * f b)
    (hA : IsUnit A) (hD : IsUnit D)
    (h₁ : ∀ i j, A.map (δ₁ i j) = Matrix.single i j 1 ∧ D.map (δ₁ i j) = 0)
    (h₂ : ∀ i j, D.map (δ₂ i j) = Matrix.single i j 1 ∧ A.map (δ₂ i j) = 0)
    {z : Matrix (Fin n) (Fin n) ℂ}
    (t₁ : ∀ i j, (z * ((D * A⁻¹ * D⁻¹ * A)⁻¹.map f *
      (D * A⁻¹ * D⁻¹ * A).map (δ₁ i j))).trace = 0)
    (t₂ : ∀ i j, (z * ((D * A⁻¹ * D⁻¹ * A)⁻¹.map f *
      (D * A⁻¹ * D⁻¹ * A).map (δ₂ i j))).trace = 0) :
    z * A.map f = A.map f * z ∧ z * D.map f = D.map f * z := by
  refine commute_of_loop (map_mul_map_inv f hA) (mul_eq_one_comm.1 (map_mul_map_inv f hA))
    (map_mul_map_inv f hD) (mul_eq_one_comm.1 (map_mul_map_inv f hD)) ?_ ?_
  · ext j i
    have h₃ := t₁ i j
    rw [inv_mul_map_commutator (hδ₁ i j) hA hD, (h₁ i j).1, (h₁ i j).2] at h₃
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, add_zero, Matrix.mul_sub,
      Matrix.trace_sub] at h₃
    have h₄ := trace_mul_single_mul (z * A⁻¹.map f) i j 1
    have h₅ := trace_mul_single_mul (z * A⁻¹.map f * D.map f) i j
      (A⁻¹.map f * D⁻¹.map f * A.map f)
    rw [Matrix.mul_one, Matrix.one_mul] at h₄
    simp only [Matrix.mul_assoc] at h₃ h₄ h₅ ⊢
    rw [← h₄, ← h₅]
    exact sub_eq_zero.1 h₃
  · ext j i
    have h₃ := t₂ i j
    rw [inv_mul_map_commutator (hδ₂ i j) hA hD, (h₂ i j).1, (h₂ i j).2] at h₃
    simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero, zero_add, Matrix.mul_sub,
      Matrix.trace_sub] at h₃
    have h₄ := trace_mul_single_mul (z * A⁻¹.map f * D.map f * A.map f * D⁻¹.map f) i j
      (A⁻¹.map f * D⁻¹.map f * A.map f)
    have h₅ := trace_mul_single_mul (z * A⁻¹.map f) i j (D⁻¹.map f * A.map f)
    simp only [Matrix.mul_assoc] at h₃ h₄ h₅ ⊢
    rw [← h₄, ← h₅]
    exact sub_eq_zero.1 h₃

end Commutator

/-- Matrices between equal vertices, read as square ones. -/
theorem mul_submatrix_cast_iff {d : Q.I₀ → ℕ} {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ}
    {x y : Q.I₀} (h : x = y) (A : Matrix (Fin (d x)) (Fin (d y)) ℂ)
    (D : Matrix (Fin (d y)) (Fin (d x)) ℂ) :
    (z x * A.submatrix id (Fin.cast (congrArg d h)) =
      A.submatrix id (Fin.cast (congrArg d h)) * z x ↔ z x * A = A * z y) ∧
    (z x * atVertexMatrix h.symm (D.submatrix id (Fin.cast (congrArg d h.symm))) =
      atVertexMatrix h.symm (D.submatrix id (Fin.cast (congrArg d h.symm))) * z x ↔
      z y * D = D * z x) := by
  subst h
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Matrix units between equal vertices, read as square matrices. -/
theorem single_submatrix_cast {d : Q.I₀ → ℕ} {x y : Q.I₀} (h : x = y) (i j : Fin (d x)) :
    (Matrix.single i (Fin.cast (congrArg d h) j) (1 : ℂ)).submatrix id
        (Fin.cast (congrArg d h)) = Matrix.single i j 1 ∧
      atVertexMatrix h.symm ((Matrix.single (Fin.cast (congrArg d h) i) j (1 : ℂ)).submatrix id
        (Fin.cast (congrArg d h.symm))) = Matrix.single i j 1 := by
  subst h
  exact ⟨rfl, rfl⟩

variable {R : Type*} [CommRing R] {d : Q.I₀ → ℕ}

theorem atVertexMatrix_inv {x v : Q.I₀} (h : x = v) (M : Matrix (Fin (d x)) (Fin (d x)) R) :
    atVertexMatrix h M⁻¹ = (atVertexMatrix h M)⁻¹ := by
  subst h
  rfl

theorem isUnit_atVertexMatrix {x v : Q.I₀} (h : x = v) {M : Matrix (Fin (d x)) (Fin (d x)) R}
    (hM : IsUnit M) : IsUnit (atVertexMatrix h M) := by
  subst h
  exact hM

variable [DecidableEq Q.I₀] [DecidableEq Q.I₁] [Fintype Q.I₀] [Algebra ℂ R]
  {G : Q.MatrixFamily d R} {f : R →ₐ[ℂ] ℂ}
  {δ : Q.Entry d → R →+ ℂ} (hδ : ∀ p a b, δ p (a * b) = f a * δ p b + δ p a * f b)
  (hgen : ∀ p x i j, δ p (G x i j) = (Pi.single p 1 : Q.Entry d → ℂ) ⟨x, (i, j)⟩)
  {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ} {e : Q.I₁}
  (hs : IsUnit (sourceFactor (1 : ℂ) G e)) (ht : IsUnit (targetFactor (1 : ℂ) G e))
  (h : ∀ p : Q.Entry d, Sum.elim id id p.1 = e →
    logPairing f (δ p) z (classicalMoment G e) = 0)

include hδ hgen hs ht h

/-- For a loop, if the pairing vanishes then `z` intertwines its matrices. -/
theorem intertwines_of_loop (he : Q.s e = Q.t e) :
    z (Q.doubledSource (.inl e)) * (G (.inl e)).map f =
        (G (.inl e)).map f * z (Q.doubledTarget (.inl e)) ∧
      z (Q.doubledSource (.inr e)) * (G (.inr e)).map f =
        (G (.inr e)).map f * z (Q.doubledTarget (.inr e)) := by
  set A := sourceFactor (1 : ℂ) G e with hA
  set D := atVertexMatrix he.symm (targetFactor (1 : ℂ) G e) with hD
  have hDu : IsUnit D := isUnit_atVertexMatrix he.symm ht
  have hA' : A = (G (.inl e)).submatrix id (Fin.cast (congrArg d he)) := dif_pos he
  have hD' : D = atVertexMatrix he.symm
    ((G (.inr e)).submatrix id (Fin.cast (congrArg d he.symm))) := by
      rw [hD]
      exact congrArg _ (dif_pos he)
  have hm : classicalMoment G e (Q.s e) = D * A⁻¹ * D⁻¹ * A := by
    rw [classicalMoment, arrowMoment, dif_pos rfl, dif_pos he.symm, atVertexMatrix_inv he.symm]
    rfl
  have hp : ∀ p : Q.Entry d, Sum.elim id id p.1 = e →
      (z (Q.s e) * ((D * A⁻¹ * D⁻¹ * A)⁻¹.map f * (D * A⁻¹ * D⁻¹ * A).map (δ p))).trace = 0 :=
    fun p hpe => by
      rw [← Matrix.mul_assoc, ← hm, ← h p hpe, logPairing]
      symm
      refine Finset.sum_eq_single (Q.s e) (fun v _ hv => ?_)
        fun h => absurd (Finset.mem_univ _) h
      have : classicalMoment G e v = 1 := by
        rw [classicalMoment, arrowMoment, dif_neg (Ne.symm hv),
          dif_neg fun h => hv (h.symm.trans he.symm)]
      rw [this, map_one_derivative (hδ p), Matrix.mul_zero, Matrix.trace_zero]
  have h₁ : ∀ i j, A.map (δ ⟨.inl e, (i, Fin.cast (congrArg d he) j)⟩) = Matrix.single i j 1 ∧
      D.map (δ ⟨.inl e, (i, Fin.cast (congrArg d he) j)⟩) = 0 := fun i j => by
    refine ⟨?_, ?_⟩
    · rw [hA']
      exact (congrArg (fun M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) ℂ =>
        M.submatrix id (Fin.cast (congrArg d he))) (map_gen_same hgen (.inl e) i _)).trans
          (single_submatrix_cast he i j).1
    · rw [hD']
      exact congrArg (fun M : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) ℂ =>
        atVertexMatrix he.symm (M.submatrix id (Fin.cast (congrArg d he.symm))))
        (map_gen_of_ne hgen (x := .inr e) (by simp))
  have h₂ : ∀ i j, D.map (δ ⟨.inr e, (Fin.cast (congrArg d he) i, j)⟩) = Matrix.single i j 1 ∧
      A.map (δ ⟨.inr e, (Fin.cast (congrArg d he) i, j)⟩) = 0 := fun i j => by
    refine ⟨?_, ?_⟩
    · rw [hD']
      exact (congrArg (fun M : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) ℂ =>
        atVertexMatrix he.symm (M.submatrix id (Fin.cast (congrArg d he.symm))))
        (map_gen_same hgen (.inr e) _ j)).trans (single_submatrix_cast he i j).2
    · rw [hA']
      exact congrArg (fun M : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) ℂ =>
        M.submatrix id (Fin.cast (congrArg d he))) (map_gen_of_ne hgen (x := .inl e) (by simp))
  obtain ⟨h₃, h₄⟩ := commute_of_trace_commutator (f := f) (fun i j => hδ _) (fun i j => hδ _) hs hDu
    h₁ h₂ (fun i j => hp _ rfl) fun i j => hp _ rfl
  rw [hA'] at h₃
  rw [hD'] at h₄
  exact ⟨(mul_submatrix_cast_iff he ((G (.inl e)).map f) ((G (.inr e)).map f)).1.1 h₃,
    (mul_submatrix_cast_iff he ((G (.inl e)).map f) ((G (.inr e)).map f)).2.1 h₄⟩

end Loop

end FurtherProofs.QuiverAzumaya

end

import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# The root character and coordinate of the upper triangular subgroup of `GL₂`

On the upper triangular matrices `[[p, q], [0, r]]` the positive root is `p / r`, and `q / r` is
a crossed homomorphism for it that vanishes on the diagonal and has derivative `1` at the
elementary matrix at `(0, 1)`.

## Main definitions

* `HopfAlgebra.GLTwoBorelTorus.rootPinning`: `GL₂` pinned by that elementary matrix.
* `HopfAlgebra.GLTwoBorelTorus.rootChar`, `HopfAlgebra.GLTwoBorelTorus.rootCoord`: the two
  functions.
-/

noncomputable section

open scoped TensorProduct
open AddMonoidAlgebra HopfPoint

namespace HopfAlgebra.GLTwoBorelTorus

open PointDerivation

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `GL₂` pinned by the elementary matrix at `(0, 1)`. -/
def rootPinning [CharZero k] : Pinning k (G k) (ℤ × ℤ) where
  toBorelTorus := glTwo k
  rootVector χ := if χ = (1, -1) then unitTangent 0 1 else 0
  rootVector_mem χ := by
    split_ifs with h
    · rw [h]
      simpa [e] using unitTangent_mem_weightSpace (k := k) 0 1
    · exact zero_mem _
  rootVector_ne_zero_iff χ := by
    rw [show χ ∈ (glTwo k).simpleRoots ↔ χ = (1, -1) from simple_iff]
    split_ifs with h
    · simp [h, unitTangent_ne_zero]
    · simp [h]

/-- The inverse of the lower diagonal entry, away from the lower triangular ones. -/
def lowerInv : G k :=
  (1 : k) ⊗ₜ[k] (GLTwo.x 0 0 * GLTwo.dinv : GLTwo k)

/-- The matrix entries as functions on the upper triangular matrices. -/
def borelEntry (i j : Fin 2) : G k ⧸ (glTwo k).borel :=
  Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] GLTwo.x i j)

/-- The positive root on the upper triangular matrices. -/
def rootChar : G k ⧸ (glTwo k).borel :=
  borelEntry k 0 0 * Ideal.Quotient.mk _ (lowerInv k)

/-- The coordinate `q / r`, as a function on `GL₂`. -/
def rootCoordFun : G k :=
  (1 : k) ⊗ₜ[k] GLTwo.x 0 1 * lowerInv k

/-- The additive coordinate on the upper triangular matrices. -/
def rootCoord : G k ⧸ (glTwo k).borel :=
  Ideal.Quotient.mk _ (rootCoordFun k)

theorem borelEntry_one_zero : borelEntry k 1 0 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))

theorem borelEntry_one_one_mul :
    borelEntry k 1 1 * Ideal.Quotient.mk _ (lowerInv k) = 1 := by
  have h := congrArg (fun a : GLTwo k => (Ideal.Quotient.mk (glTwo k).borel)
    ((1 : k) ⊗ₜ[k] a)) (GLTwo.det_mul_dinv (k := k))
  have hmul : ∀ a b : GLTwo k, (Ideal.Quotient.mk (glTwo k).borel) ((1 : k) ⊗ₜ[k] (a * b)) =
      Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] a) * Ideal.Quotient.mk _ ((1 : k) ⊗ₜ[k] b) := fun a b => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp only [hmul, TensorProduct.tmul_sub, map_sub] at h
  rw [lowerInv, hmul, borelEntry]
  have h0 := borelEntry_one_zero k
  rw [borelEntry] at h0
  rw [h0, mul_zero, sub_zero, ← Algebra.TensorProduct.one_def, map_one] at h
  rw [← h]
  ring

theorem comul_borelEntry (i j : Fin 2) :
    Coalgebra.comul (R := k) (borelEntry k i j) =
      ∑ l, borelEntry k i l ⊗ₜ[k] borelEntry k l j := by
  have h := CoalgHomClass.map_comp_comul_apply
    (Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel) ((1 : k) ⊗ₜ[k] GLTwo.x i j)
  rw [GLTwo.comul_one_tmul_x, map_sum] at h
  exact h.symm

theorem comul_borelEntry_one_one :
    Coalgebra.comul (R := k) (borelEntry k 1 1) = borelEntry k 1 1 ⊗ₜ[k] borelEntry k 1 1 := by
  rw [comul_borelEntry, Fin.sum_univ_two, borelEntry_one_zero, TensorProduct.zero_tmul, zero_add]

theorem comul_lowerInv :
    Coalgebra.comul (R := k) (Ideal.Quotient.mk (glTwo k).borel (lowerInv k)) =
      Ideal.Quotient.mk _ (lowerInv k) ⊗ₜ[k] Ideal.Quotient.mk _ (lowerInv k) := by
  have h1 : Coalgebra.comul (R := k) (borelEntry k 1 1) *
      Coalgebra.comul (R := k) (Ideal.Quotient.mk (glTwo k).borel (lowerInv k)) = 1 := by
    rw [← Bialgebra.comul_mul, borelEntry_one_one_mul, Bialgebra.comul_one]
  have h2 : (Ideal.Quotient.mk (glTwo k).borel (lowerInv k) ⊗ₜ[k]
      Ideal.Quotient.mk (glTwo k).borel (lowerInv k)) *
        Coalgebra.comul (R := k) (borelEntry k 1 1) = 1 := by
    rw [comul_borelEntry_one_one, Algebra.TensorProduct.tmul_mul_tmul, mul_comm _ (borelEntry k 1 1),
      borelEntry_one_one_mul, Algebra.TensorProduct.one_def]
  exact (left_inv_eq_right_inv h2 h1).symm

/-- The root is a character. -/
theorem comul_rootChar :
    Coalgebra.comul (R := k) (rootChar k) = rootChar k ⊗ₜ[k] rootChar k := by
  rw [rootChar, Bialgebra.comul_mul, comul_lowerInv, comul_borelEntry, Fin.sum_univ_two,
    borelEntry_one_zero, TensorProduct.tmul_zero, add_zero, Algebra.TensorProduct.tmul_mul_tmul]

/-- The coordinate is a crossed homomorphism for the root. -/
theorem comul_rootCoord :
    Coalgebra.comul (R := k) (rootCoord k) =
      rootChar k ⊗ₜ[k] rootCoord k + rootCoord k ⊗ₜ[k] 1 := by
  have h : rootCoord k = borelEntry k 0 1 * Ideal.Quotient.mk _ (lowerInv k) := map_mul _ _ _
  rw [h, Bialgebra.comul_mul, comul_lowerInv, comul_borelEntry, Fin.sum_univ_two, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    borelEntry_one_one_mul, rootChar]

omit [IsAlgClosed k] in
theorem torus_lowerInv :
    diagAlgHom k (lowerInv k) = single ((0, -1) : ℤ × ℤ) 1 := by
  have h := congrArg (fun a : GLTwo k => diagAlgHom k ((1 : k) ⊗ₜ[k] a))
    (GLTwo.det_mul_dinv (k := k))
  have hmul : ∀ a b : GLTwo k, diagAlgHom k ((1 : k) ⊗ₜ[k] (a * b)) =
      diagAlgHom k (1 ⊗ₜ a) * diagAlgHom k (1 ⊗ₜ b) := fun a b => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp only [hmul, TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one,
    diagAlgHom_x] at h
  simp only [diagEntry, e, zero_ne_one, one_ne_zero, reduceIte, single_mul_single,
    mul_zero, sub_zero, one_mul, Prod.mk_add_mk, zero_add, add_zero] at h
  rw [lowerInv, hmul, diagAlgHom_x]
  have h' := congrArg (fun f => single ((0, -1) : ℤ × ℤ) (1 : k) * f) h
  simpa [diagEntry, e, ← mul_assoc, single_mul_single] using h'

theorem torus_mk (a : G k) :
    Ideal.Quotient.liftₐ (glTwo k).borel ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))
      (glTwo k).borel_le_ker_torus (Ideal.Quotient.mk _ a) = diagAlgHom k a :=
  Ideal.Quotient.lift_mk _ _ _

/-- The root character restricts to `(1, -1)`. -/
theorem torus_rootChar :
    Ideal.Quotient.liftₐ (glTwo k).borel ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))
      (glTwo k).borel_le_ker_torus (rootChar k) = single ((1, -1) : ℤ × ℤ) 1 := by
  rw [rootChar, map_mul, borelEntry, torus_mk, torus_mk, torus_lowerInv, diagAlgHom_x]
  simp [diagEntry, e, single_mul_single]

/-- The coordinate vanishes on the diagonal. -/
theorem torus_rootCoord :
    Ideal.Quotient.liftₐ (glTwo k).borel ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))
      (glTwo k).borel_le_ker_torus (rootCoord k) = 0 := by
  rw [rootCoord, torus_mk, rootCoordFun, map_mul, diagAlgHom_x, diagEntry, if_neg (by decide), zero_mul]

omit [IsAlgClosed k] in
theorem counit_lowerInv : Coalgebra.counit (R := k) (lowerInv k) = 1 := by
  have h := congrArg (fun a : GLTwo k => Coalgebra.counit (R := k) ((1 : k) ⊗ₜ[k] a))
    (GLTwo.det_mul_dinv (k := k))
  simp only [TensorProduct.counit_tmul, Bialgebra.counit_mul, map_sub, GLTwo.counit_x,
    Bialgebra.counit_one, CommSemiring.counit_apply] at h
  simp only [lowerInv, TensorProduct.counit_tmul, Bialgebra.counit_mul, GLTwo.counit_x,
    CommSemiring.counit_apply]
  simpa using h

/-- The derivative of a function that agrees with the coordinate on the upper triangular matrices
is `1` at the elementary matrix. -/
theorem toForm_rootCoord {b : G k} (hb : Ideal.Quotient.mk _ b = rootCoord k) :
    toForm k (G k) (unitTangent 0 1) b = 1 := by
  have h0 := mem_borelLie_iff.2 (entry_unitTangent (k := k) 1 0 0 1 |>.trans (if_neg (by decide)))
  have h1 := (BorelTorus.mem_borelLie (glTwo k)).1 h0 _ (Ideal.Quotient.eq.1 hb)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1, rootCoordFun, toForm_mul, counit_lowerInv]
  have h2 := entry_unitTangent (k := k) 0 1 0 1
  rw [if_pos ⟨rfl, rfl⟩, entry] at h2
  rw [h2]
  simp [GLTwo.counit_x]

end HopfAlgebra.GLTwoBorelTorus

end

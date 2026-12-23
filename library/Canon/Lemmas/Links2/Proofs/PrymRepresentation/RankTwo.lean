import Canon.Lemmas.Links2.PrymRepresentation.Surface
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Prym
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrices of the Prym representation in genus one and two

The action of the automorphisms of a surface group of genus one or two by integer matrices of order
two, through twisted cocycles, is the Prym representation of the sign in matrix form.

## Main results

* `Published2.Links.PrymRepresentation.signStabilizer_eq`: the automorphisms are the same.
* `Published2.Links.PrymRepresentation.exists_basis_toMatrix`: so are the matrices.
-/

open Matrix Published2.Prym Published2.Links.Prym Surface.surfaceGroup

namespace Published2.Links.PrymRepresentation

variable {m : ℕ}

/-- The automorphisms that act by matrices are those that preserve the sign. -/
theorem signStabilizer_eq : signStabilizer (m := m) = stabilizer twistSign :=
  rfl

/-- Every class of the covering given by the sign is the restriction of a twisted cocycle. -/
theorem exists_isTwistedCocycle (f : isotypicPart (twistSign (m := m))) :
    ∃ c, IsTwistedCocycle c ∧ ∀ x : (twistSign (m := m)).ker, f.1 (.ofMul x) = c x.1 := by
  by_cases h : ∃ t, twistSign (m := m) t = -1
  · obtain ⟨t, ht⟩ := h
    obtain ⟨c, hc, rfl, -⟩ := exists_crossed f ht
    exact ⟨c, hc, fun _ => rfl⟩
  · have h1 (x) : twistSign (m := m) x = 1 :=
      (Int.units_eq_one_or _).resolve_right fun hx => h ⟨x, hx⟩
    refine ⟨fun x => f.1 (.ofMul ⟨x, h1 x⟩), fun x y => ?_, fun _ => rfl⟩
    rw [h1, Units.val_one, one_mul, ← map_add]
    rfl

/-- In genus one and two, in a basis of the lattice of the covering, the matrix of an automorphism
is the transpose of the one by which its inverse acts in the Prym representation of the sign. -/
theorem exists_basis_toMatrix (hm : m ≤ 1) :
    ∃ b : Module.Basis (Fin 2) ℤ (isotypicPart (twistSign (m := m))), ∀ α : stabilizer twistSign,
      prymHom hm ⟨α.1, α.2⟩ = (LinearMap.toMatrix b b (representation twistSign α⁻¹))ᵀ := by
  let A : (twistSign (m := m)).ker := ⟨genA (Fin.last m), by simp [twistSign]⟩
  let B : (twistSign (m := m)).ker := ⟨genB (Fin.last m), by simp [twistSign]⟩
  let c (a b : ℤ) : isotypicPart (twistSign (m := m)) :=
    ofCrossed twistSign (cocycle a b) (isTwistedCocycle_cocycle a b)
  have hc (a b : ℤ) (x : (twistSign (m := m)).ker) : (c a b).1 (.ofMul x) = cocycle a b x.1 := rfl
  let e : isotypicPart (twistSign (m := m)) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun f := ![f.1 (.ofMul A), f.1 (.ofMul B)]
      map_add' f g := by ext i; fin_cases i <;> rfl
      map_smul' r f := by ext i; fin_cases i <;> rfl
      invFun v := v 0 • c 1 0 + v 1 • c 0 1
      left_inv f := by
        obtain ⟨d, hd, hfd⟩ := exists_isTwistedCocycle f
        refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
        have h := hd.eq_combination hm x.toMul.2
        rw [← hfd A, ← hfd B, ← hfd x.toMul] at h
        exact h.symm
      right_inv v := by
        ext i
        fin_cases i
        · have h : v 0 * cocycle 1 0 A.1 + v 1 * cocycle 0 1 A.1 = v 0 := by simp [A]
          exact h
        · have h : v 0 * cocycle 1 0 B.1 + v 1 * cocycle 0 1 B.1 = v 1 := by simp [B]
          exact h }
  refine ⟨.ofEquivFun e, fun α => ?_⟩
  ext i j
  rw [transpose_apply, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply]
  have h0 : Module.Basis.ofEquivFun e 0 = c 1 0 := by
    rw [Module.Basis.coe_ofEquivFun]
    show (Pi.single 0 1 : Fin 2 → ℤ) 0 • c 1 0 + (Pi.single 0 1 : Fin 2 → ℤ) 1 • c 0 1 = _
    simp
  have h1 : Module.Basis.ofEquivFun e 1 = c 0 1 := by
    rw [Module.Basis.coe_ofEquivFun]
    show (Pi.single 1 1 : Fin 2 → ℤ) 0 • c 1 0 + (Pi.single 1 1 : Fin 2 → ℤ) 1 • c 0 1 = _
    simp
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, h0, h1] <;> fin_cases j <;> rfl

end Published2.Links.PrymRepresentation

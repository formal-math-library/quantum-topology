/-
Exchanges of the slopes of collapsed edges.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Null
import Canon.Lemmas.Jacobi.Strands.Collision.Shift
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Exchanging the slopes of two collapsed edges

At a vertex with two collapsed edges the reflection `x ↦ y + w - x` in the midpoint of their other
ends exchanges the differences along them up to sign, and fixes the collapsed configurations.  So
exchanging the slopes of the two edges changes the sign of the determinant, keeps the limiting
configuration and reflects the first-order configuration, with no computation in the other edges.

## Main definitions

* `Jacobi.Strands.SlopeSystem.Exchange`: a reflection with these properties.

## Main results

* `Jacobi.Strands.SlopeSystem.Exchange.det_mul`
* `Jacobi.Strands.SlopeSystem.Exchange.solve_eq`
* `Jacobi.Strands.SlopeSystem.Exchange.apply_solve_shift`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace Jacobi.Strands.SlopeSystem

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- An affine map that exchanges the equations of `Z` up to sign, together with their moving
constants, and fixes the directions `V` of the configurations collapsed on `Z`. -/
structure Exchange (S : SlopeSystem H) (a b : H → ℝ) (Z : Finset H)
    (V : Submodule ℝ (H → ℝ)) where
  /-- The reflection. -/
  map : (H → ℝ) →ᵃ[ℝ] (H → ℝ)
  /-- The permutation of the equations. -/
  perm : Equiv.Perm H
  /-- The signs. -/
  sign : H → ℝ
  /-- The velocity of the reflection in the moving parameter. -/
  move : H → ℝ
  sign_ne : ∀ h, sign h ≠ 0
  perm_of_not_mem : ∀ h ∉ Z, perm h = h
  num_map : ∀ h ∈ Z, ∀ x, S.num h (map x) = sign h * S.num (perm h) x
  den_map : ∀ h ∈ Z, ∀ x, S.den h (map x) = sign h * S.den (perm h) x
  shift_num_map : ∀ h ∈ Z, (S.num h).linear move + a h = sign h * a (perm h)
  shift_den_map : ∀ h ∈ Z, (S.den h).linear move + b h = sign h * b (perm h)
  linear_map : ∀ v ∈ V, map.linear v = v

namespace Exchange

variable {S : SlopeSystem H} {a b : H → ℝ} {Z : Finset H} {V : Submodule ℝ (H → ℝ)}
  (E : S.Exchange a b Z V)

omit [Fintype H] [DecidableEq H] in
/-- The permutation keeps the collapsed equations. -/
theorem perm_mem {h : H} (hh : h ∈ Z) : E.perm h ∈ Z := by
  by_contra hne
  have := E.perm.injective (E.perm_of_not_mem _ hne)
  exact hne (this.symm ▸ hh)

omit [Fintype H] [DecidableEq H] in
/-- The linear part of a numerator on a reflected direction. -/
theorem linear_num_map {h : H} (hh : h ∈ Z) (v : H → ℝ) :
    (S.num h).linear (E.map.linear v) = E.sign h * (S.num (E.perm h)).linear v := by
  have e : ∀ x, (S.num h).comp E.map x = (E.sign h • S.num (E.perm h)) x := E.num_map h hh
  exact LinearMap.congr_fun (congrArg AffineMap.linear (AffineMap.ext e)) v

omit [Fintype H] [DecidableEq H] in
/-- The linear part of a denominator on a reflected direction. -/
theorem linear_den_map {h : H} (hh : h ∈ Z) (v : H → ℝ) :
    (S.den h).linear (E.map.linear v) = E.sign h * (S.den (E.perm h)).linear v := by
  have e : ∀ x, (S.den h).comp E.map x = (E.sign h • S.den (E.perm h)) x := E.den_map h hh
  exact LinearMap.congr_fun (congrArg AffineMap.linear (AffineMap.ext e)) v

omit [Fintype H] [DecidableEq H] in
/-- A row of the exchanged system on a reflected direction. -/
theorem row_map {h : H} (hh : h ∈ Z) (u v : H → ℝ) :
    (S.num h).linear (E.map.linear v) - (u ∘ E.perm) h * (S.den h).linear (E.map.linear v) =
      E.sign h * ((S.num (E.perm h)).linear v - u (E.perm h) * (S.den (E.perm h)).linear v) := by
  rw [E.linear_num_map hh, E.linear_den_map hh, Function.comp_apply]
  ring

/-- The exchange multiplies the determinant by the ratio of the signs. -/
theorem det_mul {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0)
    (hdim : Module.finrank ℝ V + Z.card = Fintype.card H) :
    (S.matrix (u ∘ E.perm)).det * LinearMap.det E.map.linear =
      (∏ h ∈ Z, E.sign h) * ((Equiv.Perm.sign E.perm : ℤ) : ℝ) * (S.matrix u).det := by
  classical
  set M := S.matrix u
  set M' := S.matrix (u ∘ E.perm)
  set R := LinearMap.toMatrix' E.map.linear
  have hR : ∀ v, R.mulVec v = E.map.linear v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  set L := M' * R * M⁻¹
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu)
  have hinv' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu)
  set D : H → ℝ := fun h => if h ∈ Z then E.sign h else 1
  set P : Matrix H H ℝ := E.perm.toPEquiv.toMatrix
  have hP : ∀ i j, P i j = if E.perm i = j then (1 : ℝ) else 0 := fun i j => by
    simp [P, PEquiv.toMatrix_apply, eq_comm]
  have hZ : ∀ i ∈ Z, ∀ j, L i j = E.sign i * P i j := fun i hi j => by
    have : L.mulVec (Pi.single j 1) i = E.sign i * P i j := by
      set v := M⁻¹.mulVec (Pi.single j (1 : ℝ))
      rw [show L.mulVec (Pi.single j 1) = M'.mulVec (R.mulVec v) by
        simp only [L, v, Matrix.mulVec_mulVec, Matrix.mul_assoc], hR, matrix_mulVec, E.row_map hi u,
        ← matrix_mulVec, Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec, hP, Pi.single_apply]
    simpa [Matrix.mulVec_single] using this
  have hrest : ∀ i ∉ Z, ∀ j ∉ Z, L i j = P i j := fun i hi j hj => by
    have : L.mulVec (Pi.single j 1) i = P i j := by
      set v := M⁻¹.mulVec (Pi.single j (1 : ℝ))
      have hv : v ∈ V := S.mem_of_collapsed_rows Z hu V hV hdim fun h hh => by
        have := S.matrix_mulVec u v h
        rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec,
          Pi.single_eq_of_ne (fun e : h = j => hj (by rwa [← e]))] at this
        linarith
      rw [show L.mulVec (Pi.single j 1) = M'.mulVec (R.mulVec v) by
        simp only [L, v, Matrix.mulVec_mulVec, Matrix.mul_assoc], hR, E.linear_map v hv, matrix_mulVec,
        Function.comp_apply, E.perm_of_not_mem i hi, ← matrix_mulVec, Matrix.mulVec_mulVec, hinv',
        Matrix.one_mulVec, hP, E.perm_of_not_mem i hi, Pi.single_apply]
    simpa [Matrix.mulVec_single] using this
  have key : L.det = (Matrix.diagonal D * P).det := by
    have hN : ∀ i j, (Matrix.diagonal D * P) i j = D i * P i j := fun i j => by
      rw [Matrix.diagonal_mul]
    have h₁ : ∀ i, i ∈ Z → ∀ j, j ∉ Z → P i j = 0 := fun i hi j hj => by
      rw [hP, if_neg]
      rintro rfl
      exact hj (E.perm_mem hi)
    rw [Matrix.twoBlockTriangular_det' L (· ∈ Z) (fun i hi j hj => by rw [hZ i hi, h₁ i hi j hj,
        mul_zero]),
      Matrix.twoBlockTriangular_det' (Matrix.diagonal D * P) (· ∈ Z)
        (fun i hi j hj => by rw [hN, h₁ i hi j hj, mul_zero])]
    congr 2
    · ext i j
      simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
      rw [hZ i i.2, hN]
      simp [D, i.2]
    · ext i j
      simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply]
      rw [hrest i i.2 j j.2, hN]
      simp [D, i.2]
  have hL : L.det * M.det = M'.det * R.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [← LinearMap.det_toMatrix' E.map.linear, ← hL, key, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_permutation, Finset.prod_ite_mem_eq]

/-- The exchanged system is not singular. -/
theorem det_ne_zero {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0)
    (hdim : Module.finrank ℝ V + Z.card = Fintype.card H) :
    (S.matrix (u ∘ E.perm)).det ≠ 0 := by
  intro h0
  have := E.det_mul hu hV hdim
  rw [h0, zero_mul] at this
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun h _ => E.sign_ne h) ?_) hu this.symm
  exact Int.cast_ne_zero.2 (Units.ne_zero _)

/-- A configuration collapsed on `Z` is not moved by the exchange of the slopes. -/
theorem solve_eq {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (hu' : (S.matrix (u ∘ E.perm)).det ≠ 0)
    (hx : ∀ h ∈ Z, S.num h (S.solve u) = 0 ∧ S.den h (S.solve u) = 0) :
    S.solve (u ∘ E.perm) = S.solve u := by
  have hu₀ := (S.mulVec_eq_target_iff u _).1 (S.mulVec_solve hu)
  have : (S.matrix (u ∘ E.perm)).mulVec (S.solve u) = S.target (u ∘ E.perm) := by
    rw [mulVec_eq_target_iff]
    intro h
    by_cases hh : h ∈ Z
    · rw [(hx h hh).1, (hx h hh).2, mul_zero]
    · rw [hu₀ h, Function.comp_apply, E.perm_of_not_mem h hh]
  rw [SlopeSystem.solve, ← this, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu'), Matrix.one_mulVec]

/-- An affine function that is constant along the collapsed configurations takes at the moving
configuration of the exchanged slopes its value at the reflection of that of the given ones. -/
theorem apply_solve_shift {u : H → ℝ} (hu : (S.matrix u).det ≠ 0)
    (hV : ∀ v ∈ V, ∀ h ∈ Z, (S.num h).linear v = 0 ∧ (S.den h).linear v = 0)
    (hdim : Module.finrank ℝ V + Z.card = Fintype.card H)
    (f : (H → ℝ) →ᵃ[ℝ] ℝ) (hf : ∀ v ∈ V, f.linear v = 0) (s : ℝ) :
    f ((S.shift a b s).solve (u ∘ E.perm)) =
      f (E.map ((S.shift a b s).solve u) + s • E.move) := by
  have hu' := E.det_ne_zero hu hV hdim
  set x := (S.shift a b s).solve u
  set x' := (S.shift a b s).solve (u ∘ E.perm)
  have hx : ∀ h, (S.shift a b s).num h x = u h * (S.shift a b s).den h x :=
    ((S.shift a b s).mulVec_eq_target_iff u x).1
      ((S.shift a b s).mulVec_solve (by rwa [matrix_shift]))
  have hx' : ∀ h, (S.shift a b s).num h x' = (u ∘ E.perm) h * (S.shift a b s).den h x' :=
    ((S.shift a b s).mulVec_eq_target_iff _ x').1
      ((S.shift a b s).mulVec_solve (by rwa [matrix_shift]))
  have hd : x' - (E.map x + s • E.move) ∈ V := by
    refine S.mem_of_collapsed_rows Z hu' V hV hdim fun h hh => ?_
    have e : ∀ g : (H → ℝ) →ᵃ[ℝ] ℝ, g.linear (x' - (E.map x + s • E.move)) =
        g x' - (g (E.map x) + s * g.linear E.move) := fun g => by
      rw [← affine_add_smul g]
      exact g.linearMap_vsub _ _
    rw [e, e, E.num_map h hh, E.den_map h hh]
    have h1 := hx (E.perm h)
    have h2 := hx' h
    simp only [shift_num, shift_den, Function.comp_apply] at h1 h2 ⊢
    have h3 := E.shift_num_map h hh
    have h4 := E.shift_den_map h hh
    linear_combination h2 - E.sign h * h1 - s * h3 + u (E.perm h) * s * h4
  have := f.linearMap_vsub x' (E.map x + s • E.move)
  rw [vsub_eq_sub, hf _ hd, vsub_eq_sub] at this
  linarith

end Exchange

end Jacobi.Strands.SlopeSystem

end

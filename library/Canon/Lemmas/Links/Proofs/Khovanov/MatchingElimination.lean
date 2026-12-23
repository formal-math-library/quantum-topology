/-
The cancellation of enhanced states in Khovanov homology as a Gaussian elimination.
-/
import Canon.Khovanov.NormalizedComplex
import Canon.Lemmas.Khovanov.MoveHomology
import Canon.Lemmas.Links.Proofs.Homology.PieceElimination

/-!
# Cancelling enhanced states in Khovanov homology is a Gaussian elimination

Let the enhanced states of a link diagram `D'` be divided into matched pairs, joined by entries
`1` or `-1` of the matrix of the Khovanov differential, and a rest that corresponds to the enhanced
states of another diagram `D`.  `KhovanovB.bracketHomologyEquivOfMatching` identifies the homologies
of the Khovanov brackets of `D'` and `D` when the matrix that the cancellation leaves on the rest
is the matrix of the differential of `D`, up to signs.

This file shows that the identification comes from the homotopy equivalence
`Published.Homology.GaussianElimination.homotopyEquiv`: the matched pairs are a Gaussian elimination
on the bracket of `D'`, the complex that it leaves is the bracket of `D`, up to signs and up to a
shift of the heights and the degrees, and the identification of the homologies is induced by the
homotopy equivalence between the two complexes.

## Main definitions and results

* `elimination`: the Gaussian elimination of the matched pairs.
* `restIso`, `restIso_comm`: the complex that remains is the bracket of `D`.
* `toBracket`: the map of the homotopy equivalence from the bracket of `D'` to that of `D`.
* `bracketHomologyEquivOfMatching_mk`, `homologyEquivOfMatching_mk`: on homology, this map is the
  identification of the homologies of the brackets, and of the Khovanov homologies.
-/

open CategoryTheory KhovanovB Diagram MatchingSplitting

noncomputable section

namespace Published.Links.MatchingElimination

universe u

variable (R : Type u) [CommRing R] {D D' : PD} {K : Type*} [Fintype K] [DecidableEq K]
  {e : K ⊕ K ⊕ EnhancedState D ≃ EnhancedState D'} {ε : K → ℤˣ}

section Cancellation

variable (hε : ∀ k k', incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
  if k = k' then ((ε k : ℤˣ) : ℤ) else 0)

include hε

open Classical in
/-- The matched pairs of enhanced states form a cancellation. -/
theorem isCancellation : IsCancellation (differential R D') (restr R (IsSource e))
    (restr R (IsTarget e)) (matchInv e fun k => (((ε k : ℤˣ) : ℤ) : R)) :=
  isCancellation_of_matching (fun x y => ((incidence D' x y : ℤ) : R)) (differential R D')
    (fun _ _ => rfl) (LinearMap.congr_fun (differential_comp_differential R D'.isPlanar)) e _
    (fun k => by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one])
    (fun k k' => by
      rw [hε]
      split_ifs
      · rfl
      · exact Int.cast_zero)

omit [Fintype K] in
open Classical in
/-- The cancellation of matched pairs of enhanced states respects the heights. -/
theorem isGraded (j : ℤ) : IsGraded (fun i => bracketPiece R D' i j) (differential R D')
    (restr R (IsSource e)) (restr R (IsTarget e)) (matchInv e fun k => (((ε k : ℤˣ) : ℤ) : R))
    (restr R (IsSource e)) 0 := by
  have h1 : ∀ (S : EnhancedState D' → Prop) (i : ℤ), ∀ x ∈ bracketPiece R D' i j,
      restr R S x ∈ bracketPiece R D' i j := by
    intro S i x hx g hg
    rw [restr_apply] at hg
    exact hx g fun h0 => hg (by rw [h0, ite_self])
  refine ⟨fun i x hx => differential_mem_bracketPiece R D'.isPlanar hx, h1 _, h1 _, h1 _,
    fun i x _ => Submodule.zero_mem _, fun i x hx g hg => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective g
  rcases t with k | t
  · rw [matchInv_apply_inl] at hg
    have h2 := hx _ (right_ne_zero_of_mul hg)
    have h3 : incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k))) ≠ 0 := by
      rw [hε, if_pos rfl]
      exact (ε k).ne_zero
    obtain ⟨h4, h5⟩ := incidence_ne_zero D'.isPlanar h3
    omega
  · exact absurd (matchInv_apply_inr _ _ _ _) hg

/-- **The Gaussian elimination of the matched pairs** of enhanced states, on the part of degree `j`
of the Khovanov bracket. -/
def elimination (j : ℤ) : Published.Homology.GaussianElimination (unnormalizedComplex R D' j) :=
  PieceElimination.elimination (isCancellation R hε) (isGraded R hε j)

end Cancellation

section Rest

open Classical in
/-- The chains of height `i'` and degree `j'` of `D'` that vanish on the matched enhanced
states. -/
abbrev restPart (e : K ⊕ K ⊕ EnhancedState D ≃ EnhancedState D') (i' j' : ℤ) :
    Submodule R (EnhancedState D' → R) :=
  PieceElimination.part (fun i => bracketPiece R D' i j')
    (pW (restr R (IsSource e)) (restr R (IsTarget e))) i'

variable {R}

open Classical in
omit [Fintype K] [DecidableEq K] in
/-- The projection to the rest does not change the coefficients of the enhanced states that are not
matched. -/
theorem pW_apply_rest (f : EnhancedState D' → R) (x : EnhancedState D) :
    pW (restr R (IsSource e)) (restr R (IsTarget e)) f (e (Sum.inr (Sum.inr x))) =
      f (e (Sum.inr (Sum.inr x))) := by
  rw [pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply,
    if_neg (not_isSource_inr _), if_neg (not_isTarget_inr_inr _), sub_zero, sub_zero]

open Classical in
omit [Fintype K] [DecidableEq K] in
/-- The projection to the rest fixes the chains that vanish on the matched enhanced states. -/
theorem pW_apply_eq_self_iff (f : EnhancedState D' → R) :
    pW (restr R (IsSource e)) (restr R (IsTarget e)) f = f ↔
      (∀ k, f (e (Sum.inl k)) = 0) ∧ ∀ k, f (e (Sum.inr (Sum.inl k))) = 0 := by
  constructor
  · intro h
    constructor
    · intro k
      rw [← h, pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply,
        if_pos (isSource_inl _), if_neg (not_isTarget_inl _), sub_self, sub_zero]
    · intro k
      rw [← h, pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply,
        if_neg (not_isSource_inr _), if_pos (isTarget_inr_inl _), sub_zero, sub_self]
  · rintro ⟨h1, h2⟩
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | k | x
    · rw [pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply, h1, ite_self, ite_self,
        sub_zero, sub_zero]
    · rw [pW_apply, Pi.sub_apply, Pi.sub_apply, restr_apply, restr_apply, h2, ite_self, ite_self,
        sub_zero, sub_zero]
    · exact pW_apply_rest f x

variable (R) (u : EnhancedState D → ℤˣ) {a b : ℤ}
  (hdeg : ∀ x : EnhancedState D, (e (Sum.inr (Sum.inr x))).height = x.height + a ∧
    (e (Sum.inr (Sum.inr x))).qDegree = x.qDegree + b)

/-- The chains of `D'` that vanish on the matched enhanced states are the chains of `D`: the
coefficients of corresponding enhanced states differ by the signs `u`. -/
def restEquiv {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b) :
    restPart R e i' j' ≃ₗ[R] bracketPiece R D i j where
  toFun w := ⟨fun x => w.1 (e (Sum.inr (Sum.inr x))) * (((u x : ℤˣ) : ℤ) : R), fun x hx => by
    obtain ⟨h1, h2⟩ := w.2.1 _ (left_ne_zero_of_mul hx)
    obtain ⟨h3, h4⟩ := hdeg x
    omega⟩
  map_add' w w' := Subtype.ext (funext fun x => add_mul _ _ _)
  map_smul' r w := Subtype.ext (funext fun x => mul_assoc _ _ _)
  invFun y := ⟨fun g => Sum.elim 0 (Sum.elim 0 fun x => y.1 x * (((u x : ℤˣ) : ℤ) : R)) (e.symm g),
    fun g hg => by
      obtain ⟨t, rfl⟩ := e.surjective g
      rcases t with k | k | x
      · exact absurd (by simp) hg
      · exact absurd (by simp) hg
      · simp only [Equiv.symm_apply_apply, Sum.elim_inr] at hg
        obtain ⟨h1, h2⟩ := y.2 _ (left_ne_zero_of_mul hg)
        obtain ⟨h3, h4⟩ := hdeg x
        omega,
    (pW_apply_eq_self_iff _).2 ⟨fun k => by simp, fun k => by simp⟩⟩
  left_inv w := Subtype.ext (funext fun g => by
    obtain ⟨h1, h2⟩ := (pW_apply_eq_self_iff _).1 w.2.2
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | k | x
    · simp [h1]
    · simp [h2]
    · simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, mul_one])
  right_inv y := Subtype.ext (funext fun x => by
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    rw [mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, mul_one])

end Rest

section Main

variable (hε : ∀ k k', incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
    if k = k' then ((ε k : ℤˣ) : ℤ) else 0)
  (u : EnhancedState D → ℤˣ)
  (hB : ∀ x y, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inr y))) -
      ∑ k, incidence D' (e (Sum.inr (Sum.inr x))) (e (Sum.inr (Sum.inl k))) *
        (((ε k)⁻¹ : ℤˣ) : ℤ) * incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) =
    (u x : ℤ) * (u y : ℤ) * incidence D x y)
  {a b : ℤ}
  (hdeg : ∀ x : EnhancedState D, (e (Sum.inr (Sum.inr x))).height = x.height + a ∧
    (e (Sum.inr (Sum.inr x))).qDegree = x.qDegree + b)

omit [Fintype K] [DecidableEq K] in
/-- The differential of the Khovanov bracket, on chains. -/
theorem unnormalizedComplex_d_apply (D : PD) (i j : ℤ) (x : bracketPiece R D i j) :
    (bracketPiece R D (i + 1) j).subtype (((unnormalizedComplex R D j).d i (i + 1)).hom x) =
      differential R D x.1 :=
  ModuleComplex.ofPieces_d_apply (differential R D) (fun r => bracketPiece R D r j)
    (fun _ _ hx => differential_mem_bracketPiece R D.isPlanar hx)
    (fun _ x _ => LinearMap.congr_fun (differential_comp_differential R D.isPlanar) x) rfl x

/-- The complex that remains after the cancellation, in height `i'` and degree `j'`, is the bracket
of `D` in height `i` and degree `j`: the chains are the same up to the signs `u`. -/
def restIso {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b) :
    (elimination R hε j').reducedComplex.X i' ≅ (unnormalizedComplex R D j).X i :=
  (restEquiv R u hdeg hi hj).toModuleIso

include hB in
omit [DecidableEq K] in
open Classical in
/-- The differential that remains after the cancellation, on chains that vanish on the matched
enhanced states, is the differential of `D` up to the signs `u`. -/
theorem differential_rest_apply (w : EnhancedState D' → R)
    (hw : pW (restr R (IsSource e)) (restr R (IsTarget e)) w = w) (y : EnhancedState D) :
    differential R D' (w - matchInv e (fun k => (((ε k : ℤˣ) : ℤ) : R)) (differential R D' w))
        (e (Sum.inr (Sum.inr y))) * (((u y : ℤˣ) : ℤ) : R) =
      ∑ x, w (e (Sum.inr (Sum.inr x))) * (((u x : ℤˣ) : ℤ) : R) * ((incidence D x y : ℤ) : R) := by
  have h := d_incl_apply (fun x y => ((incidence D' x y : ℤ) : R)) (differential R D')
    (fun _ _ => rfl) e (fun k => (((ε k : ℤˣ) : ℤ) : R)) w (e (Sum.inr (Sum.inr y)))
  obtain ⟨h1, h2⟩ := (pW_apply_eq_self_iff w).1 hw
  rw [incl_apply, hw, Cancellation.sum_eq_sum_add e] at h
  simp only [h1, h2, zero_mul, Finset.sum_const_zero, zero_add] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h3 := congrArg (fun n : ℤ => (n : R)) (hB x y)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.units_inv_eq_self] at h3
  rw [h3]
  have h4 : (((u y : ℤˣ) : ℤ) : R) * (((u y : ℤˣ) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  linear_combination (w (e (Sum.inr (Sum.inr x))) * (((u x : ℤˣ) : ℤ) : R) *
    ((incidence D x y : ℤ) : R)) * h4

include hB in
/-- The differential that remains after the cancellation is the differential of the bracket of
`D`. -/
theorem restIso_comm {i j i' j' : ℤ} (hi : i' = i + a) (hi' : i' + 1 = i + 1 + a)
    (hj : j' = j + b) :
    (elimination R hε j').reducedComplex.d i' (i' + 1) ≫ (restIso R hε u hdeg hi' hj).hom =
      (restIso R hε u hdeg hi hj).hom ≫ (unnormalizedComplex R D j).d i (i + 1) := by
  ext w
  refine Subtype.ext (funext fun y => ?_)
  have h1 := congrFun (PieceElimination.reducedComplex_d_apply (isCancellation R hε)
    (isGraded R hε j') (i := i') rfl w) (e (Sum.inr (Sum.inr y)))
  refine (congrArg (· * (((u y : ℤˣ) : ℤ) : R)) (h1.trans (pW_apply_rest _ y))).trans ?_
  refine (differential_rest_apply R u hB w.1 w.2.2 y).trans ?_
  exact congrFun (unnormalizedComplex_d_apply R D i j (restEquiv R u hdeg hi hj w)).symm y

/-- The map from the bracket of `D'` to the bracket of `D` given by the homotopy equivalence of the
Gaussian elimination. -/
def toBracket {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b) :
    (unnormalizedComplex R D' j').X i' ⟶ (unnormalizedComplex R D j).X i :=
  (elimination R hε j').homotopyEquiv.hom.f i' ≫ (restIso R hε u hdeg hi hj).hom

/-- The values of the map from the bracket of `D'` to the bracket of `D`. -/
theorem toBracket_apply {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b)
    (z : bracketPiece R D' i' j') (y : EnhancedState D) :
    (bracketPiece R D i j).subtype ((toBracket R hε u hdeg hi hj).hom z) y =
      (z.1 (e (Sum.inr (Sum.inr y))) - ∑ k, z.1 (e (Sum.inr (Sum.inl k))) *
        (((ε k : ℤˣ) : ℤ) : R) * ((incidence D' (e (Sum.inl k)) (e (Sum.inr (Sum.inr y))) : ℤ) : R))
        * (((u y : ℤˣ) : ℤ) : R) := by
  have h1 := congrFun (PieceElimination.homotopyEquiv_hom_apply (isCancellation R hε)
    (isGraded R hε j') i' z) (e (Sum.inr (Sum.inr y)))
  refine congrArg (· * (((u y : ℤˣ) : ℤ) : R)) ((h1.trans (pW_apply_rest _ y)).trans ?_)
  refine congrArg (z.1 (e (Sum.inr (Sum.inr y))) - ·) ?_
  refine (Cancellation.sum_eq_sum_add e _).trans ?_
  simp only [matchInv_apply_inl, matchInv_apply_inr, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (((ε k : ℤˣ) : ℤ) : R)]
  rfl

include hB in
/-- The map from the bracket of `D'` to the bracket of `D` carries cycles to cycles. -/
theorem toBracket_mem {i j i' j' : ℤ} (hi : i' = i + a) (hj : j' = j + b)
    (z : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i' j')) :
    (bracketPiece R D i j).subtype ((toBracket R hε u hdeg hi hj).hom ⟨z.1, z.2.2⟩) ∈
      LinearMap.ker (differential R D) ⊓ bracketPiece R D i j := by
  refine ⟨LinearMap.mem_ker.2 ?_, Subtype.property _⟩
  have h1 : (unnormalizedComplex R D' j').d i' (i' + 1) ≫
      toBracket R hε u hdeg (by omega) hj = toBracket R hε u hdeg hi hj ≫
        (unnormalizedComplex R D j).d i (i + 1) := by
    rw [toBracket, toBracket, Category.assoc, ← restIso_comm R hε u hB hdeg hi (by omega) hj,
      HomologicalComplex.Hom.comm_assoc]
  have h2 : ((unnormalizedComplex R D' j').d i' (i' + 1)).hom ⟨z.1, z.2.2⟩ = 0 :=
    Subtype.ext ((unnormalizedComplex_d_apply R D' i' j' ⟨z.1, z.2.2⟩).trans
      (LinearMap.mem_ker.1 z.2.1))
  have h3 := congrArg (fun f => f.hom ⟨z.1, z.2.2⟩) h1
  refine (unnormalizedComplex_d_apply R D i j _).symm.trans ?_
  refine (congrArg (bracketPiece R D (i + 1) j).subtype h3.symm).trans ?_
  refine (congrArg (fun y => (bracketPiece R D (i + 1) j).subtype
    ((toBracket R hε u hdeg (by omega) hj).hom y)) h2).trans ?_
  rw [map_zero]
  rfl

/-- **The identification of the homologies of two brackets under a cancellation is induced by a
homotopy equivalence.**  `KhovanovB.bracketHomologyEquivOfMatching` sends the class of a cycle of
the bracket of `D'` to the class of its image under
`Published.Homology.GaussianElimination.homotopyEquiv`, for the Gaussian elimination of the matched
pairs of enhanced states, the complex that remains being identified with the bracket of `D`. -/
theorem bracketHomologyEquivOfMatching_mk (hD' : D'.IsPlanar) {i j i' j' : ℤ} (hi : i' = i + a)
    (hj : j' = j + b) (z : ↥(LinearMap.ker (differential R D') ⊓ bracketPiece R D' i' j')) :
    bracketHomologyEquivOfMatching R hD' e ε hε u hB a b hdeg hi hj (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(bracketPiece R D i j).subtype
        ((toBracket R hε u hdeg hi hj).hom ⟨z.1, z.2.2⟩),
        toBracket_mem R hε u hB hdeg hi hj z⟩ := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun y => ?_))
  refine Eq.trans ?_ (toBracket_apply R hε u hdeg hi hj ⟨z.1, z.2.2⟩ y).symm
  refine congrArg (· * (((u y : ℤˣ) : ℤ) : R)) ((Cancellation.matrixProj_apply _ e _ _ _).trans ?_)
  refine congrArg (z.1 (e (Sum.inr (Sum.inr y))) - ·) (Finset.sum_congr rfl fun k _ => ?_)
  have h : (((Units.map (Int.castRingHom R).toMonoidHom (ε k))⁻¹ : Rˣ) : R) =
      (((ε k : ℤˣ) : ℤ) : R) := by
    rw [← map_inv, Int.units_inv_eq_self]
    rfl
  exact congrArg (· * _) ((Matrix.vecMul_diagonal _ _ _).trans
    (congrArg (z.1 (e (Sum.inr (Sum.inl k))) * ·) h))

/-- **The identification of two Khovanov homologies under a cancellation is induced by a homotopy
equivalence.**  `KhovanovB.homologyEquivOfMatching` sends the class of a cycle of the bracket of
`D'` to the class of its image under `Published.Homology.GaussianElimination.homotopyEquiv`, for the
Gaussian elimination of the matched pairs of enhanced states, the complex that remains being
identified with the bracket of `D`. -/
theorem homologyEquivOfMatching_mk (hD' : D'.IsPlanar) (o : D.Orientation) (o' : D'.Orientation)
    (hneg : ((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card : ℤ) =
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card + a)
    (hpos : ((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = 1).card : ℤ) =
      (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card + 2 * a - b)
    (i j : ℤ) : ∃ hi hj, ∀ z, homologyEquivOfMatching R hD' e ε hε u hB a b hdeg o o' hneg hpos i j
      (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨(bracketPiece R D _ _).subtype
        ((toBracket R hε u hdeg hi hj).hom ⟨z.1, z.2.2⟩),
        toBracket_mem R hε u hB hdeg hi hj z⟩ :=
  ⟨by rw [hneg]; ring, by rw [hneg, hpos]; ring,
    bracketHomologyEquivOfMatching_mk R hε u hB hdeg hD' _ _⟩

end Main

end Published.Links.MatchingElimination

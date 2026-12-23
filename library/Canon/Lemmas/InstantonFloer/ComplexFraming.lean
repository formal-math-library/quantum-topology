/-
Framings of complex linear maps: a complex border of a bijective complex linear map gives the
orientation of the empty border.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.Framing
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Complex borders of bijective complex linear maps

The comparison of a complex border with the empty border of a bijective complex linear map is the
real form of a complex matrix, whose determinant is the square norm of a complex determinant.  So
all complex borders of such a map give one orientation, that of the empty border.

## Main results

* `SingularInstanton.det_realification`: the determinant of the real form of a complex matrix.
* `SingularInstanton.relSign_ofComplex_of_bijOn`: the sign of a complex border against the empty
  border is `1`.
-/

namespace SingularInstanton

open Matrix

universe u v

/-- The determinant of the real form of a complex square matrix, with the real and the imaginary
part of each coordinate next to each other, is the square norm of its determinant. -/
theorem det_realification {k : ℕ} (N : Matrix (Fin k) (Fin k) ℂ) :
    (Matrix.of fun i j : Fin (k * 2) =>
      if (i.modNat : ℕ) = (j.modNat : ℕ) then (N i.divNat j.divNat).re
      else if (i.modNat : ℕ) = 0 then -(N i.divNat j.divNat).im
      else (N i.divNat j.divNat).im).det = Complex.normSq N.det := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_eq_matrix_det Complex.basisOneI,
    ← AlgHom.coe_toRingHom, Matrix.det_det,
    ← Matrix.det_submatrix_equiv_self finProdFinEquiv.symm]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.comp_apply, Matrix.map_apply, AlgHom.coe_toRingHom,
    Algebra.leftMulMatrix_complex, Matrix.of_apply, finProdFinEquiv_symm_apply]
  generalize i.modNat = a
  generalize j.modNat = b
  fin_cases a <;> fin_cases b <;> rfl

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {J : U → U}
  {JT : T → T}

/-- A complex border of a bijective complex linear map gives the orientation of a border without
unknowns and equations. -/
theorem relSign_ofComplex_of_bijOn (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hJ : ∀ u ∈ U0, J u ∈ U0) (hcomm : ∀ u ∈ U0, D (J u) = JT (D u))
    (hb : Set.BijOn D U0 T0) {k l : ℕ} {ψ : Fin k → T} {Q : U → Fin l → ℂ}
    {M : Matrix (Fin l) (Fin k) ℂ} (hQ : ∀ u ∈ U0, ∀ i, Q (J u) i = Complex.I * Q u i)
    (hc : (Border.ofComplex JT k l ψ Q M).IsFraming D U0 T0 Q0) {e : Border U T}
    (he : e.IsFraming D U0 T0 Q0) (he0 : e.m = 0 ∧ e.n = 0) :
    relSign D (U0 : Set U) T0 Q0 (Border.ofComplex JT k l ψ Q M) e = 1 := by
  obtain ⟨me, ne, ψe, Qe, Me⟩ := e
  obtain ⟨rfl, rfl⟩ : me = 0 ∧ ne = 0 := he0
  let ψr : Fin (k * 2) → T := fun j =>
    if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat)
  let Qr : U → Fin (l * 2) → ℝ := fun u i =>
    if (i.modNat : ℕ) = 0 then (Q u i.divNat).re else (Q u i.divNat).im
  let Mr : Matrix (Fin (l * 2)) (Fin (k * 2)) ℝ := Matrix.of fun i j =>
    if (i.modNat : ℕ) = (j.modNat : ℕ) then (M i.divNat j.divNat).re
    else if (i.modNat : ℕ) = 0 then -(M i.divNat j.divNat).im else (M i.divNat j.divNat).im
  obtain ⟨hψ, hQ0', hQadd, hQsmul, huniq⟩ := hc
  have hψ' : ∀ j, ψr j ∈ T0 := hψ
  let v : Fin (k * 2) → U0 := fun j =>
    ⟨Function.invFunOn D U0 (ψr j), Function.invFunOn_mem (hb.surjOn (hψ' j))⟩
  have hv : ∀ j, D (v j) = ψr j := fun j => Function.invFunOn_eq (hb.surjOn (hψ' j))
  let DL := IsLinearMap.mk' _ hD
  let QL : U0 →ₗ[ℝ] Fin (l * 2) → ℝ :=
    { toFun := fun u => Qr u
      map_add' := fun x y => hQadd x x.2 y y.2
      map_smul' := fun c x => hQsmul c x x.2 }
  let A : Matrix (Fin (l * 2)) (Fin (k * 2)) ℝ := Matrix.of fun i j => Qr (v j) i
  let L := Mr - A
  have hA : ∀ p : Fin (k * 2) → ℝ, A.mulVec p = QL (∑ j, p j • v j) := fun p => by
    funext i
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hDv : ∀ p : Fin (k * 2) → ℝ, D ((∑ j, p j • v j : U0) : U) = ∑ j, p j • ψr j :=
    fun p => by
      change DL (∑ j, p j • v j) = _
      simp [DL, map_sum, hv]
  -- the bordered equation with right-hand side zero is `L p = y`
  have hL : Function.Bijective L.mulVecLin := by
    have key : ∀ p : Fin (k * 2) → ℝ, ((-(∑ j, p j • v j) : U0) : U) ∈ (U0 : Set U) ∧
        Border.extend D ψr Qr Mr (((-(∑ j, p j • v j) : U0) : U), p) = (0, L.mulVecLin p) :=
      fun p => by
        refine ⟨Subtype.mem _, Prod.ext ?_ ?_⟩
        · change DL (-(∑ j, p j • v j)) + ∑ j, p j • ψr j = 0
          rw [map_neg, show DL (∑ j, p j • v j) = _ from hDv p, neg_add_cancel]
        · change QL (-(∑ j, p j • v j)) + Mr.mulVec p = L.mulVec p
          rw [map_neg, ← hA, Matrix.sub_mulVec]
          abel
    refine ⟨fun p p' h => ?_, fun y => ?_⟩
    · exact congrArg Prod.snd ((huniq 0 T0.zero_mem (L.mulVecLin p)).unique
        (y₁ := (((-(∑ j, p j • v j) : U0) : U), p))
        (y₂ := (((-(∑ j, p' j • v j) : U0) : U), p'))
        (key p) ⟨(key p').1, (key p').2.trans (Prod.ext rfl h.symm)⟩)
    · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := huniq 0 T0.zero_mem y
      have h1 : D u + ∑ j, p j • ψr j = 0 := congrArg Prod.fst hx
      have h2 : Qr u + Mr.mulVec p = y := congrArg Prod.snd hx
      have hu' : u = ((-(∑ j, p j • v j) : U0) : U) := by
        refine hb.injOn hu (Subtype.mem _) ?_
        rw [eq_neg_of_add_eq_zero_left h1]
        change _ = DL (-(∑ j, p j • v j))
        rw [map_neg, show DL (∑ j, p j • v j) = _ from hDv p]
        rfl
      refine ⟨p, ?_⟩
      have h3 := congrArg Prod.snd (key p).2
      rw [← h2, hu']
      exact h3.symm
  have hkl : l * 2 = k * 2 := by
    simpa using (LinearEquiv.ofBijective L.mulVecLin hL).finrank_eq.symm
  obtain rfl : l = k := by omega
  -- the inverse images of a complex pair of vectors are a complex pair
  have hpair : ∀ j : Fin (l * 2), (j.modNat : ℕ) ≠ 0 →
      ((v j : U0) : U) = J (v (finProdFinEquiv (j.divNat, 0)) : U0) := fun j hj => by
    refine hb.injOn (v j).2 (hJ _ (v _).2) ?_
    rw [hcomm _ (v _).2, hv, hv]
    have e : ((finProdFinEquiv (j.divNat, (0 : Fin 2))).divNat,
        (finProdFinEquiv (j.divNat, (0 : Fin 2))).modNat) = (j.divNat, (0 : Fin 2)) :=
      finProdFinEquiv.symm_apply_apply _
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun q : Fin l × Fin 2 => (q.2 : ℕ)) e
    simp only [Fin.val_zero] at e1 e2
    simp only [ψr, if_neg hj, e1, e2, if_true]
  have hLeq : L = Matrix.of fun i j : Fin (l * 2) =>
      if (i.modNat : ℕ) = (j.modNat : ℕ) then
        ((M - Matrix.of fun i j => Q (v (finProdFinEquiv (j, 0)) : U0) i) i.divNat j.divNat).re
      else if (i.modNat : ℕ) = 0 then
        -((M - Matrix.of fun i j => Q (v (finProdFinEquiv (j, 0)) : U0) i) i.divNat j.divNat).im
      else
        ((M - Matrix.of fun i j =>
          Q (v (finProdFinEquiv (j, 0)) : U0) i) i.divNat j.divNat).im := by
    ext i j
    have hij : (i.modNat : ℕ) < 2 ∧ (j.modNat : ℕ) < 2 := ⟨i.modNat.2, j.modNat.2⟩
    by_cases hj : (j.modNat : ℕ) = 0
    · have hj' : finProdFinEquiv (j.divNat, (0 : Fin 2)) = j := by
        rw [← Equiv.eq_symm_apply, finProdFinEquiv_symm_apply]
        exact Prod.ext rfl (Fin.ext hj.symm)
      by_cases hi : (i.modNat : ℕ) = 0
      · simp only [L, A, Qr, Mr, Matrix.sub_apply, Matrix.of_apply, hi, hj, hj', if_true]
        simp
      · have hi1 : (i.modNat : ℕ) = 1 := by omega
        simp only [L, A, Qr, Mr, Matrix.sub_apply, Matrix.of_apply, hi1, hj, hj', one_ne_zero,
          if_false]
        simp
    · have hj1 : (j.modNat : ℕ) = 1 := by omega
      by_cases hi : (i.modNat : ℕ) = 0
      · simp only [L, A, Qr, Mr, Matrix.sub_apply, Matrix.of_apply, hi, hj1, hpair j hj,
          hQ _ (v (finProdFinEquiv (j.divNat, 0))).2, zero_ne_one, if_true, if_false]
        simp
        ring
      · have hi1 : (i.modNat : ℕ) = 1 := by omega
        simp only [L, A, Qr, Mr, Matrix.sub_apply, Matrix.of_apply, hi1, hj1, hpair j hj,
          hQ _ (v (finProdFinEquiv (j.divNat, 0))).2, one_ne_zero, if_true, if_false]
        simp
  have hdet : 0 < L.det := by
    have hne : L.det ≠ 0 := by
      rw [← LinearMap.det_toLin', Matrix.toLin'_apply']
      exact (LinearEquiv.ofBijective L.mulVecLin hL).isUnit_det'.ne_zero
    rw [hLeq, det_realification] at hne ⊢
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) hne.symm
  -- the empty border, padded to the level of the complex one, solves by `D⁻¹` and the identity
  have hsolve : ∀ w ∈ T0, ∀ y : Fin (l * 2) → ℝ,
      Border.solve D (U0 : Set U) (Border.padψ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
          (Border.padQ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
          (Border.padM (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) (l * 2)) (w, y) =
        (Function.invFunOn D U0 w, y) := fun w hw y => by
    have hext : ∀ x : U × (Fin (l * 2) → ℝ),
        Border.extend D (Border.padψ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
          (Border.padQ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
          (Border.padM (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) (l * 2)) x = (D x.1, x.2) :=
      fun x => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · simp [Border.extend, Border.padψ, Border.m]
        · simp [Border.extend, Border.padQ, Border.padM, Border.n, Border.m, Matrix.mulVec,
            dotProduct, ← Fin.ext_iff]
    refine Border.solve_eq ⟨(Function.invFunOn D U0 w, y),
      ⟨Function.invFunOn_mem (hb.surjOn hw), by rw [hext, Function.invFunOn_eq (hb.surjOn hw)]⟩,
      fun x hx => ?_⟩
      ⟨Function.invFunOn_mem (hb.surjOn hw), by rw [hext, Function.invFunOn_eq (hb.surjOn hw)]⟩
    obtain ⟨hx1, hx2⟩ := hx
    rw [hext] at hx2
    refine Prod.ext (hb.injOn hx1 (Function.invFunOn_mem (hb.surjOn hw)) ?_)
      (congrArg Prod.snd hx2 : _)
    rw [Function.invFunOn_eq (hb.surjOn hw)]
    exact congrArg Prod.fst hx2
  have h0 : Function.invFunOn D U0 0 = (0 : U) :=
    hb.injOn (Function.invFunOn_mem (hb.surjOn T0.zero_mem)) U0.zero_mem
      ((Function.invFunOn_eq (hb.surjOn T0.zero_mem)).trans (DL.map_zero).symm)
  have hQ0 : Qr (0 : U) = 0 := QL.map_zero
  unfold relSign
  rw [if_pos ⟨⟨hψ, hQ0', hQadd, hQsmul, huniq⟩, he, (Nat.zero_add (l * 2)).symm⟩]
  have hmat : Border.compMatrix D (U0 : Set U)
      (Border.padψ (Border.ofComplex JT l l ψ Q M) (l * 2))
      (Border.padψ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
      (Border.padQ (Border.ofComplex JT l l ψ Q M) (l * 2))
      (Border.padQ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
      (Border.padM (Border.ofComplex JT l l ψ Q M) (l * 2) (l * 2))
      (Border.padM (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) (l * 2)) =
        Matrix.fromBlocks 1 1 A Mr := by
    have pψ : Border.padψ (Border.ofComplex JT l l ψ Q M) (l * 2) = ψr :=
      funext fun j => dif_pos j.2
    have pQ : Border.padQ (Border.ofComplex JT l l ψ Q M) (l * 2) = Qr :=
      funext fun u => funext fun i => dif_pos i.2
    have pM : Border.padM (Border.ofComplex JT l l ψ Q M) (l * 2) (l * 2) = Mr := by
      ext i j
      exact (dif_pos i.2).trans (dif_pos j.2)
    have eψ : ∀ j, Border.padψ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) j = 0 :=
      fun j => dif_neg (Nat.not_lt_zero _)
    have eQ : ∀ u i, Border.padQ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) u i = 0 :=
      fun u i => dif_neg (Nat.not_lt_zero _)
    have eM : Border.padM (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) (l * 2) = 1 := by
      ext i j
      simp [Border.padM, Border.n, Border.m, Matrix.one_apply, ← Fin.ext_iff]
    rw [eM] at hsolve ⊢
    ext r c
    rcases c with j | i
    · rcases r with j' | i' <;>
        simp [Border.compMatrix, pψ, pQ, pM, eψ, eQ, hsolve _ (hψ' j), Matrix.one_apply, A, v]
    · rcases r with j' | i' <;>
        simp [Border.compMatrix, pψ, pQ, pM, eψ, eQ, hsolve _ T0.zero_mem, h0, hQ0,
          Matrix.one_apply, Pi.single_apply]
  change ((SignType.sign (Border.compMatrix D (U0 : Set U)
      (Border.padψ (Border.ofComplex JT l l ψ Q M) (l * 2))
      (Border.padψ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
      (Border.padQ (Border.ofComplex JT l l ψ Q M) (l * 2))
      (Border.padQ (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2))
      (Border.padM (Border.ofComplex JT l l ψ Q M) (l * 2) (l * 2))
      (Border.padM (⟨0, 0, ψe, Qe, Me⟩ : Border U T) (l * 2) (l * 2))).det : ℤ)) = 1
  rw [hmat, Matrix.det_fromBlocks_one₁₁, Matrix.mul_one, sign_pos hdet]
  rfl

end SingularInstanton

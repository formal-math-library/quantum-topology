/-
Curves from the points of the trinion of SL₃ without tensors into the cell.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsHolonomic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsPoints
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.RootCell
import Mathlib.RingTheory.Nullstellensatz

/-!
# Curves through the points without tensors

A point of the trinion whose tensor and cotensor vanish has at most one moment that is not zero,
and that one is a conjugate of the root vector at `(0, 2)`.  On the root cell the root vector and
one entry of the tensor, with all else zero, are a point.  So a line in the tensor with constant
moments, or a multiple of such a point with the glued moment zero, runs into the cell.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.rootLine r e`: the root vector on the leg `r` and `e` at
  the corner of the tensor.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_tensor_curve`: the curves.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

open Triple

/-- The root vector at `(0, 2)` on the leg `r` and `e` at the corner of the tensor. -/
def rootLine (r : Fin 3) (e : ℂ) : Var → ℂ
  | .moment l i j => if l = r ∧ i = 0 ∧ j = 2 then 1 else 0
  | .tensor u => if u = 0 then e else 0
  | .cotensor _ => 0

/-- Multiples of points of the trinion are points of it. -/
theorem smul_mem_zeroLocus {y : Var → ℂ} (hy : y ∈ zeroLocus ℂ pantsIdeal) (c : ℂ) :
    c • y ∈ zeroLocus ℂ pantsIdeal := fun p hp ↦ by
  have hq : aeval (fun v ↦ c • (X v : VarPolynomial)) p ∈ pantsIdeal :=
    mem_pantsIdeal.2 fun g s hs ↦ by
      rw [← AlgHom.comp_apply, comp_aeval,
        show (fun v ↦ aeval (orbitPoint g s) (c • (X v : VarPolynomial))) =
            orbitPoint g (c • s) from
          funext fun v ↦ by
            cases v <;>
              simp [orbitPoint, Fin.sum_univ_three, Fin.prod_univ_three] <;> ring]
      exact mem_pantsIdeal.1 hp g _ (by simp [← Finset.mul_sum, hs])
  have h := hy _ hq
  rwa [← AlgHom.comp_apply, comp_aeval,
    show (fun v ↦ aeval y (c • (X v : VarPolynomial))) = c • y from
      funext fun v ↦ by simp] at h

variable {P : PoissonAlgebra ℂ PantsFunctions}
  (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
include hP

/-- On the third leg the root line lies on the trinion. -/
theorem rootLine_two_mem_zeroLocus (e : ℂ) : rootLine 2 e ∈ zeroLocus ℂ pantsIdeal := by
  classical
  obtain ⟨χ, hχ, -⟩ := existsUnique_rootPoint hP
    (fun k ↦ if k = .t then (1 : ℂ) else if k = .a 0 0 then e else 0) (by simp)
  set x := ofCoord (χ ∘ coord) with hx0
  obtain ⟨hx, -, hx''⟩ := relations_ofCoord χ
  rw [← hx0] at hx hx''
  have hk : ∀ k, χ (rootFunction k) =
      χ (coord (rootTerm k).1) + (rootTerm k).2.2 • χ (coord (rootTerm k).2.1) := fun k ↦ by
    rw [rootFunction_eq, map_add, map_smul]
  have ht : x.moment 2 0 2 = 1 := by simpa [hk, rootTerm, x, ofCoord] using hχ .t
  have hm : x.moment 2 0 1 = 0 := by simpa [hk, rootTerm, x, ofCoord] using hχ .m
  have hn : x.moment 2 1 2 = 0 := by simpa [hk, rootTerm, x, ofCoord] using hχ .n
  have hh : x.moment 2 0 0 - x.moment 2 2 2 = 0 := by
    simpa [hk, rootTerm, x, ofCoord, sub_eq_add_neg] using hχ .h
  have hA : ∀ i j, x.tensor i j 0 = if i = 0 ∧ j = 0 then e else 0 := fun i j ↦ by
    simpa [hk, rootTerm, x, ofCoord] using hχ (.a i j)
  have hB : ∀ i j, x.cotensor i j 2 = 0 := fun i j ↦ by
    simpa [hk, rootTerm, x, ofCoord] using hχ (.b i j)
  have hBs : x.rootCoslice = 0 := Matrix.ext hB
  have hq : x.rootSquare = 0 := by
    have h := hx.three_mul_rootSquare
    simpa [hB] using h
  have hs : x.moment 2 0 0 + x.moment 2 2 2 = 0 := by simpa [rootSquare, ht, hm] using hq
  have h00 : x.moment 2 0 0 = 0 := by linear_combination (hs + hh) / 2
  have h22 : x.moment 2 2 2 = 0 := by linear_combination (hs - hh) / 2
  have h11 : x.moment 2 1 1 = 0 := by
    have h := hx.trace_moment 2
    rw [trace_fin_three] at h
    linear_combination h - hs
  have hμ0 : x.moment 0 = 0 := by
    have h := hx.rootSlice_mul_transpose
    rw [hBs, hq, ht] at h
    simpa using h
  have hμ1 : x.moment 1 = 0 := by
    have h := Relations.transpose_rootSlice_mul hx''
    rw [hBs, hq, ht] at h
    simpa using h
  have h21 : x.moment 2 2 1 = 0 := by
    have h := hx.det_rootSlice
    rw [det_fin_three] at h
    simpa [rootSlice, hA, hq, ht, hm] using h.symm
  have h10 : x.moment 2 1 0 = 0 := by
    have h := hx.det_rootCoslice
    rw [hBs, det_fin_three] at h
    simpa [hq, ht, hn] using h
  have h20 : x.moment 2 2 0 = 0 := by
    have h := hx.two_mul_corner_mul
    simpa [hμ0, h00, h11, h22, hm, hn, ht] using h
  have hQ1 : ∀ i j, x.tensor i j 1 = 0 := fun i j ↦ by
    have h := congrFun (congrFun (hx.adjugate_coslice (Pi.single 2 1)) i) j
    rw [slice_cotensor_single_two, hBs] at h
    simpa [slice, cross_apply, dotProduct, Fin.sum_univ_three, ht, hn, hA] using h.symm
  have hQ2 : ∀ i j, x.tensor i j 2 = 0 := fun i j ↦ by
    have h := congrFun (congrFun (hx.moment_mul_slice (Pi.single 0 1)) i) j
    rw [hμ0, zero_mul] at h
    simpa [slice, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, ht, hm, h00] using h.symm
  have hP1 : ∀ i j, x.cotensor i j 1 = 0 := fun i j ↦ by
    have h := congrFun (congrFun (hx.adjugate_slice (Pi.single 0 1)) i) j
    rw [slice_tensor_single_zero, adjugate_fin_three] at h
    have h' : slice x.cotensor
        (Pi.single 0 1 ⨯₃ ((x.moment 2)ᵀ *ᵥ Pi.single 0 1)) i j = 0 := by
      rw [← h]; fin_cases i <;> fin_cases j <;> simp [rootSlice, hA]
    simpa [slice, cross_apply, dotProduct, Fin.sum_univ_three, ht, hm] using h'
  have hP0 : ∀ i j, x.cotensor i j 0 = 0 := fun i j ↦ by
    have h := congrFun (congrFun (hx.moment_mul_coslice (Pi.single 2 1)) i) j
    rw [hμ0, transpose_zero, zero_mul] at h
    simpa [slice, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply, ht, hn, h22] using h.symm
  have hval : rootLine 2 e = fun v ↦ χ (coord v) := funext fun v ↦ by
    cases v with
    | moment l i j =>
      show rootLine 2 e (.moment l i j) = x.moment l i j
      fin_cases l
      · simp [rootLine, hμ0]
      · simp [rootLine, hμ1]
      · fin_cases i <;> fin_cases j <;>
          simp [rootLine, ht, hm, hn, h00, h11, h22, h10, h20, h21]
    | tensor u =>
      obtain ⟨a, b, k, rfl⟩ := eq_legs u
      show rootLine 2 e (.tensor ![a, b, k]) = x.tensor a b k
      fin_cases k
      · simp [rootLine, hA, funext_iff, Fin.forall_fin_succ]
      · simp [rootLine, hQ1, funext_iff, Fin.forall_fin_succ]
      · simp [rootLine, hQ2, funext_iff, Fin.forall_fin_succ]
    | cotensor u =>
      obtain ⟨a, b, k, rfl⟩ := eq_legs u
      show 0 = x.cotensor a b k
      fin_cases k <;> simp [hB, hP0, hP1]
  intro p hp
  rw [hval, ← show χ.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal) = aeval (fun v ↦ χ (coord v)) from
    MvPolynomial.algHom_ext fun v ↦ by simp [coord]]
  simp [Ideal.Quotient.eq_zero_iff_mem.2 hp]

/-- The root lines lie on the trinion. -/
theorem rootLine_mem_zeroLocus (r : Fin 3) (e : ℂ) : rootLine r e ∈ zeroLocus ℂ pantsIdeal := by
  have h := comp_legPerm_mem_zeroLocus (rootLine_two_mem_zeroLocus hP e) (Equiv.swap r 2)
  convert h using 1
  funext v
  cases v with
  | moment l i j =>
    simp only [rootLine, Function.comp_apply, legPerm, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right]
  | tensor u =>
    simp only [rootLine, Function.comp_apply, legPerm]
    refine if_congr ⟨fun h ↦ by rw [h]; rfl, fun h ↦ funext fun m ↦ ?_⟩ rfl rfl
    simpa using congrFun h (Equiv.swap r 2 m)
  | cotensor u => rfl

/-- A point without tensors is the start of a curve into the cell along which the moments of a
given leg are constant. -/
theorem exists_tensor_curve {x : Var → ℂ} (hx : x ∈ zeroLocus ℂ pantsIdeal)
    (hQ : ∀ u, x (.tensor u) = 0) (hQ' : ∀ u, x (.cotensor u) = 0) (l : Fin 3) :
    ∃ c : Var → Polynomial ℂ, (∀ e, (fun v ↦ (c v).eval e) ∈ zeroLocus ℂ pantsIdeal) ∧
      (∀ v, (c v).eval 0 = x v) ∧ (∀ e i j, (c (.moment l i j)).eval e = x (.moment l i j)) ∧
      ∀ e, e ≠ 0 → ∃ u, (c (.tensor u)).eval e ≠ 0 := by
  let φ : PantsFunctions →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ pantsIdeal (aeval x) hx
  have hφ : ∀ v, φ (coord v) = x v := fun v ↦ aeval_X x v
  set X₀ := ofCoord (φ ∘ coord)
  obtain ⟨h, h', h''⟩ := relations_ofCoord φ
  have hT : ∀ i j k, X₀.tensor i j k = 0 := fun i j k ↦ (hφ _).trans (hQ _)
  have hsq : ∀ m, X₀.moment m * X₀.moment m = 0 := fun m ↦ by
    fin_cases m
    · exact h.moment_zero_mul_self hT
    · exact h'.moment_zero_mul_self fun i j k ↦ hT _ _ _
    · exact h''.moment_zero_mul_self fun i j k ↦ hT _ _ _
  have hone : ∀ {y : Triple ℂ}, y.Relations → (∀ i j k, y.tensor i j k = 0) →
      y.moment 0 * y.moment 0 = 0 → y.moment 2 * y.moment 2 = 0 →
      y.moment 0 = 0 ∨ y.moment 2 = 0 := fun {y} hy hy0 h0 h2 ↦ by
    refine or_iff_not_imp_right.2 fun hne ↦ ?_
    obtain ⟨k, k', hk⟩ : ∃ k k', y.moment 2 k k' ≠ 0 := by
      by_contra hall
      exact hne (Matrix.ext fun k k' ↦ not_not.1 fun hk ↦ hall ⟨k, k', hk⟩)
    ext i i'
    have := hy.sum_tensor_mul_cotensor i i' k k'
    simp only [hy0, h0, h2, zero_mul, mul_zero, Finset.sum_const_zero, trace_zero,
      Matrix.zero_apply, ite_self, add_zero, zero_add, zero_sub] at this
    have hmul : y.moment 2 k k' * y.moment 0 i i' = 0 := by linear_combination this / 2
    exact (mul_eq_zero.1 hmul).resolve_left hk
  by_cases hall : ∀ r, X₀.moment r = 0
  · have hx0 : ∀ v, x v = 0 := fun v ↦ by
      cases v with
      | moment r i j => exact (hφ _).symm.trans (congrFun (congrFun (hall r) i) j)
      | tensor u => exact hQ u
      | cotensor u => exact hQ' u
    refine ⟨fun v ↦ Polynomial.C (rootLine (l + 1) 1 v) * Polynomial.X, fun e ↦ ?_,
      fun v ↦ by simp [hx0], fun e i j ↦ ?_, fun e he ↦ ⟨0, by simpa [rootLine] using he⟩⟩
    · convert smul_mem_zeroLocus (rootLine_mem_zeroLocus hP (l + 1) 1) e using 1
      funext v
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply,
        smul_eq_mul]
      ring
    · simp [hx0, rootLine, (by decide : ∀ l : Fin 3, l ≠ l + 1) l]
  obtain ⟨r, hr⟩ := not_forall.1 hall
  have hothers : ∀ m, m ≠ r → X₀.moment m = 0 := fun m hm ↦ by
    have e1 := hone h hT (hsq 0) (hsq 2)
    have e2 := hone h' (fun i j k ↦ hT _ _ _) (hsq 1) (hsq 0)
    have e3 := hone h'' (fun i j k ↦ hT _ _ _) (hsq 2) (hsq 1)
    change X₀.moment 1 = 0 ∨ X₀.moment 0 = 0 at e2
    change X₀.moment 2 = 0 ∨ X₀.moment 1 = 0 at e3
    fin_cases r <;> fin_cases m <;>
      first
        | exact absurd rfl hm | exact e1.resolve_left hr | exact e1.resolve_right hr
        | exact e2.resolve_left hr | exact e2.resolve_right hr | exact e3.resolve_left hr
        | exact e3.resolve_right hr
  obtain ⟨g, hg, ⟨p, hp⟩, hgM⟩ := exists_conjugate_rootVector (hsq r) hr
  have hga : g.adjugate.adjugate = g := by
    rw [adjugate_adjugate _ (by simp), hg, one_pow, one_smul]
  let d : Var → ℂ
    | .tensor u => if update u r 0 = 0 then g (u r) 0 else 0
    | _ => 0
  refine ⟨fun v ↦ Polynomial.C (x v) + Polynomial.C (d v) * Polynomial.X, fun e ↦ ?_,
    fun v ↦ by simp, fun e i j ↦ by simp [d], fun e he ↦ ⟨update 0 r p, ?_⟩⟩
  · convert legVar_mem_zeroLocus (rootLine_mem_zeroLocus hP r e) r
      ⟨g.adjugate, by rw [det_adjugate, hg, one_pow]⟩ using 1
    funext v
    cases v with
    | moment m i j =>
      show _ = legVar r g.adjugate _ _
      simp only [legVar, hga, Polynomial.eval_C, d, map_zero, zero_mul, add_zero]
      rw [← hφ]
      show X₀.moment m i j = _
      split_ifs with hm
      · subst hm
        rw [hgM]
        simp [Matrix.mul_apply, momentMatrix, rootLine, Fin.sum_univ_three]
      · simp [hothers m hm, rootLine, hm]
    | tensor u =>
      show _ = legVar r g.adjugate _ _
      simp only [legVar, hga, rootLine, hQ, map_zero, zero_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, d]
      rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by
        rw [if_neg fun h ↦ hk (by simpa using congrFun h r), mul_zero]) (by simp)]
      split_ifs <;> simp
    | cotensor u =>
      show _ = legVar r g.adjugate _ _
      simp [legVar, rootLine, hQ', d]
  · simpa [hQ, d, he] using hp

end GarsideBaxter.MooreTachikawa.SlThree

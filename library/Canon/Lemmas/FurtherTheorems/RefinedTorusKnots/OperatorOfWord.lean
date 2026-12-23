/-
The knot operators of refined Chern–Simons theory as operators of words.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.RefinedInvariant
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Representation
import Canon.Lemmas.FurtherNotions.RefinedTorusKnots.KnotOperator

/-!
# Knot operators and words

The word `w` in `τ₊`, `τ₋` carries the Macdonald polynomial of a diagram to an element of the double
affine Hecke algebra, and this element acts on the space of the torus as the knot operator of the
torus knot that the first column of the matrix of `w` describes.

## Main results

* `FurtherTheorems.RefinedTorusKnots.isKnotOperator_iff_actsOnTorusSpace`: the knot operators.
* `FurtherTheorems.RefinedTorusKnots.mem_of_rectangle`,
  `FurtherTheorems.RefinedTorusKnots.rectangle_of_mem`: the diagrams of a basis and the rectangle.
-/

noncomputable section

open DAHA.TypeA FurtherNotions.RefinedTorusKnots

namespace FurtherTheorems.RefinedTorusKnots

variable {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- Each basis of Macdonald polynomials contains those of the diagrams in the `k × N` rectangle. -/
theorem mem_of_rectangle (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1) (hk : μ.rowLen 0 ≤ k) : μ ∈ B := by
  have := hL.beta_pos
  exact (hb.mem_iff hL μ).2 ⟨hn, by omega, by omega⟩

/-- For `t = q` all diagrams of the basis lie in the rectangle. -/
theorem rectangle_of_mem (hL : IsRefinedLevel n k β r v) (hb : IsTorusBasis k r v B P b)
    (hβ : β = 1) {μ : YoungDiagram} (hμ : μ ∈ B) : μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ k := by
  have := (hb.mem_iff hL μ).1 hμ
  exact ⟨this.1, by omega⟩

/-- **The knot operators are the operators of the images of `P_μ(X)`** under the automorphisms of
the double affine Hecke algebra. -/
theorem isKnotOperator_iff_actsOnTorusSpace (hL : IsRefinedLevel n k β r v)
    (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1) (hb : IsTorusBasis k r v B P b)
    {μ : YoungDiagram} {Q : Laurent ℂ n} (hQ : ∀ Q', IsMacdonaldSpecialization r v μ Q' ↔ Q' = Q)
    (hQs : Q ∈ symmetricLaurent ℂ n) (w : FreeGroup (Fin 2))
    {W : Module.End ℂ (TorusSpace n r v)} :
    IsKnotOperator hL hb μ ((modularImage w).1 0 0) ((modularImage w).1 1 0) W ↔
      ActsOnTorusSpace (tauWord n r v w (ofLaurent Q)) W := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨S, T, hS, hT, hact, -⟩ := exists_refined_operators hb hL hr
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  have hmem := ofLaurent_mem_finiteHeckeCentralizer (r := r) (v := v) hQs
  obtain ⟨A, hA⟩ :=
    exists_actsOnTorusSpace hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hmem
  have hword : ∀ h,
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)).1 0 0 =
        (modularImage w).1 0 0 →
      (modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] h)).1 1 0 =
        (modularImage w).1 1 0 →
      ActsOnTorusSpace (tauWord n r v w (ofLaurent Q))
        ((FreeGroup.lift ![S, T⁻¹] h).val * A * ((FreeGroup.lift ![S, T⁻¹] h)⁻¹).val) :=
    fun h h0 h1 => by
      rw [tauWord_eq_scalarTauWord, scalarTauWord_ofLaurent_eq (by rw [mul_one, sq])
        (mem_symmetricLaurent.1 hQs) h0.symm h1.symm]
      exact actsOnTorusSpace_word hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hact h
        hmem hA
  rw [isKnotOperator_iff hL hr hb]
  constructor
  · rintro ⟨S', T', h, Q', A', hS', hT', h0, h1, hQ', hA', rfl⟩
    obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
    obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
    obtain rfl := (hQ Q').1 hQ'
    obtain rfl := actsOnTorusSpace_unique hA hA'
    exact hword h h0 h1
  · intro hW
    obtain ⟨h, hh⟩ := exists_word (modularImage w)
    exact ⟨S, T, h, Q, A, hS, hT, by rw [hh], by rw [hh], (hQ Q).2 rfl, hA,
      actsOnTorusSpace_unique hW (hword h (by rw [hh]) (by rw [hh]))⟩

/-- The numbers `1 + t + ⋯ + t^j`, `j < N`, are not zero at a level. -/
theorem geom_sum_ne_zero (hL : IsRefinedLevel n k β r v) {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ Finset.range (j + 1), ((v : ℂ) ^ 2) ^ i ≠ 0 := by
  intro h
  have h1 := geom_sum_mul ((v : ℂ) ^ 2) (j + 1)
  rw [h, zero_mul, eq_comm, sub_eq_zero] at h1
  have h2 : (r ^ 2) ^ (β * (j + 1)) = 1 := by
    rw [pow_mul, ← hL.sq_root]
    exact Units.ext (by simpa using h1)
  have h3 := Nat.le_of_dvd (Nat.mul_pos hL.beta_pos j.succ_pos)
    (hL.isPrimitiveRoot_sq.dvd_of_pow_eq_one _ h2)
  exact absurd h3 (not_le.2 (lt_of_le_of_lt (Nat.mul_le_mul_left β (Nat.succ_le_succ hj))
    hL.lt_order))

end FurtherTheorems.RefinedTorusKnots

end

/-
The parity of the rows of Neumann–Zagier data.
-/
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.SpineCalculus.Flattening.ManyCusps
import Canon.Lemmas.SpineCalculus.Flattening.Parity

/-!
# The parity of the rows of Neumann–Zagier data

The corners of a loop on the cusps, or of an edge of the triangulation, lie at edges of the
tetrahedra, and as many of them lie in a side as in the side glued to it.  Counting the pairs of
corners in a common side shows that the products of the incidence numbers of different types add up
to an even number.  So the vector `ν` of a Neumann–Zagier datum is the diagonal of `A Bᵀ` modulo
two, and the exponents `(u · ν + u A · u B) / 2` of the q-difference equations of its state integral
are integers.

## Main results

* `TuraevViro.IsAttachedToTriangulation.two_dvd_add_dotProduct`: `ν` and the diagonal of `A Bᵀ`.
* `NeumannZagierDatum.two_dvd_exponent`: the exponents are integers.
-/

noncomputable section

open Equiv Finset Matrix

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Integers at the edges of the tetrahedra with equal sums around glued sides: the products of
the sums over different pairs of opposite edges of a tetrahedron add up to an even number. -/
theorem two_dvd_sum_oppositeSum_mul {e : T.Tet → Fin 4 → Fin 4 → ℤ}
    (h : ∀ f : T.Face, sideSum e (T.side (f, true)).1 (T.side (f, true)).2 =
      sideSum e (T.side (f, false)).1 (T.side (f, false)).2) :
    2 ∣ ∑ t, (oppositeSum e t 0 * oppositeSum e t 1 + oppositeSum e t 1 * oppositeSum e t 2 +
      oppositeSum e t 2 * oppositeSum e t 0) := by
  have key (n : ℤ) : (2 : ℤ) ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
  let r (t : T.Tet) : ℤ := e t 0 1 * (e t 0 1 - 1) + e t 0 2 * (e t 0 2 - 1) +
    e t 0 3 * (e t 0 3 - 1) + e t 1 2 * (e t 1 2 - 1) + e t 1 3 * (e t 1 3 - 1) +
    e t 2 3 * (e t 2 3 - 1)
  have hs := sum_sides_eq (fun t d => sideSum e t d * (sideSum e t d - 1)) fun f => by simp only [h]
  have ht (t : T.Tet) : ∑ d, sideSum e t d * (sideSum e t d - 1) =
      2 • (oppositeSum e t 0 * oppositeSum e t 1 + oppositeSum e t 1 * oppositeSum e t 2 +
        oppositeSum e t 2 * oppositeSum e t 0 + r t) := by
    simp [Fin.sum_univ_four, sideSum, oppositeSum, r]
    ring
  simp only [ht, ← smul_sum, smul_right_inj (two_ne_zero : (2 : ℕ) ≠ 0)] at hs
  rw [sum_add_distrib] at hs
  refine (dvd_add_left (dvd_sum fun t _ => ?_)).1 (hs ▸ dvd_sum fun f _ => key _)
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (key _) (key _)) (key _)) (key _)) (key _))
    (key _)

/-- The incidence numbers of an edge have this parity. -/
theorem two_dvd_sum_edgeCount_mul (e : T.Edge) :
    (2 : ℤ) ∣ ∑ t, ((T.edgeCount e t 0 : ℤ) * T.edgeCount e t 1 +
      T.edgeCount e t 1 * T.edgeCount e t 2 + T.edgeCount e t 2 * T.edgeCount e t 0) := by
  classical
  let k : T.Edge → ℤ := Pi.single e 1
  have hk (t : T.Tet) (j : Fin 3) :
      (T.edgeCount e t j : ℤ) = oppositeSum (fun t a b => k (T.joinEdge t a b)) t j :=
    congrFun (congrFun (edgeCount_eq_pairWeight e) t) j
  simp only [hk]
  refine two_dvd_sum_oppositeSum_mul fun f => ?_
  have hs (t : T.Tet) (a b : Fin 4) : k (T.joinEdge t a b) = k (T.joinEdge t b a) := by
    simp only [joinEdge, TetEdge.join_comm a b]
  obtain ⟨π, hb⟩ : ∃ π : Perm (Fin 4), π 3 = (T.side (f, false)).2 :=
    ⟨swap 3 _, swap_apply_left _ _⟩
  have hn {i j : Fin 4} (h : i ≠ j) : π i ≠ π j := π.injective.ne h
  have hn' {i j : Fin 4} (h : i ≠ j) : T.perm f (π i) ≠ T.perm f (π j) :=
    (T.perm f).injective.ne (hn h)
  rw [← T.perm_apex f, ← hb,
    sideSum_eq hs _ (hn (show 0 ≠ 1 by decide)) (hn (show 0 ≠ 2 by decide))
      (hn (show 0 ≠ 3 by decide)) (hn (show 1 ≠ 2 by decide)) (hn (show 1 ≠ 3 by decide))
      (hn (show 2 ≠ 3 by decide)),
    sideSum_eq hs _ (hn' (show 0 ≠ 1 by decide)) (hn' (show 0 ≠ 2 by decide))
      (hn' (show 0 ≠ 3 by decide)) (hn' (show 1 ≠ 2 by decide)) (hn' (show 1 ≠ 3 by decide))
      (hn' (show 2 ≠ 3 by decide))]
  have hg {i j : Fin 4} (h : i ≠ j) (hi : i ≠ 3) (hj : j ≠ 3) :
      T.joinEdge (T.side (f, true)).1 (T.perm f (π i)) (T.perm f (π j)) =
        T.joinEdge (T.side (f, false)).1 (π i) (π j) :=
    T.joinEdge_glue f (hn h) (hb ▸ hn hi) (hb ▸ hn hj)
  rw [hg (by decide) (by decide) (by decide), hg (by decide) (by decide) (by decide),
    hg (by decide) (by decide) (by decide)]

open Classical in
/-- The corner numbers of a loop on the cusps have this parity. -/
theorem two_dvd_sum_cornerCount_mul (L : T.CuspLoop) :
    2 ∣ ∑ t, (L.cornerCount t 0 * L.cornerCount t 1 + L.cornerCount t 1 * L.cornerCount t 2 +
      L.cornerCount t 2 * L.cornerCount t 0) := by
  let e (t : T.Tet) (a b : Fin 4) : ℤ :=
    ∑ i, if (L.step i).1 = t ∧ leadingEdge (L.step i).2 = TetEdge.join a b then 1 else 0
  have hs (t : T.Tet) (d : Fin 4) : sideSum e t d = SpineCalculus.sideCrossings L t d := by
    have key : ∀ (π : Perm (Fin 4)) (d : Fin 4), sideSum (T := T)
        (fun _ a b => if leadingEdge π = TetEdge.join a b then (1 : ℤ) else 0) t d =
          (if π 2 = d then 1 else 0) + if π 3 = d then 1 else 0 := by
      simp only [sideSum]
      decide +kernel
    have hi (i : Fin (L.n + 1)) : ((if (L.step i).1 = t ∧ (L.step i).2 2 = d then (1 : ℤ) else 0) +
        if (L.step i).1 = t ∧ (L.step i).2 3 = d then 1 else 0) = sideSum (T := T) (fun t a b =>
          if (L.step i).1 = t ∧ leadingEdge (L.step i).2 = TetEdge.join a b then 1 else 0) t d := by
      by_cases ht : (L.step i).1 = t
      · simp only [ht, true_and, ← key, sideSum]
      · simp only [sideSum, ht, false_and, if_false, add_zero]
        fin_cases d <;> rfl
    rw [SpineCalculus.sideCrossings, sum_congr rfl fun i _ => hi i]
    fin_cases d <;> simp [sideSum, e, sum_add_distrib]
  have h := two_dvd_sum_oppositeSum_mul (e := e) fun f => by
    rw [hs, hs, SpineCalculus.sideCrossings_side]
  have hc (t : T.Tet) (j : Fin 3) :
      ((oppositeSum e t j : ℤ) : ZMod 2) = (L.cornerCount t j : ℤ) := by
    have key : ∀ (π : Perm (Fin 4)) (j : Fin 3),
        ((if leadingEdge π = TetEdge.join 0 (![1, 2, 3] j) then (1 : ZMod 2) else 0) +
          if leadingEdge π = TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) then 1 else 0) =
        if (leadingEdge π).parameterIndex = j then ((-(Perm.sign π : ℤ) : ℤ) : ZMod 2) else 0 := by
      decide +kernel
    simp only [oppositeSum, e, CuspLoop.cornerCount, ← sum_add_distrib, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases ht : (L.step i).1 = t
    · simpa [ht] using key (L.step i).2 j
    · simp [ht]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h
  push_cast at h ⊢
  simpa only [hc] using h

end SpineCalculus

namespace TuraevViro

open SpineCalculus

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} {ν : ι → ℤ}

/-- **The parity of the rows**: in matrices read off from a one-cusped triangulation `ν` is the
diagonal of `A Bᵀ` modulo two. -/
theorem IsAttachedToTriangulation.two_dvd_add_dotProduct (h : IsAttachedToTriangulation A B ν)
    (i : ι) : 2 ∣ ν i + A i ⬝ᵥ B i := by
  obtain ⟨M, _, T, tet, L, -, -, e, i₀, h⟩ := h
  have key (c : T.Tet → Fin 3 → ℤ) (d : ℤ) (hd : 2 ∣ d)
      (hc : 2 ∣ ∑ t, (c t 0 * c t 1 + c t 1 * c t 2 + c t 2 * c t 0))
      (hA : ∀ j, A i j = c (tet j) 0 - c (tet j) 1 ∧ B i j = c (tet j) 2 - c (tet j) 1)
      (hν : ν i = d - ∑ t, c t 1) : 2 ∣ ν i + A i ⬝ᵥ B i := by
    have h1 : A i ⬝ᵥ B i = ∑ t, (c t 0 - c t 1) * (c t 2 - c t 1) := by
      rw [← Equiv.sum_comp tet]
      exact sum_congr rfl fun j _ => by rw [(hA j).1, (hA j).2]
    have h2 : ν i + A i ⬝ᵥ B i = d + ∑ t, (c t 0 * c t 1 + c t 1 * c t 2 + c t 2 * c t 0) +
        ∑ t, (c t 1 * (c t 1 - 1) - 2 * (c t 0 * c t 1 + c t 1 * c t 2)) := by
      rw [h1, hν, sub_add, add_assoc, ← sum_add_distrib, ← sum_sub_distrib, sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun t _ => by ring
    rw [h2]
    exact dvd_add (dvd_add hd hc) (dvd_sum fun t _ =>
      dvd_sub (Int.even_mul_pred_self _).two_dvd (dvd_mul_right _ _))
  by_cases hi : i = i₀
  · obtain ⟨hA, hν⟩ := (h i).2 hi
    exact key L.cornerCount 0 (dvd_zero _) (two_dvd_sum_cornerCount_mul L) hA (by rw [hν, zero_sub])
  · obtain ⟨hA, hν⟩ := (h i).1 hi
    exact key (fun t j => T.edgeCount (e i) t j) 2 dvd_rfl (two_dvd_sum_edgeCount_mul _) hA hν

end TuraevViro

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- **Twice the exponent** of an integral combination `u` of the gluing equations is even. -/
theorem two_dvd_exponent (u : ι → ℤ) : 2 ∣ u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) := by
  have hsymm (u v : ι → ℤ) : (v ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) = (u ᵥ* D.A) ⬝ᵥ (v ᵥ* D.B) := by
    rw [dotProduct_comm, ← dotProduct_mulVec, ← dotProduct_mulVec, ← mulVec_transpose,
      ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec, D.mul_transpose_eq]
  let φ : (ι → ℤ) →+ ZMod 2 := AddMonoidHom.mk'
    (fun u => ((u ⬝ᵥ D.ν + (u ᵥ* D.A) ⬝ᵥ (u ᵥ* D.B) : ℤ) : ZMod 2)) fun u v => by
      rw [← Int.cast_add, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨(u ᵥ* D.A) ⬝ᵥ (v ᵥ* D.B), ?_⟩
      simp only [add_dotProduct, add_vecMul, dotProduct_add, hsymm u v, Nat.cast_ofNat]
      ring
  have hφ : φ = 0 := by
    ext i
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ?_
    simpa [row_def] using D.attached.two_dvd_add_dotProduct i
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (DFunLike.congr_fun hφ u)

end NeumannZagierDatum

end

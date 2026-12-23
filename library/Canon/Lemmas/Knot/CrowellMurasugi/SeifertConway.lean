/-
The symmetrised Alexander polynomial of a link diagram from a Seifert matrix of the link.
-/
import Canon.Knot.SeifertAlexander
import Canon.LinkPoly.SymmetrizedAlexander
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.SeifertFormula
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Knot.SeifertBandSkein
import Canon.Lemmas.Knot.Signature.JonesNegOne
import Canon.Lemmas.Knot.SkeinTriple.Diagram
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.Lemmas.LinkPoly.ConwayDescent

/-!
# The symmetrised Alexander polynomial and the Seifert matrices of a link

For a Seifert matrix `S` with `r` rows of an oriented link with at least one component, the
symmetrised Alexander polynomial `∇ (T - T⁻¹)` of every diagram of the link is
`det (T⁻¹ S - T Sᵀ)`.  For a knot both are the Conway-normalised Alexander polynomial.  A link
with more components is the third link of a skein triple whose other two links have bordered
Seifert matrices with corners `c` and `c + 1`, and the determinants of these differ by
`(T - T⁻¹)` times that of `S`, as Conway's relation asks.

## Main results

* `Matrix.det_symmetricSeifert_bordered_sub`: the determinants of the two bordered matrices.
* `Knot.IsSeifertMatrix.det_eq_symmetrizedAlexander`: the identity.
* `Knot.IsSeifertMatrix.mapDomain_seifertAlexander`: `det (S - t Sᵀ)` at `t = T ^ 2` is `T ^ r`
  times the symmetrised Alexander polynomial.
-/

open scoped Manifold
open LaurentPolynomial Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant `det (s⁻¹ S - s Sᵀ)` is `(-1) ^ n` times `det (s S - s⁻¹ Sᵀ)`. -/
theorem det_symmetricSeifert_eq (S : Matrix ι ι ℤ) :
    ((T (-1) : ℤ[T;T⁻¹]) • S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C).det =
      (-1) ^ Fintype.card ι *
        ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map C).det := by
  rw [← det_seifert_transpose S, ← det_neg, transpose_transpose, neg_sub]

/-- Two matrices obtained by bordering `Qᵀ S Q`, `det Q = ± 1`, with the same column and row and
corners `c` and `c + 1`: the values of `det (s⁻¹ X - s Xᵀ)` differ by `s - s⁻¹` times that at
`S`. -/
theorem det_symmetricSeifert_bordered_sub {r : ℕ} (S Q : Matrix (Fin r) (Fin r) ℤ)
    (hQ : IsUnit Q.det) (u v : Fin r → ℤ) (c : ℤ) :
    let B : ℤ → Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ := fun z =>
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
        (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => z))
    let d : ∀ {m : ℕ}, Matrix (Fin m) (Fin m) ℤ → ℤ[T;T⁻¹] := fun X =>
      ((T (-1) : ℤ[T;T⁻¹]) • X.map C - (T 1 : ℤ[T;T⁻¹]) • Xᵀ.map C).det
    d (B c) - d (B (c + 1)) = (T 1 - T (-1)) * d S := by
  intro B d
  have hQ2 : (C Q.det : ℤ[T;T⁻¹]) * C Q.det = 1 := by
    rw [← map_mul, Int.isUnit_mul_self hQ, map_one]
  have hB : ∀ z, d (B z) = (fromBlocks
      ((T (-1) : ℤ[T;T⁻¹]) • (Qᵀ * S * Q).map C - (T 1 : ℤ[T;T⁻¹]) • (Qᵀ * S * Q)ᵀ.map C)
      (of fun i (_ : Fin 1) => T (-1) * C (u i) - T 1 * C (v i))
      (of fun (_ : Fin 1) j => T (-1) * C (v j) - T 1 * C (u j))
      (of fun _ _ => (T (-1) - T 1) * C z)).det := by
    intro z
    rw [← det_reindex_self (finSumFinEquiv (m := r) (n := 1))]
    refine congrArg det ?_
    refine Matrix.ext fun i j => ?_
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j
    · simp [B, -eq_intCast, -transpose_mul, -Matrix.map_mul]
    · simp [B, -eq_intCast]
    · simp [B, -eq_intCast]
    · simp [B, -eq_intCast]
      ring
  have hQS : ((Q.map C)ᵀ * ((T (-1) : ℤ[T;T⁻¹]) • S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C) *
      Q.map C) = (T (-1) : ℤ[T;T⁻¹]) • (Qᵀ * S * Q).map C -
        (T 1 : ℤ[T;T⁻¹]) • (Qᵀ * S * Q)ᵀ.map C := by
    simp only [transpose_mul, transpose_transpose, Matrix.map_mul, transpose_map,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hB, hB, show (of fun _ _ => (T (-1) - T 1) * C (c + 1) : Matrix (Fin 1) (Fin 1) ℤ[T;T⁻¹]) =
      (of fun _ _ => (T (-1) - T 1) * C c) + of fun _ _ => T (-1) - T 1 by
        exact Matrix.ext fun i j => by simp [-eq_intCast]; ring,
    det_fromBlocks_add_corner, ← hQS, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  linear_combination (T 1 - T (-1)) * d S * hQ2

end Matrix

namespace Knot

open Diagram LinkPoly

/-- Two diagrams of one link of `ℝ³` have the same Conway polynomial. -/
theorem conway_eq_of_isDiagramOf {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) : conway P o = conway P' o' :=
  Homfly.eq_of_isDiagramOfSphere isHomflyPT_conway (D := ⟨P, o⟩) (D' := ⟨P', o'⟩)
    ⟨L, Link.IsotopicB.refl _, h⟩ ⟨L, Link.IsotopicB.refl _, h'⟩ (Link.Equivalent.refl _)

/-- The symmetrised Alexander polynomial of a diagram of a knot with Seifert matrix `S` is
`det (T S - T⁻¹ Sᵀ)`. -/
theorem IsSeifertMatrix.det_eq_symmetrizedAlexander_of_knot
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ((T 1 : ℤ[T;T⁻¹]) • S.map C - (T (-1) : ℤ[T;T⁻¹]) • Sᵀ.map C).det =
      symmetrizedAlexander P o := by
  obtain ⟨⟨Δ, hΔ, hΔn⟩, hall⟩ :=
    Alexander.conwayNormalized_eq_det_of_isSeifertMatrix L.toSphere L (Link.IsotopicB.refl _) S hS
  obtain ⟨k, N, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot L.toSphere
  have hΔβ := hΔn.eq_alexander_of_isClosure hΔ hK hβ
  obtain ⟨w, L', rfl, hL', hiso⟩ := hβ
  have hN : 0 < N := by
    obtain ⟨f, -⟩ := hL'
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hdiag : (Braid.closureDiagram w).IsDiagramOfSphere (Braid.closureOrientation w) L.toSphere :=
    ⟨L', hK.trans (Link.isotopic_toSphere_iff.2 hiso).symm, hL'.isDiagramOf⟩
  obtain ⟨-, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w k ⟨w, L', rfl, hL', hiso⟩
  have hev : Even (((N + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum
      (N + 1) (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w)))) := by
    rw [Burau.toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred (Nat.succ_pos N)]
    exact ColoredJones.even_of_isCycleOn (Nat.succ_pos N) w hcyc
  have hconway : conway P o = conway (Braid.closureDiagram w) (Braid.closureOrientation w) :=
    Homfly.eq_of_isDiagramOfSphere isHomflyPT_conway (D := ⟨P, o⟩)
      (D' := ⟨_, _⟩) ⟨L, Link.IsotopicB.refl _, hP⟩ hdiag (Link.Equivalent.refl _)
  rw [← hall Δ hΔ hΔn, symmetrizedAlexander, hconway,
    isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w,
    Burau.aeval_conwayPolynomial_of_even _ hev, hΔβ]

/-- **The symmetrised Alexander polynomial and a Seifert matrix.**  For a Seifert matrix `S` of
a link with at least one component and an oriented diagram `(P, o)` of the link, the symmetrised
Alexander polynomial of `(P, o)` is `det (T⁻¹ S - T Sᵀ)`. -/
theorem IsSeifertMatrix.det_eq_symmetrizedAlexander {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ((T (-1) : ℤ[T;T⁻¹]) • S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C).det =
      symmetrizedAlexander P o := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing r P with
  | zero =>
    obtain ⟨g, rfl, -⟩ := hS.exists_eq_two_mul_and_det_sub_transpose
    rw [det_symmetricSeifert_eq, hS.det_eq_symmetrizedAlexander_of_knot hP, Fintype.card_fin,
      pow_mul, neg_one_sq, one_pow, one_mul]
  | succ m ih =>
    obtain ⟨L0, Lp, Lm, Q, u, v, c, hiso, hT, hQ, hSp, hSm⟩ := hS.exists_isSkeinTriple_bordered
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, hDm, hDz⟩ := hT.exists_isSkeinTriple_diagram
    have hp := ih hSp hDp
    have hm := ih hSm hDm
    have hz : conway P o = conway Pz.1 Pz.2 :=
      conway_eq_of_isDiagramOf (hP.of_isotopic hiso) hDz
    have hskein : conway Pp.1 Pp.2 - conway Pm.1 Pm.2 = Polynomial.X * conway Pz.1 Pz.2 := by
      simpa using isHomflyPT_conway.skein Pp Pm Pz Fact.out hPMZ
    have hd := Matrix.det_symmetricSeifert_bordered_sub S Q hQ u v c
    dsimp only at hd
    rw [hp, hm] at hd
    have hne : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
      have h1 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)
      omega
    refine mul_left_cancel₀ hne ?_
    rw [← hd, symmetrizedAlexander, symmetrizedAlexander, symmetrizedAlexander, hz, ← map_sub,
      hskein, map_mul, Polynomial.aeval_X]

/-- **`det (S - t Sᵀ)` of a Seifert matrix.**  With `t = T ^ 2` it is `T ^ r` times the
symmetrised Alexander polynomial of every diagram of the link, `r` the number of rows. -/
theorem IsSeifertMatrix.mapDomain_seifertAlexander {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) S.seifertAlexander =
      T r * symmetrizedAlexander P o := by
  rw [← hS.det_eq_symmetrizedAlexander hn hP, ← mapDomainRingHom_mulLeft_two_apply,
    Matrix.seifertAlexander, RingHom.map_det]
  have h : (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))).mapMatrix
        (S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C) =
      (T 1 : ℤ[T;T⁻¹]) • ((T (-1) : ℤ[T;T⁻¹]) • S.map C - (T 1 : ℤ[T;T⁻¹]) • Sᵀ.map C) := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.map_sub, RingHom.map_mul, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_T, mapDomain_two_mul_C, transpose_apply]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
    norm_num
  rw [h, det_smul, T_pow, Fintype.card_fin, mul_one]

end Knot

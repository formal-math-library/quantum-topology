/-
Sawollek's polynomial as an exact value of the determinant of the classical Gauss code.
-/
import Canon.Lemmas.Virtual.Alexander.MoveInvariance
import Canon.Lemmas.Virtual.Alexander.Polynomials

/-!
# Sawollek's polynomial under the moves

The sign `(-1) ^ w` cancels the sign of the passage from left and right to over and under, so
Sawollek's polynomial is `x ^ w` times the determinant of the classical code.  Hence it is an
invariant of virtual links up to powers of `x`, sign included, and vanishes on classical links.

## Main results

* `FurtherTheory.Sawollek.sawollekPolynomial_eq_codeAlexander`: the exact value.
* `FurtherTheory.Sawollek.exists_zpow_mul_of_equivalent`: invariance up to powers of `x`.
* `FurtherTheory.Sawollek.sawollekPolynomial_eq_zero_of_isClassical`: classical links.
-/

open Matrix Diagram Reidemeister Virtual Virtual.Alexander

namespace FurtherTheory.Sawollek

variable {R : Type*} [CommRing R]

/-- Powers of one unit multiply by adding the exponents. -/
theorem prod_zpow_eq {ι : Type*} (s : Finset ι) (a : Rˣ) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, _root_.zpow_add]

variable (X : OrientedDiagram)

/-- `-1` to the writhe is `-1` to the number of classical crossings. -/
theorem neg_one_zpow_writhe :
    ((-1 : Rˣ) ^ X.writhe) = (-1 : Rˣ) ^ Fintype.card X.ClassicalCrossing := by
  rw [OrientedDiagram.writhe, ← prod_zpow_eq, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [PD.sign]
  split_ifs <;> simp

/-- Exchanging over and under at every crossing, as a permutation of the passages. -/
def flipPassages : Equiv.Perm X.Passage :=
  Equiv.prodCongrRight fun _ => Equiv.swap false true

/-- Its sign. -/
theorem sign_flipPassages :
    Equiv.Perm.sign (flipPassages X) = (-1) ^ Fintype.card X.ClassicalCrossing := by
  rw [flipPassages, Equiv.Perm.sign_prodCongrRight]
  simp

/-- From left and right to over and under: every crossing exchanges the two. -/
theorem outSide_trans_inSide : (outSide X).trans (inSide X).symm = flipPassages X := by
  refine Equiv.ext fun ⟨c, b⟩ => ?_
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  cases b <;> cases h : (Arrow.diagramCode X).sgn c <;>
    simp [flipPassages, h]

/-- With `x = (s t)⁻¹`, `y = -t⁻¹` the determinant of `M - P` is `(-1) ^ n x ^ w` times that of
the code. -/
theorem det_blockMatrix_sub_joinMatrix (s t : Rˣ) :
    (X.blockMatrix (s * t)⁻¹ (-t⁻¹) - X.joinMatrix (R := R)).det =
      (((-1 : Rˣ) ^ Fintype.card X.ClassicalCrossing * (s * t)⁻¹ ^ X.writhe : Rˣ) : R) *
        transferDet (Arrow.diagramCode X).nxt
          (GaussCode.crossingBlocks s t (Arrow.diagramCode X).sgn) := by
  set G := Arrow.diagramCode X
  set e : X.ClassicalCrossing → Matrix Bool Bool R := fun c => Matrix.of fun α β =>
    if α then (if β then GaussCode.signUnit s (!G.sgn c) else 0)
    else if β then -((1 - GaussCode.signUnit s (G.sgn c) * GaussCode.signUnit t (G.sgn c)) *
      (GaussCode.signUnit s (!G.sgn c) * GaussCode.signUnit t (!G.sgn c)))
    else GaussCode.signUnit t (!G.sgn c) with he
  have hrow : (X.blockMatrix (s * t)⁻¹ (-t⁻¹) - X.joinMatrix (R := R)).submatrix (inSide X)
      (outSide X) = Matrix.of fun p k =>
      ∑ β, e p.1 p.2 β * (1 - (GaussCode.crossingBlocks s t G.sgn).submatrix id G.nxt) (p.1, β) k
      := by
    ext ⟨c, α⟩ ⟨d, γ⟩
    have hjoin : X.joinMatrix (R := R) (inSide X (c, α)) (outSide X (d, γ)) =
        if G.nxt (d, γ) = (c, α) then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [← joinedTo_iff, OrientedDiagram.JoinedTo]
      have h1 := (halfEdge_eq X d.1 (γ == G.sgn d)).2
      have h2 := (halfEdge_eq X c.1 (α != G.sgn c)).1
      have e1 : ((γ == G.sgn d) == (gaussOfPD X.code X.orientation).sgn d.1) = γ := by
        show ((γ == G.sgn d) == G.sgn d) = γ
        cases γ <;> cases G.sgn d <;> rfl
      have e2 : ((α != G.sgn c) != (gaussOfPD X.code X.orientation).sgn c.1) = α := by
        show ((α != G.sgn c) != G.sgn c) = α
        cases α <;> cases G.sgn c <;> rfl
      rw [e1] at h1
      rw [e2] at h2
      show X.code.straightened X.virtualCrossings (X.halfEdge d.1 true (γ == G.sgn d)) =
        X.halfEdge c.1 false (α != G.sgn c) ↔ _
      rw [h1, h2]
    have hsum : ∀ k, ∑ β, e c α β * GaussCode.crossingBlocks s t G.sgn (c, β) k =
        if k = (c, α) then 1 else 0 := by
      intro k
      obtain ⟨c', β'⟩ := k
      by_cases hc : c = c'
      · subst hc
        cases hs : G.sgn c <;> cases α <;> cases β' <;>
          simp [he, GaussCode.crossingBlocks, GaussCode.signUnit, hs] <;>
          grind [Units.mul_inv, Units.inv_mul]
      · simp [GaussCode.crossingBlocks, hc, Ne.symm hc]
    have hblock : X.blockMatrix (s * t)⁻¹ (-t⁻¹) (inSide X (c, α)) (outSide X (d, γ)) =
        if c = d then e c α γ else 0 := by
      show (if c = d then _ else 0) = _
      by_cases hcd : c = d
      · subst hcd
        simp only [if_pos, sign_eq_one_iff, inSide_apply, outSide_apply]
        cases hs : G.sgn c <;> cases α <;> cases γ <;>
          simp [he, hs, GaussCode.signUnit, mul_comm] <;>
          grind [Units.mul_inv, Units.inv_mul]
      · rw [if_neg hcd, if_neg hcd]
    rw [Matrix.submatrix_apply, Matrix.sub_apply, hblock, hjoin, of_apply]
    simp only [Matrix.sub_apply, submatrix_apply, id_eq, mul_sub, Finset.sum_sub_distrib, hsum]
    congr 1
    · by_cases hcd : c = d
      · subst hcd; simp [one_apply, mul_ite]
      · simp [one_apply, hcd]
  set A := X.blockMatrix (s * t)⁻¹ (-t⁻¹) - X.joinMatrix (R := R)
  have hA : A.submatrix (inSide X) (outSide X) =
      (A.submatrix (inSide X) (inSide X)).submatrix id (flipPassages X) := by
    ext i j
    simp [← outSide_trans_inSide]
  have hdet := congrArg Matrix.det (hA.symm.trans hrow)
  rw [det_permute', det_submatrix_equiv_self, det_crossingwise_mul, sign_flipPassages] at hdet
  have he2 : ∀ c, (e c).det =
      (((s * t)⁻¹ ^ X.code.sign X.orientation c.1 : Rˣ) : R) := fun c => by
    have hs : X.code.sign X.orientation c.1 = if G.sgn c then 1 else -1 := by
      have h := sign_eq_one_iff X c
      rw [PD.sign] at h ⊢
      cases hg : G.sgn c <;> simp [G] at hg <;> simp [hg] at h <;> simp [h]
    rw [← det_submatrix_equiv_self finTwoEquiv, det_fin_two, hs]
    simp only [he, submatrix_apply, of_apply, show finTwoEquiv 0 = false from rfl,
      show finTwoEquiv 1 = true from rfl, Bool.false_eq_true, if_false, if_true, mul_zero,
      sub_zero]
    cases G.sgn c <;> simp [GaussCode.signUnit, mul_comm]
  have hsq : (((-1 : ℤˣ) ^ Fintype.card X.ClassicalCrossing : ℤˣ) : R) *
      (((-1 : ℤˣ) ^ Fintype.card X.ClassicalCrossing : ℤˣ) : R) = 1 := by
    simp [← mul_pow]
  rw [show X.writhe = ∑ c : X.ClassicalCrossing, X.code.sign X.orientation c from rfl,
    ← prod_zpow_eq]
  simp only [he2] at hdet
  rw [Units.val_mul, Units.coe_prod, mul_assoc,
    show transferDet G.nxt (GaussCode.crossingBlocks s t G.sgn) =
      (1 - (GaussCode.crossingBlocks s t G.sgn).submatrix id G.nxt).det from rfl, ← hdet,
    ← mul_assoc]
  conv_lhs => rw [← one_mul A.det, ← hsq]
  simp

/-- Sawollek's polynomial at `x = (s t)⁻¹`, `y = -t⁻¹` is `x ^ w` times the determinant of the
code. -/
theorem sawollekPolynomial_substitute (hX : 0 < X.code.numComponentsB) (s t : Rˣ) :
    X.sawollekPolynomial (s * t)⁻¹ (-t⁻¹) =
      (((s * t)⁻¹ ^ X.writhe : Rˣ) : R) *
        GaussCode.codeAlexander s t (Arrow.diagramCode X) := by
  unfold OrientedDiagram.sawollekPolynomial GaussCode.codeAlexander
  by_cases hm : X.numCrossingFreeComponents = 0
  · rw [if_pos ⟨hm, numClassical_pos X hX hm⟩, if_pos (by rwa [← numCrossingFreeComponents_eq]),
      det_blockMatrix_sub_joinMatrix, neg_one_zpow_writhe, ← mul_assoc, ← Units.val_mul,
      ← mul_assoc, ← mul_pow]
    simp
  · rw [if_neg fun h => hm h.1, if_neg (by rwa [← numCrossingFreeComponents_eq]), mul_zero]

/-- Sawollek's polynomial is `x ^ w` times the determinant of the code at `s = -y x⁻¹`,
`t = -y⁻¹`. -/
theorem sawollekPolynomial_eq_codeAlexander (hX : 0 < X.code.numComponentsB) (x y : Rˣ) :
    X.sawollekPolynomial x y = ((x ^ X.writhe : Rˣ) : R) *
      GaussCode.codeAlexander (-y * x⁻¹) (-y⁻¹) (Arrow.diagramCode X) := by
  have hx : (-y * x⁻¹ * -y⁻¹)⁻¹ = x := by
    simp [mul_comm]
  have h := sawollekPolynomial_substitute X hX (-y * x⁻¹) (-y⁻¹)
  rwa [hx, inv_neg, inv_inv, neg_neg] at h

/-- Without components the polynomial is zero. -/
theorem sawollekPolynomial_eq_zero_of_no_component (hX : ¬ 0 < X.code.numComponentsB) (x y : Rˣ) :
    X.sawollekPolynomial x y = 0 := by
  refine if_neg fun ⟨hm, hn⟩ => hX ((Arrow.componentCount_diagramCode_pos X).1 ?_)
  obtain ⟨c, hc⟩ := Finset.card_pos.1 hn
  have : Nonempty X.ClassicalCrossing := ⟨⟨c, by simpa using hc⟩⟩
  unfold Arrow.componentCount
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  unfold Diagram.numCycles
  exact (@Fintype.card_pos_iff _ (_)).2
    ⟨Quotient.mk'' (Classical.arbitrary X.ClassicalCrossing, true)⟩

/-- Diagrams of one virtual link have polynomials that differ by a power of `x`, with no sign. -/
theorem exists_zpow_mul_of_equivalent (x y : Rˣ) {X Y : OrientedDiagram} (h : X.Equivalent Y) :
    ∃ k : ℤ, Y.sawollekPolynomial x y = ((x ^ k : Rˣ) : R) * X.sawollekPolynomial x y := by
  by_cases hX : 0 < X.code.numComponentsB
  · obtain ⟨n, hn⟩ := codeAlexander_of_equivalent (-y * x⁻¹) (-y⁻¹) h
    refine ⟨Y.writhe + -n + -X.writhe, ?_⟩
    rw [sawollekPolynomial_eq_codeAlexander X hX,
      sawollekPolynomial_eq_codeAlexander Y ((Arrow.invariant_of_equivalent h).1.1 hX), hn,
      show -y * x⁻¹ * -y⁻¹ = x⁻¹ by simp [mul_comm]]
    simp only [← mul_assoc, ← Units.val_mul, _root_.inv_zpow', ← _root_.zpow_add]
    rw [add_assoc _ (-X.writhe), neg_add_cancel, add_zero]
  · exact ⟨0, by
      rw [sawollekPolynomial_eq_zero_of_no_component X hX, mul_zero,
        sawollekPolynomial_eq_zero_of_no_component Y
          fun hY => hX ((Arrow.invariant_of_equivalent h).1.2 hY)]⟩

/-- The polynomial vanishes on the diagrams of classical links. -/
theorem sawollekPolynomial_eq_zero_of_isClassical (x y : Rˣ) (h : X.IsClassical) :
    X.sawollekPolynomial x y = 0 := by
  by_cases hX : 0 < X.code.numComponentsB
  · obtain ⟨Y, hY, hV⟩ := h
    rw [sawollekPolynomial_eq_codeAlexander X hX,
      codeAlexander_eq_zero_of_equivalent_classical _ _ hY hV hX, mul_zero]
  · exact sawollekPolynomial_eq_zero_of_no_component X hX x y

/-- On a diagram each of whose components meets a classical crossing, `(-1) ^ w det (M - P)` is
zero as soon as some diagram of the same virtual link has a component that meets none. -/
theorem det_eq_zero_of_equivalent_of_crossingFree (x y : Rˣ) {X Y : OrientedDiagram}
    (h : X.Equivalent Y) (hX : X.numCrossingFreeComponents ≠ 0)
    (hY : Y.numCrossingFreeComponents = 0) (hn : 0 < Y.numClassical) :
    (Y.blockMatrix x y - Y.joinMatrix (R := R)).det = 0 := by
  obtain ⟨k, hk⟩ := exists_zpow_mul_of_equivalent x y h
  rw [OrientedDiagram.sawollekPolynomial, if_pos ⟨hY, hn⟩, OrientedDiagram.sawollekPolynomial,
    if_neg fun h => hX h.1, mul_zero] at hk
  exact (Units.isUnit _).mul_right_eq_zero.1 hk

end FurtherTheory.Sawollek

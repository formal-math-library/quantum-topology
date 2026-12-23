/-
The shapes of the three ideal tetrahedra of the knot 5₂ and the official equations.
-/
import Canon.Lemmas.FurtherTheory.IdealExterior.FiveTwoTable
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.Links2.Proofs.FiveTwo.Gluing
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Representations

/-!
# The shapes of the three ideal tetrahedra of the knot `5₂`

The data `Canon.FiveTwo.gluing q` of the proofs place the three ideal tetrahedra in hyperbolic
space.  With the official names of the vertices their shapes are `-q ^ 3`, `q ^ (-2)` and `-q ^ 3`.
For the root `q` of the proofs these are the solutions of the official gluing and completeness
equations of the complement of `5₂` whose imaginary parts are positive.

## Main results

* `Published2.Links.FiveTwo.crossRatio_eq`: the shapes of the tetrahedra.
* `Published2.Links.FiveTwo.isCompleteShape_iff`: they are the solutions of the gluing and
  completeness equations with positive imaginary parts.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace

namespace Published2.Links.FiveTwo

open Canon.FiveTwo Canon.IdealTetrahedron FurtherTheory.IdealExterior

open FigureEightCusp (ofValues)

/-- Vectors along the sides of the truncation triangles that fit across the faces, and turn by the
shapes at the corners, show that every normal loop has holonomy one. -/
theorem holonomy_eq_one {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    (hT : T.IsOrientedIdeal) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    {S : T.Tet → Fin 4 → Fin 4 → Fin 4 → ℂ} (h0 : ∀ t (π : Perm (Fin 4)), S t (π 0) (π 1) (π 2) ≠ 0)
    (hswap : ∀ t a b c, S t a c b = -S t a b c)
    (hturn : ∀ t (π : Perm (Fin 4)), S t (π 0) (π 1) (π 2) =
      edgeParameters (z t) (leadingEdge π).parameterIndex ^ (-(Perm.sign π : ℤ)) *
        S t (π 0) (π 1) (π 3))
    (hglue : ∀ t d a b c, a ≠ d → b ≠ d → c ≠ d → S (T.neighbourSide t d).1 (T.gluingPerm t d a)
      (T.gluingPerm t d b) (T.gluingPerm t d c) = S t a b c) (L : T.CuspLoop) :
    L.holonomy z = 1 := by
  let π i := (L.step i).2
  let F i : ℂ := ((Perm.sign (π i) : ℤ) : ℂ) * S (L.step i).1 (π i 0) (π i 1) (π i 3)
  have hF i : F (i + 1) = edgeParameters (z (L.step i).1) (leadingEdge (π i)).parameterIndex ^
      (-(Perm.sign (π i) : ℤ)) * F i := by
    let σ := T.gluingPerm (L.step i).1 (π i 3)
    have ht : (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 (π i 3)).1 :=
      congrArg Prod.fst (L.tet_step_succ i)
    have hb : π (i + 1) 2 = σ (π i 3) :=
      (congrArg Prod.snd (L.tet_step_succ i)).trans (T.gluingPerm_apply_self _ _).symm
    have ha : π (i + 1) 0 = σ (π i 0) := L.vertex_step_succ i
    have hτ := IdealDeveloping.transition_cases ((σ * π i)⁻¹ * π (i + 1))
      ((congrArg _ ha).trans ((σ * π i).symm_apply_apply 0))
      ((congrArg _ hb).trans ((σ * π i).symm_apply_apply 3))
    have hval j : π (i + 1) j = σ (π i (((σ * π i)⁻¹ * π (i + 1)) j)) :=
      ((σ * π i).apply_symm_apply _).symm
    have hsign : Perm.sign (π (i + 1)) = -Perm.sign (π i) *
        Perm.sign ((σ * π i)⁻¹ * π (i + 1)) := by
      rw [← neg_one_mul (Perm.sign (π i)), ← hT.sign_gluingPerm (L.step i).1 (π i 3),
        ← Perm.sign_mul, ← Perm.sign_mul, mul_inv_cancel_left]
    have hside : S (T.neighbourSide (L.step i).1 (π i 3)).1 (σ (π i 0)) (σ (π i 1)) (σ (π i 2)) =
        S (L.step i).1 (π i 0) (π i 1) (π i 2) :=
      hglue _ _ _ _ _ ((π i).injective.ne (by decide)) ((π i).injective.ne (by decide))
        ((π i).injective.ne (by decide))
    rw [hturn (L.step i).1 (π i)] at hside
    simp only [F, ht, ha]
    rcases hτ with ⟨e1, e3, es⟩ | ⟨e1, e3, es⟩
    · rw [hsign, es, hval 1, hval 3, e1, e3]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hside
    · rw [hsign, es, hval 1, hval 3, e1, e3, hswap]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hside
  have hF0 : ∏ i, F i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) fun h => ?_
    have h1 := hturn (L.step i).1 (π i)
    rw [h, mul_zero] at h1
    exact h0 _ _ h1
  have hshift : ∏ i, F (i + 1) = ∏ i, F i := Equiv.prod_comp (Equiv.addRight 1) F
  rw [Finset.prod_congr rfl fun i _ => hF i, Finset.prod_mul_distrib] at hshift
  rw [IdealDeveloping.holonomy_eq_prod L (fun t => (hz t).1) fun t => (hz t).2]
  exact (mul_eq_right₀ hF0).1 hshift

/-- The vertices of the three tetrahedra of the proofs, with their official names. -/
def vertex (q : ℂ) (t : Fin 3) (a : Fin 4) : Fin 2 → ℂ :=
  tileVertex q t ((relabel t).symm a)

/-- The shapes of the three tetrahedra. -/
def shape (q : ℂ) : Fin 3 → ℂ :=
  ![-q ^ 3, (q ^ 2)⁻¹, -q ^ 3]

/-- The parameters at the edges, as signs and exponents. -/
def parameterCode : Fin 3 → Fin 3 → ℤ × ℤ :=
  ![![(-1, 3), (1, -2), (1, -1)], ![(1, -2), (1, -1), (-1, 3)], ![(-1, 3), (1, -2), (1, -1)]]

variable {q : ℂ}

/-- The shapes of the proofs are neither zero nor one. -/
theorem shape_ne (hq : IsShape q) (t : Fin 3) : shape q t ≠ 0 ∧ shape q t ≠ 1 := by
  have h := hq.cube
  have h0 := hq.ne_zero
  have h1 : -q ^ 3 ≠ 0 ∧ -q ^ 3 ≠ 1 := ⟨neg_ne_zero.2 (pow_ne_zero 3 h0), fun e =>
    pow_ne_zero 2 h0 (by linear_combination -h - e)⟩
  have h2 : (q ^ 2)⁻¹ ≠ 0 ∧ (q ^ 2)⁻¹ ≠ 1 := ⟨inv_ne_zero (pow_ne_zero 2 h0), fun e =>
    pow_ne_zero 3 h0 (by rw [h, inv_eq_one.1 e, sub_self])⟩
  fin_cases t
  exacts [h1, h2, h1]

/-- The parameters at the edges are powers of `q` up to sign. -/
theorem edgeParameters_shape (hq : IsShape q) (t j : Fin 3) : edgeParameters (shape q t) j =
    ((parameterCode t j).1 : ℂ) * q ^ (parameterCode t j).2 := by
  have h := hq.cube
  have h0 := hq.ne_zero
  have h1 : 1 + q ^ 3 = q ^ 2 ∧ 1 - q ^ 2 = -q ^ 3 :=
    ⟨by linear_combination h, by linear_combination h⟩
  have h2 : 1 - (q ^ 2)⁻¹ = q ∧ 1 + (q ^ 3)⁻¹ = q⁻¹ := by
    constructor <;> field_simp
    exacts [by linear_combination -h, by linear_combination h]
  have hp : q ^ (3 : ℤ) = q ^ 3 ∧ q ^ (-2 : ℤ) = (q ^ 2)⁻¹ ∧ q ^ (-1 : ℤ) = q⁻¹ :=
    ⟨zpow_natCast q 3, by rw [zpow_neg]; rfl, zpow_neg_one q⟩
  fin_cases t <;> fin_cases j <;>
    simp [edgeParameters, shape, parameterCode, hp, h1, h2]

/-- The signs and exponents are those of the cross-ratios. -/
theorem cross_eq : ∀ (t : Fin 3) (π : Perm (Fin 4)),
    crossSign (t, (relabel t)⁻¹ * π) = (parameterCode t (leadingEdge π).parameterIndex).1 ∧
      crossExp (t, (relabel t)⁻¹ * π) =
        Perm.sign π * (parameterCode t (leadingEdge π).parameterIndex).2 := by
  decide +kernel

/-- The cross-ratio of the vertices in any order is the official parameter of the edge between the
first two. -/
theorem crossRatio_vertex (hq : IsShape q) (t : Fin 3) (π : Perm (Fin 4)) :
    crossRatio (vertex q t (π 0)) (vertex q t (π 1)) (vertex q t (π 2)) (vertex q t (π 3)) =
      edgeParameters (shape q t) (leadingEdge π).parameterIndex ^ (Perm.sign π : ℤ) := by
  have h1 : ∀ t j, (parameterCode t j).1 = 1 ∨ (parameterCode t j).1 = -1 := by decide
  obtain ⟨hs, he⟩ := cross_eq t π
  refine (crossRatio_tileVertex hq (t, (relabel t)⁻¹ * π)).trans ?_
  rw [hs, he, edgeParameters_shape hq, mul_zpow, ← zpow_mul, mul_comm (Perm.sign π : ℤ)]
  congr 1
  rcases h1 t (leadingEdge π).parameterIndex with h | h <;>
    rcases Int.units_eq_one_or (Perm.sign π) with h' | h' <;> simp [h, h']

/-- The three tetrahedra have the shapes `-q ^ 3`, `q ^ (-2)` and `-q ^ 3`. -/
theorem crossRatio_eq (hq : IsShape q) (t : Fin 3) :
    crossRatio (vertex q t 0) (vertex q t 1) (vertex q t 2) (vertex q t 3) = shape q t := by
  simpa [edgeParameters, leadingEdge, TetEdge.parameterIndex] using crossRatio_vertex hq t 1

/-- Different vertices of a tetrahedron are different points at infinity. -/
theorem vecDet_vertex_ne_zero (hq : IsShape q) (t : Fin 3) {a b : Fin 4} (h : a ≠ b) :
    vecDet (vertex q t a) (vertex q t b) ≠ 0 :=
  vecDet_ne_zero (independent_tileVertex hq t) ((relabel t).symm.injective.ne h)

/-- The side of the truncation triangle at the vertex `a` between its corners at `b` and `c`. -/
def side (q : ℂ) (t : Fin 3) (a b c : Fin 4) : ℂ :=
  vecDet (vertex q t b) (vertex q t c) /
    (vecDet (vertex q t a) (vertex q t b) * vecDet (vertex q t a) (vertex q t c))

/-- The names of the vertices across a face. -/
theorem vertex_across : ∀ (t : Fin 3) (d a : Fin 4), a ≠ d →
    (fiveTwoIdeal.neighbourSide t d).1 = tileNeighbour t ((relabel t).symm d) ∧
      (relabel (tileNeighbour t ((relabel t).symm d))).symm (fiveTwoIdeal.gluingPerm t d a) =
        permTable t ((relabel t).symm d) ((relabel t).symm a) := by
  decide +kernel

/-- The pairings take the vertices of a side, up to sign, to those glued to them. -/
theorem exists_vertex_across (hq : IsShape q) {t : Fin 3} {d a : Fin 4} (h : a ≠ d) :
    ∃ s : ℂ, s * s = 1 ∧
      vertex q (fiveTwoIdeal.neighbourSide t d).1 (fiveTwoIdeal.gluingPerm t d a) =
        s • (((gluing q).pairing t ((relabel t).symm d) : Matrix (Fin 2) (Fin 2) ℂ).mulVec
          (vertex q t a)) := by
  obtain ⟨h1, h2⟩ := vertex_across t d a h
  rw [vertex, h1, h2]
  rcases pairing_mulVec hq t ((relabel t).symm d) ((relabel t).symm a)
    ((relabel t).symm.injective.ne h) with e | e
  · exact ⟨1, one_mul 1, by rw [one_smul]; exact e.symm⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact (neg_eq_iff_eq_neg.2 e).symm⟩

/-- The sides of the truncation triangles fit across the faces. -/
theorem side_across (hq : IsShape q) (t : Fin 3) {d a b c : Fin 4} (ha : a ≠ d) (hb : b ≠ d)
    (hc : c ≠ d) : side q (fiveTwoIdeal.neighbourSide t d).1 (fiveTwoIdeal.gluingPerm t d a)
      (fiveTwoIdeal.gluingPerm t d b) (fiveTwoIdeal.gluingPerm t d c) = side q t a b c := by
  obtain ⟨s, hs, ea⟩ := exists_vertex_across hq (t := t) ha
  obtain ⟨s', hs', eb⟩ := exists_vertex_across hq (t := t) hb
  obtain ⟨s'', hs'', ec⟩ := exists_vertex_across hq (t := t) hc
  have hdet (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (k l : ℂ) (u v : Fin 2 → ℂ) :
      vecDet (k • A.1.mulVec u) (l • A.1.mulVec v) = k * l * vecDet u v := by
    have hA := A.2
    rw [Matrix.det_fin_two] at hA
    simp only [vecDet, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination k * l * (u 0 * v 1 - u 1 * v 0) * hA
  rw [side, side, ea, eb, ec, hdet, hdet, hdet]
  refine Eq.trans (congrArg _ ?_) (mul_div_mul_left _ _
    (mul_ne_zero (left_ne_zero_of_mul_eq_one hs') (left_ne_zero_of_mul_eq_one hs'')))
  linear_combination s' * s'' * vecDet (vertex q t a) (vertex q t b) *
    vecDet (vertex q t a) (vertex q t c) * hs

/-- The number of the edge of the triangulation on which an edge of a tetrahedron lies. -/
abbrev edgeNumber (x : Fin 3 × TetEdge) : Fin 3 :=
  (![![0, 1, 2, 1, 0, 2], ![0, 2, 2, 0, 1, 1], ![1, 0, 2, 2, 2, 1]] : Fin 3 → Fin 6 → Fin 3) x.1
    (IndexExamples.edgeCode x.2)

/-- The triangulation has three edges. -/
def edgeEquiv : fiveTwoIdeal.Edge ≃ Fin 3 :=
  IndexExamples.quotEquiv edgeNumber (by unfold GluedTetrahedra.EdgeStep; decide +kernel)
    ![(0, ⟨{0, 1}, rfl⟩), (0, ⟨{0, 2}, rfl⟩), (0, ⟨{0, 3}, rfl⟩)]
    (fun x => (![![0, 0, 0, 2, 2, 3], ![1, 1, 2, 1, 1, 3], ![1, 2, 1, 2, 3, 2]] :
      Fin 3 → Fin 6 → ℕ) x.1 (IndexExamples.edgeCode x.2))
    (by unfold GluedTetrahedra.EdgeStep; decide +kernel) (by decide +kernel)

/-- The number of edges of each tetrahedron with each parameter on the three edges of the
triangulation. -/
theorem edgeCount_eq (k t j : Fin 3) : fiveTwoIdeal.edgeCount (edgeEquiv.symm k) t j =
    (![![![1, 1, 0], ![1, 0, 1], ![0, 1, 0]], ![![0, 1, 1], ![1, 1, 0], ![2, 0, 0]],
      ![![1, 0, 1], ![0, 1, 1], ![0, 1, 2]]] : Fin 3 → Fin 3 → Fin 3 → ℕ) k t j := by
  have h (s : TetEdge) : fiveTwoIdeal.edge t s = edgeEquiv.symm k ↔ edgeNumber (t, s) = k :=
    edgeEquiv.eq_symm_apply.trans Iff.rfl
  simp only [edgeCount, h]
  clear h
  revert k t j
  decide +kernel

/-- **The shapes of the proofs are complete**: they solve the official gluing and completeness
equations of the triangulation of the complement of `5₂`. -/
theorem isCompleteShape (hq : IsShape q) : fiveTwoIdeal.IsCompleteShape (shape q) := by
  refine ⟨isTorusCusped_fiveTwoIdeal.1, shape_ne hq, fun e => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := edgeEquiv.symm.surjective e
    simp only [edgeCount_eq, edgeParameters_shape hq]
    have h0 := hq.ne_zero
    fin_cases k <;> simp [Fin.prod_univ_three, parameterCode] <;> field_simp
  · refine holonomy_eq_one isTorusCusped_fiveTwoIdeal.1 (shape_ne hq) (S := side q) ?_ ?_ ?_
      fun t d a b c => side_across hq t
    · intro t π
      exact div_ne_zero (vecDet_vertex_ne_zero hq t (π.injective.ne (by decide)))
        (mul_ne_zero (vecDet_vertex_ne_zero hq t (π.injective.ne (by decide)))
          (vecDet_vertex_ne_zero hq t (π.injective.ne (by decide))))
    · intro t a b c
      simp only [side, vecDet]
      ring
    · intro t π
      have h := crossRatio_vertex hq t π
      have hd {i j : Fin 4} (h : i ≠ j) : vecDet (vertex q t (π i)) (vertex q t (π j)) ≠ 0 :=
        vecDet_vertex_ne_zero hq t (π.injective.ne h)
      rw [zpow_neg, ← h, crossRatio, side, side]
      have h01 := hd (i := 0) (j := 1) (by decide)
      have h02 := hd (i := 0) (j := 2) (by decide)
      have h03 := hd (i := 0) (j := 3) (by decide)
      have h12 := hd (i := 1) (j := 2) (by decide)
      have h13 := hd (i := 1) (j := 3) (by decide)
      field_simp

/-- A loop on the cusp that crosses two truncation triangles, one of the first (`true`) or second
(`false`) and one of the last tetrahedron. -/
@[reducible] def shortLoop (first : Bool) : fiveTwoIdeal.CuspLoop where
  n := 1
  step := if first then
      ![(0, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)),
        (2, ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide))]
    else
      ![(1, ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)),
        (2, ofValues ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by cases first <;> decide +kernel
  vertex_step_succ := by cases first <;> decide +kernel

/-- The corner counts of the two loops. -/
theorem cornerCount_shortLoop (first : Bool) (t j : Fin 3) :
    (shortLoop first).cornerCount t j = (if first then ![![-1, 0, 0], ![0, 0, 0], ![1, 0, 0]]
      else ![![0, 0, 0], ![0, 0, 1], ![-1, 0, 0]] : Fin 3 → Fin 3 → ℤ) t j := by
  simp only [CuspLoop.cornerCount]
  cases first <;> fin_cases t <;> fin_cases j <;> simp +decide

/-- **The complete shapes with positive imaginary parts are those of the proofs.** -/
theorem isCompleteShape_iff (z : Fin 3 → ℂ) :
    fiveTwoIdeal.IsCompleteShape z ∧ (∀ t, 0 < (z t).im) ↔ ∃ q, IsShape q ∧ z = shape q := by
  constructor
  · rintro ⟨⟨-, h0, he, hL⟩, hp⟩
    have h1 := hL (shortLoop true)
    have h2 := hL (shortLoop false)
    have h3 := he (edgeEquiv.symm 0)
    have hn t : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (h0 t).2.symm
    have ha t := (h0 t).1
    simp only [CuspLoop.holonomy, cornerCount_shortLoop] at h1 h2
    simp only [edgeCount_eq] at h3
    simp [Fin.prod_univ_three, edgeParameters] at h1 h2 h3
    have e0 : z 0 = z 2 := (inv_mul_eq_one₀ (ha 0)).1 h1
    have e1 : z 1 = (1 - z 2)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← (mul_inv_eq_one₀ (ha 2)).1 h2, sub_sub_cancel, mul_inv_cancel₀ (ha 1)])
    have hx := hn 2
    rw [e0, e1] at h3
    field_simp at h3
    obtain ⟨q, hq, hu⟩ := VolumeConjecture.Expansion.FiveTwo.exists_isShape_of_im_pos
      (u := z 2 - 1) (by linear_combination h3) (by
        have hb := hp 2
        have hr := congrArg Complex.re h3
        have hi := congrArg Complex.im h3
        generalize z 2 = x at hb hr hi
        simp [pow_succ] at hr hi ⊢
        have e : x.im ^ 2 = 3 * x.re ^ 2 - 4 * x.re + 3 :=
          mul_left_cancel₀ hb.ne' (by linear_combination -hi)
        nlinarith [sq_nonneg (2 * x.re - 1)])
    refine ⟨q, hq, funext fun t => ?_⟩
    have e2 : z 2 = -q ^ 3 := by linear_combination hu + hq.cube
    fin_cases t
    exacts [e0.trans e2, e1.trans (congrArg _ (by linear_combination -hu)), e2]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨isCompleteShape hq, fun t => ?_⟩
    obtain ⟨ha, ha'⟩ := hq.arg_mem
    have hre : 0 < q.re := (Complex.abs_arg_lt_pi_div_two_iff.1 (abs_lt.2
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)).resolve_right hq.ne_zero
    have him : q.im < 0 := Complex.arg_neg_iff.1 (ha'.trans (by linarith [Real.pi_pos]))
    have h2 : (q ^ 2).im < 0 := by
      simp [pow_two]
      nlinarith
    have h0 : 0 < (-q ^ 3).im := by
      rw [hq.cube]
      simpa using h2
    have h1 : 0 < ((q ^ 2)⁻¹).im := by
      rw [Complex.inv_im]
      exact div_pos (neg_pos.2 h2) (Complex.normSq_pos.2 (pow_ne_zero 2 hq.ne_zero))
    fin_cases t
    exacts [h0, h1, h0]

end Published2.Links.FiveTwo

end

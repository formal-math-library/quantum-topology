/-
The tetrahedra of the Whitehead link in the complement of the figure-eight knot.
-/
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Gluing
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.InfinityStabiliser
import Canon.Lemmas.FurtherNotions.FigureEightFilling.Cusp

/-!
# The figure-eight knot as a filling of the Whitehead link

The complement of the figure-eight knot is a Dehn filling of that of the Whitehead link. The four
tetrahedra of the Whitehead link get ideal vertices that are matched over the glued triangles by
elements of the group of the figure-eight knot. The vertex of the filled cusp is fixed by a
loxodromic element.

## Main definitions and results

* `FurtherNotions.FigureEightFilling.matT`, `matP`, `matH`: elements of the group.
* `FurtherNotions.FigureEightFilling.points`, `edgePoint`: the points of the corners and the edges.
* `FurtherNotions.FigureEightFilling.isGlued`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure FurtherTheorems.FigureEight
open FiniteTypeFoundations.Whitehead Complex ComplexConjugate
open scoped MatrixGroups OnePoint

namespace FurtherNotions.FigureEightFilling

/-- The entries of a congruent matrix. -/
theorem toMatrix_congruence_apply (g : SL(2, ℂ)) (x : Space) (i j : Fin 2) :
    toMatrix (congruence g x) i j = g i 0 * conj (g j 0) * x.1 + g i 1 * conj (g j 1) * x.2.1 +
      g i 0 * conj (g j 1) * x.2.2 + g i 1 * conj (g j 0) * conj x.2.2 := by
  rw [toMatrix_congruence]
  simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The coordinates of a point with respect to the tetrahedron from its Hermitian matrix. -/
theorem coord_eq_toMatrix (p : Hyperbolic.UpperHalfSpace) : coord p =
    ![((toMatrix (ofPoint p) 0 0).re - (toMatrix (ofPoint p) 1 1).re) / 3,
      ((toMatrix (ofPoint p) 1 1).re + 2 * (toMatrix (ofPoint p) 0 1).re) / 3,
      ((toMatrix (ofPoint p) 1 1).re - (toMatrix (ofPoint p) 0 1).re +
        √3 * (toMatrix (ofPoint p) 0 1).im) / 3,
      ((toMatrix (ofPoint p) 1 1).re - (toMatrix (ofPoint p) 0 1).re -
        √3 * (toMatrix (ofPoint p) 0 1).im) / 3] := by
  have ht := p.t_pos.ne'
  rw [coord_eq]
  ext j
  fin_cases j <;> simp [toMatrix, ofPoint, div_re, div_im, normSq_apply, -ofReal_pow] <;>
    field_simp

/-- The cube root of unity in the upper half-plane. -/
def omega : ℂ := ⟨-1 / 2, √3 / 2⟩

theorem omega_sq : omega ^ 2 = -omega - 1 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [sq]
  apply Complex.ext <;> simp [omega]
  · linear_combination -h / 4
  · ring

/-- A translation in the group. -/
def matT : SL(2, ℂ) := ⟨!![1, -(2 + omega); 0, 1], by simp⟩

/-- A parabolic matrix in the group. -/
def matP : SL(2, ℂ) :=
  ⟨!![(4 - omega) / 3, (2 + omega) / 3; (1 + 2 * omega) / 3, (2 + omega) / 3], by
    rw [Matrix.det_fin_two_of]
    linear_combination -omega_sq / 3⟩

/-- The loxodromic matrix. -/
def matH : SL(2, ℂ) :=
  ⟨!![(4 * omega - 1) / 3, -(2 + omega) / 3; (2 + omega) / 3, -(2 + omega) / 3], by
    rw [Matrix.det_fin_two_of]
    linear_combination -omega_sq / 3⟩

/-- The three matrices are chains of two crossings. -/
theorem coord_smul (p : Hyperbolic.UpperHalfSpace) :
    coord (matT • p) = act ℝ [1, 1] (coord p) ∧ coord (matP • p) = act ℝ [2, 2] (coord p) ∧
      coord (matH • p) = act ℝ [3, 2] (coord p) := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [coord_eq_toMatrix, coord_eq_toMatrix, ← congruence_ofPoint]
    simp only [toMatrix_congruence_apply]
    generalize ofPoint p = x
    ext j
    fin_cases j <;> simp [-map_add, -map_sub, -map_div₀, matT, matP, matH, omega, toMatrix,
      act_cons, cross] <;> ring_nf <;> simp only [h, h3] <;> ring

open DecoratedSimplex (exists_smul_coord act_ne_zero coord_ne_zero smul_mk SignedVec.point_mk
  pointOf_coord) in
/-- The image of a point at infinity in homogeneous coordinates. -/
theorem moebiusAtInfinity_eq_of_coord {g : SL(2, ℂ)} {p q : OnePoint ℂ}
    (h : (DecoratedSimplex.act g (PreBloch.coord p)).1 * (PreBloch.coord q).2 =
      (DecoratedSimplex.act g (PreBloch.coord p)).2 * (PreBloch.coord q).1) :
    moebiusAtInfinity g p = q := by
  obtain ⟨r, hr, e⟩ := exists_smul_coord (act_ne_zero g (coord_ne_zero p))
  rw [← SignedVec.point_mk _ (act_ne_zero g (coord_ne_zero p)), ← smul_mk g _ (coord_ne_zero p),
    ← moebiusAtInfinity_point, SignedVec.point_mk, pointOf_coord] at e
  rw [e] at h
  refine (PreBloch.det_eq_zero_iff _ _).1 (mul_left_cancel₀ hr ?_)
  rw [PreBloch.det, mul_zero, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc]
  exact h

/-! ### The tetrahedra -/

/-- The points at infinity of the corners of the four tetrahedra. -/
def points (b : ℂ) : Fin 4 → Fin 4 → OnePoint ℂ :=
  ![![(b - omega - 1 : ℂ), (1 - b : ℂ), ∞, (-omega - 1 : ℂ)],
    ![(b - omega - 1 : ℂ), (1 - b : ℂ), ∞, (1 : ℂ)],
    ![(-b - omega - 1 : ℂ), (1 - b : ℂ), ∞, (-omega - 1 : ℂ)],
    ![(b - 2 * omega - 3 : ℂ), (b - omega - 1 : ℂ), ∞, (-omega - 1 : ℂ)]]

/-- The chains of crossings of the edges. -/
def edgeWord : Fin 4 → Fin 4 → Fin 4 → List (Fin 4) :=
  ![![![[], [], [], [0, 1, 1, 0]], ![[], [], [], [0, 1, 0, 0]], ![[], [], [], []],
      ![[], [], [], []]],
    ![![[], [], [], [0, 1, 1, 1]], ![[], [], [], [0, 1]], ![[], [], [], [3, 3]], ![[], [], [], []]],
    ![![[], [3, 2], [1, 1], [1, 1, 0, 1]], ![[], [], [], [0, 1, 0, 0]], ![[], [], [], []],
      ![[], [], [], []]],
    ![![[], [2, 2, 3, 2], [1, 1], [1, 1, 0, 1, 1, 1]], ![[], [], [], [0, 1, 1, 0]],
      ![[], [], [], []], ![[], [], [], []]]]

theorem act_eq_act {w w' : List (Fin 4)}
    (h : ∀ a, act ℤ w (Pi.single a 1) = act ℤ w' (Pi.single a 1)) : act ℝ w = act ℝ w' := by
  refine LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_
  have h1 (w : List (Fin 4)) := map_act (Int.castRingHom ℝ) w (Pi.single a 1)
  simp only [comp_single] at h1
  exact (h1 w).trans ((congrArg _ (h a)).trans (h1 w').symm)

/-- The points of hyperbolic space of the edges. -/
def edgePoint (t i j : Fin 4) : Hyperbolic.UpperHalfSpace :=
  (exists_coord_act (edgeWord t i j) (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)).choose

theorem coord_edgePoint (t i j : Fin 4) : coord (edgePoint t i j) =
    act ℝ (edgeWord t i j) (coord (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)) :=
  (exists_coord_act (edgeWord t i j) _).choose_spec

/-- The corners and edges of a triangle are carried to those of the triangle to which it is glued by
an element of the group. -/
def IsGlued (b : ℂ) (a : Fin 4 × Fin 4) : Prop :=
  letI := infinityAction isOriented_model
  ∃ γ : model.Γ, (∀ j, γ • points b a.1 (a.2.succAbove j) =
      points b (octPartner a).1 ((octPartner a).2.succAbove j)) ∧
    ∀ i j, i < j → γ • edgePoint a.1 (a.2.succAbove i) (a.2.succAbove j) =
      edgePoint (octPartner a).1 ((octPartner a).2.succAbove i) ((octPartner a).2.succAbove j)

theorem IsGlued.symm {b : ℂ} {a : Fin 4 × Fin 4} (h : IsGlued b a) : IsGlued b (octPartner a) := by
  let _ := infinityAction isOriented_model
  obtain ⟨γ, h1, h2⟩ := h
  have e : octPartner (octPartner a) = a := octGluing.partner_partner a
  refine ⟨γ⁻¹, fun j => ?_, fun i j hij => ?_⟩ <;> rw [e, inv_smul_eq_iff]
  exacts [(h1 j).symm, (h2 i j hij).symm]

theorem isGlued_of_word {b : ℂ} {a : Fin 4 × Fin 4} {M : SL(2, ℂ)} {w : List (Fin 4)}
    (hw : Even w.length) (hM : ∀ p : Hyperbolic.UpperHalfSpace, coord (M • p) = act ℝ w (coord p))
    (h : ∀ j, moebiusAtInfinity M (points b a.1 (a.2.succAbove j)) =
      points b (octPartner a).1 ((octPartner a).2.succAbove j))
    (h' : ∀ i j, i < j → ∀ k,
      act ℤ (w ++ edgeWord a.1 (a.2.succAbove i) (a.2.succAbove j)) (Pi.single k 1) =
        act ℤ (edgeWord (octPartner a).1 ((octPartner a).2.succAbove i)
          ((octPartner a).2.succAbove j)) (Pi.single k 1)) : IsGlued b a := by
  refine ⟨⟨moebius M, w, hw, hM⟩, fun j => ?_, fun i j hij => coord_injective ?_⟩
  · rw [← h]
    exact moebiusAtInfinity_eq_of_moebius_eq (moebius_lift isOriented_model _) _
  · refine (hM _).trans ?_
    rw [coord_edgePoint, coord_edgePoint, ← act_eq_act (h' i j hij), act_append]
    rfl

/-- The loxodromic element fixes a corner and carries the triangle at it on. -/
theorem moebiusAtInfinity_matH {b : ℂ} (hb : b ^ 2 = 3 * omega * (1 - b)) :
    moebiusAtInfinity matH (b - omega - 1 : ℂ) = (-b - omega - 1 : ℂ) ∧
      moebiusAtInfinity matH (1 - b : ℂ) = (1 - b : ℂ) ∧
      moebiusAtInfinity matH (1 : ℂ) = ∞ ∧ moebiusAtInfinity matH (-omega - 1 : ℂ) = omega := by
  have ho := omega_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine moebiusAtInfinity_eq_of_coord ?_ <;>
    simp [DecoratedSimplex.act, PreBloch.coord, matH] <;> grind

/-- The parabolic element on the corners. -/
theorem moebiusAtInfinity_matP {b : ℂ} (hb : b ^ 2 = 3 * omega * (1 - b)) :
    moebiusAtInfinity matP (-b - omega - 1 : ℂ) = (b - 2 * omega - 3 : ℂ) ∧
      moebiusAtInfinity matP (1 - b : ℂ) = (b - omega - 1 : ℂ) ∧
      moebiusAtInfinity matP (-omega - 1 : ℂ) = (-omega - 1 : ℂ) ∧
      moebiusAtInfinity matP omega = ∞ := by
  have ho := omega_sq
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine moebiusAtInfinity_eq_of_coord ?_ <;>
    simp [DecoratedSimplex.act, PreBloch.coord, matP] <;> grind

/-- The translation on the corners. -/
theorem moebiusAtInfinity_matT (z : ℂ) :
    moebiusAtInfinity matT z = (z - omega - 2 : ℂ) ∧ moebiusAtInfinity matT ∞ = ∞ := by
  refine ⟨?_, ?_⟩ <;> refine moebiusAtInfinity_eq_of_coord ?_ <;>
    simp [DecoratedSimplex.act, PreBloch.coord, matT]
  ring

/-- **The tetrahedra are glued by the group.** -/
theorem isGlued {b : ℂ} (hb : b ^ 2 = 3 * omega * (1 - b)) (a : Fin 4 × Fin 4) : IsGlued b a := by
  obtain ⟨H1, H2, H3, H4⟩ := moebiusAtInfinity_matH hb
  obtain ⟨P1, P2, P3, P4⟩ := moebiusAtInfinity_matP hb
  have hT (z z' : ℂ) (h : z - omega - 2 = z') : moebiusAtInfinity matT z = z' :=
    h ▸ (moebiusAtInfinity_matT z).1
  have cT p := (coord_smul p).1
  have cP p := (coord_smul p).2.1
  have cH p := (coord_smul p).2.2
  have h1 (i : Fin 4) (hi : i ≠ 2) : IsGlued b (0, i) := by
    refine isGlued_of_word (M := 1) (w := []) (by decide) (fun p => by rw [one_smul]; rfl)
      (fun j => ?_) ?_
    · fin_cases i <;> fin_cases j <;> first | exact moebiusAtInfinity_one _ | exact absurd rfl hi
    · clear H1 H2 H3 H4 P1 P2 P3 P4 hT cT cP cH
      revert i
      decide +kernel
  have h10 : IsGlued b (1, 0) := isGlued_of_word (by decide) cT (fun j => by
    fin_cases j
    exacts [hT _ _ (by ring), (moebiusAtInfinity_matT 0).2, hT _ _ (by ring)]) (by decide +kernel)
  have h11 : IsGlued b (1, 1) := isGlued_of_word (by decide) cT (fun j => by
    fin_cases j
    exacts [hT _ _ (by ring), (moebiusAtInfinity_matT 0).2, hT _ _ (by ring)]) (by decide +kernel)
  have h22 : IsGlued b (2, 2) := isGlued_of_word (by decide) cP (fun j => by
    fin_cases j
    exacts [P1, P2, P3]) (by decide +kernel)
  have h12 : IsGlued b (1, 2) := isGlued_of_word (by decide) cH (fun j => by
    fin_cases j
    exacts [H1, H2, H3]) (by decide +kernel)
  have h02 : IsGlued b (0, 2) := by
    refine isGlued_of_word (M := matP * matH) (w := [2, 2, 3, 2]) (by decide) (fun p => ?_)
      (fun j => ?_) (by decide +kernel)
    · rw [mul_smul, cP, cH]
      rfl
    · rw [moebiusAtInfinity_mul]
      fin_cases j
      exacts [(congrArg _ H1).trans P1, (congrArg _ H2).trans P2, (congrArg _ H4).trans P4]
  obtain ⟨t, i⟩ := a
  fin_cases t <;> fin_cases i
  exacts [h1 0 (by decide), h1 1 (by decide), h02, h1 3 (by decide), h10, h11, h12,
    (h1 3 (by decide)).symm, (h1 0 (by decide)).symm, h10.symm, h22, h12.symm,
    (h1 1 (by decide)).symm, h11.symm, h22.symm, h02.symm]

end FurtherNotions.FigureEightFilling

end

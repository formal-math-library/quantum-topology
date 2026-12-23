/-
Duality in fusion theories with multiplicities.
-/
import Canon.Lemmas.FusionTheory.Vacuum
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Bending the legs of a splitting, with fusion multiplicities

In a fusion theory the F-symbols with a vacuum channel bend a leg of a splitting of `c` into
`a b` to the left or to the right. For splitting spaces of any dimension these maps are unitary
up to the factor `√(d_c / (d_a d_b))` (Kitaev's Theorem E.6), which gives the sum rules for
quantum dimensions.

The proof: the two ways of pulling a zigzag straight invert each bend by the bend of the rotated
vertex; the pentagon equation of `ā a b b̄` with total charge the vacuum and the equality case of
the Cauchy–Schwarz inequality express the left bend by the right one; the pentagon equation of
`a b c̄ a` expresses a rotation of the vertex by both. Together they give a positive matrix that
is a multiple of a unitary one, hence a scalar.

## Main results

* `FusionTheory.bendRight_mul_conjTranspose`, `FusionTheory.conjTranspose_mul_bendRight`,
  `FusionTheory.bendLeft_mul_conjTranspose`, `FusionTheory.conjTranspose_mul_bendLeft`: bending
  is unitary up to `√(d_c / (d_a d_b))`.
* `FusionTheory.vacuumMove_rotation`: the three rotations of a vertex compose to a phase.
* `FusionTheory.sum_card_V_mul_qdim`, `FusionTheory.sum_card_V_middle_mul_qdim`: the sum rules.
-/

open Matrix
open scoped ComplexOrder

namespace FusionTheory

/-- A positive matrix `Aᴴ A` that is a multiple `k` of a unitary matrix is `‖k‖`, and so is
`A Aᴴ`: the form in which it is used, for `A` with an inverse up to a factor. -/
theorem smul_one_of_mul_unitary_mul_conjTranspose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (B : Matrix n m ℂ) (W : Matrix n n ℂ)
    {k s : ℂ} (hk : k ≠ 0) (hs : s ≠ 0) (hBA : B * A = s • 1) (hW : W * Wᴴ = 1)
    (h : A * W * Aᴴ = k • 1) :
    Aᴴ * A = (‖k‖ : ℂ) • 1 ∧ A * Aᴴ = (‖k‖ : ℂ) • 1 ∧ W = (k / ‖k‖) • 1 := by
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have h1 : W * Aᴴ = (k / s) • B := by
    have h2 := congrArg (B * ·) h
    simp only [← Matrix.mul_assoc, hBA, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at h2
    rw [div_eq_inv_mul, mul_smul, ← h2, inv_smul_smul₀ hs]
  have hWQ : W * (Aᴴ * A) = k • 1 := by
    rw [← Matrix.mul_assoc, h1, Matrix.smul_mul, hBA, smul_smul, div_mul_cancel₀ _ hs]
  have hQ : Aᴴ * A = k • Wᴴ := by
    calc Aᴴ * A = Wᴴ * W * (Aᴴ * A) := by rw [hW', Matrix.one_mul]
      _ = k • Wᴴ := by rw [Matrix.mul_assoc, hWQ, Matrix.mul_smul, Matrix.mul_one]
  have hQQ : (Aᴴ * A) * (Aᴴ * A) = ((‖k‖ : ℂ) * ‖k‖) • 1 := by
    have hherm : (Aᴴ * A)ᴴ = Aᴴ * A := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hsq : Aᴴ * A * (Aᴴ * A) = (star k • W) * (k • Wᴴ) := by
      nth_rw 1 [← hherm]
      rw [hQ, conjTranspose_smul, conjTranspose_conjTranspose]
    rw [hsq, Matrix.smul_mul, Matrix.mul_smul, hW, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_mul', sq]
  have hk' : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hQeq : Aᴴ * A = (‖k‖ : ℂ) • 1 := by
    have hprod : (Aᴴ * A + (‖k‖ : ℂ) • 1) * (Aᴴ * A - (‖k‖ : ℂ) • 1) = 0 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      abel
    have hpos : (Aᴴ * A + (‖k‖ : ℂ) • 1).PosDef :=
      Matrix.PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self A)
        (Matrix.PosDef.one.smul (by exact_mod_cast hk'))
    obtain ⟨u, hu⟩ := hpos.isUnit
    rw [← hu] at hprod
    exact sub_eq_zero.mp ((Units.mul_right_eq_zero u).mp hprod)
  refine ⟨hQeq, ?_, ?_⟩
  · have h3 : k • (A * Aᴴ) = k • ((‖k‖ : ℂ) • (1 : Matrix m m ℂ)) := by
      calc k • (A * Aᴴ) = A * Aᴴ * (k • 1) := by rw [Matrix.mul_smul, Matrix.mul_one]
        _ = A * (Aᴴ * A) * (W * Aᴴ) := by rw [← h]; simp only [Matrix.mul_assoc]
        _ = (‖k‖ : ℂ) • (A * W * Aᴴ) := by
          rw [hQeq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc]
        _ = k • ((‖k‖ : ℂ) • 1) := by rw [h, smul_comm]
    exact smul_right_injective _ hk h3
  · have h4 : (‖k‖ : ℂ) • W = k • 1 := by
      rw [← hWQ, hQeq, Matrix.mul_smul, Matrix.mul_one]
    rw [div_eq_inv_mul, mul_smul, ← h4, inv_smul_smul₀ (by exact_mod_cast hk'.ne')]

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The F-symbols with total charge the vacuum, as a map from the splittings of `e` into `x y`
to those of `f` into `y z`: a rotation of a vertex. -/
def vacuumMove {x y z e f : M} (p : T.V e z T.one) (q : T.V x f T.one) :
    Matrix (T.V x y e) (T.V y z f) ℂ :=
  of fun i j => T.F x y z T.one ⟨e, i, p⟩ ⟨f, q, j⟩

/-- A sum over the right trees of total charge the vacuum. -/
theorem sum_rightTree_one {x y z f : M} (q : T.V x f T.one)
    (G : (Σ f', T.V x f' T.one × T.V y z f') → ℂ) :
    ∑ r, G r = ∑ j : T.V y z f, G ⟨f, q, j⟩ := by
  have := T.subsingleton_V_one x f
  rw [Fintype.sum_sigma, Fintype.sum_eq_single f, Fintype.sum_prod_type,
    Fintype.sum_subsingleton _ q]
  intro f' hf
  have : IsEmpty (T.V x f' T.one × T.V y z f') := ⟨fun w => hf (T.eq_of_V_one w.1 q)⟩
  exact Fintype.sum_empty _

/-- A sum over the left trees of total charge the vacuum. -/
theorem sum_leftTree_one {x y z e : M} (p : T.V e z T.one)
    (G : (Σ e', T.V x y e' × T.V e' z T.one) → ℂ) :
    ∑ l, G l = ∑ i : T.V x y e, G ⟨e, i, p⟩ := by
  have := T.subsingleton_V_one e z
  rw [Fintype.sum_sigma, Fintype.sum_eq_single e, Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun i _ => Fintype.sum_subsingleton _ p
  · intro e' he
    have : IsEmpty (T.V x y e' × T.V e' z T.one) := ⟨fun w => he (T.eq_of_V_one_left w.2 p)⟩
    exact Fintype.sum_empty _

/-- A rotation of a vertex is unitary, on the rows. -/
theorem vacuumMove_mul_conjTranspose {x y z e f : M} (p : T.V e z T.one) (q : T.V x f T.one) :
    T.vacuumMove (y := y) p q * (T.vacuumMove (y := y) p q)ᴴ = 1 := by
  ext i i'
  have h := T.F_mul_star x y z T.one ⟨e, i, p⟩ ⟨e, i', p⟩
  rw [T.sum_rightTree_one q] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, vacuumMove, of_apply, h, Matrix.one_apply]
  simp

/-- A rotation of a vertex is unitary, on the columns. -/
theorem conjTranspose_mul_vacuumMove {x y z e f : M} (p : T.V e z T.one) (q : T.V x f T.one) :
    (T.vacuumMove (y := y) p q)ᴴ * T.vacuumMove (y := y) p q = 1 := by
  ext j j'
  have h := T.star_F_mul x y z T.one ⟨f, q, j⟩ ⟨f, q, j'⟩
  rw [T.sum_leftTree_one p] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, vacuumMove, of_apply, h, Matrix.one_apply]
  simp

/-- A bend to the right composed with a bend to the left of the rotated vertex is the amplitude
of the middle leg times two rotations. -/
theorem bendRight_mul_transpose_bendLeft {a b c a' b' c' : M} (pb : T.V b b' T.one)
    (pc : T.V c c' T.one) (pa : T.V a a' T.one) (qa : T.V a' a T.one) :
    T.bendRight pb a c * (T.bendLeft pc a b')ᵀ =
      T.F a a' a a ⟨T.one, pa, T.unitR a⟩ ⟨T.one, T.unitL a, qa⟩ •
        (T.vacuumMove pc pa * T.vacuumMove qa pb : Matrix (T.V a b c) (T.V c' a b') ℂ) := by
  classical
  ext i k
  simp only [Matrix.mul_apply, transpose_apply, bendLeft, bendRight, of_apply,
    Matrix.smul_apply, smul_eq_mul, vacuumMove, Finset.mul_sum]
  have key := T.pentagon a b c' a a c T.one T.one b' i pc (T.unitR a) (T.unitL a) pb k
  calc ∑ g : T.V c b' a, T.F a b b' a ⟨c, i, g⟩ ⟨T.one, T.unitL a, pb⟩ *
        T.F c c' a a ⟨T.one, pc, T.unitR a⟩ ⟨b', g, k⟩
      = ∑ g : T.V c b' a, T.F c c' a a ⟨T.one, pc, T.unitR a⟩ ⟨b', g, k⟩ *
          T.F a b b' a ⟨c, i, g⟩ ⟨T.one, T.unitL a, pb⟩ :=
        Finset.sum_congr rfl fun g _ => mul_comm _ _
    _ = _ := key
    _ = _ := by
      have := T.subsingleton_V_one a a'
      have := T.subsingleton_V_one a' a
      rw [Fintype.sum_eq_single a', Fintype.sum_subsingleton _ pa]
      · refine Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_subsingleton _ qa]
        ring
      · intro r hr
        have : IsEmpty (T.V a r T.one) := ⟨fun w => hr (T.eq_of_V_one w pa)⟩
        exact Fintype.sum_empty _

/-- The left bend is the conjugate of the right bend followed by a rotation: the equality case
of the Cauchy–Schwarz inequality in the pentagon equation of `ā a b b̄`. -/
theorem bendLeft_eq {a a' b b' c : M} (q : T.V a' a T.one) (p : T.V b b' T.one) :
    T.bendLeft q b c = (T.bendRight p a c).map star * (T.vacuumMove p q)ᴴ := by
  classical
  let A : (Σ r, T.V a' r b × T.V a b r) → ℂ := fun x =>
    T.F a' a b b ⟨T.one, q, T.unitR b⟩ x
  let w : (Σ r, T.V a' r b × T.V a b r) → ℂ := fun x =>
    ∑ j, T.vacuumMove p q x.2.1 j * T.bendRight p a x.1 x.2.2 j
  have hA : ∑ x, A x * star (A x) = 1 :=
    (T.F_mul_star a' a b b _ _).trans (if_pos rfl)
  have hw : ∑ x, star (w x) * w x = 1 := by
    have hcol := T.star_F_mul a b b' a ⟨T.one, T.unitL a, p⟩ ⟨T.one, T.unitL a, p⟩
    rw [if_pos rfl, Fintype.sum_sigma] at hcol
    rw [← hcol, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hU := T.conjTranspose_mul_vacuumMove (y := r) p q
    set v := T.bendRight p a r i
    calc ∑ h, star (w ⟨r, h, i⟩) * w ⟨r, h, i⟩
        = star (T.vacuumMove p q *ᵥ v) ⬝ᵥ (T.vacuumMove p q *ᵥ v) := rfl
      _ = star v ⬝ᵥ v := by
          rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
      _ = _ := rfl
  have hAw : ∑ x, A x * w x = 1 := by
    have key := T.pentagon a' a b b' T.one T.one b a T.one q (T.unitR b) p q (T.unitL a) p
    rw [Fintype.sum_eq_single (T.unitR T.one) (fun g hg => absurd (T.unitR_unique _ g) hg),
      F_vacuum_left, if_pos rfl, one_mul, unitR_one, F_vacuum_right, if_pos rfl] at key
    rw [key, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [A, w, Finset.mul_sum, vacuumMove, bendRight, of_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hall : ∀ x, A x = star (w x) := fun x =>
    Anyon.eq_star_of_sum_mul_eq_one (fun _ => True) A w (by simpa using hA) (by simpa using hw)
      (by simpa using hAw) trivial
  ext i h
  refine (hall ⟨c, h, i⟩).trans ?_
  simp only [w, star_sum, star_mul', Matrix.mul_apply, map_apply, conjTranspose_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The conjugate of the left bend. -/
theorem map_star_bendLeft {a a' b b' c : M} (q : T.V a' a T.one) (p : T.V b b' T.one) :
    (T.bendLeft q b c).map star = T.bendRight p a c * (T.vacuumMove p q)ᵀ := by
  ext i h
  simp [T.bendLeft_eq q p, Matrix.mul_apply]

/-- The data common to both unitarity results: the conjugate of the right bend is unitary up to
the factor, and the three rotations of the vertex compose to a scalar. -/
theorem bendRight_data {a a' b b' c c' : M} (pa : T.V a a' T.one) (qa : T.V a' a T.one)
    (pb : T.V b b' T.one) (qb : T.V b' b T.one) (pc : T.V c c' T.one) (qc : T.V c' c T.one) :
    ((T.bendRight pb a c).map star)ᴴ * (T.bendRight pb a c).map star =
        ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 ∧
      (T.bendRight pb a c).map star * ((T.bendRight pb a c).map star)ᴴ =
        ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 ∧
      T.vacuumMove (x := c) (y := b') pa pc * T.vacuumMove (y := a') qc qb *
          T.vacuumMove (y := c) pb qa =
        (T.F a a' a a ⟨T.one, pa, T.unitR a⟩ ⟨T.one, T.unitL a, qa⟩ *
            T.F b b' b b ⟨T.one, pb, T.unitR b⟩ ⟨T.one, T.unitL b, qb⟩ /
            T.F c c' c c ⟨T.one, pc, T.unitR c⟩ ⟨T.one, T.unitL c, qc⟩ *
          ((T.qdim a * T.qdim b / T.qdim c : ℝ) : ℂ)) • 1 := by
  set A := (T.bendRight pb a c).map star
  set U := T.vacuumMove (x := c) (y := b') pa pc * T.vacuumMove (y := a') qc qb
  set Φ := T.vacuumMove (y := c) pb qa
  set ua := T.F a a' a a ⟨T.one, pa, T.unitR a⟩ ⟨T.one, T.unitL a, qa⟩
  set ub := T.F b b' b b ⟨T.one, pb, T.unitR b⟩ ⟨T.one, T.unitL b, qb⟩
  set uc := T.F c c' c c ⟨T.one, pc, T.unitR c⟩ ⟨T.one, T.unitL c, qc⟩
  set ub' := T.F b' b b' b' ⟨T.one, qb, T.unitR b'⟩ ⟨T.one, T.unitL b', pb⟩
  have hA : Aᴴ = (T.bendRight pb a c)ᵀ := by
    ext i j
    simp [A]
  have hBA : T.bendRight qb c a * A = star ub' • 1 := by
    have h := congrArg (fun X => X.map star) (T.map_star_bendRight_mul (a := c) (c := a) qb pb)
    ext i j
    have h' := congrFun (congrFun h i) j
    simpa [A, ub', Matrix.mul_apply, Matrix.one_apply, apply_ite] using h'
  have hrot : T.bendRight qb c a * (T.bendLeft pa c b)ᵀ = uc • U :=
    T.bendRight_mul_transpose_bendLeft qb pa pc qc
  have hR : A * T.bendRight qb c a = ub • 1 := T.map_star_bendRight_mul pb qb
  have hL : (T.bendLeft pa c b)ᵀ * (Φ * Aᴴ) = ua • 1 := by
    have h := congrArg transpose (T.map_star_bendLeft_mul (b := b) (c := c) pa qa)
    rw [transpose_mul, transpose_smul, transpose_one, T.map_star_bendLeft qa pb, transpose_mul,
      transpose_transpose, ← hA] at h
    exact h
  have huc : uc ≠ 0 := T.zigzag_ne_zero pc qc
  have h : A * (U * Φ) * Aᴴ = (ua * ub / uc) • 1 := by
    have h1 : uc • (A * (U * Φ) * Aᴴ) = (ua * ub) • (1 : Matrix _ _ ℂ) := by
      calc uc • (A * (U * Φ) * Aᴴ) = A * (uc • U) * (Φ * Aᴴ) := by
            simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
        _ = A * T.bendRight qb c a * ((T.bendLeft pa c b)ᵀ * (Φ * Aᴴ)) := by
            rw [← hrot]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hR, hL, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm ub]
    rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ huc]
  have hW : U * Φ * (U * Φ)ᴴ = 1 := by
    simp only [U, Φ, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (T.vacuumMove pb qa), T.vacuumMove_mul_conjTranspose,
      Matrix.one_mul, ← Matrix.mul_assoc (T.vacuumMove qc qb), T.vacuumMove_mul_conjTranspose,
      Matrix.one_mul, T.vacuumMove_mul_conjTranspose]
  have hk : ua * ub / uc ≠ 0 :=
    div_ne_zero (mul_ne_zero (T.zigzag_ne_zero pa qa) (T.zigzag_ne_zero pb qb)) huc
  have hkn : ‖ua * ub / uc‖ = T.qdim c / (T.qdim a * T.qdim b) := by
    rw [norm_div, norm_mul, T.norm_zigzag, T.norm_zigzag, T.norm_zigzag]
    field_simp
  obtain ⟨h1, h2, h3⟩ := smul_one_of_mul_unitary_mul_conjTranspose A (T.bendRight qb c a) (U * Φ)
    hk (star_ne_zero.mpr (T.zigzag_ne_zero qb pb)) hBA hW h
  rw [hkn] at h1 h2
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [hkn, div_eq_mul_inv (_ : ℂ) ((_ : ℝ) : ℂ), ← Complex.ofReal_inv, inv_div]

/-- The pivotal identity: the three rotations of a vertex `a b → c` compose to the product of
the phases of the amplitudes of `a` and `b` divided by that of `c`. -/
theorem vacuumMove_rotation {a a' b b' c c' : M} (pa : T.V a a' T.one)
    (qa : T.V a' a T.one) (pb : T.V b b' T.one) (qb : T.V b' b T.one) (pc : T.V c c' T.one)
    (qc : T.V c' c T.one) :
    T.vacuumMove (x := c) (y := b') pa pc * T.vacuumMove (y := a') qc qb *
        T.vacuumMove (y := c) pb qa =
      (T.F a a' a a ⟨T.one, pa, T.unitR a⟩ ⟨T.one, T.unitL a, qa⟩ *
          T.F b b' b b ⟨T.one, pb, T.unitR b⟩ ⟨T.one, T.unitL b, qb⟩ /
          T.F c c' c c ⟨T.one, pc, T.unitR c⟩ ⟨T.one, T.unitL c, qc⟩ *
        ((T.qdim a * T.qdim b / T.qdim c : ℝ) : ℂ)) • 1 :=
  (T.bendRight_data pa qa pb qb pc qc).2.2

/-- The pivotal identity with the chosen pair vectors: the three rotations of a vertex `a b → c`
compose to `κ_c / (κ_a κ_b)`, where `κ_x` is the phase `d_x` times the amplitude of `x`. -/
theorem pivotal (a b c : M) :
    T.vacuumMove (y := b) (T.cup c) (T.cup a) * T.vacuumMove (y := T.dual c) (T.cupRev a) (T.cup b) *
        T.vacuumMove (y := a) (T.cupRev b) (T.cupRev c) =
      ((T.qdim c : ℂ) * T.F c (T.dual c) c c ⟨T.one, T.cup c, T.unitR c⟩
            ⟨T.one, T.unitL c, T.cupRev c⟩ /
          ((T.qdim a : ℂ) * T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩
              ⟨T.one, T.unitL a, T.cupRev a⟩ *
            ((T.qdim b : ℂ) * T.F b (T.dual b) b b ⟨T.one, T.cup b, T.unitR b⟩
              ⟨T.one, T.unitL b, T.cupRev b⟩))) • 1 := by
  rw [T.vacuumMove_rotation (T.cup c) (T.cupRev c) (T.cupRev b) (T.cup b) (T.cup a) (T.cupRev a),
    qdim_dual, F_zigzag_star]
  congr 1
  have hu := T.zigzag_ne_zero (T.cup b) (T.cupRev b)
  have hn := T.norm_zigzag (T.cup b) (T.cupRev b)
  have hua := T.zigzag_ne_zero (T.cup a) (T.cupRev a)
  generalize T.F b (T.dual b) b b ⟨T.one, T.cup b, T.unitR b⟩ ⟨T.one, T.unitL b, T.cupRev b⟩ = ub
    at hu hn ⊢
  have hb : star ub = ((T.qdim b : ℂ) * T.qdim b * ub)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Complex.star_def, mul_comm _ ub, ← mul_assoc, Complex.conj_mul', hn]
    have := (T.qdim_pos b).ne'
    push_cast
    field_simp
  rw [hb]
  have h1 : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  have h2 : (T.qdim b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos b).ne'
  push_cast
  field_simp

/-- Kitaev's Theorem E.6, lowering an index, with multiplicities: bending the right leg is
unitary up to `√(d_c / (d_a d_b))`. -/
theorem bendRight_mul_conjTranspose {b b' : M} (p : T.V b b' T.one) (a c : M) :
    T.bendRight p a c * (T.bendRight p a c)ᴴ =
      ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 := by
  obtain rfl := eq_dual_of_V_one T p
  have h := (T.bendRight_data (a := a) (c := c) (T.cup a) (T.cupRev a) p (T.cupRev b) (T.cup c)
    (T.cupRev c)).2.1
  ext i j
  have h' := congrArg star (congrFun (congrFun h i) j)
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, mul_comm] using h'

/-- Kitaev's Theorem E.6, lowering an index, the other composite. -/
theorem conjTranspose_mul_bendRight {b b' : M} (p : T.V b b' T.one) (a c : M) :
    (T.bendRight p a c)ᴴ * T.bendRight p a c =
      ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 := by
  obtain rfl := eq_dual_of_V_one T p
  have h := (T.bendRight_data (a := a) (c := c) (T.cup a) (T.cupRev a) p (T.cupRev b) (T.cup c)
    (T.cupRev c)).1
  ext i j
  have h' := congrArg star (congrFun (congrFun h i) j)
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite, mul_comm] using h'

/-- Kitaev's Theorem E.6, raising an index, with multiplicities: bending the left leg is unitary
up to `√(d_c / (d_a d_b))`. -/
theorem bendLeft_mul_conjTranspose {a a' : M} (q : T.V a' a T.one) (b c : M) :
    T.bendLeft q b c * (T.bendLeft q b c)ᴴ =
      ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 := by
  obtain rfl := eq_dual_of_V_one_left T q
  obtain ⟨-, h, -⟩ := T.bendRight_data (c := c) (T.cup a) q (T.cup b) (T.cupRev b) (T.cup c)
    (T.cupRev c)
  rw [T.bendLeft_eq q (T.cup b), conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (T.vacuumMove _ _)ᴴ, T.conjTranspose_mul_vacuumMove,
    Matrix.one_mul, h]

/-- Kitaev's Theorem E.6, raising an index, the other composite. -/
theorem conjTranspose_mul_bendLeft {a a' : M} (q : T.V a' a T.one) (b c : M) :
    (T.bendLeft q b c)ᴴ * T.bendLeft q b c =
      ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) • 1 := by
  obtain rfl := eq_dual_of_V_one_left T q
  obtain ⟨h, -, -⟩ := T.bendRight_data (c := c) (T.cup a) q (T.cup b) (T.cupRev b) (T.cup c)
    (T.cupRev c)
  rw [T.bendLeft_eq q (T.cup b), conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (((T.bendRight _ _ _).map star)ᴴ), h, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, T.vacuumMove_mul_conjTranspose]

/-- `c` occurs in `a b` as often as `b` occurs in the dual of `a` and `c`. -/
theorem card_V_dual_left (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V (T.dual a) c b) := by
  set r : ℂ := ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ)
  have hr : r ≠ 0 := by
    have := T.qdim_pos a
    have := T.qdim_pos b
    have := T.qdim_pos c
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine Matrix.square_of_invertible (T.bendLeft (T.cupRev a) b c)
    (r⁻¹ • (T.bendLeft (T.cupRev a) b c)ᴴ) ?_ ?_
  · rw [Matrix.mul_smul, T.bendLeft_mul_conjTranspose, inv_smul_smul₀ hr]
  · rw [Matrix.smul_mul, T.conjTranspose_mul_bendLeft, inv_smul_smul₀ hr]

/-- The sum rule `∑_c N_ab^c d_c = d_a d_b`. -/
theorem sum_card_V_mul_qdim (a b : M) :
    ∑ c, (Fintype.card (T.V a b c) : ℝ) * T.qdim c = T.qdim a * T.qdim b := by
  have hcol := T.star_F_mul a b (T.dual b) a ⟨T.one, T.unitL a, T.cup b⟩
    ⟨T.one, T.unitL a, T.cup b⟩
  rw [if_pos rfl, Fintype.sum_sigma] at hcol
  have hc : ∀ c, ∑ xy : T.V a b c × T.V c (T.dual b) a,
      star (T.F a b (T.dual b) a ⟨c, xy⟩ ⟨T.one, T.unitL a, T.cup b⟩) *
        T.F a b (T.dual b) a ⟨c, xy⟩ ⟨T.one, T.unitL a, T.cup b⟩ =
      ((Fintype.card (T.V a b c) * (T.qdim c / (T.qdim a * T.qdim b)) : ℝ) : ℂ) := by
    intro c
    rw [Fintype.sum_prod_type]
    have hx : ∀ x, ∑ y, star (T.bendRight (T.cup b) a c x y) * T.bendRight (T.cup b) a c x y =
        ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ) := fun x => by
      have h := congrFun (congrFun (T.bendRight_mul_conjTranspose (T.cup b) a c) x) x
      simpa [Matrix.mul_apply, mul_comm] using h
    simp only [bendRight, of_apply] at hx
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring
  simp only [hc, ← Complex.ofReal_sum] at hcol
  have h : ∑ c, (Fintype.card (T.V a b c) : ℝ) * (T.qdim c / (T.qdim a * T.qdim b)) = 1 := by
    exact_mod_cast hcol
  have hab : T.qdim a * T.qdim b ≠ 0 := (mul_pos (T.qdim_pos a) (T.qdim_pos b)).ne'
  rw [← div_eq_one_iff_eq hab, div_eq_mul_inv, Finset.sum_mul, ← h]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The sum rule `∑_t N_st^u d_t = d_s d_u`. -/
theorem sum_card_V_middle_mul_qdim (s u : M) :
    ∑ t, (Fintype.card (T.V s t u) : ℝ) * T.qdim t = T.qdim s * T.qdim u := by
  simp only [T.card_V_dual_left s _ u]
  rw [T.sum_card_V_mul_qdim, qdim_dual]

/-- The weights `d_s` reproduce themselves under fusion: `∑_{s,t} d_s d_t N_st^u = D² d_u`. -/
theorem sum_qdim_mul_qdim_mul_card_V (u : M) :
    ∑ s, ∑ t, T.qdim s * T.qdim t * (Fintype.card (T.V s t u) : ℝ) =
      (∑ s, T.qdim s * T.qdim s) * T.qdim u := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, ← T.sum_card_V_middle_mul_qdim, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

end FusionTheory

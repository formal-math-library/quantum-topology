/-
The half Picard set is a fundamental domain of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.PicardVolumeBounds

/-!
# The half Picard set is a fundamental domain

The open half Picard set `|Re z| < 1/2`, `0 < Im z < 1/2`, `|z|² + t² > 1` contains at most one
point of each orbit of the Picard group `SL(2, ℤ[i])` on hyperbolic 3-space: a matrix of the
group that maps one of its points to another one is `1` or `-1`.
-/

open Matrix Complex Set

noncomputable section

namespace Hyperbolic.Picard

open UpperHalfSpace

/-- The open half Picard set: the points `(z, t)` of the upper half-space with
`|Re z| < 1/2`, `0 < Im z < 1/2` and `|z|² + t² > 1`. -/
def halfSetInterior : Set UpperHalfSpace :=
  {p | |p.z.re| < 1 / 2 ∧ 0 < p.z.im ∧ p.z.im < 1 / 2 ∧ 1 < normSq p.z + p.t ^ 2}

/-- A real number of absolute value at most `1/2` is at least as close to `0` as to any other
integer. -/
theorem sq_le_add_intCast_sq {u : ℝ} (hu : |u| ≤ 1 / 2) (n : ℤ) : u ^ 2 ≤ (u + n) ^ 2 := by
  rw [abs_le] at hu
  rcases lt_trichotomy n 0 with h | h | h
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · subst h
    simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    nlinarith

/-- The squared modulus of the image of a Gaussian integer in `ℂ` in coordinates. -/
theorem normSq_mul_add (c d : GaussianInt) (z : ℂ) :
    normSq ((c : ℂ) * z + d) = (c.re * z.re - c.im * z.im + d.re) ^ 2 +
      (c.re * z.im + c.im * z.re + d.im) ^ 2 := by
  rw [normSq_apply]
  simp only [add_re, mul_re, add_im, mul_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  ring

/-- At a point of the open half Picard set the form `(c, d) ↦ |c z + d|² + |c|² t²` is greater
than `1` on the pairs with `c ≠ 0`. -/
theorem one_lt_rowForm {p : UpperHalfSpace} (hp : p ∈ halfSetInterior) {c : GaussianInt}
    (hc : c ≠ 0) (d : GaussianInt) : 1 < rowForm p (c, d) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [abs_lt] at h1
  have hz : normSq p.z = p.z.re ^ 2 + p.z.im ^ 2 := by
    rw [normSq_apply]
    ring
  rw [hz] at h4
  have ht : 1 / 2 < p.t ^ 2 := by nlinarith
  have hN : (c.norm : ℝ) = normSq (c : ℂ) := GaussianInt.intCast_real_norm c
  have hpos : 0 < c.norm := GaussianInt.norm_pos.2 hc
  rw [rowForm]
  rcases (show c.norm = 1 ∨ 2 ≤ c.norm by omega) with h | h
  · rw [← hN, h, Int.cast_one, one_mul, normSq_mul_add]
    rw [Zsqrtd.norm_def] at h
    have hre : -1 ≤ c.re ∧ c.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg c.im]
    have him : -1 ≤ c.im ∧ c.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg c.re]
    obtain ⟨l1, u1⟩ := hre
    obtain ⟨l2, u2⟩ := him
    have hx : |p.z.re| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hy : |p.z.im| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hx' : |-p.z.re| ≤ 1 / 2 := by rwa [abs_neg]
    have hy' : |-p.z.im| ≤ 1 / 2 := by rwa [abs_neg]
    have a1 := sq_le_add_intCast_sq hx d.re
    have a2 := sq_le_add_intCast_sq hx d.im
    have a3 := sq_le_add_intCast_sq hy d.re
    have a4 := sq_le_add_intCast_sq hy d.im
    have a5 := sq_le_add_intCast_sq hx' d.re
    have a6 := sq_le_add_intCast_sq hx' d.im
    have a7 := sq_le_add_intCast_sq hy' d.re
    have a8 := sq_le_add_intCast_sq hy' d.im
    interval_cases hcr : c.re <;> interval_cases hci : c.im <;> simp at h <;> push_cast <;>
      nlinarith
  · have h5 : (2 : ℝ) ≤ normSq (c : ℂ) := by
      rw [← hN]
      exact_mod_cast h
    nlinarith [normSq_nonneg ((c : ℂ) * p.z + d)]

/-- A matrix of the Picard group that does not fix the point at infinity lowers the height of
every point of the open half Picard set. -/
theorem toSL_smul_t_lt {g : SpecialLinearGroup (Fin 2) GaussianInt} (hc : g 1 0 ≠ 0)
    {p : UpperHalfSpace} (hp : p ∈ halfSetInterior) : (toSL g • p).t < p.t := by
  have h := one_lt_rowForm hp hc (g 1 1)
  rw [← denom_toSL] at h
  rw [smul_t, div_lt_iff₀ (by linarith)]
  nlinarith [p.t_pos]

/-- A matrix of the Picard group that maps a point of the open half Picard set into this set
fixes the point at infinity. -/
theorem lower_left_eq_zero_of_smul_mem {g : SpecialLinearGroup (Fin 2) GaussianInt}
    {p : UpperHalfSpace} (hp : p ∈ halfSetInterior) (hq : toSL g • p ∈ halfSetInterior) :
    g 1 0 = 0 := by
  by_contra hc
  have h1 := toSL_smul_t_lt hc hp
  have hc' : (g⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 0 ≠ 0 := by
    rw [(entry_inv_one g).1]
    exact neg_ne_zero.2 hc
  have h2 := toSL_smul_t_lt hc' hq
  rw [map_inv, inv_smul_smul] at h2
  linarith

/-- The open half Picard set contains at most one point of each orbit of the Picard group: a
matrix of the group that maps a point of this set into it is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_smul_mem {g : SpecialLinearGroup (Fin 2) GaussianInt}
    {p : UpperHalfSpace} (hp : p ∈ halfSetInterior) (hq : toSL g • p ∈ halfSetInterior) :
    g = 1 ∨ g = -1 := by
  have hc := lower_left_eq_zero_of_smul_mem hp hq
  have hdet := entry_det g
  rw [hc, mul_zero, sub_zero] at hdet
  have hz := smul_z_of_lower_left_eq_zero (toSL g) (by rw [toSL_apply, hc, map_zero]) p
  rw [toSL_apply, toSL_apply] at hz
  obtain ⟨p1, p2, p3, -⟩ := hp
  obtain ⟨q1, q2, q3, -⟩ := hq
  rw [abs_lt] at p1 q1
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  have hn := norm_eq_one_of_mul_eq_one hdet
  rw [Zsqrtd.norm_def] at hn
  have hre' : -1 ≤ (g 0 0).re ∧ (g 0 0).re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (g 0 0).im]
  have him' : -1 ≤ (g 0 0).im ∧ (g 0 0).im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (g 0 0).re]
  obtain ⟨l1, u1⟩ := hre'
  obtain ⟨l2, u2⟩ := him'
  simp only [pow_two, add_re, mul_re, add_im, mul_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im] at hre him
  have key : ∀ a b : GaussianInt, a * b = 1 → a = 1 → b = 1 := fun a b h ha => by
    rw [ha, one_mul] at h
    exact h
  interval_cases hcr : (g 0 0).re <;> interval_cases hci : (g 0 0).im <;> simp at hn
  · -- `a = -1`
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hre him
    have hb1 : (g 0 1).re = 0 := by
      have h1 : ((g 0 1).re : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < (g 0 1).re := by linarith
      have h3 : (g 0 1).re < 1 := by exact_mod_cast h1
      have h4 : -1 < (g 0 1).re := by exact_mod_cast h2
      omega
    have hb2 : (g 0 1).im = 0 := by
      have h1 : ((g 0 1).im : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < (g 0 1).im := by linarith
      have h3 : (g 0 1).im < 1 := by exact_mod_cast h1
      have h4 : -1 < (g 0 1).im := by exact_mod_cast h2
      omega
    have ha : g 0 0 = -1 := Zsqrtd.ext hcr hci
    have hb : g 0 1 = 0 := Zsqrtd.ext hb1 hb2
    have hd : g 1 1 = -1 := by
      rw [ha] at hdet
      linear_combination -hdet
    refine Or.inr (SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · -- `a = -i`
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero] at hre him
    have h1 : ((g 0 1).re : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < (g 0 1).re := by linarith
    have h3 : (g 0 1).re < 0 := by exact_mod_cast h1
    have h4 : -1 < (g 0 1).re := by exact_mod_cast h2
    omega
  · -- `a = i`
    simp only [Int.cast_one, Int.cast_zero] at hre him
    have h1 : ((g 0 1).re : ℝ) < 1 := by linarith
    have h2 : (0 : ℝ) < (g 0 1).re := by linarith
    have h3 : (g 0 1).re < 1 := by exact_mod_cast h1
    have h4 : 0 < (g 0 1).re := by exact_mod_cast h2
    omega
  · -- `a = 1`
    simp only [Int.cast_one, Int.cast_zero] at hre him
    have hb1 : (g 0 1).re = 0 := by
      have h1 : ((g 0 1).re : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < (g 0 1).re := by linarith
      have h3 : (g 0 1).re < 1 := by exact_mod_cast h1
      have h4 : -1 < (g 0 1).re := by exact_mod_cast h2
      omega
    have hb2 : (g 0 1).im = 0 := by
      have h1 : ((g 0 1).im : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < (g 0 1).im := by linarith
      have h3 : (g 0 1).im < 1 := by exact_mod_cast h1
      have h4 : -1 < (g 0 1).im := by exact_mod_cast h2
      omega
    have ha : g 0 0 = 1 := Zsqrtd.ext hcr hci
    have hb : g 0 1 = 0 := Zsqrtd.ext hb1 hb2
    have hd : g 1 1 = 1 := key _ _ hdet ha
    refine Or.inl (SpecialLinearGroup.ext _ _ fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-! ### Sixty open half Picard sets -/

/-- The matrix `[[1, x], [0, 1]] [[1, 0], [c, 1]] [[1, y], [0, 1]]` of the Picard group. -/
def elemProd (x c y : GaussianInt) : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1 + x * c, (1 + x * c) * y + x; c, c * y + 1], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The residues of the matrix `elemProd x c y` modulo `2 + i`. -/
theorem residues_elemProd (x c y : GaussianInt) :
    residues (elemProd x c y) = (1 + red5 x * red5 c, (1 + red5 x * red5 c) * red5 y + red5 x,
      red5 c, red5 c * red5 y + 1) := by
  simp [residues, elemProd]

/-- The residues of a product of two matrices of the Picard group. -/
theorem residues_mul (g h : SpecialLinearGroup (Fin 2) GaussianInt) :
    residues (g * h) =
      ((residues g).1 * (residues h).1 + (residues g).2.1 * (residues h).2.2.1,
        (residues g).1 * (residues h).2.1 + (residues g).2.1 * (residues h).2.2.2,
        (residues g).2.2.1 * (residues h).1 + (residues g).2.2.2 * (residues h).2.2.1,
        (residues g).2.2.1 * (residues h).2.1 + (residues g).2.2.2 * (residues h).2.2.2) := by
  simp only [residues, entry_mul, map_add, map_mul]

/-- The residues of the opposite of a matrix of the Picard group. -/
theorem residues_neg (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    residues (-g) = (-(residues g).1, -(residues g).2.1, -(residues g).2.2.1,
      -(residues g).2.2.2) := by
  simp [residues]

/-- The matrix `[[0, 1], [-1, 0]]` of the Picard group. -/
def quarterTurn : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- The residues of the matrix `[[0, 1], [-1, 0]]` modulo `2 + i`. -/
theorem residues_quarterTurn : residues quarterTurn = (0, 1, -1, 0) := by
  simp [residues, quarterTurn]

/-- Every residue class modulo `2 + i` is the class of a Gaussian integer. -/
theorem exists_red5_eq (x : ZMod 5) : ∃ X : GaussianInt, red5 X = x :=
  ⟨((x.val : ℕ) : GaussianInt), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

/-- Reduction modulo `2 + i` maps the Picard group onto `SL(2, ℤ/5)`: every quadruple of residues
of determinant one is the quadruple of residues of a matrix of the Picard group. -/
theorem exists_residues_eq {k : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5}
    (hk : k.1 * k.2.2.2 - k.2.1 * k.2.2.1 = 1) :
    ∃ g : SpecialLinearGroup (Fin 2) GaussianInt, residues g = k := by
  obtain ⟨a, b, c, d⟩ := k
  simp only at hk
  have key : ∀ a b c d : ZMod 5, a * d - b * c = 1 → c ≠ 0 →
      ∃ g : SpecialLinearGroup (Fin 2) GaussianInt, residues g = (a, b, c, d) := by
    intro a b c d h hc
    have hinv : ∀ c : ZMod 5, c ≠ 0 → ∃ e : ZMod 5, c * e = 1 := by decide
    obtain ⟨e, hcc⟩ := hinv c hc
    obtain ⟨X, hX⟩ := exists_red5_eq ((a - 1) * e)
    obtain ⟨C, hC⟩ := exists_red5_eq c
    obtain ⟨Y, hY⟩ := exists_red5_eq ((d - 1) * e)
    refine ⟨elemProd X C Y, ?_⟩
    rw [residues_elemProd, hX, hC, hY]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
    · show 1 + (a - 1) * e * c = a
      linear_combination (a - 1) * hcc
    · show (1 + (a - 1) * e * c) * ((d - 1) * e) + (a - 1) * e = b
      linear_combination ((a - 1) * (d - 1) * e + b) * hcc + e * h
    · show c * ((d - 1) * e) + 1 = d
      linear_combination (d - 1) * hcc
  by_cases hc : c = 0
  · subst hc
    rw [mul_zero, sub_zero] at hk
    have hd : d ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      exact absurd hk (by decide)
    obtain ⟨g, hg⟩ := key b (-a) d 0 (by linear_combination hk) hd
    refine ⟨g * quarterTurn, ?_⟩
    rw [residues_mul, hg, residues_quarterTurn]
    simp
  · exact key a b c d hk hc

/-- The chosen matrix with a given quadruple of residues of determinant one has these
residues. -/
theorem residues_ofResidues_of_det {k : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5}
    (hk : k.1 * k.2.2.2 - k.2.1 * k.2.2.1 = 1) : residues (ofResidues k) = k := by
  obtain ⟨g, rfl⟩ := exists_residues_eq hk
  exact residues_ofResidues g

/-- The chosen matrix with a normalised quadruple of residues has these residues. -/
theorem residues_ofResidues_of_mem {k : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5}
    (hk : k ∈ halfResidues) : residues (ofResidues k) = k :=
  residues_ofResidues_of_det (Finset.mem_filter.1 hk).2.1

/-- The opposite of a normalised quadruple of residues is not normalised. -/
theorem neg_notMem_halfResidues {k : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5} (hk : k ∈ halfResidues) :
    (-k.1, -k.2.1, -k.2.2.1, -k.2.2.2) ∉ halfResidues := by
  have aux : ∀ a c : ZMod 5, (a = 1 ∨ a = 2 ∨ (a = 0 ∧ (c = 1 ∨ c = 2))) →
      ¬ (-a = 1 ∨ -a = 2 ∨ (-a = 0 ∧ (-c = 1 ∨ -c = 2))) := by
    decide
  simp only [halfResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact fun h => aux _ _ hk.2 h.2

/-- Multiplication on the left by a matrix of the congruence subgroup does not change the
residues. -/
theorem residues_mul_of_mem_Gamma {G : SpecialLinearGroup (Fin 2) GaussianInt} (hG : G ∈ Gamma)
    (g : SpecialLinearGroup (Fin 2) GaussianInt) : residues (G * g) = residues g := by
  obtain ⟨g00, g01, g10, g11⟩ := (mem_Gamma_iff G).1 hG
  rw [residues_mul]
  simp [residues, g00, g01, g10, g11]

/-- Precise invariance of the sixty open half Picard sets: if an element of the congruence
subgroup maps a point of the translate of the open half Picard set by the `k`-th matrix to a
point of its translate by the `l`-th matrix, then `k = l` and the element is the identity. -/
theorem eq_and_eq_one_of_smul_eq_of_mem_halfSetInterior
    {G : SpecialLinearGroup (Fin 2) GaussianInt} (hG : G ∈ Gamma)
    {k l : ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5} (hk : k ∈ halfResidues) (hl : l ∈ halfResidues)
    {p q : UpperHalfSpace} (hp : p ∈ halfSetInterior) (hq : q ∈ halfSetInterior)
    (h : toSL G • toSL (ofResidues k) • p = toSL (ofResidues l) • q) : k = l ∧ G = 1 := by
  set s := (ofResidues l)⁻¹ * G * ofResidues k with hs
  have hsp : toSL s • p = q := by
    rw [hs, map_mul, map_mul, mul_smul, mul_smul, h, map_inv, inv_smul_smul]
  have hmul : ofResidues l * s = G * ofResidues k := by
    rw [hs]
    group
  have hres := congrArg residues hmul
  rw [residues_mul_of_mem_Gamma hG, residues_ofResidues_of_mem hk] at hres
  rcases eq_one_or_eq_neg_one_of_smul_mem hp (hsp ▸ hq) with h1 | h1
  · rw [h1, mul_one, residues_ofResidues_of_mem hl] at hres
    subst hres
    refine ⟨rfl, ?_⟩
    rw [h1, mul_one] at hmul
    exact mul_eq_right.1 hmul.symm
  · exfalso
    rw [h1, mul_neg, mul_one, residues_neg, residues_ofResidues_of_mem hl] at hres
    exact neg_notMem_halfResidues hl (hres ▸ hk)

/-- The union of the translates of the open half Picard set by the `60` matrices of
`halfCoverSet`. -/
def halfInteriorSet : Set UpperHalfSpace :=
  ⋃ k ∈ halfResidues, moebius (toSL (ofResidues k)) '' halfSetInterior

/-- The open half Picard set is open in the upper half-space. -/
theorem isOpen_halfSetInterior : IsOpen halfSetInterior := by
  have h : halfSetInterior = coords ⁻¹' {q : ℂ × ℝ | |q.1.re| < 1 / 2 ∧ 0 < q.1.im ∧
      q.1.im < 1 / 2 ∧ 1 < normSq q.1 + q.2 ^ 2} := rfl
  rw [h]
  refine IsOpen.preimage continuous_coords (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)))
  · exact isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_fst)) continuous_const
  · exact isOpen_lt continuous_const (continuous_im.comp continuous_fst)
  · exact isOpen_lt (continuous_im.comp continuous_fst) continuous_const
  · exact isOpen_lt continuous_const
      ((continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2))

/-- The set `halfInteriorSet` is measurable. -/
theorem measurableSet_halfInteriorSet : MeasurableSet halfInteriorSet :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    measurableSet_image_isometryEquiv _ isOpen_halfSetInterior.measurableSet

/-- The set `halfInteriorSet` is disjoint from its translates by the nontrivial elements of the
congruence group. -/
theorem disjoint_image_halfInteriorSet {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ isomGamma)
    (hγ1 : γ ≠ 1) : Disjoint (γ '' halfInteriorSet) halfInteriorSet := by
  obtain ⟨G, hG, rfl⟩ := hγ
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hy
  obtain ⟨k, hk, p, hp, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨l, hl, q, hq, hqp⟩ := mem_iUnion₂.1 hy
  refine hγ1 ?_
  have h : toSL G • toSL (ofResidues k) • p = toSL (ofResidues l) • q := by
    rw [MonoidHom.comp_apply, moebius_apply, moebius_apply, moebius_apply] at hqp
    exact hqp.symm
  rw [(eq_and_eq_one_of_smul_eq_of_mem_halfSetInterior hG hk hl hp hq h).2, map_one]

/-- The hyperbolic volume of `halfInteriorSet` is `60` times that of the open half Picard
set. -/
theorem volume_halfInteriorSet :
    MeasureTheory.volume halfInteriorSet = 60 * MeasureTheory.volume halfSetInterior := by
  have hdisj : (halfResidues : Set (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 5)).PairwiseDisjoint
      fun k => moebius (toSL (ofResidues k)) '' halfSetInterior := by
    intro k hk l hl hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    refine hkl (eq_and_eq_one_of_smul_eq_of_mem_halfSetInterior Gamma.one_mem hk hl hp hq ?_).1
    rw [map_one, one_smul]
    rw [moebius_apply, moebius_apply] at hqp
    exact hqp.symm
  rw [halfInteriorSet, MeasureTheory.measure_biUnion_finset hdisj fun _ _ =>
    measurableSet_image_isometryEquiv _ isOpen_halfSetInterior.measurableSet]
  simp only [volume_image_isometryEquiv, Finset.sum_const, card_halfResidues, nsmul_eq_mul]
  norm_num

end Hyperbolic.Picard

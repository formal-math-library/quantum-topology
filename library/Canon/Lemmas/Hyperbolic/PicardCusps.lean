/-
The six cusps of the congruence subgroup of level `2 + i` of the Picard group.
-/
import Canon.Lemmas.Hyperbolic.PicardAction
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The cusps of the congruence subgroup of level `2 + i` of the Picard group

The congruence subgroup `Gamma` of level `2 + i` of the Picard group `SL(2, ℤ[i])` has six
cusps, one for each point of the projective line over `ℤ[i] / (2 + i) = ℤ/5`. This file gives
representatives `cuspRep i` of the Picard group that map the point at infinity to the six cusps,
and the two generators `cuspMeridian i`, `cuspLongitude i` of the stabiliser of each cusp in
`Gamma`, and proves, for the horoballs `cuspRep i • {(z, t) | 1 < t}`:

* `cuspMeridian_smul`, `cuspLongitude_smul`: in the coordinate of the `i`-th cusp the two
  generators are the translations by `2 + i` and by `-1 + 2 i`, which are linearly independent
  over the real numbers (`linearIndependent_cusp`);
* `eq_and_mem_closure_of_smul_eq`: an element of `Gamma` that maps a point of one of the six
  horoballs into one of them maps the horoball to itself and is a product of powers of the two
  generators of its cusp;
* `exists_isCompact_forall_exists_mem_Gamma`: some compact set and the six horoballs together
  meet every orbit of `Gamma`.

The proofs reduce matrices modulo `2 + i`: a matrix of the Picard group maps the horoball of
height one below the height one unless its lower left entry vanishes
(`toSL_smul_t_lt_one`, `toSL_smul_t_eq`), and the first columns of the six representatives
represent the six points of the projective line over `ℤ/5` (`eq_of_cusp_mul_eq`,
`exists_cusp_mul_eq`).
-/

open Matrix Complex

noncomputable section

namespace Hyperbolic.Picard

open UpperHalfSpace

/-- Representatives of the six cusps: `cuspRep 0 = 1`, for the cusp at infinity, and
`cuspRep (j + 1) = !![j, -1; 1, 0]`, which maps infinity to the cusp at `j`, for `j = 0, …, 4`. -/
def cuspRep (i : Fin 6) : SpecialLinearGroup (Fin 2) GaussianInt :=
  if i = 0 then 1 else transl (((i : ℕ) : ℤ) - 1) * invn

/-- The meridian of the `i`-th cusp: the conjugate of the translation by `2 + i`. -/
def cuspMeridian (i : Fin 6) : SpecialLinearGroup (Fin 2) GaussianInt :=
  cuspRep i * transl ⟨2, 1⟩ * (cuspRep i)⁻¹

/-- The longitude of the `i`-th cusp: the conjugate of the translation by `(2 + i) i = -1 + 2 i`. -/
def cuspLongitude (i : Fin 6) : SpecialLinearGroup (Fin 2) GaussianInt :=
  cuspRep i * transl ⟨-1, 2⟩ * (cuspRep i)⁻¹

/-- The entries of a product of two matrices of the Picard group. -/
theorem entry_mul (g h : SpecialLinearGroup (Fin 2) GaussianInt) (a b : Fin 2) :
    (g * h) a b = g a 0 * h 0 b + g a 1 * h 1 b := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant condition on the entries of a matrix of the Picard group. -/
theorem entry_det (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

/-- The second row of the inverse of a matrix of the Picard group. -/
theorem entry_inv_one (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 0 = -g 1 0 ∧
      (g⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp

/-- The translation matrices are in the congruence subgroup when the entry is a multiple of
`2 + i`. -/
theorem transl_mem_Gamma_of_red5 {m : GaussianInt} (hm : red5 m = 0) : transl m ∈ Gamma := by
  rw [mem_Gamma_iff]
  simp [transl, hm]

/-- The Gaussian integer `2 + i` reduces to zero modulo `2 + i`. -/
theorem red5_two_one : red5 ⟨2, 1⟩ = 0 := by
  rw [red5_apply]
  decide

/-- The Gaussian integer `-1 + 2 i = (2 + i) i` reduces to zero modulo `2 + i`. -/
theorem red5_neg_one_two : red5 ⟨-1, 2⟩ = 0 := by
  rw [red5_apply]
  decide

/-- The meridian of each cusp lies in the congruence subgroup. -/
theorem cuspMeridian_mem (i : Fin 6) : cuspMeridian i ∈ Gamma :=
  Gamma_normal.conj_mem _ (transl_mem_Gamma_of_red5 red5_two_one) _

/-- The longitude of each cusp lies in the congruence subgroup. -/
theorem cuspLongitude_mem (i : Fin 6) : cuspLongitude i ∈ Gamma :=
  Gamma_normal.conj_mem _ (transl_mem_Gamma_of_red5 red5_neg_one_two) _

/-- A translation matrix of the Picard group acts as a horizontal translation. -/
theorem toSL_transl_smul (m : GaussianInt) (p : UpperHalfSpace) :
    toSL (transl m) • p = UpperHalfSpace.mk (p.z + m) p.t p.t_pos :=
  UpperHalfSpace.ext (by rw [transl_smul_z, mk_z]) (by rw [transl_smul_t, mk_t])

/-- In the coordinate of the `i`-th cusp the meridian is the translation by `2 + i`. -/
theorem cuspMeridian_smul (i : Fin 6) (p : UpperHalfSpace) :
    toSL (cuspMeridian i) • toSL (cuspRep i) • p =
      toSL (cuspRep i) • UpperHalfSpace.mk (p.z + (2 + I)) p.t p.t_pos := by
  rw [← mul_smul, ← map_mul, cuspMeridian, inv_mul_cancel_right, map_mul, mul_smul,
    toSL_transl_smul]
  congr 2
  rw [GaussianInt.toComplex_def']
  simp

/-- In the coordinate of the `i`-th cusp the longitude is the translation by `-1 + 2 i`. -/
theorem cuspLongitude_smul (i : Fin 6) (p : UpperHalfSpace) :
    toSL (cuspLongitude i) • toSL (cuspRep i) • p =
      toSL (cuspRep i) • UpperHalfSpace.mk (p.z + (-1 + 2 * I)) p.t p.t_pos := by
  rw [← mul_smul, ← map_mul, cuspLongitude, inv_mul_cancel_right, map_mul, mul_smul,
    toSL_transl_smul]
  congr 2
  rw [GaussianInt.toComplex_def']
  simp

/-- The translation vectors `2 + i` and `-1 + 2 i` of the meridian and the longitude are linearly
independent over the real numbers. -/
theorem linearIndependent_cusp : LinearIndependent ℝ ![(2 + I : ℂ), (-1 + 2 * I : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  constructor <;> linarith

/-- The squared modulus of a nonzero Gaussian integer is at least one. -/
theorem one_le_normSq_of_ne_zero {x : GaussianInt} (hx : x ≠ 0) : 1 ≤ normSq (x : ℂ) := by
  rw [← GaussianInt.intCast_real_norm]
  have h : 0 < x.norm := GaussianInt.norm_pos.2 hx
  exact_mod_cast h

/-- A Gaussian integer with an inverse has norm one. -/
theorem norm_eq_one_of_mul_eq_one {a d : GaussianInt} (h : a * d = 1) : a.norm = 1 := by
  have h1 : a.norm * d.norm = 1 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_one]
  exact Int.eq_one_of_mul_eq_one_right (GaussianInt.norm_nonneg a) h1

/-- The only Gaussian integer of norm one that is congruent to `1` modulo `2 + i` is `1`. -/
theorem eq_one_of_norm_eq_one_of_red5 {a : GaussianInt} (h : a.norm = 1) (hr : red5 a = 1) :
    a = 1 := by
  rw [Zsqrtd.norm_def] at h
  rw [red5_apply] at hr
  have h1 : -1 ≤ a.re ∧ a.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.im]
  have h2 : -1 ≤ a.im ∧ a.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg a.re]
  obtain ⟨l1, u1⟩ := h1
  obtain ⟨l2, u2⟩ := h2
  have hre : a.re = 1 ∧ a.im = 0 := by
    interval_cases hx : a.re <;> interval_cases hy : a.im <;> simp_all <;> revert hr <;> decide
  exact Zsqrtd.ext hre.1 hre.2

/-- A matrix of the Picard group that does not fix the point at infinity maps the horoball of
height one below the height one. -/
theorem toSL_smul_t_lt_one {h : SpecialLinearGroup (Fin 2) GaussianInt} (hc : h 1 0 ≠ 0)
    {p : UpperHalfSpace} (hp : 1 < p.t) : (toSL h • p).t < 1 := by
  have hc' : toSL h 1 0 ≠ 0 := by
    rw [toSL_apply]
    exact fun h0 => hc (GaussianInt.toComplex_injective (by rw [h0, map_zero]))
  have h1 := smul_t_lt_of_lower_left_ne_zero (toSL h) hc' p hp
  have h2 : 1 ≤ normSq (toSL h 1 0) := one_le_normSq_of_ne_zero hc
  refine h1.trans_le ?_
  rw [div_le_one (by linarith)]
  exact h2

/-- A matrix of the Picard group that fixes the point at infinity preserves heights. -/
theorem toSL_smul_t_eq {h : SpecialLinearGroup (Fin 2) GaussianInt} (hc : h 1 0 = 0)
    (p : UpperHalfSpace) : (toSL h • p).t = p.t := by
  have hdet := entry_det h
  rw [hc, mul_zero, sub_zero] at hdet
  have h1 : normSq (toSL h 0 0) = 1 := by
    rw [toSL_apply, ← GaussianInt.intCast_real_norm, norm_eq_one_of_mul_eq_one hdet]
    simp
  rw [smul_t_of_lower_left_eq_zero (toSL h) (by rw [toSL_apply, hc, map_zero]) p, h1, one_mul]

/-- The first column of the `i`-th cusp representative modulo `2 + i`: upper entry. -/
def cuspA (i : Fin 6) : ZMod 5 := if i = 0 then 1 else ((i : ℕ) : ZMod 5) - 1

/-- The first column of the `i`-th cusp representative modulo `2 + i`: lower entry. -/
def cuspC (i : Fin 6) : ZMod 5 := if i = 0 then 0 else 1

/-- The upper left entry of the `i`-th cusp representative modulo `2 + i`. -/
theorem red5_cuspRep_zero_zero (i : Fin 6) : red5 (cuspRep i 0 0) = cuspA i := by
  unfold cuspRep cuspA
  split_ifs with h
  · simp
  · rw [entry_mul]
    simp [transl, invn]

/-- The lower left entry of the `i`-th cusp representative modulo `2 + i`. -/
theorem red5_cuspRep_one_zero (i : Fin 6) : red5 (cuspRep i 1 0) = cuspC i := by
  unfold cuspRep cuspC
  split_ifs with h
  · simp
  · rw [entry_mul]
    simp [transl, invn]

/-- The six first columns are pairwise non-proportional modulo `2 + i`. -/
theorem eq_of_cusp_mul_eq : ∀ (i j : Fin 6) (σ σ' : ZMod 5), σ * σ' = 1 →
    cuspC j * σ = cuspC i → cuspA j * σ = cuspA i → i = j := by
  decide

/-- Every nonzero vector modulo `2 + i` is proportional to one of the six first columns. -/
theorem exists_cusp_mul_eq : ∀ x y : ZMod 5, ∃ i : Fin 6, -cuspC i * x + cuspA i * y = 0 := by
  decide

/-- The translation matrices multiply by adding their entries. -/
theorem transl_add (m n : GaussianInt) : transl (m + n) = transl m * transl n := by
  refine SpecialLinearGroup.ext _ _ fun a b => ?_
  rw [entry_mul]
  fin_cases a <;> fin_cases b <;> simp [transl, add_comm]

/-- The translation matrix of an integer multiple is a power. -/
theorem transl_intCast_mul (n : ℤ) (m : GaussianInt) :
    transl ((n : GaussianInt) * m) = transl m ^ n := by
  have h0 : transl 0 = 1 := by
    refine SpecialLinearGroup.ext _ _ fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [transl]
  have hnat : ∀ k : ℕ, transl ((k : GaussianInt) * m) = transl m ^ k := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, transl_add, ih, pow_succ]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [Int.cast_natCast, zpow_natCast, hnat]
  · rw [zpow_neg, zpow_natCast, ← hnat, eq_inv_iff_mul_eq_one, ← transl_add]
    simp [h0]

/-- A matrix of the Picard group with first column `(1, 0)` and lower right entry `1` is a
translation matrix. -/
theorem eq_transl {s : SpecialLinearGroup (Fin 2) GaussianInt} (h00 : s 0 0 = 1)
    (h10 : s 1 0 = 0) (h11 : s 1 1 = 1) : s = transl (s 0 1) := by
  refine SpecialLinearGroup.ext _ _ fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [transl, h00, h10, h11]

/-- Precise invariance of the six horoballs: an element of the congruence group that maps a
point of the horoball of height one of the `i`-th cusp to a point of that of the `j`-th cusp has
`i = j` and is a product of powers of the meridian and the longitude of this cusp. -/
theorem eq_and_mem_closure_of_smul_eq {γ : SpecialLinearGroup (Fin 2) GaussianInt}
    (hγ : γ ∈ Gamma) {i j : Fin 6} {p q : UpperHalfSpace} (hp : 1 < p.t) (hq : 1 < q.t)
    (h : toSL γ • toSL (cuspRep i) • p = toSL (cuspRep j) • q) :
    i = j ∧ γ ∈ Subgroup.closure {cuspMeridian i, cuspLongitude i} := by
  set s := (cuspRep j)⁻¹ * γ * cuspRep i with hs
  have hsp : toSL s • p = q := by
    rw [hs, map_mul, map_mul, mul_smul, mul_smul, h, map_inv, inv_smul_smul]
  have hs10 : s 1 0 = 0 := by
    by_contra hne
    have h1 := toSL_smul_t_lt_one hne hp
    rw [hsp] at h1
    linarith
  have hmul : cuspRep j * s = γ * cuspRep i := by
    rw [hs]
    group
  obtain ⟨g00, g01, g10, g11⟩ := (mem_Gamma_iff γ).1 hγ
  have hdet := entry_det s
  rw [hs10, mul_zero, sub_zero] at hdet
  have e0 := congrArg (fun m : SpecialLinearGroup (Fin 2) GaussianInt => red5 (m 0 0)) hmul
  have e1 := congrArg (fun m : SpecialLinearGroup (Fin 2) GaussianInt => red5 (m 1 0)) hmul
  simp only [entry_mul, hs10, mul_zero, add_zero, map_add, map_mul, g00, g01, g10, g11,
    one_mul, zero_mul, zero_add, red5_cuspRep_zero_zero, red5_cuspRep_one_zero] at e0 e1
  have hσ : red5 (s 0 0) * red5 (s 1 1) = 1 := by rw [← map_mul, hdet, map_one]
  have hij : i = j := eq_of_cusp_mul_eq i j _ _ hσ e1 e0
  subst hij
  refine ⟨rfl, ?_⟩
  have hsΓ : s ∈ Gamma := by
    have h1 := Gamma_normal.conj_mem γ hγ (cuspRep i)⁻¹
    rwa [inv_inv] at h1
  obtain ⟨s00, s01, -, s11⟩ := (mem_Gamma_iff s).1 hsΓ
  have ha : s 0 0 = 1 := eq_one_of_norm_eq_one_of_red5 (norm_eq_one_of_mul_eq_one hdet) s00
  have hd : s 1 1 = 1 := by linear_combination hdet - s 1 1 * ha
  obtain ⟨w, hw⟩ := exists_eq_mul_of_red5_eq_zero s01
  have hw' : s 0 1 = (w.re : GaussianInt) * ⟨2, 1⟩ + (w.im : GaussianInt) * ⟨-1, 2⟩ := by
    rw [hw]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hst : s = transl ⟨2, 1⟩ ^ w.re * transl ⟨-1, 2⟩ ^ w.im := by
    rw [← transl_intCast_mul, ← transl_intCast_mul, ← transl_add, ← hw']
    exact eq_transl ha hs10 hd
  have hγ' : γ = cuspMeridian i ^ w.re * cuspLongitude i ^ w.im := by
    have h1 : γ = cuspRep i * s * (cuspRep i)⁻¹ := by
      rw [hs]
      group
    rw [h1, hst, cuspMeridian, cuspLongitude, conj_zpow, conj_zpow]
    group
  rw [hγ']
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)

/-- Every nonzero residue modulo `2 + i` is the residue of a unit of the Gaussian integers. -/
theorem exists_unit_red5_eq {x : ZMod 5} (hx : x ≠ 0) :
    ∃ ε ε' : GaussianInt, ε * ε' = 1 ∧ red5 ε = x := by
  have h : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    revert x
    decide
  rcases h with h | h | h | h
  · exact ⟨1, 1, one_mul 1, by rw [h, map_one]⟩
  · exact ⟨⟨0, -1⟩, ⟨0, 1⟩, by decide, by rw [h, red5_apply]; decide⟩
  · exact ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by rw [h, red5_apply]; decide⟩
  · exact ⟨-1, -1, by simp, by rw [h, map_neg, map_one]; decide⟩

/-- A matrix of the Picard group whose lower left entry is divisible by `2 + i` becomes upper
triangular after multiplication by an element of the congruence subgroup. -/
theorem exists_mem_Gamma_mul_lower_left_eq_zero {k : SpecialLinearGroup (Fin 2) GaussianInt}
    (hk : red5 (k 1 0) = 0) : ∃ γ ∈ Gamma, (γ * k) 1 0 = 0 := by
  have hσ : red5 (k 0 0) * red5 (k 1 1) = 1 := by
    have h1 := congrArg red5 (entry_det k)
    rwa [map_sub, map_mul, map_mul, hk, mul_zero, sub_zero, map_one] at h1
  have hne : red5 (k 0 0) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hσ
    exact absurd hσ (by decide)
  obtain ⟨ε, ε', hε, hεr⟩ := exists_unit_red5_eq hne
  have hε' : red5 ε' = red5 (k 1 1) := by
    have h1 : red5 (k 0 0) * red5 ε' = 1 := by rw [← hεr, ← map_mul, hε, map_one]
    calc red5 ε' = red5 ε' * (red5 (k 0 0) * red5 (k 1 1)) := by rw [hσ, mul_one]
      _ = red5 (k 0 0) * red5 ε' * red5 (k 1 1) := by ring
      _ = red5 (k 1 1) := by rw [h1, one_mul]
  set s : SpecialLinearGroup (Fin 2) GaussianInt :=
    ⟨!![ε, k 0 1; 0, ε'], by simp [Matrix.det_fin_two, hε]⟩ with hs
  refine ⟨s * k⁻¹, ?_, ?_⟩
  · refine MonoidHom.mem_ker.2 ?_
    rw [map_mul, map_inv, mul_inv_eq_one]
    refine SpecialLinearGroup.ext _ _ fun a b => ?_
    fin_cases a <;> fin_cases b
    · exact hεr
    · rfl
    · exact hk.symm
    · exact hε'
  · rw [inv_mul_cancel_right]
    simp [hs]

/-- Every matrix of the Picard group becomes upper triangular after multiplication on the left
by an element of the congruence subgroup and by the inverse of one of the six cusp
representatives. -/
theorem exists_mem_Gamma_cuspRep_inv_mul (h : SpecialLinearGroup (Fin 2) GaussianInt) :
    ∃ γ ∈ Gamma, ∃ i : Fin 6, ((cuspRep i)⁻¹ * γ * h) 1 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_cusp_mul_eq (red5 (h 0 0)) (red5 (h 1 0))
  set k := (cuspRep i)⁻¹ * h with hk
  have hk10 : red5 (k 1 0) = 0 := by
    rw [hk, entry_mul, (entry_inv_one _).1, (entry_inv_one _).2, map_add, map_mul, map_mul,
      map_neg, red5_cuspRep_one_zero, red5_cuspRep_zero_zero]
    exact hi
  obtain ⟨γ', hγ', h0⟩ := exists_mem_Gamma_mul_lower_left_eq_zero hk10
  refine ⟨cuspRep i * γ' * (cuspRep i)⁻¹, Gamma_normal.conj_mem _ hγ' _, i, ?_⟩
  have h1 : (cuspRep i)⁻¹ * (cuspRep i * γ' * (cuspRep i)⁻¹) * h = γ' * k := by
    rw [hk]
    group
  rw [h1]
  exact h0

/-- The part of the Picard set below the height one is compact. -/
theorem isCompact_fundSet_inter : IsCompact (fundSet ∩ {p : UpperHalfSpace | p.t ≤ 1}) := by
  set C : Set (ℂ × ℝ) := {q | |q.1.re| ≤ 1 / 2 ∧ |q.1.im| ≤ 1 / 2 ∧
    1 ≤ normSq q.1 + q.2 ^ 2 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1} with hC
  have hpre : fundSet ∩ {p : UpperHalfSpace | p.t ≤ 1} = coords ⁻¹' C := by
    ext p
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, p.t_pos.le, h4⟩
    · rintro ⟨h1, h2, h3, -, h4⟩
      exact ⟨⟨h1, h2, h3⟩, h4⟩
  rw [hpre]
  have hCr : C ⊆ Set.range coords := by
    rw [range_coords]
    rintro q ⟨h1, h2, h3, h4, h5⟩
    have h6 : normSq q.1 ≤ 1 / 2 := by
      rw [normSq_apply]
      nlinarith [abs_le.1 h1, abs_le.1 h2]
    by_contra hn
    have h0 : q.2 = 0 := le_antisymm (not_lt.1 hn) h4
    rw [h0] at h3
    norm_num at h3
    linarith
  refine (isOpenEmbedding_coords.isInducing.isCompact_preimage_iff hCr).2 ?_
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hC' : C = {q : ℂ × ℝ | |q.1.re| ≤ 1 / 2} ∩ ({q | |q.1.im| ≤ 1 / 2} ∩
        ({q | 1 ≤ normSq q.1 + q.2 ^ 2} ∩ ({q | 0 ≤ q.2} ∩ {q | q.2 ≤ 1}))) := rfl
    rw [hC']
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact isClosed_le (continuous_abs.comp (continuous_re.comp continuous_fst)) continuous_const
    · exact isClosed_le (continuous_abs.comp (continuous_im.comp continuous_fst)) continuous_const
    · exact isClosed_le continuous_const
        ((continuous_normSq.comp continuous_fst).add (continuous_snd.pow 2))
    · exact isClosed_le continuous_const continuous_snd
    · exact isClosed_le continuous_snd continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset ?_
    rintro q ⟨h1, h2, -, h4, h5⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_
    · exact (Complex.norm_le_abs_re_add_abs_im q.1).trans (by linarith)
    · rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, h5⟩

/-- The complement of the six cusps is compact: there is a compact set such that every
point of the upper half-space is moved by an element of the congruence subgroup into it or into
the horoball of height one of one of the six cusps. -/
theorem exists_isCompact_forall_exists_mem_Gamma :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧ ∀ p : UpperHalfSpace, ∃ γ ∈ Gamma,
      toSL γ • p ∈ K ∨ ∃ (i : Fin 6) (q : UpperHalfSpace), 1 < q.t ∧
        toSL γ • p = toSL (cuspRep i) • q := by
  have := Gamma_finite_quotient
  refine ⟨⋃ q : SpecialLinearGroup (Fin 2) GaussianInt ⧸ Gamma,
    (fun p : UpperHalfSpace => toSL (Quotient.out q) • p) '' (fundSet ∩ {p | p.t ≤ 1}), ?_, ?_⟩
  · exact isCompact_iUnion fun q => isCompact_fundSet_inter.image (continuous_const_smul _)
  · intro p
    obtain ⟨γ₁, hγ₁, hmem⟩ := exists_mem_Gamma_smul_mem_coverSet p
    obtain ⟨q, p', hp', hpp'⟩ := Set.mem_iUnion.1 hmem
    by_cases ht : p'.t ≤ 1
    · exact ⟨γ₁, hγ₁, Or.inl (Set.mem_iUnion.2 ⟨q, p', ⟨hp', ht⟩, hpp'⟩)⟩
    · obtain ⟨γ₂, hγ₂, i, h0⟩ := exists_mem_Gamma_cuspRep_inv_mul (Quotient.out q)
      refine ⟨γ₂ * γ₁, Gamma.mul_mem hγ₂ hγ₁, Or.inr ⟨i,
        toSL ((cuspRep i)⁻¹ * γ₂ * Quotient.out q) • p', ?_, ?_⟩⟩
      · rw [toSL_smul_t_eq h0]
        exact not_le.1 ht
      · have hpp'' : toSL (Quotient.out q) • p' = toSL γ₁ • p := hpp'
        rw [map_mul, mul_smul, ← hpp'', ← mul_smul, ← mul_smul, ← map_mul, ← map_mul]
        congr 2
        group

end Hyperbolic.Picard

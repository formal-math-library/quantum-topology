/-
The fixed points of the cusp stabilisers of a discrete parabolic representation.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Hyperbolic.PleatingLocus
import Canon.Lemmas.FareySet.ShearDevelopment
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# The cusp map of a parabolic representation

A parabolic element of `PSL(2, ℂ)` has exactly one matrix `!![1 - a b, a²; -b², 1 + a b]`, and
`(a, b)`, determined up to a sign, is a homogeneous vector of its fixed point.  For an injective
homomorphism `r` from `G` to a discrete group and a `G`-set of cusps with cyclic stabilisers of
parabolic image, no non-trivial element fixing two cusps, this gives a normalised equivariant
vector `W c` for every cusp: the inequality of Shimizu and Leutbecher says that two different
vectors have a determinant of absolute value at least `1`, and discreteness that only finitely
many are bounded.  The points of the vectors are the only equivariant map of the cusps to
`ℂ ∪ {∞}`.

## Main result

* `Hyperbolic.exists_cuspVector`: the normalised vectors and the cusp map.
-/

open Matrix Metric
open FareySet.Developing (hdet)
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The image of a vector under a matrix of `SL(2, ℂ)`. -/
def vecAct (A : SL(2, ℂ)) (W : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * W.1 + A 0 1 * W.2, A 1 0 * W.1 + A 1 1 * W.2)

/-- The parabolic matrix of a vector `(a, b)`: the identity plus the product of `(a, b)` with the
linear form `hdet (a, b)`. -/
def parabolicOf (W : ℂ × ℂ) : SL(2, ℂ) :=
  ⟨!![1 - W.1 * W.2, W.1 ^ 2; -W.2 ^ 2, 1 + W.1 * W.2], by rw [det_fin_two_of]; ring⟩

/-- The four entries of the parabolic matrix of a vector. -/
theorem parabolicOf_apply (W : ℂ × ℂ) :
    parabolicOf W 0 0 = 1 - W.1 * W.2 ∧ parabolicOf W 0 1 = W.1 ^ 2 ∧
      parabolicOf W 1 0 = -W.2 ^ 2 ∧ parabolicOf W 1 1 = 1 + W.1 * W.2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Conjugation moves the parabolic matrix of a vector to that of the image vector. -/
theorem conj_parabolicOf (A : SL(2, ℂ)) (W : ℂ × ℂ) :
    A * parabolicOf W * A⁻¹ = parabolicOf (vecAct A W) := by
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parabolicOf, vecAct, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (first | ring1 | linear_combination hdet)

/-- The parabolic matrices of proportional vectors commute. -/
theorem parabolicOf_comm (W : ℂ × ℂ) (t : ℂ) :
    parabolicOf W * parabolicOf (t • W) = parabolicOf (t • W) * parabolicOf W := by
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parabolicOf, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The parabolic matrix determines its vector up to a sign, also in `PSL(2, ℂ)`. -/
theorem eq_or_eq_neg_of_parabolicOf_eq {W W' : ℂ × ℂ}
    (h : (parabolicOf W : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = parabolicOf W') :
    W' = W ∨ W' = -W := by
  obtain ⟨p00, p01, p10, p11⟩ := parabolicOf_apply W
  obtain ⟨q00, q01, q10, q11⟩ := parabolicOf_apply W'
  rcases (Pleated.coe_eq_coe_iff _ _).1 h with e | e
  · have h1 : W'.1 ^ 2 = W.1 ^ 2 := by rw [← q01, ← p01, e]
    have h2 : W'.2 ^ 2 = W.2 ^ 2 := by rw [← neg_inj, ← q10, ← p10, e]
    have h3 : W'.1 * W'.2 = W.1 * W.2 := by
      have : parabolicOf W' 1 1 = parabolicOf W 1 1 := by rw [e]
      rw [q11, p11] at this
      linear_combination this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with a | a
    · rcases eq_or_ne W.1 0 with z | z
      · rw [z] at a
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with b | b
        · exact Or.inl (Prod.ext (a.trans z.symm) b)
        · exact Or.inr (Prod.ext (by simp [a, z]) b)
      · rw [a] at h3
        exact Or.inl (Prod.ext a (mul_left_cancel₀ z h3))
    · rcases eq_or_ne W.1 0 with z | z
      · rw [z, neg_zero] at a
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with b | b
        · exact Or.inl (Prod.ext (a.trans z.symm) b)
        · exact Or.inr (Prod.ext (by simp [a, z]) b)
      · rw [a] at h3
        exact Or.inr (Prod.ext a (mul_left_cancel₀ z (by simp; linear_combination -h3)))
  · have e00 : parabolicOf W' 0 0 = -parabolicOf W 0 0 := by rw [e]; simp
    have e11 : parabolicOf W' 1 1 = -parabolicOf W 1 1 := by rw [e]; simp
    rw [q00, p00] at e00
    rw [q11, p11] at e11
    exfalso
    have : (4 : ℂ) = 0 := by linear_combination e00 + e11
    norm_num at this

/-- Every parabolic element of `PSL(2, ℂ)` is that of a non-zero vector. -/
theorem exists_parabolicOf {M : SL(2, ℂ)}
    (h : (Matrix.SpecialLinearGroup.toGL M).IsParabolic) :
    ∃ W : ℂ × ℂ, W ≠ 0 ∧
      (parabolicOf W : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M := by
  obtain ⟨hns, hdisc⟩ := h
  rw [discr_fin_two, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, M.det_coe, trace_fin_two] at hdisc
  have key : ∀ N : SL(2, ℂ), N 0 0 + N 1 1 = 2 → ∃ W : ℂ × ℂ, parabolicOf W = N := by
    intro N htr
    have hN := N.det_coe
    rw [det_fin_two] at hN
    rcases eq_or_ne (N 0 1) 0 with hq | hq
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(N 1 0)) (show 0 < 2 by norm_num)
      rw [hq, zero_mul, sub_zero] at hN
      have hsq : (N 0 0 - 1) ^ 2 = 0 := by linear_combination N 0 0 * htr - hN
      have h00 : N 0 0 = 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
      refine ⟨(0, b), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [parabolicOf]
      · exact h00.symm
      · exact hq.symm
      · linear_combination -hb
      · linear_combination h00 - htr
    · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (N 0 1) (show 0 < 2 by norm_num)
      have ha0 : a ≠ 0 := by rintro rfl; exact hq (by rw [← ha]; simp)
      refine ⟨(a, (1 - N 0 0) / a), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [parabolicOf]
      · field_simp; ring
      · exact ha
      · field_simp
        linear_combination hN - (N 1 0) * ha - N 0 0 * htr
      · field_simp
        linear_combination -htr
  have htr : M 0 0 + M 1 1 = 2 ∨ M 0 0 + M 1 1 = -2 :=
    sq_eq_sq_iff_eq_or_eq_neg.1 (by linear_combination hdisc)
  obtain ⟨W, hW⟩ : ∃ W : ℂ × ℂ,
      (parabolicOf W : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = M := by
    rcases htr with e | e
    · obtain ⟨W, hW⟩ := key M e
      exact ⟨W, by rw [hW]⟩
    · obtain ⟨W, hW⟩ := key (-M) (by simp; linear_combination -e)
      exact ⟨W, by rw [hW]; exact ((Pleated.coe_eq_coe_iff _ _).2 (Or.inr (neg_neg M).symm))⟩
  refine ⟨W, ?_, hW⟩
  rintro rfl
  refine hns ?_
  have h1 : parabolicOf 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [parabolicOf]
  rcases (Pleated.coe_eq_coe_iff _ _).1 hW with e | e <;> rw [e, h1]
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The point of `ℂ ∪ {∞}` with a given homogeneous vector. -/
private def pointOf (W : ℂ × ℂ) : OnePoint ℂ :=
  if W.2 = 0 then (OnePoint.infty : OnePoint ℂ) else ((W.1 / W.2 : ℂ) : OnePoint ℂ)

/-- The coordinates of the point of a vector are a multiple of the vector. -/
private theorem exists_homogeneousCoord_pointOf {W : ℂ × ℂ} (hW : W ≠ 0) :
    ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (pointOf W) = l • W := by
  rcases eq_or_ne W.2 0 with h | h
  · have h1 : W.1 ≠ 0 := fun h1 => hW (Prod.ext h1 h)
    exact ⟨W.1⁻¹, inv_ne_zero h1, by simp [pointOf, h, homogeneousCoord, Prod.ext_iff, h1]⟩
  · exact ⟨W.2⁻¹, inv_ne_zero h,
      by simp [pointOf, h, homogeneousCoord, Prod.ext_iff, div_eq_inv_mul]⟩

/-- A point whose coordinates have determinant `0` with a non-zero vector is its point. -/
private theorem eq_pointOf {W : ℂ × ℂ} (hW : W ≠ 0) {x : OnePoint ℂ}
    (h : hdet W (homogeneousCoord x) = 0) : x = pointOf W := by
  obtain ⟨l, hl, hx⟩ := exists_homogeneousCoord_pointOf hW
  refine (idealBracket_eq_zero_iff.1 ?_).symm
  rw [idealBracket, hx]
  simp only [hdet] at h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination l * h

/-- A matrix carries the point of a vector to the point of the image vector. -/
private theorem smul_pointOf (A : SL(2, ℂ)) {W W' : ℂ × ℂ} (hW : W ≠ 0) (hW' : W' ≠ 0)
    (h : hdet W' (vecAct A W) = 0) :
    Matrix.SpecialLinearGroup.toGL A • pointOf W = pointOf W' := by
  obtain ⟨l, hl, hx⟩ := exists_homogeneousCoord_pointOf hW
  obtain ⟨m, hm, e1, e2⟩ := exists_homogeneousCoord_smul A (pointOf W)
  rw [hx] at e1 e2
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
  refine eq_pointOf hW' ((mul_eq_zero.1 (?_ : m * hdet W'
    (homogeneousCoord (Matrix.SpecialLinearGroup.toGL A • pointOf W)) = 0)).resolve_left hm)
  simp only [hdet, vecAct] at h ⊢
  linear_combination l * h - W'.1 * e2 + W'.2 * e1

/-- The only fixed point of the parabolic matrix of a non-zero vector is its point. -/
private theorem eq_pointOf_of_fixed {W : ℂ × ℂ} (hW : W ≠ 0) {x : OnePoint ℂ}
    (h : Matrix.SpecialLinearGroup.toGL (parabolicOf W) • x = x) : x = pointOf W := by
  refine eq_pointOf hW ?_
  by_contra hne
  obtain ⟨l, hl, e1, e2⟩ := exists_homogeneousCoord_smul (parabolicOf W) x
  rw [h] at e1 e2
  simp only [(parabolicOf_apply W).1, (parabolicOf_apply W).2.1, (parabolicOf_apply W).2.2.1,
    (parabolicOf_apply W).2.2.2] at e1 e2
  simp only [hdet] at hne
  have hl1 : l = 1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (l - 1) *
      (W.1 * (homogeneousCoord x).2 - W.2 * (homogeneousCoord x).1) = 0)).resolve_right hne)
    linear_combination W.2 * e1 - W.1 * e2
  subst hl1
  refine hW (Prod.ext ?_ ?_)
  · exact (mul_eq_zero.1 (show W.1 * (W.1 * (homogeneousCoord x).2 -
      W.2 * (homogeneousCoord x).1) = 0 by linear_combination e1)).resolve_right hne
  · exact (mul_eq_zero.1 (show W.2 * (W.1 * (homogeneousCoord x).2 -
      W.2 * (homogeneousCoord x).1) = 0 by linear_combination e2)).resolve_right hne

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **Shimizu's inequality for two parabolic elements.**  Two parabolic matrices in a discrete
group have proportional vectors or vectors with a determinant of absolute value at least `1`. -/
theorem hdet_eq_zero_or_one_le_norm
    (hpd : ∀ (c : UpperHalfSpace) (s : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c s ∩ closedBall c s).Nonempty}.Finite)
    {W W' : ℂ × ℂ} (hW : W ≠ 0) (h : moebius (parabolicOf W) ∈ Γ)
    (h' : moebius (parabolicOf W') ∈ Γ) : hdet W W' = 0 ∨ 1 ≤ ‖hdet W W'‖ := by
  obtain ⟨A, hA⟩ : ∃ A : SL(2, ℂ), vecAct A (1, 0) = W := by
    rcases eq_or_ne W.1 0 with ha | ha
    · have hb : W.2 ≠ 0 := fun hb => hW (Prod.ext ha hb)
      exact ⟨⟨!![0, -W.2⁻¹; W.2, 0], by rw [det_fin_two_of]; field_simp; ring⟩,
        Prod.ext (by simp [vecAct, ha]) (by simp [vecAct])⟩
    · exact ⟨⟨!![W.1, 0; W.2, W.1⁻¹], by rw [det_fin_two_of]; field_simp; ring⟩,
        Prod.ext (by simp [vecAct]) (by simp [vecAct])⟩
  set e := moebius A
  have hpd' : ∀ (c : UpperHalfSpace) (s : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ.comap (MulAut.conj e).toMonoidHom ∧
        (g '' closedBall c s ∩ closedBall c s).Nonempty}.Finite := by
    intro c s
    refine ((hpd (e c) s).preimage (f := fun g => MulAut.conj e g)
      (MulAut.conj e).injective.injOn).subset ?_
    rintro g ⟨hg, y, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨hg, e (g x), ⟨e x, ?_, ?_⟩, ?_⟩
    · rw [mem_closedBall, e.dist_eq]; exact hx
    · simp [MulAut.conj_apply]
    · rw [mem_closedBall, e.dist_eq]; exact hy
  have hT : translation (1 : ℂ) ∈ Γ.comap (MulAut.conj e).toMonoidHom := by
    have hT1 : translationMatrix 1 = parabolicOf (1, 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix, parabolicOf]
    rw [← moebius_translationMatrix, hT1, Subgroup.mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, e, ← map_inv, ← map_mul,
      conj_parabolicOf, hA]
    exact h
  have hM : moebius (A⁻¹ * parabolicOf W' * A) ∈ Γ.comap (MulAut.conj e).toMonoidHom := by
    rw [Subgroup.mem_comap]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, e, ← map_inv, ← map_mul]
    rw [show A * (A⁻¹ * parabolicOf W' * A) * A⁻¹ = parabolicOf W' by group]
    exact h'
  have hb : (vecAct A⁻¹ W').2 = hdet W W' := by
    rw [← hA]
    simp [vecAct, hdet, Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    ring
  have h10 : (A⁻¹ * parabolicOf W' * A) 1 0 = -hdet W W' ^ 2 := by
    have hc := conj_parabolicOf A⁻¹ W'
    rw [inv_inv] at hc
    rw [hc, (parabolicOf_apply _).2.2.1, hb]
  rcases lower_left_eq_zero_or_one_le_norm_mul hpd' one_ne_zero hT hM with h0 | h1
  · rw [h10, neg_eq_zero] at h0
    exact Or.inl ((pow_eq_zero_iff two_ne_zero).1 h0)
  · rw [h10, mul_one, norm_neg, norm_pow] at h1
    exact Or.inr ((one_le_sq_iff₀ (norm_nonneg _)).1 h1)

variable {G C : Type*} [Group G] [MulAction G C]

/-- **The cusp map.**  Normalised vectors of the parabolic fixed points of the cusps: equivariant
up to sign, apart by at least `1`, only finitely many bounded, and their points the only
equivariant map of the cusps to `ℂ ∪ {∞}`. -/
theorem exists_cuspVector
    (hpd : ∀ (c : UpperHalfSpace) (s : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c s ∩ closedBall c s).Nonempty}.Finite)
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hr : ∀ g, pslIsometry (r g) ∈ Γ)
    (hinj : Function.Injective r)
    (hone : ∀ (g : G) (c c' : C), c ≠ c' → g • c = c → g • c' = c' → g = 1)
    (hcusp : ∀ c : C, ∃ g : G, MulAction.stabilizer G c = Subgroup.zpowers g ∧
      ∀ M : SL(2, ℂ), (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
        (Matrix.SpecialLinearGroup.toGL M).IsParabolic) :
    ∃ (W : C → ℂ × ℂ) (z : C → OnePoint ℂ),
      (∀ c, W c ≠ 0) ∧
      (∀ g, ∃ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g ∧
        ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c)) ∧
      (∀ u v, u ≠ v → 1 ≤ ‖hdet (W u) (W v)‖) ∧
      (∀ R : ℝ, {c | ‖(W c).1‖ ≤ R ∧ ‖(W c).2‖ ≤ R}.Finite) ∧
      (∀ c, ∃ l : ℂ, l ≠ 0 ∧ homogeneousCoord (z c) = l • W c) ∧
      Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (r g) (z c)) ∧
      ∀ z' : C → OnePoint ℂ, (∀ g c, z' (g • c) = pslBoundary (r g) (z' c)) → z' = z := by
  classical
  choose γ₀ hγ₀ hpar using hcusp
  let rep : C → C := fun c => (Quotient.mk (MulAction.orbitRel G C) c).out
  have hrep : ∀ c, ∃ h : G, h • rep c = c := fun c => by
    obtain ⟨h, hh⟩ := Quotient.mk_out (s := MulAction.orbitRel G C) c
    exact ⟨h⁻¹, inv_smul_eq_iff.2 hh.symm⟩
  choose h hh using hrep
  -- generators of the stabilisers, chosen equivariantly
  let γ : C → G := fun c => h c * γ₀ (rep c) * (h c)⁻¹
  have hγ : ∀ g c, γ (g • c) = g * γ c * g⁻¹ := by
    intro g c
    have hq : rep (g • c) = rep c :=
      congrArg Quotient.out (Quotient.sound (⟨g, rfl⟩ : g • c ∈ MulAction.orbit G c))
    have hst : (g * h c)⁻¹ * h (g • c) ∈ MulAction.stabilizer G (rep c) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hh, ← hq, hh]
    rw [hγ₀] at hst
    obtain ⟨n, hn⟩ := hst
    simp only at hn
    simp only [γ, hq, show h (g • c) = g * h c * γ₀ (rep c) ^ n by rw [hn]; group]
    group
  have hγc : ∀ c, γ c • c = c := fun c => by
    have hmem : γ₀ (rep c) • rep c = rep c :=
      MulAction.mem_stabilizer_iff.1 ((hγ₀ (rep c)).symm ▸ Subgroup.mem_zpowers _)
    calc γ c • c = γ c • (h c • rep c) := by rw [hh]
      _ = c := by simp only [γ, mul_smul, hmem, hh,
            inv_smul_eq_iff.2 (hh c).symm]
  have hW : ∀ c, ∃ W : ℂ × ℂ, W ≠ 0 ∧
      (parabolicOf W : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r (γ c) := by
    intro c
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (r (γ₀ (rep c)))
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r (h c))
    obtain ⟨W, hW0, hW⟩ := exists_parabolicOf (hpar (rep c) M hM)
    refine ⟨vecAct A W, fun h0 => hW0 ?_, ?_⟩
    · have hd := A.det_coe
      rw [det_fin_two] at hd
      simp only [vecAct, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
      exact Prod.ext (by simp; linear_combination A 1 1 * h0.1 - A 0 1 * h0.2 - W.1 * hd)
        (by simp; linear_combination A 0 0 * h0.2 - A 1 0 * h0.1 - W.2 * hd)
    · simp only [γ, map_mul, map_inv, ← hA, ← hM, ← hW, ← conj_parabolicOf,
        QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  choose W hW0 hWγ using hW
  clear_value γ
  have hγ1 : ∀ c, γ c ≠ 1 := by
    intro c hc
    have h0 : parabolicOf 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [parabolicOf]
    have h1 := hWγ c
    rw [hc, map_one, ← QuotientGroup.mk_one, ← h0] at h1
    rcases eq_or_eq_neg_of_parabolicOf_eq h1 with e | e
    · exact hW0 c e.symm
    · exact hW0 c (neg_eq_zero.1 e.symm)
  have hmemΓ : ∀ c, moebius (parabolicOf (W c)) ∈ Γ := fun c => by
    have := hr (γ c)
    rwa [← hWγ c] at this
  have hA : ∀ (g : G) (A : SL(2, ℂ)), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g →
      ∀ c, W (g • c) = vecAct A (W c) ∨ W (g • c) = -vecAct A (W c) := by
    intro g A hA c
    refine eq_or_eq_neg_of_parabolicOf_eq ?_
    rw [← conj_parabolicOf, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hWγ, hWγ, hA, hγ, map_mul, map_mul, map_inv]
  have hdet_ne : ∀ u v, u ≠ v → hdet (W u) (W v) ≠ 0 := by
    intro u v huv h0
    obtain ⟨t, ht⟩ : ∃ t : ℂ, W v = t • W u := by
      simp only [hdet] at h0
      rcases eq_or_ne (W u).1 0 with ha | ha
      · have hb : (W u).2 ≠ 0 := fun hb => hW0 u (Prod.ext ha hb)
        refine ⟨(W v).2 / (W u).2, Prod.ext ?_ (by simp [hb])⟩
        rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
        simp [ha, h0.resolve_left hb]
      · refine ⟨(W v).1 / (W u).1, Prod.ext (by simp [ha]) ?_⟩
        simp
        field_simp
        linear_combination h0
    have hcomm : r (γ u * γ v) = r (γ v * γ u) := by
      rw [map_mul, map_mul, ← hWγ, ← hWγ, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ht,
        parabolicOf_comm]
    have e := hinj hcomm
    have hfix : γ v • γ u • v = γ u • v := by rw [← mul_smul, ← e, mul_smul, hγc]
    have hfix' : γ u • v = v := by
      by_contra hne
      exact hγ1 v (hone _ _ _ (Ne.symm hne) (hγc v) hfix)
    exact hγ1 u (hone _ _ _ huv (hγc u) hfix')
  have hz : ∀ g c, pointOf (W (g • c)) = pslBoundary (r g) (pointOf (W c)) := by
    intro g c
    obtain ⟨A, hA'⟩ := QuotientGroup.mk_surjective (r g)
    rw [← hA']
    refine (smul_pointOf A (hW0 c) (hW0 _) ?_).symm
    rcases hA g A hA' c with e | e <;> rw [e] <;> simp [hdet] <;> ring
  refine ⟨W, fun c => pointOf (W c), hW0, fun g => ?_, fun u v huv => ?_, fun R => ?_,
    fun c => exists_homogeneousCoord_pointOf (hW0 c), fun u v e => ?_, hz, fun z' hz' => ?_⟩
  · obtain ⟨A, hA'⟩ := QuotientGroup.mk_surjective (r g)
    exact ⟨A, hA', hA g A hA'⟩
  · exact (hdet_eq_zero_or_one_le_norm hpd (hW0 u) (hmemΓ u) (hmemΓ v)).resolve_left
      (hdet_ne u v huv)
  · set K : ℝ := 2 * (1 + |R| * |R|) ^ 2
    have hK : 0 ≤ K := by positivity
    have hfin := hpd basePoint K
    refine Set.Finite.of_finite_image (f := fun c => pslIsometry (r (γ c))) (hfin.subset ?_) ?_
    · rintro _ ⟨c, ⟨h1, h2⟩, rfl⟩
      refine ⟨hr _, _, ⟨basePoint, mem_closedBall_self hK, rfl⟩, ?_⟩
      simp only [mem_closedBall]
      rw [dist_comm, ← hWγ c]
      refine le_trans (dist_basePoint_smul_le (parabolicOf (W c))) ?_
      have b1 : ‖(W c).1‖ ≤ |R| := h1.trans (le_abs_self R)
      have b2 : ‖(W c).2‖ ≤ |R| := h2.trans (le_abs_self R)
      have hs : ∀ x : ℂ, ‖x‖ ≤ 1 + |R| * |R| → Complex.normSq x ≤ (1 + |R| * |R|) ^ 2 :=
        fun x hx => by rw [Complex.normSq_eq_norm_sq]; gcongr
      obtain ⟨p00, p01, p10, p11⟩ := parabolicOf_apply (W c)
      rw [p00, p01, p10, p11]
      have q1 := hs (1 - (W c).1 * (W c).2) ((norm_sub_le _ _).trans
        (by rw [norm_one, norm_mul]; gcongr))
      have q2 := hs ((W c).1 ^ 2) (by
        rw [norm_pow, sq]
        exact le_add_of_nonneg_of_le zero_le_one
          (mul_le_mul b1 b1 (norm_nonneg _) (abs_nonneg R)))
      have q3 := hs (-(W c).2 ^ 2) (by
        rw [norm_neg, norm_pow, sq]
        exact le_add_of_nonneg_of_le zero_le_one
          (mul_le_mul b2 b2 (norm_nonneg _) (abs_nonneg R)))
      have q4 := hs (1 + (W c).1 * (W c).2) ((norm_add_le _ _).trans
        (by rw [norm_one, norm_mul]; gcongr))
      linarith
    · intro u _ v _ huv
      have e : γ u = γ v := hinj (pslIsometry_injective_of_moebius huv)
      by_contra hne
      exact hγ1 u (hone _ _ _ hne (hγc u) (by rw [e]; exact hγc v))
  · by_contra hne
    refine hdet_ne u v hne ?_
    obtain ⟨l, hl, hu⟩ := exists_homogeneousCoord_pointOf (hW0 u)
    obtain ⟨m, hm, hv⟩ := exists_homogeneousCoord_pointOf (hW0 v)
    simp only at e
    rw [← e, hu] at hv
    simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv
    refine (mul_eq_zero.1 (?_ : (l * m) * hdet (W u) (W v) = 0)).resolve_left (mul_ne_zero hl hm)
    simp only [hdet]
    linear_combination m * (W v).2 * hv.1 - m * (W v).1 * hv.2
  · funext c
    refine eq_pointOf_of_fixed (hW0 c) ?_
    have h1 := hz' (γ c) c
    rw [hγc, ← hWγ c] at h1
    exact h1.symm

end Hyperbolic

/-
Orientation reversing elements of `PGL(2, ℝ)` and the cyclic order of the projective line.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.Anosov.CircleOrder

/-!
# Orientation in `PGL(2, ℝ)`

The sign of the determinant is a homomorphism of `PGL(2, ℝ)` with kernel the image of `PSL(2, ℝ)`,
and a matrix of negative determinant reverses the cyclic order of the projective line.  So a map
between two sets of lines that preserves, or reverses, the cyclic order does not carry such a
matrix to one of determinant one.

## Main statements

* `GarsideBaxter.HigherTeichmuller.mem_range_pslToPGL_iff`
* `GarsideBaxter.HigherTeichmuller.false_of_reversing`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

/-- The sign of the determinant of an invertible matrix, a homomorphism. -/
def glDetSign : GL (Fin 2) ℝ →* ℤˣ where
  toFun A := if 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det then 1 else -1
  map_one' := by simp
  map_mul' A B := by
    have hA : (A : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := A.det_ne_zero
    have hB : (B : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := B.det_ne_zero
    rw [Units.val_mul, Matrix.det_mul]
    rcases lt_or_gt_of_ne hA with ha | ha <;> rcases lt_or_gt_of_ne hB with hb | hb
    · rw [if_pos (mul_pos_of_neg_of_neg ha hb), if_neg ha.asymm, if_neg hb.asymm]
      simp
    · rw [if_neg (mul_neg_of_neg_of_pos ha hb).asymm, if_neg ha.asymm, if_pos hb, mul_one]
    · rw [if_neg (mul_neg_of_pos_of_neg ha hb).asymm, if_pos ha, if_neg hb.asymm, one_mul]
    · rw [if_pos (mul_pos ha hb), if_pos ha, if_pos hb, one_mul]

/-- The sign of the determinant on `PGL(2, ℝ)`. -/
def pglDetSign : RealPGL 2 →* ℤˣ :=
  QuotientGroup.lift _ glDetSign fun A hA => by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hA
    obtain ⟨r, rfl⟩ := hA
    rw [MonoidHom.mem_ker]
    refine if_pos ?_
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal]
    simp [sq_pos_iff]

/-- The sign on a class is that of the determinant of any lift. -/
theorem pglDetSign_mk (A : GL (Fin 2) ℝ) :
    pglDetSign (A : RealPGL 2) = if 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det then 1 else -1 :=
  rfl

/-- The image of `PSL(2, ℝ)` consists of the classes of positive determinant. -/
theorem mem_range_pslToPGL_iff (P : RealPGL 2) : P ∈ pslToPGL.range ↔ pglDetSign P = 1 := by
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective M
    show pglDetSign ((Matrix.SpecialLinearGroup.toGL M : GL (Fin 2) ℝ) : RealPGL 2) = 1
    rw [pglDetSign_mk, if_pos]
    simp
  · obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective P
    intro h
    rw [pglDetSign_mk] at h
    have hd : 0 < (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
      by_contra hn
      rw [if_neg hn] at h
      exact absurd h (by decide)
    set r := (Real.sqrt (A : Matrix (Fin 2) (Fin 2) ℝ).det)⁻¹ with hr
    have hr0 : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hd).ne'
    let M : SL(2, ℝ) := ⟨r • (A : Matrix (Fin 2) (Fin 2) ℝ), by
      rw [Matrix.det_smul, Fintype.card_fin, hr, inv_pow, Real.sq_sqrt hd.le,
        inv_mul_cancel₀ hd.ne']⟩
    refine ⟨(M : PSL(2, ℝ)), ?_⟩
    show ((Matrix.SpecialLinearGroup.toGL M : GL (Fin 2) ℝ) : RealPGL 2) = (A : RealPGL 2)
    rw [QuotientGroup.eq, Matrix.GeneralLinearGroup.center_eq_range_scalar]
    refine ⟨(Units.mk0 r hr0)⁻¹, ?_⟩
    rw [eq_inv_mul_iff_mul_eq]
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal]
    show r * (A : Matrix (Fin 2) (Fin 2) ℝ) i j * (((Units.mk0 r hr0)⁻¹ : ℝˣ) : ℝ) = _
    simp [mul_comm r, hr0]

/-- A matrix of negative determinant reverses the cyclic order. -/
theorem isInPositiveOrder_comp_rev_of_det_neg {n : ℕ} {x : Fin n → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) {A : GL (Fin 2) ℝ}
    (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) :
    IsInPositiveOrder fun i => A • x i.rev := by
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  refine (isInPositiveOrder_iff _).2
    ⟨fun i => (A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w i.rev, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨hne, h⟩ := hw i.rev
    exact ⟨fun h0 => hne (Matrix.eq_zero_of_mulVec_eq_zero hA.ne h0), by rw [h]; rfl⟩
  · rw [crossValue_mulVec]
    refine mul_neg_of_neg_of_pos hA ?_
    have h := hdet j.rev i.rev (Fin.rev_lt_rev.2 hij)
    simp only [crossValue] at h ⊢
    linarith

/-- Three lines are not positively ordered in both senses. -/
theorem not_isInPositiveOrder_comp_rev {x : Fin 3 → ℙ ℝ (Fin 2 → ℝ)}
    (hx : IsInPositiveOrder x) : ¬ IsInPositiveOrder fun i => x i.rev := by
  intro hrev
  obtain ⟨w, hw, hdet⟩ := (isInPositiveOrder_iff x).1 hx
  obtain ⟨u, hu, hdet'⟩ := (isInPositiveOrder_iff _).1 hrev
  have hscal : ∀ i, ∃ c : ℝ, u i = c • w i.rev := fun i => by
    obtain ⟨hne, h⟩ := hw i.rev
    obtain ⟨hne', h'⟩ := hu i
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ hne' hne).1 (h'.symm.trans h)
    exact ⟨c, hc.symm⟩
  choose c hc using hscal
  have h01 := hdet 0 1 (by decide)
  have h02 := hdet 0 2 (by decide)
  have h12 := hdet 1 2 (by decide)
  have g01 := hdet' 0 1 (by decide)
  have g02 := hdet' 0 2 (by decide)
  have g12 := hdet' 1 2 (by decide)
  rw [hc, hc] at g01 g02 g12
  simp only [show Fin.rev (0 : Fin 3) = 2 from rfl, show Fin.rev (1 : Fin 3) = 1 from rfl,
    show Fin.rev (2 : Fin 3) = 0 from rfl, crossValue, Pi.smul_apply, smul_eq_mul] at g01 g02 g12
  simp only [crossValue] at h01 h02 h12
  have e1 : c 0 * c 1 < 0 := by
    by_contra hn
    nlinarith [mul_nonneg (not_lt.1 hn) (neg_nonneg.2 h12.le)]
  have e2 : c 0 * c 2 < 0 := by
    by_contra hn
    nlinarith [mul_nonneg (not_lt.1 hn) (neg_nonneg.2 h02.le)]
  have e3 : c 1 * c 2 < 0 := by
    by_contra hn
    nlinarith [mul_nonneg (not_lt.1 hn) (neg_nonneg.2 h01.le)]
  nlinarith [mul_pos_of_neg_of_neg e1 e2, mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg e1 e2) e3,
    sq_nonneg (c 0 * c 1 * c 2)]

/-- A map of lines that preserves or reverses the cyclic order of the triples of a set does not
carry a matrix of negative determinant to one of determinant one. -/
theorem false_of_reversing {E : Set (ℙ ℝ (Fin 2 → ℝ))} {h : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)}
    (horder : (∀ x : Fin 3 → ℙ ℝ (Fin 2 → ℝ), (∀ i, x i ∈ E) → IsInPositiveOrder x →
        IsInPositiveOrder fun i => h (x i)) ∨
      ∀ x : Fin 3 → ℙ ℝ (Fin 2 → ℝ), (∀ i, x i ∈ E) → IsInPositiveOrder x →
        IsInPositiveOrder fun i => h (x i.rev))
    {x : Fin 3 → ℙ ℝ (Fin 2 → ℝ)} (hxE : ∀ i, x i ∈ E) (hx : IsInPositiveOrder x)
    {A : GL (Fin 2) ℝ} (hA : (A : Matrix (Fin 2) (Fin 2) ℝ).det < 0) {M : SL(2, ℝ)}
    (hAE : ∀ y ∈ E, A • y ∈ E) (hequiv : ∀ y ∈ E, h (A • y) = M • h y) : False := by
  have hr := isInPositiveOrder_comp_rev_of_det_neg hx hA
  rcases horder with hp | hp
  · have h1 := IsInPositiveOrder.smul (hp x hxE hx) M
    have h2 := hp _ (fun i => hAE _ (hxE i.rev)) hr
    simp only [hequiv _ (hxE _)] at h2
    exact not_isInPositiveOrder_comp_rev h1 h2
  · have h1 := IsInPositiveOrder.smul (hp x hxE hx) M
    have h2 := hp _ (fun i => hAE _ (hxE i.rev)) hr
    simp only [Fin.rev_rev, hequiv _ (hxE _)] at h2
    exact not_isInPositiveOrder_comp_rev h2 h1

end GarsideBaxter.HigherTeichmuller

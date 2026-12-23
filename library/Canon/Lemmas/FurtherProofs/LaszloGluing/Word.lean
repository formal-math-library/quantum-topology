/-
The word of a family of matrices with a pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.DifferenceQuotient
import Canon.Lemmas.FurtherProofs.LaszloGluing.TorusWord
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The word of a family of matrices with a pole

Let `A x` be a smooth family of holomorphic matrices of determinant one on a punctured disc with a
pole at zero, in such a form that `s ^ n` times all the columns except `i₀`, and `s ^ n'` times the
column `i₀`, extend to zero, where the first remain independent. Then there is a word of root
factors with smooth coefficients whose loop `W x` makes `A x * W x` holomorphic and invertible at
zero.

The other columns are completed to an invertible matrix `P x`. With respect to `P x` the matrix
`A x` differs from a torus element in the column `i₀` only. The word removes the beginning of the
Taylor expansion of this column, to the order of the determinant, and then the torus element. What
remains is `P x` times a holomorphic matrix, by an identity of matrices
(`LaszloRoute.torus_identity`).

## Main results

* `LaszloRoute.isSmoothWithin_taylorRemainder`: the Taylor coefficients of a smooth family are
  smooth;
* `LaszloRoute.exists_word`: the word of a family of matrices with a pole.
-/

noncomputable section

open Filter Set Topology FurtherTheory.Faithful QuantumRep.SUn QuantisationTheory.ThetaGluing
open scoped ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

section Taylor

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {R : Set E} {x₀ : E} {f : E → ℂ → V}

/-- The remainder of order `m` of the Taylor expansion of `f` at zero, divided by `sᵐ`. -/
def taylorRemainder (f : ℂ → V) (m : ℕ) : ℂ → V :=
  (fun g => dslope g 0)^[m] f

/-- The Taylor expansion with remainder. -/
theorem eq_sum_taylorRemainder (f : ℂ → V) (M : ℕ) (s : ℂ) :
    f s =
      (∑ m ∈ Finset.range M, s ^ m • taylorRemainder f m 0) + s ^ M • taylorRemainder f M s := by
  induction M with
  | zero => simp [taylorRemainder]
  | succ M ih =>
    have h := sub_smul_dslope (taylorRemainder f M) 0 s
    rw [sub_zero] at h
    rw [taylorRemainder, Function.iterate_succ_apply', ← taylorRemainder, Finset.sum_range_succ,
      pow_succ, mul_smul, h, smul_sub, add_assoc, add_sub_cancel, ← ih]

/-- **The remainders of a smooth family of holomorphic functions** form such a family. -/
theorem isSmoothWithin_taylorRemainder [CompleteSpace V]
    (hf : IsSmoothWithin (fun y : E × ℂ => f y.1 y.2) (R ×ˢ univ) (x₀, 0)) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (f x) (Metric.ball 0 δ)) (m : ℕ) :
    IsSmoothWithin (fun y : E × ℂ => taylorRemainder (f y.1) m y.2) (R ×ˢ univ) (x₀, 0) ∧
      ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (taylorRemainder (f x) m) (Metric.ball 0 δ) := by
  induction m with
  | zero => exact ⟨hf, hd⟩
  | succ m ih =>
    have hball : Metric.ball (0 : ℂ) δ ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hδ
    simp only [taylorRemainder, Function.iterate_succ_apply']
    refine ⟨IsSmoothWithin.dslope (f := fun x => taylorRemainder (f x) m) ih.1 ?_,
      ih.2.mono fun x hx => (Complex.differentiableOn_dslope hball).2 hx⟩
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    filter_upwards [ih.2.prod_mk hball] with y hy
    exact hy.1.differentiableAt (Metric.isOpen_ball.mem_nhds hy.2)

end Taylor

/-- A matrix `U` that differs from the unit in one column, times the inverse `q⁻¹, q'⁻¹` of a torus
element, the word that removes the column `U - b q' V`, and a torus element `q, b⁻¹`. -/
theorem torus_identity {R : Type*} [Ring R] [Algebra ℂ R] {E U : R} (V : R) (hE : E * E = E)
    {β q q' b : ℂ} (hU : U * E = U - 1 + E) (hβ : E * U = β • E) (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hb : b ≠ 0) :
    U * ((q⁻¹ • (1 - E) + q'⁻¹ • E) *
      ((1 - (q * q'⁻¹) • ((1 - E) * ((U - (b * q') • V) * E))) * (q • (1 - E) + b⁻¹ • E))) =
        1 - E + ((b * q')⁻¹ * β) • E + (1 - E) * (V * E) := by
  have h1 : (q⁻¹ • (1 - E) + q'⁻¹ • E) *
      ((1 - (q * q'⁻¹) • ((1 - E) * ((U - (b * q') • V) * E))) * (q • (1 - E) + b⁻¹ • E)) =
      1 - E + (b * q')⁻¹ • (E - (1 - E) * ((U - (b * q') • V) * E)) := by
    have h2 : (U - (b * q') • V) * E * E = (U - (b * q') • V) * E := by rw [mul_assoc, hE]
    generalize (U - (b * q') • V) * E = X at h2 ⊢
    have h3 : E * (E * X) = E * X := by rw [← mul_assoc, hE]
    have h4 : E * X * E = E * X := by rw [mul_assoc, h2]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      hE, h2, h3, h4]
    match_scalars <;> field_simp <;> ring
  have h2 : ∀ X, U * ((1 - E) * X) = (1 - E) * X := fun X => by
    rw [← mul_assoc, mul_sub, hU, mul_one]
    congr 1
    abel
  have h3 : U * (1 - E) = 1 - E := by simpa using h2 1
  have h4 : E * (U * E) = β • E := by rw [← mul_assoc, hβ, smul_mul_assoc, hE]
  have hbq : b * q' ≠ 0 := mul_ne_zero hb hq'
  rw [h1, mul_add, h3, mul_smul_comm, mul_sub, h2, sub_mul U, smul_mul_assoc, mul_sub (1 - E),
    sub_mul 1 E (U * E), one_mul, h4, mul_smul_comm]
  match_scalars <;> field_simp
  ring

variable {N : ℕ} {i₀ : Fin N}

/-- There is a vector that completes the other columns of a matrix to a basis. -/
theorem exists_isUnit_updateCol {G : Matrix (Fin N) (Fin N) ℂ}
    (hi : LinearIndependent ℂ fun i : {i // i ≠ i₀} => G.col i) :
    ∃ e : Fin N → ℂ, IsUnit (G.updateCol i₀ e) := by
  have h1 : Submodule.span ℂ (range fun i : {i // i ≠ i₀} => G.col i) ≠ ⊤ := fun h => by
    have h2 := finrank_span_eq_card hi
    rw [h, finrank_top, Module.finrank_fin_fun, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq] at h2
    have := i₀.pos
    omega
  obtain ⟨e, -, he⟩ := SetLike.exists_of_lt h1.lt_top
  refine ⟨e, Matrix.linearIndependent_cols_iff_isUnit.1 ?_⟩
  have h2 : ((G.updateCol i₀ e).col ∘ Equiv.optionSubtypeNe i₀) ∘ (fun i => some i) =
      fun i : {i // i ≠ i₀} => G.col i := funext fun i => funext fun k => by
    simp [Matrix.col_apply, Matrix.updateCol_ne i.2]
  have h3 : ((G.updateCol i₀ e).col ∘ Equiv.optionSubtypeNe i₀) none = e := funext fun k => by
    simp [Matrix.col_apply]
  rw [← linearIndependent_equiv (Equiv.optionSubtypeNe i₀), linearIndependent_option, h2, h3]
  exact ⟨hi, he⟩

/-- The part of a matrix in the column `i₀` off the diagonal. -/
theorem mul_single_eq_sum (X : Matrix (Fin N) (Fin N) ℂ) :
    (1 - Matrix.single i₀ i₀ 1) * (X * Matrix.single i₀ i₀ 1) =
      ∑ i : {i // i ≠ i₀}, Matrix.single (i : Fin N) i₀ (X i i₀) := by
  ext k l
  rw [sub_mul, one_mul, Matrix.sub_apply, Matrix.sum_apply]
  by_cases hl : l = i₀
  · subst hl
    by_cases hk : k = l
    · subst hk
      rw [Finset.sum_eq_zero fun i _ => Matrix.single_apply_of_row_ne i.2 _ _ _]
      simp
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : {i // i ≠ l})]
      · simp [Matrix.single_mul_apply_of_ne, hk]
      · exact fun i _ hne => Matrix.single_apply_of_row_ne (fun h => hne (Subtype.ext h)) _ _ _
      · exact fun h => (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_zero fun i _ => Matrix.single_apply_of_col_ne _ _ (Ne.symm hl) _]
    simp [hl, ← mul_assoc]

/-- The matrices that differ from a multiple of the unit in one place of the diagonal. -/
theorem diagonal_ite (a b : ℂ) : (Matrix.diagonal fun k => if k = i₀ then b else a) =
    a • (1 - Matrix.single i₀ i₀ (1 : ℂ)) + b • Matrix.single i₀ i₀ (1 : ℂ) := by
  rw [← Matrix.diagonal_single, ← Matrix.diagonal_one, Matrix.diagonal_sub, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  by_cases hk : k = i₀ <;> simp [hk]

/-- A matrix with a new column. -/
theorem mul_add_updateCol (X : Matrix (Fin N) (Fin N) ℂ) (e : Fin N → ℂ) :
    X * (1 - Matrix.single i₀ i₀ 1) + (0 : Matrix (Fin N) (Fin N) ℂ).updateCol i₀ e =
      X.updateCol i₀ e := by
  ext k l
  by_cases hl : l = i₀
  · subst hl
    simp [mul_sub]
  · simp [mul_sub, hl]

/-- The determinant of a matrix that differs from the unit in one column. -/
theorem det_eq_apply {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U * (1 - Matrix.single i₀ i₀ 1) = 1 - Matrix.single i₀ i₀ 1) : U.det = U i₀ i₀ := by
  have h1 : U = (1 : Matrix (Fin N) (Fin N) ℂ).updateCol i₀ (U.col i₀) := by
    rw [← mul_add_updateCol, one_mul, ← hU, mul_add_updateCol]
    ext k l
    by_cases hl : l = i₀
    · subst hl
      simp
    · simp [hl]
  conv_lhs => rw [h1]
  rw [← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

/-- The loop of the word that removes the beginning of a Taylor expansion from a column. -/
theorem loopMatrix_taylor (u : ℂ → Matrix (Fin N) (Fin N) ℂ) (n n' M : ℕ) {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (((Finset.univ : Finset {i // i ≠ i₀}) ×ˢ Finset.range M).toList.map fun q =>
      columnFactor q.1 (q.2 + n - n') (-taylorRemainder u q.2 0 q.1 i₀)) s =
      1 - (s ^ n * (s ^ n')⁻¹) • ((1 - Matrix.single i₀ i₀ 1) *
        ((u s - s ^ M • taylorRemainder u M s) * Matrix.single i₀ i₀ 1)) := by
  have h1 := loopMatrix_columnFactor ((((Finset.univ : Finset {i // i ≠ i₀}) ×ˢ
    Finset.range M).toList).map fun q : {i // i ≠ i₀} × ℕ =>
      (q.1, (q.2 + n - n' : ℤ), -taylorRemainder u q.2 0 q.1 i₀)) s
  rw [List.map_map, List.map_map] at h1
  refine h1.trans ?_
  have h2 := eq_sum_taylorRemainder u M s
  rw [Finset.sum_map_toList, Finset.sum_product, mul_single_eq_sum, sub_eq_iff_eq_add.2 h2,
    sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.sum_apply, Matrix.smul_single, Matrix.single_neg, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
    (map_sum (Matrix.singleAddMonoidHom (α := ℂ) (i : Fin N) i₀) _ _).symm
  refine congrArg (Matrix.single (i : Fin N) i₀) ?_
  rw [Matrix.smul_apply, smul_eq_mul, zpow_sub₀ hs, zpow_add₀ hs, zpow_natCast, zpow_natCast,
    zpow_natCast]
  ring

/-- The determinant is a smooth function. -/
theorem contDiff_det : ContDiff ℂ ∞ (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
  have h1 : (Matrix.det : Matrix (Fin N) (Fin N) ℂ → ℂ) = fun X => ∑ σ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign σ : ℂ) * ∏ i, X (σ i) i := funext fun X => Matrix.det_apply' X
  rw [h1]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    (Matrix.entryLinearMap ℂ ℂ (σ i) i).toContinuousLinearMap.contDiff)

/-- The loop of a word is holomorphic off zero. -/
theorem differentiableAt_loopMatrix (w : List (RootFactor N)) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (loopMatrix w) s := by
  induction w with
  | nil => exact differentiableAt_const 1
  | cons f w ih =>
    obtain ⟨p, m, a⟩ := f
    have h1 : loopMatrix ((p, m, a) :: w) = fun s =>
        (1 + (a * s ^ m) • Matrix.single p.1.1 p.1.2 1) * loopMatrix w s := funext fun s => by
      rw [loopMatrix, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact (((((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hs)).const_mul a).smul_const _).const_add
      1).mul ih

/-- The loop of a word with smooth coefficients is smooth off zero. -/
theorem isSmoothWithin_loopMatrix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
    {x₀ : E} (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
    (hL : ∀ f ∈ L, IsSmoothWithin f.2.2 R x₀) {s : ℂ} (hs : s ≠ 0) :
    IsSmoothWithin (fun y : E × ℂ => loopMatrix (wordAt L y.1) y.2) (R ×ˢ univ) (x₀, s) := by
  induction L with
  | nil => exact contDiffAt_const.isSmoothWithin
  | cons f L ih =>
    obtain ⟨p, m, a⟩ := f
    obtain ⟨a', ha', haa'⟩ := hL _ List.mem_cons_self
    have h1 : IsSmoothWithin (fun y : E × ℂ => 1 + (a y.1 * y.2 ^ m) • Matrix.single p.1.1 p.1.2
        (1 : ℂ)) (R ×ˢ univ) (x₀, s) := by
      refine ⟨fun y => 1 + (a' y.1 * y.2 ^ m) • Matrix.single p.1.1 p.1.2 (1 : ℂ),
        contDiffAt_const.add (((ha'.comp (x₀, s) contDiffAt_fst).mul ?_).smul contDiffAt_const), ?_⟩
      · have h2 : DifferentiableOn ℂ (fun z : ℂ => z ^ m) {0}ᶜ := fun z hz =>
          ((differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hz)).differentiableWithinAt
        exact ((h2.contDiffOn isOpen_compl_singleton).contDiffAt
          (isOpen_compl_singleton.mem_nhds hs)).restrict_scalars ℝ |>.comp (x₀, s) contDiffAt_snd
      · rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        filter_upwards [haa'.prod_inl _] with y hy
        rw [hy]
    refine (h1.mul (ih fun f hf => hL f (List.mem_cons_of_mem _ hf))).congr
      (Eventually.of_forall fun y => ?_)
    change loopMatrix ((p, m, a y.1) :: wordAt L y.1) y.2 = _
    beta_reduce
    rw [loopMatrix, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The word of a family of matrices with a pole.** If the matrices `A x` have determinant one and
become holomorphic at zero when `s ^ n'` multiplies the column `i₀` and `s ^ n` the others, and the
others remain independent at zero, a word of root factors with smooth coefficients makes them
holomorphic and invertible. -/
theorem exists_word {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ R) {n n' : ℕ} {r : ℝ} (hr : 0 < r) (A G : E → ℂ → Matrix (Fin N) (Fin N) ℂ)
    (i₀ : Fin N)
    (hG : ∀ s ∈ Metric.ball (0 : ℂ) r,
      IsSmoothWithin (fun y : E × ℂ => G y.1 y.2) (R ×ˢ univ) (x₀, s))
    (hGA : ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (G x) (Metric.ball 0 r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → (A x s).det = 1 ∧
        G x s = A x s * Matrix.diagonal fun i => if i = i₀ then s ^ n' else s ^ n)
    (hi : LinearIndependent ℂ fun i : {i // i ≠ i₀} => (G x₀ 0).col i) :
    ∃ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)))
      (B : E → ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ f ∈ L, IsSmoothWithin f.2.2 R x₀) ∧
      (∀ s ∈ Metric.ball (0 : ℂ) r,
        IsSmoothWithin (fun y : E × ℂ => B y.1 y.2) (R ×ˢ univ) (x₀, s)) ∧
      ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (B x) (Metric.ball 0 r) ∧
        ∀ s ∈ Metric.ball (0 : ℂ) r, (B x s).det = 1 ∧
          (s ≠ 0 → B x s = A x s * loopMatrix (wordAt L x) s) := by
  obtain ⟨e, he⟩ := exists_isUnit_updateCol hi
  set E₀ := Matrix.single i₀ i₀ (1 : ℂ) with hE₀
  have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hr
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  -- the other columns, completed to a basis
  let c : Matrix (Fin N) (Fin N) ℂ := (0 : Matrix (Fin N) (Fin N) ℂ).updateCol i₀ e
  let P : E → ℂ → Matrix (Fin N) (Fin N) ℂ := fun x s => G x s * (1 - E₀) + c
  have hPs : ∀ s ∈ Metric.ball (0 : ℂ) r,
      IsSmoothWithin (fun y : E × ℂ => P y.1 y.2) (R ×ˢ univ) (x₀, s) := fun s hs =>
    (hG s hs).comp₂ (hG s hs) ⟨hx₀, mem_univ _⟩ (B := fun p => p.1 * (1 - E₀) + c)
      ((contDiffAt_fst.mul contDiffAt_const).add contDiffAt_const)
  have hPu : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, (0 : ℂ)), IsUnit (P y.1 y.2) := by
    refine ((hPs 0 h0).continuousWithinAt ⟨hx₀, mem_univ _⟩).eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (G x₀ 0 * (1 - E₀) + c)
    rwa [mul_add_updateCol]
  obtain ⟨δ, hδ, hδr, hPδ⟩ : ∃ δ > 0, Metric.ball (0 : ℂ) δ ⊆ Metric.ball 0 r ∧
      ∀ᶠ x in 𝓝[R] x₀, ∀ s ∈ Metric.ball (0 : ℂ) δ, IsUnit (P x s) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hPu
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 hPu
    obtain ⟨δ, hδ, hδq⟩ := Metric.mem_nhds_iff.1 (inter_mem hq hball)
    exact ⟨δ, hδ, fun s hs => (hδq hs).2, hp.mono fun x hx s hs => hpq hx (hδq hs).1⟩
  let U : E → ℂ → Matrix (Fin N) (Fin N) ℂ := fun x s => Ring.inverse (P x s) * G x s
  have hUs : IsSmoothWithin (fun y : E × ℂ => U y.1 y.2) (R ×ˢ univ) (x₀, 0) := by
    refine (hPs 0 h0).comp₂ (hG 0 h0) ⟨hx₀, mem_univ _⟩ (B := fun p => Ring.inverse p.1 * p.2)
      (ContDiffAt.mul ?_ contDiffAt_snd)
    obtain ⟨u, hu⟩ := hPδ.self_of_nhdsWithin hx₀ 0 (Metric.mem_ball_self hδ)
    refine ContDiffAt.comp (g := Ring.inverse) _ ?_ contDiffAt_fst
    change ContDiffAt ℝ ∞ Ring.inverse (P x₀ 0)
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hPd : ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (P x) (Metric.ball 0 r) :=
    hGA.mono fun x hx => (hx.1.mul_const _).add_const _
  have hUd : ∀ᶠ x in 𝓝[R] x₀, DifferentiableOn ℂ (U x) (Metric.ball 0 δ) := by
    filter_upwards [hPd, hGA, hPδ] with x hP hG hu s hs
    exact (((hP.mono hδr) s hs).inverse (hu s hs)).mul ((hG.1.mono hδr) s hs)
  have hE : E₀ * E₀ = E₀ := by simp [hE₀]
  have hAG : ∀ᶠ x in 𝓝[R] x₀, ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 →
      A x s = G x s * ((s ^ n)⁻¹ • (1 - E₀) + (s ^ n')⁻¹ • E₀) := by
    filter_upwards [hGA] with x hx s hs hs0
    have hq : s ^ n ≠ 0 := pow_ne_zero n hs0
    have hq' : s ^ n' ≠ 0 := pow_ne_zero n' hs0
    have h1 : (s ^ n • (1 - E₀) + s ^ n' • E₀) * ((s ^ n)⁻¹ • (1 - E₀) + (s ^ n')⁻¹ • E₀) = 1 := by
      simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc,
        mul_smul_comm, hE]
      match_scalars <;> field_simp
      ring
    rw [(hx.2 s hs hs0).2, diagonal_ite, mul_assoc, h1, mul_one]
  set M := n * (N - 1) + n' with hM
  let V : E → ℂ → Matrix (Fin N) (Fin N) ℂ := fun x => taylorRemainder (U x) M
  have hV := isSmoothWithin_taylorRemainder hUs hδ hUd M
  -- the word
  let L₁ : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ)) :=
    ((Finset.univ : Finset {i // i ≠ i₀}) ×ˢ Finset.range M).toList.map fun q =>
      (⟨(q.1, i₀), q.1.2⟩, q.2 + n - n', fun x => -taylorRemainder (U x) q.2 0 q.1 i₀)
  let L := L₁ ++ (poleWord i₀ n).map fun f => (f.1, f.2.1, fun _ => f.2.2)
  have hL : ∀ x, wordAt L x = (((Finset.univ : Finset {i // i ≠ i₀}) ×ˢ
      Finset.range M).toList.map fun q =>
        columnFactor q.1 (q.2 + n - n') (-taylorRemainder (U x) q.2 0 q.1 i₀)) ++
          poleWord i₀ n := fun x => by
    simp [wordAt, L, L₁, columnFactor, Function.comp_def]
  have hLs : ∀ f ∈ L, IsSmoothWithin f.2.2 R x₀ := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf
      have h1 : IsSmoothWithin (fun x => taylorRemainder (U x) q.2 0) R x₀ :=
        (isSmoothWithin_taylorRemainder hUs hδ hUd q.2).1.comp (φ := fun x => (x, (0 : ℂ)))
          (contDiffAt_id.prodMk contDiffAt_const)
          (eventually_mem_nhdsWithin.mono fun x hx => ⟨hx, mem_univ _⟩)
      exact h1.comp₂ h1 hx₀ (B := fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        -p.1 q.1 i₀) (((Matrix.entryLinearMap ℂ ℂ (q.1 : Fin N)
          i₀).toContinuousLinearMap.contDiff.restrict_scalars ℝ).contDiffAt.comp _
            contDiffAt_fst).neg
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf
      exact contDiffAt_const.isSmoothWithin
  -- the matrix near zero
  let W : E → ℂ → Matrix (Fin N) (Fin N) ℂ := fun x s =>
    1 - E₀ + (P x s).det⁻¹ • E₀ + (1 - E₀) * (V x s * E₀)
  have key : ∀ᶠ x in 𝓝[R] x₀, ∀ s ∈ Metric.ball (0 : ℂ) δ, s ≠ 0 →
      A x s * loopMatrix (wordAt L x) s = P x s * W x s := by
    filter_upwards [hGA, hPδ, hAG] with x hx hPx hAG s hs hs0
    obtain ⟨hdet, hGAs⟩ := hx.2 s (hδr hs) hs0
    have hq : s ^ n ≠ 0 := pow_ne_zero n hs0
    have hq' : s ^ n' ≠ 0 := pow_ne_zero n' hs0
    have hb : (s ^ n) ^ (N - 1) ≠ 0 := pow_ne_zero _ hq
    have hsM : s ^ M = (s ^ n) ^ (N - 1) * s ^ n' := by rw [hM, pow_add, pow_mul]
    have hPU : P x s * U x s = G x s := by
      simp only [U]
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (hPx s hs), one_mul]
    have hEE : (1 - E₀) * (1 - E₀) = 1 - E₀ := (IsIdempotentElem.one_sub hE).eq
    have hc : c * (1 - E₀) = 0 := by
      have h1 := mul_add_updateCol (i₀ := i₀) c e
      rw [← sub_eq_zero, add_sub_assoc] at h1
      rw [← h1, left_eq_add, sub_eq_zero]
      ext k l
      by_cases hl : l = i₀
      · subst hl
        simp [c]
      · simp [c, hl]
    have hU1 : U x s * (1 - E₀) = 1 - E₀ := by
      have h1 : P x s * (1 - E₀) = G x s * (1 - E₀) := by
        simp only [P]
        rw [add_mul, hc, add_zero, mul_assoc, hEE]
      simp only [U]
      rw [mul_assoc, ← h1, ← mul_assoc, Ring.inverse_mul_cancel _ (hPx s hs), one_mul]
    have hU2 : U x s * E₀ = U x s - 1 + E₀ := by
      rw [mul_sub, mul_one] at hU1
      rw [← sub_sub_self (U x s) (U x s * E₀), hU1]
      abel
    have hβ : E₀ * U x s = U x s i₀ i₀ • E₀ := by
      have h1 : E₀ * U x s * E₀ = U x s i₀ i₀ • E₀ := by
        simp [hE₀]
      rw [← h1, mul_assoc, hU2, mul_add, mul_sub, mul_one, hE, sub_add_cancel]
    have hdetU : (P x s).det * U x s i₀ i₀ = (s ^ n) ^ (N - 1) * s ^ n' := by
      rw [← det_eq_apply hU1, ← Matrix.det_mul, hPU, hGAs, Matrix.det_mul, hdet, one_mul,
        Matrix.det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), if_pos rfl,
        Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi), Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, mul_comm]
    have hA := hAG s (hδr hs) hs0
    have hid := torus_identity (V x s) hE hU2 hβ hq hq' hb
    rw [hL, loopMatrix_append, loopMatrix_taylor _ _ _ _ hs0, loopMatrix_poleWord _ hs0,
      diagonal_ite, hA, ← hPU, mul_assoc, mul_assoc, hsM]
    have hPdet : (P x s).det ≠ 0 := fun h0 => mul_ne_zero hb hq' (by rw [← hdetU, h0, zero_mul])
    refine congrArg (P x s * ·) (hid.trans ?_)
    simp only [W]
    rw [← hdetU, mul_inv, mul_assoc, inv_mul_cancel₀ fun h0 => mul_ne_zero hb hq' (by
      rw [← hdetU, h0, mul_zero]), mul_one]
  have hWs : IsSmoothWithin (fun y : E × ℂ => W y.1 y.2) (R ×ˢ univ) (x₀, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        p.1.det) (P x₀ 0, V x₀ 0) :=
      (contDiff_det.restrict_scalars ℝ).contDiffAt.comp _ contDiffAt_fst
    have h2 : (P x₀ 0).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1
      (hPδ.self_of_nhdsWithin hx₀ 0 (Metric.mem_ball_self hδ))).ne_zero
    exact (hPs 0 h0).comp₂ hV.1 ⟨hx₀, mem_univ _⟩
      (B := fun p => 1 - E₀ + p.1.det⁻¹ • E₀ + (1 - E₀) * (p.2 * E₀))
      ((contDiffAt_const.add ((h1.inv h2).smul contDiffAt_const)).add
        (contDiffAt_const.mul (contDiffAt_snd.mul contDiffAt_const)))
  have hWd : ∀ᶠ x in 𝓝[R] x₀, DifferentiableAt ℂ (W x) 0 := by
    filter_upwards [hPd, hPδ, hV.2] with x hP hPu hV
    have h1 : DifferentiableAt ℂ (fun s => (P x s).det) 0 :=
      (contDiff_det.differentiable (by simp)).differentiableAt.comp 0 (hP.differentiableAt hball)
    exact ((differentiableAt_const _).add ((h1.inv ((Matrix.isUnit_iff_isUnit_det _).1
      (hPu 0 (Metric.mem_ball_self hδ))).ne_zero).smul_const _)).add
        (((hV.differentiableAt (Metric.ball_mem_nhds 0 hδ)).mul_const _).const_mul _)
  let B : E → ℂ → Matrix (Fin N) (Fin N) ℂ := fun x s =>
    if s = 0 then P x 0 * W x 0 else A x s * loopMatrix (wordAt L x) s
  have hB0 : ∀ᶠ x in 𝓝[R] x₀, ∀ s ∈ Metric.ball (0 : ℂ) δ, B x s = P x s * W x s := by
    filter_upwards [key] with x hx s hs
    by_cases hs0 : s = 0
    · rw [hs0]
      exact if_pos rfl
    · simp only [B, if_neg hs0, hx s hs hs0]
  refine ⟨L, B, hLs, fun s hs => ?_, ?_⟩
  · by_cases hs0 : s = 0
    · subst hs0
      refine ((hPs 0 h0).mul hWs).congr ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      filter_upwards [hB0.prod_mk (Metric.ball_mem_nhds 0 hδ)] with y hy using hy.1 _ hy.2
    · have h1 : ContDiffAt ℝ ∞ (fun y : E × ℂ => (y.2 ^ n)⁻¹ • (1 - E₀) + (y.2 ^ n')⁻¹ • E₀)
          (x₀, s) :=
        (((contDiffAt_snd.pow n).inv (pow_ne_zero n hs0)).smul contDiffAt_const).add
          (((contDiffAt_snd.pow n').inv (pow_ne_zero n' hs0)).smul contDiffAt_const)
      refine (((hG s hs).mul h1.isSmoothWithin).mul (isSmoothWithin_loopMatrix L hLs hs0)).congr ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      filter_upwards [hAG.prod_mk (inter_mem (Metric.isOpen_ball.mem_nhds hs)
        (isOpen_compl_singleton.mem_nhds hs0))] with y hy
      exact (if_neg hy.2.2).trans (by rw [hy.1 _ hy.2.1 hy.2.2])
  · filter_upwards [hB0, hWd, hPd, hGA, hAG] with x hB0 hW hP hG hA
    have hd : DifferentiableOn ℂ (B x) (Metric.ball 0 r) := fun s hs => by
      refine DifferentiableAt.differentiableWithinAt ?_
      by_cases hs0 : s = 0
      · subst hs0
        exact ((hP.differentiableAt hball).mul hW).congr_of_eventuallyEq
          (eventually_of_mem (Metric.ball_mem_nhds 0 hδ) hB0)
      · have h1 : DifferentiableAt ℂ (fun s : ℂ => (s ^ n)⁻¹ • (1 - E₀) + (s ^ n')⁻¹ • E₀) s :=
          (((differentiableAt_id.pow n).inv (pow_ne_zero n hs0)).smul_const _).add
            (((differentiableAt_id.pow n').inv (pow_ne_zero n' hs0)).smul_const _)
        refine (((hG.1.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).mul h1).mul
          (differentiableAt_loopMatrix (wordAt L x) hs0)).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hs, isOpen_compl_singleton.mem_nhds hs0]
          with t ht ht0
        exact (if_neg ht0).trans (by rw [hA t ht ht0]; rfl)
    have h1 : ∀ s ∈ Metric.ball (0 : ℂ) r, s ≠ 0 → (B x s).det = 1 := fun s hs hs0 => by
      simp only [B, if_neg hs0]
      rw [Matrix.det_mul, (hG.2 s hs hs0).1, det_loopMatrix, one_mul]
    refine ⟨hd, fun s hs => ⟨?_, fun hs0 => if_neg hs0⟩⟩
    by_cases hs0 : s = 0
    · subst hs0
      have h2 : Tendsto (fun s => (B x s).det) (𝓝[≠] 0) (𝓝 (B x 0).det) :=
        (contDiff_det.continuous.continuousAt.comp
          (hd.differentiableAt hball).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with t ht0 ht
      exact (h1 t ht ht0).symm
    · exact h1 s hs hs0

end LaszloRoute

end

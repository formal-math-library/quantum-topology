/-
Flags spanned by the points of a convex curve.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.Squeeze
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Coordinate
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese

/-!
# Flags of a convex curve

A curve in `ℝᵐ` is convex when the determinants of its values at `m` increasing parameters have one
sign.  The flags that are spanned successively by `m` neighbouring points each form a positive
tuple.

## Main definitions

* `FurtherNotions.Anosov.curveMatrix`
* `FurtherNotions.Anosov.IsConvexCurve`

## Main results

* `FurtherNotions.Anosov.IsConvexCurve.isPositiveTuple`
-/

open Matrix FockGoncharov GarsideBaxter GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- The matrix with the columns `f (t 0), f (t 1), …`. -/
def curveMatrix (f : ℝ → Fin m → ℝ) {k : ℕ} (t : Fin k → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  of fun i j => f (t j) i

/-- The curve `f` is **convex** on `J`: the determinants of its values at `m` increasing parameters
in `J` have the sign of `ε`. -/
def IsConvexCurve (f : ℝ → Fin m → ℝ) (J : Set ℝ) (ε : ℝ) : Prop :=
  ∀ t : Fin m → ℝ, StrictMono t → (∀ i, t i ∈ J) → 0 < ε * (curveMatrix f t).det

/-- The `i`-th row is the determinant with `b j` at the places `j < i`, with `c j` at the places
`j > i`, and with the argument at the place `i`. -/
noncomputable def frameMatrix (f : ℝ → Fin m → ℝ) (ε : ℝ) (b c : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  of fun i k => ε * (curveMatrix f fun j => if j < i then b j else c j).adjugate i k

theorem frameMatrix_mulVec (f : ℝ → Fin m → ℝ) (ε : ℝ) (b c : Fin m → ℝ) (s : ℝ) (i : Fin m) :
    (frameMatrix f ε b c *ᵥ f s) i =
      ε * (curveMatrix f fun j => if j < i then b j else if j = i then s else c j).det := by
  have h1 : (frameMatrix f ε b c *ᵥ f s) i =
      ε * ((curveMatrix f fun j => if j < i then b j else c j).adjugate *ᵥ f s) i := by
    simp [frameMatrix, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [h1, ← cramer_eq_adjugate_mulVec, cramer_apply]
  congr 2
  ext a j
  by_cases hj : j = i
  · subst hj
    simp [curveMatrix]
  · simp [curveMatrix, hj]

theorem frameMatrix_mulVec_left (f : ℝ → Fin m → ℝ) (ε : ℝ) (b c : Fin m → ℝ) {i j : Fin m}
    (h : j < i) : (frameMatrix f ε b c *ᵥ f (b j)) i = 0 := by
  rw [frameMatrix_mulVec, det_zero_of_column_eq h.ne fun a => ?_, mul_zero]
  simp [curveMatrix, h]

theorem frameMatrix_mulVec_right (f : ℝ → Fin m → ℝ) (ε : ℝ) (b c : Fin m → ℝ) {i j : Fin m}
    (h : i < j) : (frameMatrix f ε b c *ᵥ f (c j)) i = 0 := by
  rw [frameMatrix_mulVec, det_zero_of_column_eq h.ne fun a => ?_, mul_zero]
  simp [curveMatrix, h.ne', h.not_gt]

/-- A point of the curve between the two tuples has positive coordinates. -/
theorem frameMatrix_mulVec_pos {f : ℝ → Fin m → ℝ} {J : Set ℝ} {ε : ℝ} (hf : IsConvexCurve f J ε)
    {b c : Fin m → ℝ} (hb : StrictMono b) (hc : StrictMono c) (hbc : ∀ i j, b i < c j)
    (hbJ : ∀ i, b i ∈ J) (hcJ : ∀ i, c i ∈ J) {s : ℝ} (hs : s ∈ J) {i : Fin m}
    (h1 : ∀ j < i, b j < s) (h2 : ∀ j, i < j → s < c j) :
    0 < (frameMatrix f ε b c *ᵥ f s) i := by
  rw [frameMatrix_mulVec]
  refine hf _ (fun j k hjk => ?_) fun j => ?_
  · rcases lt_trichotomy k i with hk | rfl | hk
    · rw [if_pos (hjk.trans hk), if_pos hk]
      exact hb hjk
    · rw [if_pos hjk, if_neg (lt_irrefl k), if_pos rfl]
      exact h1 j hjk
    · rw [if_neg hk.not_gt, if_neg hk.ne']
      split_ifs
      exacts [hbc j k, h2 k hk, hc hjk]
  · split_ifs
    exacts [hbJ j, hs, hcJ j]

theorem mul_curveMatrix_apply (A : Matrix (Fin m) (Fin m) ℝ) (f : ℝ → Fin m → ℝ) {k : ℕ}
    (t : Fin k → ℝ) (i : Fin m) (j : Fin k) : (A * curveMatrix f t) i j = (A *ᵥ f (t j)) i :=
  rfl

variable {f : ℝ → Fin m → ℝ} {J : Set ℝ} {ε : ℝ} (hf : IsConvexCurve f J ε) {b c : Fin m → ℝ}
  (hb : StrictMono b) (hc : StrictMono c) (hbc : ∀ i j, b i < c j) (hbJ : ∀ i, b i ∈ J)
  (hcJ : ∀ i, c i ∈ J)

include hf hb hc hbc hbJ hcJ

/-- The first tuple goes to an upper triangular matrix with positive diagonal. -/
theorem frameMatrix_mul_left : (frameMatrix f ε b c * curveMatrix f b).BlockTriangular id ∧
    ∀ i, 0 < (frameMatrix f ε b c * curveMatrix f b) i i :=
  ⟨fun _ _ h => frameMatrix_mulVec_left f ε b c h, fun i =>
    frameMatrix_mulVec_pos hf hb hc hbc hbJ hcJ (hbJ i) (fun _ h => hb h) fun _ _ => hbc _ _⟩

/-- The second tuple goes to a lower triangular matrix with positive diagonal. -/
theorem frameMatrix_mul_right :
    (frameMatrix f ε b c * curveMatrix f c).BlockTriangular OrderDual.toDual ∧
      ∀ i, 0 < (frameMatrix f ε b c * curveMatrix f c) i i :=
  ⟨fun _ _ h => frameMatrix_mulVec_right f ε b c h, fun i =>
    frameMatrix_mulVec_pos hf hb hc hbc hbJ hcJ (hcJ i) (fun _ _ => hbc _ _) fun _ h => hc h⟩

theorem det_frameMatrix_ne_zero : (frameMatrix f ε b c).det ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := frameMatrix_mul_left hf hb hc hbc hbJ hcJ
  have h3 := det_of_isUpperTriangular h1
  rw [det_mul, h, zero_mul] at h3
  exact (Finset.prod_pos fun i _ => h2 i).ne h3

/-- The coordinates of increasing points between the two tuples have positive minors on consecutive
rows. -/
theorem det_frameMatrix_mul_pos {k a : ℕ} (h : a + k ≤ m) {s : Fin k → ℝ} (hs : StrictMono s)
    (hsJ : ∀ i, s i ∈ J) (hbs : ∀ i j, b i < s j) (hsc : ∀ i j, s i < c j) :
    0 < ((frameMatrix f ε b c * curveMatrix f s).submatrix (window k a h) id).det := by
  let p : Fin m → Prop := fun j => (j : ℕ) < a ∨ a + k ≤ j
  let τ : (Fin k → ℝ) → Fin m → ℝ := fun σ j =>
    if hj : (j : ℕ) < a then b j else if hj' : (j : ℕ) < a + k then σ ⟨j - a, by omega⟩ else c j
  let e : Fin k ≃ {j // ¬p j} :=
    { toFun := fun i => ⟨window k a h i, by simp [p, window]⟩
      invFun := fun j => ⟨j.1 - a, by have := j.2; simp only [p] at this; omega⟩
      left_inv := fun i => by simp [window]
      right_inv := fun j => by
        have := j.2
        simp only [p] at this
        refine Subtype.ext (Fin.ext ?_)
        simp only [window]
        omega }
  have hτ : ∀ σ i, τ σ (window k a h i) = σ i := fun σ i => by
    simp [τ, window]
  have hτp : ∀ σ σ' j, p j → τ σ j = τ σ' j := fun σ σ' j hj => by
    simp only [τ, p] at hj ⊢
    split_ifs
    exacts [rfl, by omega, rfl]
  have h1 : ∀ σ, (frameMatrix f ε b c).det * (curveMatrix f (τ σ)).det =
      ((frameMatrix f ε b c * curveMatrix f (τ s)).toSquareBlockProp p).det *
        ((frameMatrix f ε b c * curveMatrix f σ).submatrix (window k a h) id).det := fun σ => by
    rw [← det_mul, twoBlockTriangular_det _ p]
    · congr 1
      · congr 1
        ext i j
        simp only [toSquareBlockProp_def, of_apply, mul_curveMatrix_apply, hτp σ s j j.2]
      · rw [← det_submatrix_equiv_self e]
        congr 1
        ext i j
        exact congrArg (fun x => (frameMatrix f ε b c *ᵥ f x) (window k a h i)) (hτ σ j)
    · intro i hi j hj
      rw [mul_curveMatrix_apply]
      simp only [p, not_or, not_lt, not_le] at hi
      rcases hj with hj | hj
      · rw [show τ σ j = b j by simp [τ, hj]]
        exact frameMatrix_mulVec_left f ε b c (by omega)
      · rw [show τ σ j = c j by
          simp [τ, show ¬(j : ℕ) < a by omega, show ¬(j : ℕ) < a + k by omega]]
        exact frameMatrix_mulVec_right f ε b c (by omega)
  have h2 : ∀ σ : Fin k → ℝ, StrictMono σ → (∀ i, σ i ∈ J) →
      (∀ (i : Fin m) j, (i : ℕ) < a → b i < σ j) → (∀ i j, σ i < c j) →
        0 < ε * (curveMatrix f (τ σ)).det := by
    intro σ hσ hσJ hbσ hσc
    refine hf _ (fun i j hij => ?_) fun i => ?_
    · have hij' : (i : ℕ) < j := hij
      simp only [τ]
      split_ifs
      any_goals omega
      exacts [hb hij, hbσ _ _ ‹_›, hbc _ _, hσ (Fin.mk_lt_mk.2 (by omega)), hσc _ _, hc hij]
    · simp only [τ]
      split_ifs
      exacts [hbJ _, hσJ _, hcJ _]
  have h3 : 0 < ((frameMatrix f ε b c * curveMatrix f (b ∘ window k a h)).submatrix
      (window k a h) id).det := by
    obtain ⟨h4, h5⟩ := frameMatrix_mul_left hf hb hc hbc hbJ hcJ
    have h6 : ((frameMatrix f ε b c * curveMatrix f b).submatrix (window k a h)
        (window k a h)).IsUpperTriangular := fun i j hij =>
      h4 (strictMono_window h hij)
    exact (Finset.prod_pos fun i _ => h5 (window k a h i)).trans_eq
      (det_of_isUpperTriangular h6).symm
  have h4 := h2 s hs hsJ (fun i j _ => hbs i j) hsc
  have h5 := h2 (b ∘ window k a h) (hb.comp (strictMono_window h)) (fun i => hbJ _)
    (fun i j hi => hb (Fin.lt_def.2 (by simp only [window]; omega))) fun i j => hbc _ _
  refine (pos_iff_pos_of_mul_pos ((mul_pos h4 h3).trans_eq ?_)).2 h5
  refine mul_left_cancel₀ (det_frameMatrix_ne_zero hf hb hc hbc hbJ hcJ) ?_
  linear_combination ε * ((frameMatrix f ε b c * curveMatrix f (b ∘ window k a h)).submatrix
    (window k a h) id).det * h1 s - ε * ((frameMatrix f ε b c * curveMatrix f s).submatrix
      (window k a h) id).det * h1 (b ∘ window k a h)

/-- **The flag of a tuple between the two has a totally positive coordinate.** -/
theorem exists_coordinate {s : Fin m → ℝ} (hs : StrictMono s) (hsJ : ∀ i, s i ∈ J)
    (hbs : ∀ i j, b i < s j) (hsc : ∀ i j, s i < c j) {g C : GL (Fin m) ℝ}
    (hg : g.val = frameMatrix f ε b c) (hC : C.val = curveMatrix f s) :
    ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧
      g • C • minusFlag m = u • minusFlag m := by
  have h1 : (g * C).valᵀ.IsTotallyPositive :=
    isTotallyPositive_of_consecutive fun k r w a hr hw => by
      rcases k.eq_zero_or_pos with rfl | hk
      · simp
      have hak : a + k ≤ m := by
        have h2 := hw ⟨k - 1, by omega⟩
        have h3 := (w ⟨k - 1, by omega⟩).2
        simp only at h2
        omega
      have h2 := det_frameMatrix_mul_pos hf hb hc hbc hbJ hcJ hak (hs.comp hr) (fun i => hsJ _)
        (fun i j => hbs _ _) fun i j => hsc _ _
      have h3 : w = window k a hak := funext fun i => Fin.ext (hw i)
      rw [Units.val_mul, hg, hC, h3, ← det_transpose]
      exact h2
  simp only [smul_smul]
  refine exists_smul_minusFlag_eq (g * C) fun k t ht r hr => mul_pos ?_ ?_
  · rw [windowMinor, ← det_transpose]
    exact h1 k _ _ (strictMono_window ht.le) hr
  · rw [windowMinor, ← det_transpose]
    exact h1 k _ _ (strictMono_window ht.le) (strictMono_window ht.le)

/-- **The coordinates increase** from the second tuple to the first one. -/
theorem isTotallyPositiveUnipotent_step {s s' : Fin m → ℝ} (hs : StrictMono s)
    (hs' : StrictMono s') (hsJ : ∀ i, s i ∈ J) (hsJ' : ∀ i, s' i ∈ J) (hbs : ∀ i j, b i < s j)
    (hss : ∀ i j, s i < s' j) {g C C' u u' : GL (Fin m) ℝ}
    (hg : g.val = frameMatrix f ε b c) (hC : C.val = curveMatrix f s)
    (hC' : C'.val = curveMatrix f s') (hu : IsTotallyPositiveUnipotent u)
    (hu' : IsTotallyPositiveUnipotent u') (h : g • C • minusFlag m = u • minusFlag m)
    (h' : g • C' • minusFlag m = u' • minusFlag m) : IsTotallyPositiveUnipotent (u'⁻¹ * u) := by
  have hbs' : ∀ i j, b i < s' j := fun i j => (hbs i i).trans (hss i j)
  let g' := GeneralLinearGroup.mkOfDetNeZero _
    (det_frameMatrix_ne_zero hf hb hs' hbs' hbJ hsJ')
  obtain ⟨v, hv, hgv⟩ := exists_coordinate hf hb hs' hbs' hbJ hsJ' hs hsJ hbs hss (g := g') rfl hC
  let B := GeneralLinearGroup.mkOfDetNeZero (curveMatrix f b)
    (right_ne_zero_of_mul (hf b hb hbJ).ne')
  obtain ⟨hl, hl0⟩ := frameMatrix_mul_left hf hb hc hbc hbJ hcJ
  obtain ⟨hl', hl0'⟩ := frameMatrix_mul_left hf hb hs' hbs' hbJ hsJ'
  have hU : IsUnitUpper u := ⟨hu.1, hu.2.1⟩
  have hU' : IsUnitUpper u' := ⟨hu'.1, hu'.2.1⟩
  have hgB : g • B • plusFlag m = plusFlag m := by
    rw [smul_smul]
    refine (smul_plusFlag_eq_self_iff _).2 ?_
    rw [Units.val_mul, hg]
    exact hl
  have hgB' : g' • B • plusFlag m = plusFlag m := by
    rw [smul_smul]
    exact (smul_plusFlag_eq_self_iff _).2 hl'
  have hgC' : g' • C' • minusFlag m = minusFlag m := by
    rw [smul_smul]
    refine (smul_minusFlag_eq_self_iff _).2 ?_
    rw [Units.val_mul, hC']
    exact (frameMatrix_mul_right hf hb hs' hbs' hbJ hsJ').1
  have hD : (u'⁻¹ * g * g'⁻¹).val.IsDiag := by
    refine isDiag_of_smul_eq_self ?_ ?_
    · rw [mul_smul, ← hgB', inv_smul_smul, mul_smul, hgB, hgB']
      exact (smul_plusFlag_eq_self_iff _).2 hU'.inv.2
    · rw [mul_smul, ← hgC', inv_smul_smul, mul_smul, h', inv_smul_smul, hgC']
  have hD0 : ∀ i, 0 < (u'⁻¹ * g * g'⁻¹) i i := fun i => by
    have h1 : (u'⁻¹ * g * g'⁻¹).val * (g'.val * B.val) = u'⁻¹.val * (g.val * B.val) := by
      simp only [← Units.val_mul]
      congr 1
      group
    have h2 := congrFun (congrFun h1 i) i
    have hl1 : (g.val * B.val).IsUpperTriangular := by
      rw [hg]
      exact hl
    have hl1' : 0 < (g.val * B.val) i i := by
      rw [hg]
      exact hl0 i
    rw [mul_apply_self_of_isUpperTriangular hU'.inv.2 hl1, hU'.inv.1, one_mul, ← hD.diagonal_diag,
      diagonal_mul] at h2
    exact (pos_iff_pos_of_mul_pos (hl1'.trans_eq h2.symm)).2 (hl0' i)
  have hconj := isTotallyPositiveUnipotent_conj hD (fun i j => mul_pos (hD0 i) (hD0 j)) hv
  rwa [eq_of_smul_minusFlag_eq (hU'.inv.mul hU).2 (hU'.inv.mul hU).1 hconj.2.1 hconj.1]
  rw [mul_smul, ← h, ← smul_smul_minusFlag_of_isDiag hD, ← hgv]
  simp only [mul_smul, inv_smul_smul]

omit hb hc hbc hbJ hcJ

/-- **Flags of a convex curve.**  The flags spanned successively by neighbouring points, the first
one in increasing and the other ones in decreasing order, form a positive tuple. -/
theorem IsConvexCurve.isPositiveTuple {n : ℕ} (hn : 2 ≤ n) {t : Fin n → Fin m → ℝ}
    (ht : ∀ k, StrictMono (t k)) (htJ : ∀ k i, t k i ∈ J)
    (hlt : ∀ k l, k < l → ∀ i j, t k i < t l j) {C : Fin n → GL (Fin m) ℝ}
    (hC : ∀ k, (C k).val = curveMatrix f (t k)) :
    IsPositiveTuple fun k : Fin n =>
      if (k : ℕ) = 0 then C k • plusFlag m else C k • minusFlag m := by
  have h0 : 0 < n := by omega
  have hfl : (⟨0, h0⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
  have hd := det_frameMatrix_ne_zero hf (ht _) (ht _) (hlt _ _ hfl) (htJ _) (htJ _)
  let g := GeneralLinearGroup.mkOfDetNeZero _ hd
  have hcoord : ∀ j : ℕ, ∃ u : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧
      ∀ k : Fin n, (k : ℕ) + (j + 2) = n → 0 < (k : ℕ) →
        g • C k • minusFlag m = u • minusFlag m := by
    intro j
    by_cases hj : j + 2 < n
    · have h1 : (⟨0, h0⟩ : Fin n) < ⟨n - (j + 2), by omega⟩ := Fin.mk_lt_mk.2 (by omega)
      have h2 : (⟨n - (j + 2), by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.2 (by omega)
      obtain ⟨u, hu, hgu⟩ := exists_coordinate hf (ht _) (ht _) (hlt _ _ hfl) (htJ _) (htJ _)
        (ht _) (htJ _) (hlt _ _ h1) (hlt _ _ h2) (g := g) rfl (hC _)
      refine ⟨u, hu, fun k hk _ => ?_⟩
      rwa [show k = ⟨n - (j + 2), by omega⟩ from Fin.ext (by simp only; omega)]
    · exact ⟨_, isTotallyPositiveUnipotent_principalHom_shear one_pos, fun k hk hk0 => by omega⟩
  choose v hv hgv using hcoord
  set F : Fin n → RealFlag m := fun k =>
    if (k : ℕ) = 0 then C k • plusFlag m else C k • minusFlag m
  have key : IsPositiveTuple fun k : Fin n => F ⟨(n - k) % n, Nat.mod_lt _ k.pos⟩ := by
    refine isPositiveTuple_of_coordinates (hv 0) g v (fun k hk => ?_) (fun k hk => ?_)
      (fun k j hk => ?_) (fun _ => hv 0) fun j hj => ?_
    · rw [show (⟨(n - k) % n, Nat.mod_lt _ k.pos⟩ : Fin n) = ⟨0, h0⟩ from
        Fin.ext (by simp only [hk, Nat.sub_zero, Nat.mod_self])]
      show g • C ⟨0, h0⟩ • plusFlag m = plusFlag m
      rw [smul_smul]
      refine (smul_plusFlag_eq_self_iff _).2 ?_
      rw [Units.val_mul, hC]
      exact (frameMatrix_mul_left hf (ht _) (ht _) (hlt _ _ hfl) (htJ _) (htJ _)).1
    · rw [show (⟨(n - k) % n, Nat.mod_lt _ k.pos⟩ : Fin n) = ⟨n - 1, by omega⟩ from
        Fin.ext (by simp only [hk]; exact Nat.mod_eq_of_lt (by omega))]
      simp only [F, if_neg (show n - 1 ≠ 0 by omega)]
      rw [smul_smul]
      refine (smul_minusFlag_eq_self_iff _).2 ?_
      rw [Units.val_mul, hC]
      exact (frameMatrix_mul_right hf (ht _) (ht _) (hlt _ _ hfl) (htJ _) (htJ _)).1
    · have h1 : (n - k) % n = n - (j + 2) := by rw [hk]; exact Nat.mod_eq_of_lt (by omega)
      have h2 : (n - k) % n ≠ 0 := by have := k.2; omega
      simp only [F, if_neg h2]
      exact hgv j _ (by simp only [h1]; have := k.2; omega) (by simp only; omega)
    · have h1 : (⟨n - (j + 3), by omega⟩ : Fin n) < ⟨n - (j + 2), by omega⟩ :=
        Fin.mk_lt_mk.2 (by omega)
      have h2 : (⟨0, h0⟩ : Fin n) < ⟨n - (j + 3), by omega⟩ := Fin.mk_lt_mk.2 (by omega)
      exact isTotallyPositiveUnipotent_step hf (ht _) (ht _) (hlt _ _ hfl) (htJ _) (htJ _) (ht _)
        (ht _) (htJ _) (htJ _) (hlt _ _ h2) (hlt _ _ h1) (g := g) rfl (hC _) (hC _) (hv (j + 1))
        (hv j) (hgv (j + 1) _ (by simp only; omega) (by simp only; omega))
        (hgv j _ (by simp only; omega) (by simp only; omega))
  have h1 := comp_neg key
  refine (congrArg IsPositiveTuple (funext fun k => congrArg F (Fin.ext ?_))).mp h1
  simp only
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  · rw [Nat.mod_eq_of_lt (show n - (k : ℕ) < n by omega), Nat.sub_sub_self k.2.le,
      Nat.mod_eq_of_lt k.2]

end FurtherNotions.Anosov

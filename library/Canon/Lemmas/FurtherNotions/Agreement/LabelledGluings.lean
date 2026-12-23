/-
Gluings of two ordered tetrahedra with labels in `PSL(2, ℂ)`, and their flattenings.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.GluingFlattening
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Gluings of two tetrahedra with labels

Two tetrahedra, the faces `0` and `2` of each glued to the faces `1` and `3` of the other, form real
projective space.  Flattenings of the shape `-1` satisfy all conditions on log-parameters when the
integers of the second tetrahedron are those that the first one asks for.  The parity along a path
that is not null-homotopic can then still be odd, so they are strong for one half of the integers
only.  The shape `-1` belongs to labels whose monodromy is a half turn.

The translations by `0`, `1`, `2`, `3` are labels for the double of a tetrahedron, of shape `3/4`.

## Main definitions

* `FurtherNotions.projectiveSpace`, `FurtherNotions.projectiveFlattening`, `FurtherNotions.projectiveLabel`.
* `FurtherNotions.translationLabel`.

## Main results

* `FurtherNotions.sum_link_projectiveSpace`, `FurtherNotions.sum_edge_projectiveSpace`.
* `FurtherNotions.isStrongFlattening_projectiveFlattening`.
* `FurtherNotions.shape_projectivePoint`, `FurtherNotions.shape_translationLabel`.
-/

noncomputable section

open FlattenedBloch StrongFlattening RogersSheets
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace FurtherNotions

/-- Real projective space: two tetrahedra with the faces `0` and `2` of each glued to the faces `1`
and `3` of the other. -/
def projectiveSpace : OrderedGluing where
  numTet := 2
  partner f := (1 - f.1, ![1, 0, 3, 2] f.2)
  partner_partner := by decide
  partner_ne := by decide

/-- Both tetrahedra have the same sign. -/
theorem isOrientation_projectiveSpace : projectiveSpace.IsOrientation fun _ => 1 :=
  ⟨fun _ => .inl rfl, fun f => by
    show (1 : ℤ) * (-1) ^ ((![1, 0, 3, 2] f.2 : Fin 4) : ℕ) = -(1 * (-1) ^ (f.2 : ℕ))
    generalize f.2 = i
    revert i
    decide⟩

/-- The flattenings `(-1; p, q)` and `(-1; -2 - p, p + q + 1)`. -/
def projectiveFlattening (p q : ℤ) : Fin projectiveSpace.numTet → Flattening :=
  (![⟨⟨-1, by norm_num⟩, p, q⟩, ⟨⟨-1, by norm_num⟩, -2 - p, p + q + 1⟩] : Fin 2 → Flattening)

/-- At every corner of a face the two tetrahedra there have the same pair logarithm. -/
theorem sideLog_partner (p q : ℤ) (f : Fin projectiveSpace.numTet × Fin 4) (k : Fin 3) :
    sideLog (projectiveFlattening p q f.1) (f.2.succAbove k) f.2 =
      sideLog (projectiveFlattening p q (projectiveSpace.partner f).1)
        ((projectiveSpace.partner f).2.succAbove k) (projectiveSpace.partner f).2 := by
  obtain ⟨t, i⟩ := f
  revert t
  show ∀ t : Fin 2, _
  intro t
  have l : Complex.log (-1) = Real.pi * Complex.I := Complex.log_neg_one
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [projectiveFlattening, projectiveSpace, sideLog, pair, pairLog, flatFst, flatSnd, l,
      Fin.succAbove, Fin.lt_def] <;> ring

/-- For all integers `p` and `q` the log-parameter along every closed normal path in the star of a
vertex is zero.  A passage is given by the order of the vertices in which the path passes the edge
from the first to the second and crosses the faces opposite to the other two. -/
theorem sum_link_projectiveSpace (p q : ℤ) {m : ℕ} (t : Fin m → Fin projectiveSpace.numTet)
    (π : Fin m → Equiv.Perm (Fin 4))
    (h : projectiveSpace.IsLinkCurve (fun k => (t k, π k 2, π k 3)) fun k => π k 0) :
    ∑ k, (Equiv.Perm.sign (π k) : ℤ) •
      (projectiveFlattening p q (t k)).edgeParam (π k 0) (π k 1) = 0 := by
  have hπ : ∀ σ : Equiv.Perm (Fin 4), OrderedGluing.cornerSign 1 (σ 0) (σ 2) (σ 3) =
      Equiv.Perm.sign σ ∧ OrderedGluing.fourth (σ 0) (σ 2) (σ 3) = σ 1 := by decide
  have hterm : ∀ k, (Equiv.Perm.sign (π k) : ℤ) •
      (projectiveFlattening p q (t k)).edgeParam (π k 0) (π k 1) =
        sideLog (projectiveFlattening p q (t k)) (π k 0) (π k 3) -
          sideLog (projectiveFlattening p q (t k)) (π k 0) (π k 2) := fun k => by
    rw [← (hπ (π k)).1, ← (hπ (π k)).2]
    exact cornerSign_smul_edgeParam _ ((π k).injective.ne (by decide))
      ((π k).injective.ne (by decide)) ((π k).injective.ne (by decide))
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, sub_eq_zero]
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (Equiv.sum_comp (Equiv.addRight 1) fun k =>
      sideLog (projectiveFlattening p q (t k)) (π k 0) (π k 2))
    obtain ⟨-, l, h₁, h₂⟩ := h.2 k
    have h₃ := h.1 k
    rw [finRotate_apply] at h₃
    have := sideLog_partner p q (t k, π k 3) l
    simp only [h₃] at this
    simp only at h₁ h₂
    rw [Equiv.coe_addRight, h₁, h₂]
    exact this

/-- The flattenings `(-1; p, q)` and `(-1; -2 - p, p + q + 1)` are a strong flattening exactly when
`p` is odd. -/
theorem isStrongFlattening_projectiveFlattening (p q : ℤ) :
    FlattenedBloch.IsStrongFlattening projectiveSpace (fun _ => 1) (projectiveFlattening p q) ↔
      Odd p := by
  constructor
  · intro h
    have h' := h.2.2.2 1 ![((0 : Fin 2), 0, 2), ((1 : Fin 2), 3, 1)]
      (by unfold OrderedGluing.IsNormalPath; decide) (by decide)
    have e : ((p : ℤ) : ZMod 2) + 1 = 0 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [Fin.sum_univ_two, Flattening.edgeParity, edgePair, Flattening.parity,
        projectiveFlattening] at h'
      linear_combination h' - ((q : ZMod 2) + 2) * h2
    rw [← ZMod.intCast_eq_one_iff_odd]
    exact (eq_neg_of_add_eq_zero_left e).trans (by decide)
  · intro hp
    refine isStrongFlattening_of_potentials isOrientation_projectiveSpace 0 (![1, -1] : Fin 2 → ℂ)
      ?_ (fun f k => ?_) fun f => ?_
    · show ∀ t : Fin 2, _
      simp [Fin.forall_fin_two]
    · have := sideLog_partner p q f k
      simpa using this
    · have h₁ : (-1 : ℂ) ^ p = -1 := hp.neg_one_zpow
      have h₂ : (-1 : ℂ) ^ (-2 - p) = -1 := (even_two.neg.sub_odd hp).neg_one_zpow
      have h₃ : ∀ n : ℤ, (-1 : ℂ) ^ (n + 1) = -(-1) ^ n := fun n => by
        rw [zpow_add_one₀ (by norm_num), mul_neg_one]
      have h₄ : (-1 : ℂ) ^ q = -(-1) ^ (-2 - p + (p + q + 1)) := by
        rw [← h₃]
        congr 1
        ring
      obtain ⟨t, i⟩ := f
      revert t
      show ∀ t : Fin 2, _
      intro t
      fin_cases t <;> fin_cases i <;>
        simp [projectiveFlattening, projectiveSpace, sideSign, h₁, h₂, h₃, ← h₄]

open Classical in
/-- For all integers `p` and `q` the log-parameter around every edge is zero. -/
theorem sum_edge_projectiveSpace (p q : ℤ) {e : Fin projectiveSpace.numTet × Fin 4 × Fin 4}
    (he : e.2.1 < e.2.2) : ∑ e' with projectiveSpace.EdgeGlued e e',
      (1 : ℤ) • (projectiveFlattening p q e'.1).edgeParam e'.2.1 e'.2.2 = 0 := by
  have hodd : ∀ p : ℤ, Odd p → ∑ e' with projectiveSpace.EdgeGlued e e',
      (1 : ℤ) • (projectiveFlattening p q e'.1).edgeParam e'.2.1 e'.2.2 = 0 := fun p hp =>
    ((isStrongFlattening_projectiveFlattening p q).2 hp).2.1 e he
  rcases Int.even_or_odd p with hp | hp
  · have h := congrArg₂ (· + ·) (hodd (p - 1) (hp.sub_odd odd_one)) (hodd (p + 1) hp.add_one)
    simp only [← Finset.sum_add_distrib, add_zero] at h
    have key : ∀ (t : Fin 2) (k : Fin 3), 2 * (projectiveFlattening p q t).logParam k =
        (projectiveFlattening (p - 1) q t).logParam k +
          (projectiveFlattening (p + 1) q t).logParam k := fun t k => by
      fin_cases t <;> fin_cases k <;> simp [projectiveFlattening, Flattening.logParam] <;> ring
    rw [← mul_eq_zero_iff_left (two_ne_zero (α := ℂ)), Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun e' _ => ?_) h
    simp only [one_smul]
    exact key _ _
  · exact hodd p hp

/-! ### Labels in `PSL(2, ℂ)` -/

/-- A matrix sends the point with the coordinate `w` to its value there as a fractional linear
map. -/
theorem smul_coe_eq (g : SL(2, ℂ)) {w v : ℂ} (hv : g 1 0 * w + g 1 1 ≠ 0)
    (h : g 0 0 * w + g 0 1 = v * (g 1 0 * w + g 1 1)) :
    (OnePoint.equivProjectivization ℂ).symm
      ((g : PSL(2, ℂ)) • OnePoint.equivProjectivization ℂ (w : OnePoint ℂ)) = v := by
  have e : g • (![w, 1] : Fin 2 → ℂ) = ![g 0 0 * w + g 0 1, g 1 0 * w + g 1 1] := by
    ext i
    fin_cases i <;> simp [Matrix.SpecialLinearGroup.smul_def]
  rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk, OnePoint.equivProjectivization_apply_coe,
    Projectivization.smul_mk, OnePoint.equivProjectivization_symm_apply_mk, e]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one, hv, if_false, h]
  rw [mul_comm v, inv_mul_cancel_left₀ hv]

/-- The half turn `w ↦ -w`. -/
def halfTurn : SL(2, ℂ) :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by simp⟩

/-- The translation `w ↦ w + b`. -/
def translation (b : ℂ) : SL(2, ℂ) :=
  ⟨!![1, b; 0, 1], by simp⟩

/-- The square of the half turn is trivial in `PSL(2, ℂ)`. -/
theorem halfTurn_mul_self : (halfTurn : PSL(2, ℂ)) * (halfTurn : PSL(2, ℂ)) = 1 := by
  rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by norm_num, ?_⟩
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurn]

/-- Labels of the vertices of the two tetrahedra, with the half turn as monodromy. -/
def projectiveLabel : Fin projectiveSpace.numTet → Fin 4 → PSL(2, ℂ) :=
  let x := translation (Complex.I - 1)
  (![![(1 : SL(2, ℂ)), halfTurn, (halfTurn * x : SL(2, ℂ)), x],
    ![(1 : SL(2, ℂ)), halfTurn, x, (halfTurn * x : SL(2, ℂ))]] : Fin 2 → Fin 4 → PSL(2, ℂ))

/-- On a common face the labels differ by the half turn or not at all. -/
theorem exists_mul_projectiveLabel (f : Fin projectiveSpace.numTet × Fin 4) :
    ∃ g : PSL(2, ℂ), ∀ k : Fin 3, g * projectiveLabel f.1 (f.2.succAbove k) =
      projectiveLabel (projectiveSpace.partner f).1
        ((projectiveSpace.partner f).2.succAbove k) := by
  refine ⟨(![(halfTurn : PSL(2, ℂ)), halfTurn, 1, 1] : Fin 4 → PSL(2, ℂ)) f.2, fun k => ?_⟩
  have h := halfTurn_mul_self
  have h' : ∀ y : PSL(2, ℂ), (halfTurn : PSL(2, ℂ)) * (halfTurn * y) = y := fun y => by
    rw [← mul_assoc, h, one_mul]
  obtain ⟨t, i⟩ := f
  revert t
  show ∀ t : Fin 2, _
  intro t
  fin_cases t <;> fin_cases i <;> fin_cases k <;>
    simp [projectiveLabel, projectiveSpace, Fin.succAbove, Fin.lt_def, h, h']

/-- The points `1`, `-1`, `-i`, `i` for the first tetrahedron and `1`, `-1`, `i`, `-i` for the
second. -/
def projectivePoint : Fin projectiveSpace.numTet → Fin 4 → ℂ :=
  (![![1, -1, -Complex.I, Complex.I], ![1, -1, Complex.I, -Complex.I]] : Fin 2 → Fin 4 → ℂ)

/-- The four points of a tetrahedron are different. -/
theorem projectivePoint_injective (t : Fin projectiveSpace.numTet) :
    Function.Injective (projectivePoint t) := by
  revert t
  show ∀ t : Fin 2, _
  intro t a b h
  fin_cases t <;> fin_cases a <;> fin_cases b <;>
    simp [projectivePoint, Complex.ext_iff] at h ⊢ <;> norm_num at h

/-- The shape of both tetrahedra is `-1`. -/
theorem shape_projectivePoint (t : Fin projectiveSpace.numTet)
    (h : Function.Injective fun i => (projectivePoint t i : OnePoint ℂ)) :
    PreBloch.shape _ h = ⟨-1, by norm_num⟩ := by
  apply Subtype.ext
  simp only [PreBloch.shape, PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
  have h₁ : Complex.I + 1 ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have h₂ : Complex.I - 1 ≠ 0 := fun h => by simpa using congrArg Complex.re h
  revert t
  show ∀ t : Fin 2, _
  intro t _
  fin_cases t <;> simp only [projectivePoint] <;> simp
  · rw [div_eq_iff (mul_ne_zero h₁ (by rwa [← neg_add', neg_ne_zero]))]
    linear_combination -2 * Complex.I_sq
  · rw [div_eq_iff (mul_ne_zero (by rwa [neg_add_eq_sub, ← neg_sub, neg_ne_zero]) h₂)]
    linear_combination -2 * Complex.I_sq

/-- The flattenings above are flattenings of this shape. -/
theorem projectiveFlattening_z (p q : ℤ) (t : Fin projectiveSpace.numTet)
    (h : Function.Injective fun i => (projectivePoint t i : OnePoint ℂ)) :
    (projectiveFlattening p q t).z = PreBloch.shape _ h := by
  rw [shape_projectivePoint]
  revert t
  show ∀ t : Fin 2, _
  exact Fin.forall_fin_two.2 ⟨fun _ => rfl, fun _ => rfl⟩

/-- The labels send the point `1` to these points. -/
theorem projectiveLabel_smul (t : Fin projectiveSpace.numTet) (i : Fin 4) :
    (OnePoint.equivProjectivization ℂ).symm
      (projectiveLabel t i • OnePoint.equivProjectivization ℂ ((1 : ℂ) : OnePoint ℂ)) =
      projectivePoint t i := by
  have e : ((halfTurn * translation (Complex.I - 1) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![Complex.I, -1 - Complex.I; 0, -Complex.I] := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [halfTurn, translation, mul_sub]
  have h₀ := smul_coe_eq 1 (w := 1) (v := 1) (by simp) (by simp)
  have h₁ := smul_coe_eq halfTurn (w := 1) (v := -1) (by simp [halfTurn]) (by simp [halfTurn])
  have h₂ := smul_coe_eq (halfTurn * translation (Complex.I - 1)) (w := 1) (v := -Complex.I)
    (by rw [e]; simp) (by rw [e]; simp)
  have h₃ := smul_coe_eq (translation (Complex.I - 1)) (w := 1) (v := Complex.I)
    (by simp [translation]) (by simp [translation])
  revert t
  show ∀ t : Fin 2, _
  intro t
  fin_cases t <;> fin_cases i
  exacts [h₀, h₁, h₂, h₃, h₀, h₁, h₃, h₂]

/-- The four labels of a tetrahedron are different. -/
theorem projectiveLabel_injective (t : Fin projectiveSpace.numTet) :
    Function.Injective (projectiveLabel t) := fun a b h =>
  projectivePoint_injective t <| OnePoint.coe_injective <| by
    rw [← projectiveLabel_smul, ← projectiveLabel_smul, h]

/-- The translations by `0`, `1`, `2`, `3`. -/
def translationLabel (i : Fin 4) : PSL(2, ℂ) :=
  (translation ((i : ℕ) : ℂ) : SL(2, ℂ))

/-- They send `0` to `0`, `1`, `2`, `3`. -/
theorem translationLabel_smul (i : Fin 4) : (OnePoint.equivProjectivization ℂ).symm
    (translationLabel i • OnePoint.equivProjectivization ℂ ((0 : ℂ) : OnePoint ℂ)) =
      ((i : ℕ) : ℂ) :=
  smul_coe_eq _ (by simp [translation]) (by simp [translation])

/-- The points `0`, `1`, `2`, `3` are different. -/
theorem injective_natCast : Function.Injective fun i : Fin 4 => (((i : ℕ) : ℂ) : OnePoint ℂ) :=
  fun _ _ h => Fin.ext (by exact_mod_cast OnePoint.coe_injective h)

/-- The translations are different. -/
theorem translationLabel_injective : Function.Injective translationLabel := fun i j h =>
  injective_natCast <| (translationLabel_smul i).symm.trans <| by
    rw [h, translationLabel_smul]

/-- The shape of the tetrahedron with the vertices `0`, `1`, `2`, `3` is `3/4`. -/
theorem shape_translationLabel : (PreBloch.shape _ injective_natCast).1 = 3 / 4 := by
  simp [PreBloch.shape, PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
  norm_num

end FurtherNotions

end

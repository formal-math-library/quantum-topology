import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Jet
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The conditions on jets are submersions

The conditions for a degenerate chord, for one whose Hessian has no diagonal, for a degenerate chord
to a point, and for three points of a knot on one line normal to it, are submersions at jets with
different points.  So they are transverse to zero in families that move the jets freely.

## Main results

* `KnotContact.surjective_fderiv_chordMap`, `KnotContact.surjective_fderiv_chordMap_inner`,
  `KnotContact.surjective_fderiv_flatMap`, `KnotContact.surjective_fderiv_footMap`
* `KnotContact.surjective_fderiv_lineMap`, `KnotContact.surjective_fderiv_pointLineMap`
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

theorem contDiff_flatMap : ContDiff ℝ ∞ flatMap := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.1 i := by fun_prop
  have b : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.2 i := by fun_prop
  have d := (a 0).sub (b 0)
  exact ((d.inner ℝ (a 1)).prodMk (d.inner ℝ (b 1))).prodMk ((((a 1).inner ℝ (a 1)).add
    (d.inner ℝ (a 2))).prodMk (((b 1).inner ℝ (b 1)).sub (d.inner ℝ (b 2))))

theorem contDiff_chordMap : ContDiff ℝ ∞ chordMap := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.1 i := by fun_prop
  have b : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.2 i := by fun_prop
  have h := contDiff_flatMap
  exact h.fst.fst.prodMk (h.fst.snd.prodMk
    ((h.snd.fst.mul h.snd.snd).sub (((a 1).inner ℝ (b 1)).pow 2)))

theorem contDiff_chordMap_inner : ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) =>
    (chordMap x, ⟪x.1 0 - x.2 0, x.1 2⟫) := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.1 i := by fun_prop
  have b : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × (Fin 3 → Space) => x.2 i := by fun_prop
  exact contDiff_chordMap.prodMk (((a 0).sub (b 0)).inner ℝ (a 2))

theorem contDiff_footMap : ContDiff ℝ ∞ footMap := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : (Fin 3 → Space) × Space => x.1 i := by fun_prop
  have d := (a 0).sub contDiff_snd
  exact (d.inner ℝ (a 1)).prodMk (((a 1).inner ℝ (a 1)).add (d.inner ℝ (a 2)))

theorem contDiff_lineMap : ContDiff ℝ ∞ lineMap := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ => x.1.1 i := by
    fun_prop
  have b : ∀ i, ContDiff ℝ ∞ fun x : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ => x.1.2 i := by
    fun_prop
  have d := (a 1).sub (a 0)
  exact (((a 2).sub (a 0)).sub (contDiff_snd.smul d)).prodMk
    (contDiff_pi.2 fun i => d.inner ℝ (b i))

theorem contDiff_pointLineMap : ContDiff ℝ ∞ pointLineMap := by
  have a : ∀ i, ContDiff ℝ ∞ fun x : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ =>
    x.1.1 i := by fun_prop
  have b : ∀ i, ContDiff ℝ ∞ fun x : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ =>
    x.1.2 i := by fun_prop
  have d := (a 1).sub (a 0)
  exact ((contDiff_snd.fst.sub (a 0)).sub (contDiff_snd.snd.smul d)).prodMk
    (contDiff_pi.2 fun i => d.inner ℝ (b i))

/-- A map is a submersion at a point if its derivatives along lines take all values. -/
private theorem surjective_of_line {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → V} {x : E} (hF : DifferentiableAt ℝ F x)
    (h : ∀ w, ∃ y, HasDerivAt (fun r : ℝ => F (x + r • y)) w 0) :
    Function.Surjective (fderiv ℝ F x) := fun w => by
  obtain ⟨y, hy⟩ := h w
  exact ⟨y, (hF.hasFDerivAt.hasLineDerivAt y).unique hy⟩

/-- The derivative of a linear function along a line. -/
private theorem hasDerivAt_line {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V) (x y : E) :
    HasDerivAt (fun r : ℝ => L (x + r • y)) (L y) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (L y)).const_add (L x)

/-- The condition for a **degenerate chord** is a submersion where the Hessian has a diagonal entry
other than zero. -/
theorem surjective_fderiv_chordMap {x : (Fin 3 → Space) × (Fin 3 → Space)} (h : x.1 0 ≠ x.2 0)
    (h' : (flatMap x).2 ≠ 0) : Function.Surjective (fderiv ℝ chordMap x) := by
  let a (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let b (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let d := a 0 - b 0
  have e (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := L.differentiableAt (x := x)
  refine surjective_of_line (((e d).inner ℝ (e (a 1))).prodMk
    (((e d).inner ℝ (e (b 1))).prodMk (((((e (a 1)).inner ℝ (e (a 1))).add
      ((e d).inner ℝ (e (a 2)))).mul (((e (b 1)).inner ℝ (e (b 1))).sub
        ((e d).inner ℝ (e (b 2))))).sub (((e (a 1)).inner ℝ (e (b 1))).pow 2)))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h)
  obtain ⟨γ, δ, hγ⟩ : ∃ γ δ : ℝ, γ * ⟪d x, d x⟫ * (flatMap x).2.2 -
      (flatMap x).2.1 * (δ * ⟪d x, d x⟫) = w.2.2 -
        (2 * (w.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫ * (flatMap x).2.2 +
          (flatMap x).2.1 * (2 * (w.2.1 / ⟪d x, d x⟫) * ⟪d x, b 1 x⟫) -
          2 * ⟪a 1 x, b 1 x⟫ * (w.1 / ⟪d x, d x⟫ * ⟪d x, b 1 x⟫ +
            w.2.1 / ⟪d x, d x⟫ * ⟪d x, a 1 x⟫)) := by
    generalize w.2.2 - _ = c
    by_cases hb : (flatMap x).2.2 = 0
    · have ha : (flatMap x).2.1 ≠ 0 := fun ha => h' (Prod.ext ha hb)
      exact ⟨0, -c / ((flatMap x).2.1 * ⟪d x, d x⟫), by field_simp; ring⟩
    · exact ⟨c / (⟪d x, d x⟫ * (flatMap x).2.2), 0, by field_simp; ring⟩
  let y : (Fin 3 → Space) × (Fin 3 → Space) :=
    (![0, (w.1 / ⟪d x, d x⟫) • d x, γ • d x], ![0, (w.2.1 / ⟪d x, d x⟫) • d x, δ • d x])
  have l (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := hasDerivAt_line L x y
  refine ⟨y, (((l d).inner ℝ (l (a 1))).prodMk (((l d).inner ℝ (l (b 1))).prodMk
    (((((l (a 1)).inner ℝ (l (a 1))).add ((l d).inner ℝ (l (a 2)))).mul
      (((l (b 1)).inner ℝ (l (b 1))).sub ((l d).inner ℝ (l (b 2))))).sub
        (((l (a 1)).inner ℝ (l (b 1))).pow 2)))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : a 1 y = (w.1 / ⟪d x, d x⟫) • d x := rfl
  have h2 : a 2 y = γ • d x := rfl
  have k1 : b 1 y = (w.2.1 / ⟪d x, d x⟫) • d x := rfl
  have k2 : b 2 y = δ • d x := rfl
  have ha : (flatMap x).2.1 = ⟪a 1 x, a 1 x⟫ + ⟪d x, a 2 x⟫ := rfl
  have hb : (flatMap x).2.2 = ⟪b 1 x, b 1 x⟫ - ⟪d x, b 2 x⟫ := rfl
  rw [ha, hb] at hγ
  simp only [Pi.add_apply, Pi.sub_apply, zero_smul, add_zero, h0, h1, h2, k1, k2, inner_zero_left,
    real_inner_smul_left, real_inner_smul_right, div_mul_cancel₀ _ hd]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have c1 := real_inner_comm (a 1 x) (d x)
  have c2 := real_inner_comm (b 1 x) (d x)
  simp only [c1, c2] at hγ ⊢
  push_cast
  linear_combination hγ

/-- The condition for a degenerate chord at whose first end the knot is **not curved along the
chord** is a submersion where the first diagonal entry of the Hessian is not zero. -/
theorem surjective_fderiv_chordMap_inner {x : (Fin 3 → Space) × (Fin 3 → Space)}
    (h : x.1 0 ≠ x.2 0) (h' : (flatMap x).2.1 ≠ 0) : Function.Surjective (fderiv ℝ
      (fun x : (Fin 3 → Space) × (Fin 3 → Space) => (chordMap x, ⟪x.1 0 - x.2 0, x.1 2⟫)) x) := by
  let a (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let b (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let d := a 0 - b 0
  have e (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := L.differentiableAt (x := x)
  refine surjective_of_line ((((e d).inner ℝ (e (a 1))).prodMk
    (((e d).inner ℝ (e (b 1))).prodMk (((((e (a 1)).inner ℝ (e (a 1))).add
      ((e d).inner ℝ (e (a 2)))).mul (((e (b 1)).inner ℝ (e (b 1))).sub
        ((e d).inner ℝ (e (b 2))))).sub (((e (a 1)).inner ℝ (e (b 1))).pow 2)))).prodMk
          ((e d).inner ℝ (e (a 2)))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (flatMap x).2.1 * (δ * ⟪d x, d x⟫) = w.2 * (flatMap x).2.2 -
      (w.1.2.2 - (2 * (w.1.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫ * (flatMap x).2.2 +
          (flatMap x).2.1 * (2 * (w.1.2.1 / ⟪d x, d x⟫) * ⟪d x, b 1 x⟫) -
          2 * ⟪a 1 x, b 1 x⟫ * (w.1.1 / ⟪d x, d x⟫ * ⟪d x, b 1 x⟫ +
            w.1.2.1 / ⟪d x, d x⟫ * ⟪d x, a 1 x⟫))) := by
    generalize w.2 * _ - _ = c
    exact ⟨c / ((flatMap x).2.1 * ⟪d x, d x⟫), by field_simp⟩
  let y : (Fin 3 → Space) × (Fin 3 → Space) := (![0, (w.1.1 / ⟪d x, d x⟫) • d x,
    (w.2 / ⟪d x, d x⟫) • d x], ![0, (w.1.2.1 / ⟪d x, d x⟫) • d x, δ • d x])
  have l (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := hasDerivAt_line L x y
  refine ⟨y, ((((l d).inner ℝ (l (a 1))).prodMk (((l d).inner ℝ (l (b 1))).prodMk
    (((((l (a 1)).inner ℝ (l (a 1))).add ((l d).inner ℝ (l (a 2)))).mul
      (((l (b 1)).inner ℝ (l (b 1))).sub ((l d).inner ℝ (l (b 2))))).sub
        (((l (a 1)).inner ℝ (l (b 1))).pow 2)))).prodMk ((l d).inner ℝ (l (a 2)))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : a 1 y = (w.1.1 / ⟪d x, d x⟫) • d x := rfl
  have h2 : a 2 y = (w.2 / ⟪d x, d x⟫) • d x := rfl
  have k1 : b 1 y = (w.1.2.1 / ⟪d x, d x⟫) • d x := rfl
  have k2 : b 2 y = δ • d x := rfl
  have ha : (flatMap x).2.1 = ⟪a 1 x, a 1 x⟫ + ⟪d x, a 2 x⟫ := rfl
  have hb : (flatMap x).2.2 = ⟪b 1 x, b 1 x⟫ - ⟪d x, b 2 x⟫ := rfl
  rw [ha, hb] at hδ
  simp only [Pi.add_apply, Pi.sub_apply, zero_smul, add_zero, h0, h1, h2, k1, k2, inner_zero_left,
    real_inner_smul_left, real_inner_smul_right, div_mul_cancel₀ _ hd]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  have c1 := real_inner_comm (a 1 x) (d x)
  have c2 := real_inner_comm (b 1 x) (d x)
  simp only [c1, c2] at hδ ⊢
  push_cast
  linear_combination -hδ

/-- The condition for a chord whose Hessian has **no diagonal** is a submersion. -/
theorem surjective_fderiv_flatMap {x : (Fin 3 → Space) × (Fin 3 → Space)} (h : x.1 0 ≠ x.2 0) :
    Function.Surjective (fderiv ℝ flatMap x) := by
  let a (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let b (i : Fin 3) : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  let d := a 0 - b 0
  have e (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := L.differentiableAt (x := x)
  refine surjective_of_line ((((e d).inner ℝ (e (a 1))).prodMk
    ((e d).inner ℝ (e (b 1)))).prodMk
      ((((e (a 1)).inner ℝ (e (a 1))).add ((e d).inner ℝ (e (a 2)))).prodMk
        (((e (b 1)).inner ℝ (e (b 1))).sub ((e d).inner ℝ (e (b 2)))))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h)
  let y : (Fin 3 → Space) × (Fin 3 → Space) :=
    (![0, (w.1.1 / ⟪d x, d x⟫) • d x,
        ((w.2.1 - 2 * (w.1.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫) / ⟪d x, d x⟫) • d x],
      ![0, (w.1.2 / ⟪d x, d x⟫) • d x,
        ((2 * (w.1.2 / ⟪d x, d x⟫) * ⟪d x, b 1 x⟫ - w.2.2) / ⟪d x, d x⟫) • d x])
  have l (L : (Fin 3 → Space) × (Fin 3 → Space) →L[ℝ] Space) := hasDerivAt_line L x y
  refine ⟨y, ((((l d).inner ℝ (l (a 1))).prodMk ((l d).inner ℝ (l (b 1)))).prodMk
    ((((l (a 1)).inner ℝ (l (a 1))).add ((l d).inner ℝ (l (a 2)))).prodMk
      (((l (b 1)).inner ℝ (l (b 1))).sub ((l d).inner ℝ (l (b 2)))))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : a 1 y = (w.1.1 / ⟪d x, d x⟫) • d x := rfl
  have h2 : a 2 y = ((w.2.1 - 2 * (w.1.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫) / ⟪d x, d x⟫) • d x := rfl
  have k1 : b 1 y = (w.1.2 / ⟪d x, d x⟫) • d x := rfl
  have k2 : b 2 y = ((2 * (w.1.2 / ⟪d x, d x⟫) * ⟪d x, b 1 x⟫ - w.2.2) / ⟪d x, d x⟫) • d x := rfl
  simp only [zero_smul, add_zero, h0, h1, h2, k1, k2, inner_zero_left, real_inner_smul_left,
    real_inner_smul_right, div_mul_cancel₀ _ hd, real_inner_comm (d x)]
  exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- The condition for a degenerate chord **to a point** is a submersion. -/
theorem surjective_fderiv_footMap {x : (Fin 3 → Space) × Space} (h : x.1 0 ≠ x.2) :
    Function.Surjective (fderiv ℝ footMap x) := by
  let a (i : Fin 3) : (Fin 3 → Space) × Space →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let d := a 0 - ContinuousLinearMap.snd ℝ _ _
  have e (L : (Fin 3 → Space) × Space →L[ℝ] Space) := L.differentiableAt (x := x)
  refine surjective_of_line (((e d).inner ℝ (e (a 1))).prodMk
    (((e (a 1)).inner ℝ (e (a 1))).add ((e d).inner ℝ (e (a 2))))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h)
  let y : (Fin 3 → Space) × Space :=
    (![0, (w.1 / ⟪d x, d x⟫) • d x,
      ((w.2 - 2 * (w.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫) / ⟪d x, d x⟫) • d x], 0)
  have l (L : (Fin 3 → Space) × Space →L[ℝ] Space) := hasDerivAt_line L x y
  refine ⟨y, (((l d).inner ℝ (l (a 1))).prodMk
    (((l (a 1)).inner ℝ (l (a 1))).add ((l d).inner ℝ (l (a 2))))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : a 1 y = (w.1 / ⟪d x, d x⟫) • d x := rfl
  have h2 : a 2 y = ((w.2 - 2 * (w.1 / ⟪d x, d x⟫) * ⟪d x, a 1 x⟫) / ⟪d x, d x⟫) • d x := rfl
  simp only [zero_smul, add_zero, h0, h1, h2, inner_zero_left, real_inner_smul_left,
    real_inner_smul_right, div_mul_cancel₀ _ hd, real_inner_comm (d x)]
  exact Prod.ext rfl (by ring)

/-- The condition for **three points** on one line normal to a knot is a submersion. -/
theorem surjective_fderiv_lineMap {x : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ}
    (h : x.1.1 0 ≠ x.1.1 1) : Function.Surjective (fderiv ℝ lineMap x) := by
  let a (i : Fin 3) : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))
  let b (i : Fin 3) : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))
  let t : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  let d := a 1 - a 0
  have e (L : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ →L[ℝ] Space) := L.differentiableAt (x := x)
  refine surjective_of_line ((((e (a 2)).sub (e (a 0))).sub
    ((t.differentiableAt (x := x)).smul (e d))).prodMk
      (differentiableAt_pi.2 fun i => (e d).inner ℝ (e (b i)))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h.symm)
  let y : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ :=
    ((![0, 0, w.1], fun i => (w.2 i / ⟪d x, d x⟫) • d x), 0)
  have l (L : ((Fin 3 → Space) × (Fin 3 → Space)) × ℝ →L[ℝ] Space) := hasDerivAt_line L x y
  refine ⟨y, ((((l (a 2)).sub (l (a 0))).sub ((hasDerivAt_line t x y).smul (l d))).prodMk
    (hasDerivAt_pi.2 fun i => (l d).inner ℝ (l (b i)))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : a 2 y - a 0 y = w.1 := sub_zero w.1
  have h2 : t y = 0 := rfl
  have h3 (i : Fin 3) : b i y = (w.2 i / ⟪d x, d x⟫) • d x := rfl
  simp only [zero_smul, smul_zero, add_zero, sub_zero, h0, h1, h2, h3, inner_zero_left,
    real_inner_smul_right, div_mul_cancel₀ _ hd]

/-- The condition for two points of a knot and a **given point** on one line normal to it is a
submersion. -/
theorem surjective_fderiv_pointLineMap {x : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ}
    (h : x.1.1 0 ≠ x.1.1 1) : Function.Surjective (fderiv ℝ pointLineMap x) := by
  let a (i : Fin 2) : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))
  let b (i : Fin 2) : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))
  let c : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let t : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let d := a 1 - a 0
  have e (L : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] Space) :=
    L.differentiableAt (x := x)
  refine surjective_of_line ((((e c).sub (e (a 0))).sub
    ((t.differentiableAt (x := x)).smul (e d))).prodMk
      (differentiableAt_pi.2 fun i => (e d).inner ℝ (e (b i)))) fun w => ?_
  have hd : ⟪d x, d x⟫ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 h.symm)
  let y : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ :=
    ((0, fun i => (w.2 i / ⟪d x, d x⟫) • d x), w.1, 0)
  have l (L : ((Fin 2 → Space) × (Fin 2 → Space)) × Space × ℝ →L[ℝ] Space) :=
    hasDerivAt_line L x y
  refine ⟨y, ((((l c).sub (l (a 0))).sub ((hasDerivAt_line t x y).smul (l d))).prodMk
    (hasDerivAt_pi.2 fun i => (l d).inner ℝ (l (b i)))).congr_deriv ?_⟩
  have h0 : d y = 0 := sub_self (0 : Space)
  have h1 : c y - a 0 y = w.1 := sub_zero w.1
  have h2 : t y = 0 := rfl
  have h3 (i : Fin 2) : b i y = (w.2 i / ⟪d x, d x⟫) • d x := rfl
  simp only [zero_smul, smul_zero, add_zero, sub_zero, h0, h1, h2, h3, inner_zero_left,
    real_inner_smul_right, div_mul_cancel₀ _ hd]

end KnotContact

end

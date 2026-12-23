/-
Radial legs of a coupon are continued by vertical lines of a shell.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootCube
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellTangle

/-!
# Longer radial legs

The vertical lines of the cube become rays in the coordinates of a shell.  So radial legs of a
coupon that become longer are continued by the vertical lines over a boundary.

## Main results

* `FurtherNotions.RelativeHandlebody.map_cylinder_shellBox`: vertical lines in the coordinates of a
  shell.
* `FurtherNotions.RelativeHandlebody.footFigure_eq_sup`: longer radial legs.
-/

open CategoryTheory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {C : Type*} [Category* C]

/-- The part of a ray at the distances in a union is the union of the parts. -/
theorem rayFigure_union (H : ℝ) (p : Space) (r : ℝ) (d : Space) (I J : Set ℝ) (σ : ℝ) (X : C) :
    rayFigure H p r d (I ∪ J) σ X = rayFigure H p r d I σ X ⊔ rayFigure H p r d J σ X := by
  refine Prod.ext (Set.ext fun z => ?_) (union_self _).symm
  constructor
  · rintro ⟨ρ, hρ | hρ, h⟩
    · exact Or.inl ⟨ρ, hρ, h⟩
    · exact Or.inr ⟨ρ, hρ, h⟩
  · rintro (⟨ρ, hρ, h⟩ | ⟨ρ, hρ, h⟩)
    · exact ⟨ρ, Or.inl hρ, h⟩
    · exact ⟨ρ, Or.inr hρ, h⟩

/-- **Vertical lines become rays** in the coordinates of a shell. -/
theorem map_cylinder_shellBox {H : ℝ} {p : Space} {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hab : a < b) {S : Boundary C} (hS : S.IsCentred) (top : Bool) :
    S.cylinder.map (fun q => toCube H (p + r • shellBox top a b q)) =
      ⨆ j, rayFigure H p r (boxDirection top (1 / 2, (S.pointList.get j).1.2)) (Icc a b)
        (outward top * outward (S.pointList.get j).2.2.2) (S.pointList.get j).2.2.1 := by
  have hT : Differentiable ℝ (toCube H) := (contDiff_toCube H).differentiable (by simp)
  have hD : ∀ q w, fderiv ℝ (fun q => toCube H (p + r • shellBox top a b q)) q w =
      r • fderiv ℝ (toCube H) (p + r • shellBox top a b q) (fderiv ℝ (shellBox top a b) q w) := by
    intro q w
    have h1 := (hT (p + r • shellBox top a b q)).hasFDerivAt.comp q
      ((((contDiff_shellBox top a b).differentiable (by simp) q).hasFDerivAt.const_smul
        r).const_add p)
    rw [HasFDerivAt.fderiv (f := fun q => toCube H (p + r • shellBox top a b q)) h1]
    exact map_smul (fderiv ℝ (toCube H) _) r _
  -- the frames of the lines in the coordinates of the shell
  have hframe : ∀ y t, ∃ c > (0 : ℝ), ∃ m > (0 : ℝ), ∃ k : ℝ,
      (∀ x, fderiv ℝ (shellBox top a b) (1 / 2, y, t) (0, 0, x) =
        (x * c * outward top) • boxDirection top (1 / 2, y)) ∧
      ∀ x w, fderiv ℝ (shellBox top a b) (1 / 2, y, t) (x, 0, w) =
        (x * m) • EuclideanSpace.single 1 (-1) +
          (x * k + w * c * outward top) • boxDirection top (1 / 2, y) := by
    intro y t
    obtain ⟨c, hc, h1⟩ := exists_fderiv_shellBox_eq top ha hab (1 / 2, y, t)
    obtain ⟨l, h3⟩ : ∃ l : ℝ, boxVector top (1 / 2, y) = l • boxDirection top (1 / 2, y) :=
      ⟨_, (smul_inv_smul₀ (sqrt_box_pos (1 / 2, y)).ne' _).symm⟩
    have h4 : (!₂[4 * 0, -(4 * 1), 0] : Space) = (4 : ℝ) • EuclideanSpace.single 1 (-1) := by
      ext i
      fin_cases i <;> simp
    refine ⟨c, hc, boxFactor top a b (1 / 2, y, t) * 4, mul_pos (boxFactor_pos top a b _) four_pos,
      fderiv ℝ (boxFactor top a b) (1 / 2, y, t) (1, 0, 0) * l, h1, fun x w => ?_⟩
    have h5 : ((x, 0, w) : ℝ × ℝ × ℝ) = x • (1, 0, 0) + (0, 0, w) := by simp
    rw [h5, map_add, map_smul, h1, fderiv_shellBox, h4, h3]
    module
  have hrad : ∀ y t, p + r • shellBox top a b (1 / 2, y, t) =
      p + (r * ‖shellBox top a b (1 / 2, y, t)‖) • boxDirection top (1 / 2, y) := fun y t => by
    rw [norm_shellBox, mul_smul]
    rfl
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [Prod.fst_iSup]
    constructor
    · rintro ⟨_, ⟨s, hs, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (S.mem_pointList.2 hs)
      obtain ⟨h1, h2⟩ := hS _ hs
      obtain ⟨c, hc, m, hm, k, h3, h4⟩ := hframe (S.pointList.get j).1.2 t
      refine mem_iUnion.2 ⟨j, _, (norm_shellBox_mem_Icc_iff (top := top) (q := (1 / 2,
        (S.pointList.get j).1.2, t)) ha hab).2 ht, r * (x * c), by positivity, r * (y * m),
          by positivity, r * (y * k + w * c * outward top), ?_⟩
      simp only [hD, h1, h2, mul_one, mul_zero, h3, h4, ← hrad, map_smul, map_add, smul_smul,
        smul_add]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      dsimp only
      congr 1
      ring
    · intro hz
      obtain ⟨j, ρ, hρ, x, hx, y, hy, e, rfl⟩ := mem_iUnion.1 hz
      have hs := S.mem_pointList.1 (List.get_mem S.pointList j)
      obtain ⟨h1, h2⟩ := hS _ hs
      obtain ⟨t, ht⟩ : ∃ t, ‖shellBox top a b (1 / 2, (S.pointList.get j).1.2, t)‖ = ρ := by
        obtain ⟨t, ht⟩ := exists_boxRadius_eq ha hab (ha.trans_le hρ.1)
        cases top
        · exact ⟨1 - t, by rw [norm_shellBox, if_neg Bool.false_ne_true, boxRadius_comm,
            sub_sub_cancel, ht]⟩
        · exact ⟨t, by rw [norm_shellBox, if_pos rfl, ht]⟩
      obtain ⟨c, hc, m, hm, k, h3, h4⟩ := hframe (S.pointList.get j).1.2 t
      refine ⟨_, ⟨_, hs, t, (norm_shellBox_mem_Icc_iff (top := top) (q := (1 / 2,
        (S.pointList.get j).1.2, t)) ha hab).1 (ht ▸ hρ), x / (r * c), by positivity, y / (r * m),
          by positivity, (e / r - y / (r * m) * k) / c * outward top, rfl⟩, ?_⟩
      simp only [hD, h1, h2, mul_one, mul_zero, h3, h4, hrad, ht, map_smul, map_add, smul_smul,
        smul_add]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · dsimp only
        congr 1
        field_simp
      · dsimp only
        congr 2
        · field_simp
        · field_simp
          linear_combination (m * e - y * k) * outward_mul_self top
  · rw [Prod.snd_iSup]
    simp [Figure.map, Boundary.cylinder, rayFigure]

/-- Radial legs that become longer are continued by vertical lines of the shell. -/
theorem footFigure_eq_sup {H : ℝ} {p : Space} {r c a b b' : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hca : c ≤ a) (hab : a < b) {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (top : Bool) (u : Arrow C) :
    footFigure H p r c (fun d => if d = top then b else b') A B u =
      footFigure H p r c (fun d => if d = top then a else b') A B u ⊔
        (if top then B else A).cylinder.map fun q => toCube H (p + r • shellBox top a b q) := by
  have h1 : Icc c b = Icc c a ∪ Icc a b := (Icc_union_Icc_eq_Icc hca hab.le).symm
  rw [map_cylinder_shellBox hr (hc.trans_le hca) hab (by cases top <;> assumption) top]
  cases top
  · simp only [footFigure, iSup_bool_eq, if_true, Bool.true_eq_false, if_false, h1,
      rayFigure_union, iSup_sup_eq]
    ac_rfl
  · simp only [footFigure, iSup_bool_eq, if_true, Bool.false_eq_true, if_false, h1,
      rayFigure_union, iSup_sup_eq]
    ac_rfl

end FurtherNotions.RelativeHandlebody

end

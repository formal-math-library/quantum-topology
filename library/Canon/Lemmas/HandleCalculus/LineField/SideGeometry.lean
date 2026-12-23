/-
The geometry of the models seen from a sheet, in four coordinates.
-/
import Canon.Lemmas.HandleCalculus.LineField.SideModel
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Geometry of the side models

A point of four-space has a point of the plane of the sheet, and for `σ = ± 1` a side coordinate,
the normal coordinate less `σ φ`, which vanishes on the sheet and on the sheets on that side.  The
sheet less its edges is the core; at an edge point other than a vertex the model is two graphs.

## Main results

* `HandleCalculus.LineField.eventually_eq_zero_of_mem_sheetCore`: near the core.
* `HandleCalculus.LineField.exists_ball_frontier`: near an edge of the sheet.
-/

noncomputable section

open Set Metric Filter Topology

namespace HandleCalculus.LineField

/-- The first three coordinates. -/
def spacePart (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![q 0, q 1, q 2]

/-- The first two coordinates. -/
def planeCoord (q : Fin 4 → ℝ) : ℂ :=
  ⟨q 0, q 1⟩

/-- The point of the plane of the sheet over `u`. -/
def sheetPoint (u : ℂ) : Fin 4 → ℝ :=
  ![u.re, u.im, 0, 0]

/-- The point over `u` of the graph of `σ φ` in the hyperplane. -/
def graphPoint (κ : Fin 3) (σ : ℝ) (u : ℂ) : Fin 4 → ℝ :=
  ![u.re, u.im, σ * sideFun κ u, 0]

/-- The normal coordinate less `σ φ`. -/
def sideCoord (κ : Fin 3) (σ : ℝ) (q : Fin 4 → ℝ) : ℂ :=
  ⟨q 2 - σ * sideFun κ (planeCoord q), q 3⟩

/-- The sheet less its edges, in the plane. -/
def sheetCore (κ : Fin 3) : Set ℂ :=
  {u | κ = 0 ∨ κ = 1 ∧ 0 < u.re ∨ κ = 2 ∧ 0 < u.re ∧ 0 < u.im}

/-- The plane point of the first three coordinates. -/
theorem planePart_spacePart (q : Fin 4 → ℝ) : planePart (spacePart q) = planeCoord q := rfl

/-- The plane point of a point over `u`. -/
@[simp]
theorem planeCoord_sheetPoint (u : ℂ) : planeCoord (sheetPoint u) = u := rfl

/-- The plane point of a point of a graph over `u`. -/
@[simp]
theorem planeCoord_graphPoint (κ : Fin 3) (σ : ℝ) (u : ℂ) :
    planeCoord (graphPoint κ σ u) = u := rfl

/-- The plane point is continuous. -/
theorem continuous_planeCoord : Continuous planeCoord :=
  (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_apply (0 : Fin 4)).prodMk (continuous_apply (1 : Fin 4)))).congr fun q => by
      apply Complex.ext <;> simp [planeCoord]

/-- The points over the plane depend continuously on the plane point. -/
theorem continuous_sheetPoint : Continuous sheetPoint := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [sheetPoint] <;> fun_prop

/-- The graphs are continuous. -/
theorem continuous_graphPoint (κ : Fin 3) (σ : ℝ) : Continuous (graphPoint κ σ) := by
  refine continuous_pi fun i => ?_
  have h := continuous_sideFun κ
  fin_cases i <;> simp [graphPoint] <;> fun_prop

/-- The side coordinate is continuous. -/
theorem continuous_sideCoord (κ : Fin 3) (σ : ℝ) : Continuous (sideCoord κ σ) :=
  (Complex.equivRealProdCLM.symm.continuous.comp (((continuous_apply (2 : Fin 4)).sub
    ((continuous_const (y := σ)).mul ((continuous_sideFun κ).comp continuous_planeCoord))).prodMk
      (continuous_apply (3 : Fin 4)))).congr fun q => by
        apply Complex.ext <;> simp [sideCoord]

/-- A side coordinate vanishes exactly on the graph. -/
theorem sideCoord_eq_zero_iff {κ : Fin 3} {σ : ℝ} {q : Fin 4 → ℝ} :
    sideCoord κ σ q = 0 ↔ q 2 = σ * sideFun κ (planeCoord q) ∧ q 3 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Complex.ext_iff] at h
    exact ⟨sub_eq_zero.1 h.1, h.2⟩
  · exact Complex.ext (sub_eq_zero.2 h.1) h.2

/-- The graphs of `± φ` lie in the model. -/
theorem spacePart_graphPoint_mem (κ : Fin 3) {σ : ℝ} (hσ : |σ| = 1) (u : ℂ) :
    spacePart (graphPoint κ σ u) ∈ sideModel κ := by
  refine Or.inl ?_
  show |σ * sideFun κ u| = -sideFun κ u
  rw [abs_mul, hσ, one_mul, abs_of_nonpos (sideFun_nonpos κ u)]

/-- The core is open. -/
theorem isOpen_sheetCore (κ : Fin 3) : IsOpen (sheetCore κ) := by
  fin_cases κ
  · simp [sheetCore]
  · simpa [sheetCore] using isOpen_lt continuous_const Complex.continuous_re
  · simpa [sheetCore, ofPred_and] using (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)

/-- The core is convex. -/
theorem convex_sheetCore (κ : Fin 3) : Convex ℝ (sheetCore κ) := by
  fin_cases κ
  · simp [sheetCore, convex_univ]
  · simpa [sheetCore] using convex_halfSpace_re_gt 0
  · simpa [sheetCore, ofPred_and] using (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)

/-- The function vanishes on the core. -/
theorem sideFun_eq_zero_of_mem_sheetCore {κ : Fin 3} {u : ℂ} (hu : u ∈ sheetCore κ) :
    sideFun κ u = 0 := by
  rw [sideFun_eq_zero_iff]
  rcases hu with h | ⟨h, h1⟩ | ⟨h, h1, h2⟩
  exacts [.inl h, .inr (.inl ⟨h, h1.le⟩), .inr (.inr ⟨h, h1.le, h2.le⟩)]

/-- Moving diagonally forwards from the sheet leads into the core. -/
theorem add_diagonal_mem_sheetCore {κ : Fin 3} {u : ℂ} (hu : sideFun κ u = 0) {t : ℝ}
    (ht : 0 < t) : u + ⟨t, t⟩ ∈ sheetCore κ := by
  rw [sideFun_eq_zero_iff] at hu
  rcases hu with h | ⟨h, h1⟩ | ⟨h, h1, h2⟩
  exacts [.inl h, .inr (.inl ⟨h, by simp; linarith⟩),
    .inr (.inr ⟨h, by simp; linarith, by simp; linarith⟩)]

/-- Moving diagonally backwards from outside the core leaves the sheet. -/
theorem sideFun_sub_diagonal_neg {κ : Fin 3} {u : ℂ} (hn : u ∉ sheetCore κ) {t : ℝ} (ht : 0 < t) :
    sideFun κ (u - ⟨t, t⟩) < 0 := by
  refine lt_of_le_of_ne (sideFun_nonpos κ _) fun h0 => hn ?_
  have := add_diagonal_mem_sheetCore h0 ht
  rwa [sub_add_cancel] at this

/-- Near a point of the core the model is the plane. -/
theorem eventually_eq_zero_of_mem_sheetCore {κ : Fin 3} {u : ℂ} (hu : u ∈ sheetCore κ) :
    ∀ᶠ q in 𝓝 (sheetPoint u),
      planeCoord q ∈ sheetCore κ ∧ (spacePart q ∈ sideModel κ → q 2 = 0) := by
  filter_upwards [continuous_planeCoord.continuousAt.preimage_mem_nhds
    ((isOpen_sheetCore κ).mem_nhds (show planeCoord (sheetPoint u) ∈ _ from hu))] with q hq
  refine ⟨hq, ?_⟩
  rintro (h | ⟨hκ, h01, h⟩)
  · rw [planePart_spacePart, sideFun_eq_zero_of_mem_sheetCore hq, neg_zero] at h
    exact abs_eq_zero.1 h
  · rcases hq with e | ⟨e, -⟩ | ⟨-, h0, -⟩
    · exact absurd (hκ.symm.trans e) (by decide)
    · exact absurd (hκ.symm.trans e) (by decide)
    · have h' : |q 2| ≤ -2 * q 0 := h
      have : 0 < q 0 := h0
      linarith [abs_nonneg (q 2)]

/-- Near an edge point of the sheet other than a vertex the model is the two graphs, over a
convex domain off the sheet. -/
theorem exists_ball_frontier {κ : Fin 3} {u : ℂ} (hu : sideFun κ u = 0) (hn : u ∉ sheetCore κ)
    (hv : κ = 2 → u ≠ 0) :
    ∃ r > 0, Convex ℝ (ball u r ∩ {v | sideFun κ v < 0}) ∧
      ∀ q : Fin 4 → ℝ, planeCoord q ∈ ball u r →
        (spacePart q ∈ sideModel κ ↔ |q 2| = -sideFun κ (planeCoord q)) := by
  rw [sideFun_eq_zero_iff] at hu
  rcases hu with h | ⟨h, h1⟩ | ⟨h, h1, h2⟩
  · exact absurd (Or.inl h) hn
  · subst h
    refine ⟨1, one_pos, ?_, fun q _ => ⟨?_, Or.inl⟩⟩
    · refine (convex_ball u 1).inter ?_
      have he : {v | sideFun 1 v < 0} = {v : ℂ | v.re < 0} := by
        ext v
        simp only [sideFun, mem_ofPred_eq, Fin.isValue, Matrix.cons_val]
        rcases le_or_gt 0 v.re with h | h
        · simp [min_eq_left h, h.not_gt]
        · rw [min_eq_right h.le]
          constructor <;> intro <;> linarith
      rw [he]
      exact convex_halfSpace_re_lt 0
    · rintro (h | ⟨h, -⟩)
      exacts [h, absurd h (by decide)]
  · subst h
    have hu0 : 0 < u.re ∧ u.im = 0 ∨ u.re = 0 ∧ 0 < u.im := by
      rcases h1.lt_or_eq with a | a <;> rcases h2.lt_or_eq with b | b
      · exact absurd (Or.inr (Or.inr ⟨rfl, a, b⟩)) hn
      · exact Or.inl ⟨a, b.symm⟩
      · exact Or.inr ⟨a.symm, b⟩
      · exact absurd (Complex.ext a.symm b.symm) (hv rfl)
    have key : ∀ r : ℝ, ∀ q : Fin 4 → ℝ, planeCoord q ∈ ball u r →
        |q 0 - u.re| < r ∧ |q 1 - u.im| < r := fun r q hq => by
      rw [mem_ball_iff_norm] at hq
      exact ⟨(Complex.abs_re_le_norm (planeCoord q - u)).trans_lt hq,
        (Complex.abs_im_le_norm (planeCoord q - u)).trans_lt hq⟩
    rcases hu0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨u.re / 2, half_pos ha, ?_, fun q hq => ⟨?_, Or.inl⟩⟩
      · have he : ball u (u.re / 2) ∩ {v | sideFun 2 v < 0} =
            ball u (u.re / 2) ∩ {v | v.im < 0} := by
          ext v
          simp only [mem_inter_iff, mem_ball_iff_norm, mem_ofPred_eq, and_congr_right_iff]
          intro hv'
          have := abs_lt.1 ((Complex.abs_re_le_norm (v - u)).trans_lt hv')
          simp at this
          have hre : 0 < v.re := by linarith
          simp only [sideFun, Fin.isValue, Matrix.cons_val]
          constructor <;> intro h
          · by_contra hle
            push Not at hle
            rw [min_eq_left (le_min hre.le hle)] at h
            simp at h
          · linarith [min_le_right (0 : ℝ) (min v.re v.im), min_le_right v.re v.im]
        rw [he]
        exact (convex_ball _ _).inter (convex_halfSpace_im_lt 0)
      · rintro (h | ⟨-, h01, h⟩)
        · exact h
        · obtain ⟨k0, -⟩ := key _ q hq
          have h' : |q 2| ≤ -2 * q 0 := h
          linarith [abs_lt.1 k0, abs_nonneg (q 2)]
    · refine ⟨u.im / 2, half_pos hb, ?_, fun q hq => ⟨?_, Or.inl⟩⟩
      · have he : ball u (u.im / 2) ∩ {v | sideFun 2 v < 0} =
            ball u (u.im / 2) ∩ {v | v.re < 0} := by
          ext v
          simp only [mem_inter_iff, mem_ball_iff_norm, mem_ofPred_eq, and_congr_right_iff]
          intro hv'
          have := abs_lt.1 ((Complex.abs_im_le_norm (v - u)).trans_lt hv')
          simp at this
          have him : 0 < v.im := by linarith
          simp only [sideFun, Fin.isValue, Matrix.cons_val]
          constructor <;> intro h
          · by_contra hle
            push Not at hle
            rw [min_eq_left (le_min hle him.le)] at h
            simp at h
          · linarith [min_le_right (0 : ℝ) (min v.re v.im), min_le_left v.re v.im]
        rw [he]
        exact (convex_ball _ _).inter (convex_halfSpace_re_lt 0)
      · rintro (h | ⟨-, h01, h⟩)
        · exact h
        · obtain ⟨-, k1⟩ := key _ q hq
          have h' : |q 2| ≤ -2 * q 0 := h
          have h01' : q 0 = q 1 := h01
          linarith [abs_lt.1 k1, abs_nonneg (q 2)]

/-- The model is a cone. -/
theorem smul_mem_sideModel_iff {κ : Fin 3} {δ : ℝ} (hδ : 0 < δ) {x : Fin 3 → ℝ} :
    δ • x ∈ sideModel κ ↔ x ∈ sideModel κ := by
  have hφ : sideFun κ (planePart (δ • x)) = δ * sideFun κ (planePart x) := by
    have hm : ∀ a b : ℝ, min (δ * a) (δ * b) = δ * min a b := fun a b =>
      (mul_min_of_nonneg a b hδ.le).symm
    have h0 : ∀ a : ℝ, min 0 (δ * a) = δ * min 0 a := fun a => by
      simpa using hm 0 a
    fin_cases κ <;> simp [sideFun, planePart, hm, h0] <;> ring
  simp only [sideModel, mem_ofPred_eq, hφ, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ,
    ← mul_neg, mul_right_inj' hδ.ne', show -2 * (δ * x 0) = δ * (-2 * x 0) by ring,
    mul_le_mul_iff_right₀ hδ]

end HandleCalculus.LineField

end

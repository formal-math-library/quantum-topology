/-
Rays in the models seen from a sheet, and the reflection of a sheet.
-/
import Canon.Lemmas.HandleCalculus.LineField.SideGeometry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rays in the side models

A segment in a model that starts in the sheet stays in it when it starts in the core and does not
pass through a vertex; when it starts at an edge other than a vertex it stays in the sheet or on
one of the two graphs beside it.  The reflection that reverses the sheet and the last coordinate
keeps each model and has determinant one.

## Main results

* `HandleCalculus.LineField.eq_zero_of_ray_core`: rays from the core.
* `HandleCalculus.LineField.exists_side_of_ray`: rays from an edge.
* `HandleCalculus.LineField.det_sheetFlip`: the reflection is positive.
-/

noncomputable section

open Set Filter Topology

namespace HandleCalculus.LineField

variable {κ : Fin 3} {u : ℂ} {d : Fin 4 → ℝ}

/-- The coordinates along a segment from a point of the plane of the sheet. -/
theorem ray_apply (u : ℂ) (d : Fin 4 → ℝ) (τ : ℝ) :
    (sheetPoint u + τ • d) 0 = u.re + τ * d 0 ∧ (sheetPoint u + τ • d) 1 = u.im + τ * d 1 ∧
      (sheetPoint u + τ • d) 2 = τ * d 2 ∧ (sheetPoint u + τ • d) 3 = τ * d 3 := by
  simp [sheetPoint]

/-- The function of the vertex model. -/
theorem sideFun_two (q : Fin 4 → ℝ) :
    sideFun 2 (planeCoord q) = 2 * min 0 (min (q 0) (q 1)) := rfl

/-- A point of the middle of the vertex model off the sheet has two negative equal coordinates. -/
theorem eq_and_neg_of_mem_sideModel_two {q : Fin 4 → ℝ} (hm : spacePart q ∈ sideModel 2)
    (h2 : q 2 = 0) (hφ : sideFun 2 (planeCoord q) ≠ 0) : q 0 = q 1 ∧ q 0 < 0 := by
  rcases hm with e | ⟨-, e, hle⟩
  · have e' : |q 2| = -sideFun 2 (planeCoord q) := e
    rw [h2, abs_zero] at e'
    exact absurd (by linarith) hφ
  · have e' : q 0 = q 1 := e
    refine ⟨e', not_le.1 fun h0 => hφ ?_⟩
    rw [sideFun_two, ← e', min_self, min_eq_left h0, mul_zero]

/-- In the vertex model a segment in the plane of the sheet that starts at a point other than the
vertex and avoids the vertex stays in the sheet. -/
theorem sideFun_two_eq_zero_of_ray (hu : sideFun 2 u = 0)
    (hm : ∀ τ ∈ Ioc (0 : ℝ) 1, spacePart (sheetPoint u + τ • d) ∈ sideModel 2)
    (h2 : d 2 = 0) (h3 : d 3 = 0) (hu0 : u ≠ 0)
    (hz : ∀ τ ∈ Ioc (0 : ℝ) 1, sheetPoint u + τ • d ≠ 0) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    sideFun 2 (planeCoord (sheetPoint u + τ • d)) = 0 := by
  by_contra hφ
  have hc : Continuous fun σ : ℝ => sideFun 2 (planeCoord (sheetPoint u + σ • d)) :=
    (continuous_sideFun 2).comp (continuous_planeCoord.comp (by fun_prop))
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ Ioo (0 : ℝ) τ,
      sideFun 2 (planeCoord (sheetPoint u + a • d)) ≠ 0 := by
    have := ((hc.continuousAt.eventually_ne hφ).filter_mono
      (nhdsWithin_le_nhds (s := Iio τ))).and (Ioo_mem_nhdsLT hτ.1)
    obtain ⟨a, h1, h2⟩ := this.exists
    exact ⟨a, h2, h1⟩
  have hp : ∀ σ : ℝ, (sheetPoint u + σ • d) 2 = 0 := fun σ => by
    rw [(ray_apply u d σ).2.2.1, h2, mul_zero]
  obtain ⟨e1, n1⟩ := eq_and_neg_of_mem_sideModel_two (hm τ hτ) (hp τ) hφ
  obtain ⟨e2, -⟩ := eq_and_neg_of_mem_sideModel_two (hm a ⟨ha.1, ha.2.le.trans hτ.2⟩) (hp a) hne
  rw [(ray_apply u d _).1, (ray_apply u d _).2.1] at e1 e2
  rw [(ray_apply u d _).1] at n1
  have hd : d 0 = d 1 := by
    have : (τ - a) * (d 0 - d 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith [ha.2]
    · linarith
  have he : u.re = u.im := by rw [hd] at e1; linarith
  obtain ⟨h0, h1⟩ : 0 ≤ u.re ∧ 0 ≤ u.im := by
    rcases (sideFun_eq_zero_iff 2 u).1 hu with h | ⟨h, -⟩ | ⟨-, h⟩
    exacts [absurd h (by decide), absurd h (by decide), h]
  have hupos : 0 < u.re := lt_of_le_of_ne h0 fun e => hu0 (Complex.ext e.symm (by rw [← he, ← e]; rfl))
  have hd0 : d 0 < 0 := by nlinarith [hτ.1]
  refine hz (-u.re / d 0) ⟨div_pos_of_neg_of_neg (by linarith) hd0, ?_⟩ ?_
  · refine le_trans ?_ hτ.2
    rw [div_le_iff_of_neg hd0]
    linarith
  · have hcancel : -u.re / d 0 * d 0 = -u.re := div_mul_cancel₀ _ hd0.ne
    obtain ⟨r0, r1, r2, r3⟩ := ray_apply u d (-u.re / d 0)
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
    · rw [r0, hcancel, add_neg_cancel]
    · rw [r1, ← hd, hcancel, he, add_neg_cancel]
    · rw [r2, h2, mul_zero]
    · rw [r3, h3, mul_zero]

/-- Away from the vertex model a point of the model in the plane lies in the sheet. -/
theorem sideFun_eq_zero_of_mem_sideModel (hκ : κ ≠ 2) {q : Fin 4 → ℝ}
    (hm : spacePart q ∈ sideModel κ) (h2 : q 2 = 0) : sideFun κ (planeCoord q) = 0 := by
  rcases hm with e | ⟨h, -⟩
  · have e' : |q 2| = -sideFun κ (planeCoord q) := e
    rw [h2, abs_zero] at e'
    linarith
  · exact absurd h hκ

/-- A segment in the model from the core that avoids the vertex stays in the sheet. -/
theorem eq_zero_of_ray_core (hu : u ∈ sheetCore κ)
    (hm : ∀ τ ∈ Ioc (0 : ℝ) 1, (sheetPoint u + τ • d) 3 = 0 ∧
      spacePart (sheetPoint u + τ • d) ∈ sideModel κ)
    (hz : κ = 2 → ∀ τ ∈ Ioc (0 : ℝ) 1, sheetPoint u + τ • d ≠ 0) :
    d 2 = 0 ∧ d 3 = 0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, sideFun κ (planeCoord (sheetPoint u + τ • d)) = 0 := by
  have h3 : d 3 = 0 := by simpa [sheetPoint] using (hm 1 ⟨one_pos, le_rfl⟩).1
  have hlim : Tendsto (fun τ : ℝ => sheetPoint u + τ • d) (𝓝[>] 0) (𝓝 (sheetPoint u)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨τ, hτ, hτI⟩ := ((hlim.eventually (eventually_eq_zero_of_mem_sheetCore hu)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  have h2 : d 2 = 0 := by
    have := hτ.2 (hm τ hτI).2
    rw [(ray_apply u d τ).2.2.1] at this
    exact (mul_eq_zero.1 this).resolve_left hτI.1.ne'
  refine ⟨h2, h3, fun σ hσ => ?_⟩
  rcases hσ.1.eq_or_lt with rfl | hpos
  · simpa using sideFun_eq_zero_of_mem_sheetCore hu
  by_cases hκ : κ = 2
  · subst hκ
    refine sideFun_two_eq_zero_of_ray (sideFun_eq_zero_of_mem_sheetCore hu) (fun t ht => (hm t ht).2)
      h2 h3 ?_ (hz rfl) ⟨hpos, hσ.2⟩
    rcases hu with h | ⟨h, -⟩ | ⟨-, h, -⟩
    exacts [absurd h (by decide), absurd h (by decide), fun e => h.ne' (by simp [e])]
  · exact sideFun_eq_zero_of_mem_sideModel hκ (hm σ ⟨hpos, hσ.2⟩).2
      (by rw [(ray_apply u d σ).2.2.1, h2, mul_zero])

/-- The exchange of the first two coordinates. -/
def planeSwap (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![q 1, q 0, q 2, q 3]

/-- The vertex model is symmetric in the plane. -/
theorem planeSwap_spec (q : Fin 4 → ℝ) :
    sideFun 2 (planeCoord (planeSwap q)) = sideFun 2 (planeCoord q) ∧
      (spacePart (planeSwap q) ∈ sideModel 2 ↔ spacePart q ∈ sideModel 2) := by
  have e : sideFun 2 (planeCoord (planeSwap q)) = sideFun 2 (planeCoord q) := by
    rw [sideFun_two, sideFun_two]
    simp [planeSwap, min_comm]
  refine ⟨e, ?_⟩
  show |q 2| = -sideFun 2 (planeCoord (planeSwap q)) ∨ _ ∧ q 1 = q 0 ∧ |q 2| ≤ -2 * q 1 ↔
    |q 2| = -sideFun 2 (planeCoord q) ∨ _ ∧ q 0 = q 1 ∧ |q 2| ≤ -2 * q 0
  rw [e]
  constructor <;> rintro (h | ⟨h, h', h''⟩)
  exacts [.inl h, .inr ⟨h, h'.symm, by linarith⟩, .inl h, .inr ⟨h, h'.symm, by linarith⟩]

/-- A segment in the vertex model from a point of the edge on the first axis. -/
theorem exists_side_of_ray_axis (ha : 0 < u.re) (hb : u.im = 0) (h3 : d 3 = 0)
    (hm : ∀ τ ∈ Ioc (0 : ℝ) 1, spacePart (sheetPoint u + τ • d) ∈ sideModel 2) :
    (d 2 = 0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, sideFun 2 (planeCoord (sheetPoint u + τ • d)) = 0) ∨
      ∃ σ : ℝ, |σ| = 1 ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
        sideCoord 2 σ (sheetPoint u + τ • d) = 0 ∧
          sideFun 2 (planeCoord (sheetPoint u + τ • d)) < 0 := by
  have hlim : Tendsto (fun τ : ℝ => u.re + τ * d 0) (𝓝[>] 0) (𝓝 u.re) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun τ : ℝ => u.re + τ * (d 0 - d 1)) (𝓝[>] 0) (𝓝 u.re) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨τ, ⟨hτp, hτd⟩, hτ⟩ := (((hlim.eventually (lt_mem_nhds ha)).and
    (hlim'.eventually (lt_mem_nhds ha))).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨r0, r1, r2, -⟩ := ray_apply u d τ
  rw [hb, zero_add] at r1
  have he : |τ * d 2| = -(2 * min 0 (τ * d 1)) := by
    rcases hm τ hτ with e | ⟨-, e, hle⟩
    · have e' : |(sheetPoint u + τ • d) 2| = -sideFun 2 (planeCoord (sheetPoint u + τ • d)) := e
      rw [r2, sideFun_two, r0, r1] at e'
      rw [e']
      congr 2
      rw [← min_assoc, min_eq_left hτp.le]
    · have h' : |(sheetPoint u + τ • d) 2| ≤ -2 * (sheetPoint u + τ • d) 0 := hle
      rw [r0] at h'
      linarith [abs_nonneg ((sheetPoint u + τ • d) 2)]
  rw [abs_mul, abs_of_pos hτ.1] at he
  rcases le_or_gt 0 (d 1) with h1 | h1
  · left
    rw [min_eq_left (mul_nonneg hτ.1.le h1), mul_zero, neg_zero] at he
    have h2 : d 2 = 0 := abs_eq_zero.1 ((mul_eq_zero.1 he).resolve_left hτ.1.ne')
    refine ⟨h2, fun σ hσ => ?_⟩
    have hu : sideFun 2 u = 0 :=
      (sideFun_eq_zero_iff 2 u).2 (.inr (.inr ⟨rfl, ha.le, hb.ge⟩))
    rcases hσ.1.eq_or_lt with rfl | hpos
    · simpa using hu
    obtain ⟨s0, s1, s2, -⟩ := ray_apply u d σ
    rw [hb, zero_add] at s1
    rcases hm σ ⟨hpos, hσ.2⟩ with e | ⟨-, e, hle⟩
    · have e' : |(sheetPoint u + σ • d) 2| =
          -sideFun 2 (planeCoord (sheetPoint u + σ • d)) := e
      rw [s2, h2, mul_zero, abs_zero] at e'
      linarith
    · have e' : (sheetPoint u + σ • d) 0 = (sheetPoint u + σ • d) 1 := e
      rw [sideFun_two, e', min_self, s1, min_eq_left (mul_nonneg hpos.le h1), mul_zero]
  · right
    rw [min_eq_right (by nlinarith [hτ.1])] at he
    have h2 : |d 2| = -(2 * d 1) := mul_left_cancel₀ hτ.1.ne' (by linarith)
    obtain ⟨σ, hσ, hd2⟩ : ∃ σ : ℝ, |σ| = 1 ∧ d 2 = σ * (2 * d 1) := by
      rcases (abs_eq (by linarith)).1 h2 with e | e
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, abs_one, by linarith⟩
    refine ⟨σ, hσ, fun s hs => ?_⟩
    obtain ⟨s0, s1, s2, s3⟩ := ray_apply u d s
    rw [hb, zero_add] at s1
    have hneg : s * d 1 < 0 := mul_neg_of_pos_of_neg hs.1 h1
    have hle : s * d 1 ≤ u.re + s * d 0 := by
      by_contra hlt
      push Not at hlt
      rcases hm s hs with e | ⟨-, e, -⟩
      · have e' : |(sheetPoint u + s • d) 2| = -sideFun 2 (planeCoord (sheetPoint u + s • d)) := e
        rw [s2, sideFun_two, s0, s1, abs_mul, abs_of_pos hs.1, h2, min_eq_left hlt.le,
          min_eq_right (by linarith)] at e'
        linarith
      · have e' : (sheetPoint u + s • d) 0 = (sheetPoint u + s • d) 1 := e
        rw [s0, s1] at e'
        linarith
    have hφ : sideFun 2 (planeCoord (sheetPoint u + s • d)) = 2 * (s * d 1) := by
      rw [sideFun_two, s0, s1, min_eq_right hle, min_eq_right hneg.le]
    refine ⟨sideCoord_eq_zero_iff.2 ⟨?_, by rw [s3, h3, mul_zero]⟩, by rw [hφ]; linarith⟩
    rw [s2, hφ, hd2]
    ring

/-- **A segment in the model from an edge** of the sheet lies in the sheet or, after its
start, on one of the graphs off the sheet. -/
theorem exists_side_of_ray (hu : sideFun κ u = 0) (hn : u ∉ sheetCore κ) (hv : κ = 2 → u ≠ 0)
    (hm : ∀ τ ∈ Ioc (0 : ℝ) 1, (sheetPoint u + τ • d) 3 = 0 ∧
      spacePart (sheetPoint u + τ • d) ∈ sideModel κ) :
    (d 2 = 0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, sideFun κ (planeCoord (sheetPoint u + τ • d)) = 0) ∨
      ∃ σ : ℝ, |σ| = 1 ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
        sideCoord κ σ (sheetPoint u + τ • d) = 0 ∧
          sideFun κ (planeCoord (sheetPoint u + τ • d)) < 0 := by
  have h3 : d 3 = 0 := by simpa [sheetPoint] using (hm 1 ⟨one_pos, le_rfl⟩).1
  rcases (sideFun_eq_zero_iff κ u).1 hu with h | ⟨h, h1⟩ | ⟨h, h1, h2⟩
  · exact absurd (Or.inl h) hn
  · subst h
    have hre : u.re = 0 :=
      le_antisymm (not_lt.1 fun hp => hn (.inr (.inl ⟨rfl, hp⟩))) h1
    have hφ : ∀ τ : ℝ, sideFun 1 (planeCoord (sheetPoint u + τ • d)) = 2 * min 0 (τ * d 0) := by
      intro τ
      show 2 * min 0 ((sheetPoint u + τ • d) 0) = _
      rw [(ray_apply u d τ).1, hre, zero_add]
    have e : |d 2| = -(2 * min 0 (d 0)) := by
      rcases (hm 1 ⟨one_pos, le_rfl⟩).2 with e | ⟨e, -⟩
      · have e' : |(sheetPoint u + (1 : ℝ) • d) 2| =
            -sideFun 1 (planeCoord (sheetPoint u + (1 : ℝ) • d)) := e
        rwa [hφ, (ray_apply u d 1).2.2.1, one_mul, one_mul] at e'
      · exact absurd e (by decide)
    rcases le_or_gt 0 (d 0) with h0 | h0
    · rw [min_eq_left h0, mul_zero, neg_zero, abs_eq_zero] at e
      exact .inl ⟨e, fun τ hτ => by rw [hφ, min_eq_left (mul_nonneg hτ.1 h0), mul_zero]⟩
    · rw [min_eq_right h0.le] at e
      obtain ⟨σ, hσ, hd2⟩ : ∃ σ : ℝ, |σ| = 1 ∧ d 2 = σ * (2 * d 0) := by
        rcases (abs_eq (by linarith)).1 e with e | e
        · exact ⟨-1, by norm_num, by linarith⟩
        · exact ⟨1, abs_one, by linarith⟩
      refine .inr ⟨σ, hσ, fun τ hτ => ?_⟩
      have hneg : τ * d 0 < 0 := mul_neg_of_pos_of_neg hτ.1 h0
      refine ⟨sideCoord_eq_zero_iff.2 ⟨?_, ?_⟩, by rw [hφ, min_eq_right hneg.le]; linarith⟩
      · rw [hφ, min_eq_right hneg.le, (ray_apply u d τ).2.2.1, hd2]
        ring
      · rw [(ray_apply u d τ).2.2.2, h3, mul_zero]
  · subst h
    rcases h1.eq_or_lt with ha | ha
    · -- the second axis, by symmetry
      have hb : 0 < u.im :=
        lt_of_le_of_ne h2 fun e => hv rfl (Complex.ext ha.symm e.symm)
      have hswap : ∀ τ : ℝ, sheetPoint ⟨u.im, u.re⟩ + τ • planeSwap d =
          planeSwap (sheetPoint u + τ • d) := fun τ => by
        ext i
        fin_cases i <;> simp [sheetPoint, planeSwap]
      have := exists_side_of_ray_axis (u := ⟨u.im, u.re⟩) (d := planeSwap d) hb ha.symm h3
        fun τ hτ => by rw [hswap]; exact (planeSwap_spec _).2.2 (hm τ hτ).2
      rcases this with ⟨e, he⟩ | ⟨σ, hσ, he⟩
      · exact .inl ⟨e, fun τ hτ => by rw [← (planeSwap_spec _).1, ← hswap]; exact he τ hτ⟩
      · refine .inr ⟨σ, hσ, fun τ hτ => ?_⟩
        obtain ⟨e1, e2⟩ := he τ hτ
        rw [hswap, sideCoord_eq_zero_iff, (planeSwap_spec _).1] at e1
        rw [hswap, (planeSwap_spec _).1] at e2
        exact ⟨sideCoord_eq_zero_iff.2 e1, e2⟩
    · have hb : u.im = 0 :=
        le_antisymm (not_lt.1 fun hp => hn (.inr (.inr ⟨rfl, ha, hp⟩))) h2
      exact exists_side_of_ray_axis ha hb h3 fun τ hτ => (hm τ hτ).2

/-- The reflection of the plane of the sheet: the exchange of the two coordinates at a vertex
model, else the change of sign of the second; with the change of sign of the last coordinate. -/
def sheetFlip (κ : Fin 3) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
  Matrix.toLin' (if κ = 2 then !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
    else !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1])

/-- The values of the reflection. -/
theorem sheetFlip_apply (κ : Fin 3) (q : Fin 4 → ℝ) :
    sheetFlip κ q = if κ = 2 then ![q 1, q 0, q 2, -q 3] else ![q 0, -q 1, q 2, -q 3] := by
  rw [sheetFlip, Matrix.toLin'_apply]
  split_ifs <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The reflection has determinant one. -/
theorem det_sheetFlip (κ : Fin 3) : LinearMap.det (sheetFlip κ) = 1 := by
  rw [sheetFlip, LinearMap.det_toLin']
  split_ifs <;> simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The reflection keeps the model. -/
theorem sheetFlip_spec (κ : Fin 3) (q : Fin 4 → ℝ) :
    sheetFlip κ (sheetFlip κ q) = q ∧
      sideFun κ (planeCoord (sheetFlip κ q)) = sideFun κ (planeCoord q) ∧
        (sheetFlip κ q) 2 = q 2 ∧ (sheetFlip κ q) 3 = -q 3 ∧
          (spacePart (sheetFlip κ q) ∈ sideModel κ ↔ spacePart q ∈ sideModel κ) := by
  simp only [sheetFlip_apply]
  by_cases hκ : κ = 2
  · subst hκ
    simp only [if_true]
    refine ⟨by ext i; fin_cases i <;> simp, ?_, rfl, rfl, ?_⟩
    · exact (planeSwap_spec q).1
    · exact (planeSwap_spec q).2
  · simp only [if_neg hκ]
    have e : sideFun κ (planeCoord ![q 0, -q 1, q 2, -q 3]) = sideFun κ (planeCoord q) := by
      fin_cases κ <;> first | rfl | exact absurd rfl hκ
    refine ⟨by ext i; fin_cases i <;> simp, e, rfl, rfl, ?_⟩
    show |q 2| = -sideFun κ (planeCoord ![q 0, -q 1, q 2, -q 3]) ∨ _ ∧ _ ↔
      |q 2| = -sideFun κ (planeCoord q) ∨ _ ∧ _
    simp [e, hκ]

end HandleCalculus.LineField

end

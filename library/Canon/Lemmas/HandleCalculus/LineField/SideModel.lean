/-
The models of a simple polyhedron seen from one of their sheets.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Models seen from a sheet

In linear coordinates each of the three models has a chosen sheet in the plane `x 2 = 0`, where
the function `φ` of the plane vanishes, and the sheets beside it are the graphs `x 2 = -φ` and
`x 2 = φ`; at a vertex there is one more sheet, over the diagonal, between them.  So the graph of
`φ` is the chosen sheet with the sheets on one side of it.

## Main results

* `HandleCalculus.LineField.exists_linearEquiv_tripleLine`,
  `HandleCalculus.LineField.exists_linearEquiv_vertexCone`: the coordinates, for every sheet.
-/

noncomputable section

open Set SpineModel

namespace HandleCalculus.LineField

/-- The projection of space to the plane of the sheet. -/
def planePart (x : Fin 3 → ℝ) : ℂ :=
  ⟨x 0, x 1⟩

/-- The function of the plane whose two graphs `x 2 = ± φ` carry the sheets beside the chosen one:
the model is a disc, a triple line or a vertex. -/
def sideFun (κ : Fin 3) (u : ℂ) : ℝ :=
  ![0, 2 * min 0 u.re, 2 * min 0 (min u.re u.im)] κ

/-- The model `κ` seen from a sheet: the two graphs and, at a vertex, the sheet between them. -/
def sideModel (κ : Fin 3) : Set (Fin 3 → ℝ) :=
  {x | |x 2| = -sideFun κ (planePart x) ∨ κ = 2 ∧ x 0 = x 1 ∧ |x 2| ≤ -2 * x 0}

/-- The function is never positive. -/
theorem sideFun_nonpos (κ : Fin 3) (u : ℂ) : sideFun κ u ≤ 0 := by
  fin_cases κ <;> simp [sideFun] <;> linarith [min_le_left 0 u.re, min_le_left 0 (min u.re u.im)]

/-- The function is continuous. -/
theorem continuous_sideFun (κ : Fin 3) : Continuous (sideFun κ) := by
  fin_cases κ <;> unfold sideFun <;> simp <;> fun_prop

/-- The function vanishes exactly on the sheet. -/
theorem sideFun_eq_zero_iff (κ : Fin 3) (u : ℂ) :
    sideFun κ u = 0 ↔ κ = 0 ∨ κ = 1 ∧ 0 ≤ u.re ∨ κ = 2 ∧ 0 ≤ u.re ∧ 0 ≤ u.im := by
  fin_cases κ <;> simp [sideFun]

/-- The model is symmetric in the plane of the sheet. -/
theorem mem_sideModel_symm {κ : Fin 3} {x : Fin 3 → ℝ} :
    ![x 0, x 1, -x 2] ∈ sideModel κ ↔ x ∈ sideModel κ := by
  simp [sideModel, planePart]

/-- The model of a disc is the plane. -/
theorem mem_sideModel_zero {x : Fin 3 → ℝ} : x ∈ sideModel 0 ↔ x 2 = 0 := by
  simp [sideModel, sideFun]

/-- The linear map with the given values on the coordinate vectors. -/
def frameMap (a b c : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ where
  toFun x := x 0 • a + x 1 • b + x 2 • c
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' t x := by simp [smul_smul]

/-- The coordinates of the values of a frame map. -/
theorem frameMap_apply (a b c x : Fin 3 → ℝ) (l : Fin 3) :
    frameMap a b c x l = x 0 * a l + x 1 * b l + x 2 * c l := rfl

/-- The ends of the wings, seen from the first. -/
def sideEnd : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-(1 / 2), 0, 1], ![-(1 / 2), 0, -1]]

/-- The corners, seen from the sheet on the first two. -/
def sideCorner : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![-(1 / 2), -(1 / 2), 1], ![-(1 / 2), -(1 / 2), -1]]

/-- The model of a triple line as a union of half planes. -/
theorem mem_sideModel_one {x : Fin 3 → ℝ} :
    x ∈ sideModel 1 ↔ ∃ t : ℝ, ∃ k : Fin 3, ∃ s : ℝ, 0 ≤ s ∧
      x = t • ![0, 1, 0] + s • sideEnd k := by
  constructor
  · rintro (h | h)
    · replace h : |x 2| = -(2 * min 0 (x 0)) := h
      rcases le_total 0 (x 0) with h0 | h0
      · rw [min_eq_left h0] at h
        have h2 : x 2 = 0 := abs_eq_zero.1 (by linarith)
        refine ⟨x 1, 0, x 0, h0, ?_⟩
        ext i; fin_cases i <;> simp [sideEnd, h2]
      · rw [min_eq_right h0] at h
        rcases abs_choice (x 2) with e | e <;> rw [e] at h
        · refine ⟨x 1, 1, x 2, by linarith, ?_⟩
          ext i; fin_cases i <;> simp [sideEnd]
          linarith
        · refine ⟨x 1, 2, -x 2, by linarith, ?_⟩
          ext i; fin_cases i <;> simp [sideEnd]
          linarith
    · exact absurd h.1 (by decide)
  · rintro ⟨t, k, s, hs, rfl⟩
    refine Or.inl ?_
    fin_cases k <;> simp [sideFun, planePart, sideEnd, abs_of_nonneg hs, hs] <;> ring

/-- The model of a vertex as a union of sectors. -/
theorem mem_sideModel_two {x : Fin 3 → ℝ} :
    x ∈ sideModel 2 ↔ ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      x = a • sideCorner i + b • sideCorner j := by
  constructor
  · rintro (h | ⟨-, h01, h⟩)
    · replace h : |x 2| = -(2 * min 0 (min (x 0) (x 1))) := h
      rcases le_total 0 (min (x 0) (x 1)) with h0 | h0
      · rw [min_eq_left h0] at h
        have h2 : x 2 = 0 := abs_eq_zero.1 (by linarith)
        refine ⟨0, 1, by decide, x 0, x 1, (le_min_iff.1 h0).1, (le_min_iff.1 h0).2, ?_⟩
        ext i; fin_cases i <;> simp [sideCorner, h2]
      · rw [min_eq_right h0] at h
        rcases le_total (x 0) (x 1) with hle | hle
        · rw [min_eq_left hle] at h h0
          rcases abs_choice (x 2) with e | e <;> rw [e] at h
          · refine ⟨1, 2, by decide, x 1 - x 0, x 2, by linarith, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [sideCorner] <;> linarith
          · refine ⟨1, 3, by decide, x 1 - x 0, -x 2, by linarith, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [sideCorner] <;> linarith
        · rw [min_eq_right hle] at h h0
          rcases abs_choice (x 2) with e | e <;> rw [e] at h
          · refine ⟨0, 2, by decide, x 0 - x 1, x 2, by linarith, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [sideCorner] <;> linarith
          · refine ⟨0, 3, by decide, x 0 - x 1, -x 2, by linarith, by linarith, ?_⟩
            ext i; fin_cases i <;> simp [sideCorner] <;> linarith
    · obtain ⟨h2, h3⟩ := abs_le.1 h
      refine ⟨2, 3, by decide, (-2 * x 0 + x 2) / 2, (-2 * x 0 - x 2) / 2, by linarith,
        by linarith, ?_⟩
      ext i; fin_cases i <;> simp [sideCorner] <;> linarith
  · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
    have key : ∀ y : Fin 3 → ℝ, (y 2 = 0 ∧ 0 ≤ y 0 ∧ 0 ≤ y 1) ∨
        (|y 2| = -2 * y 0 ∧ y 0 ≤ y 1) ∨ (|y 2| = -2 * y 1 ∧ y 1 ≤ y 0) ∨
        (y 0 = y 1 ∧ |y 2| ≤ -2 * y 0) → y ∈ sideModel 2 := by
      intro y hy
      have hφ : sideFun 2 (planePart y) = 2 * min 0 (min (y 0) (y 1)) := rfl
      rcases hy with ⟨h, h0, h1⟩ | ⟨h, hle⟩ | ⟨h, hle⟩ | h
      · exact .inl (by rw [hφ, h, min_eq_left (le_min h0 h1)]; simp)
      · exact .inl (by rw [hφ, min_eq_left hle,
          min_eq_right (by linarith [abs_nonneg (y 2)]), h]; ring)
      · exact .inl (by rw [hφ, min_eq_right hle,
          min_eq_right (by linarith [abs_nonneg (y 2)]), h]; ring)
      · exact .inr ⟨rfl, h⟩
    apply key
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp only [sideCorner, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
         norm_num [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_le,
           abs_of_nonneg ha, abs_of_nonneg hb]
         first
         | (refine .inl ⟨?_, ?_⟩ <;> linarith)
         | (refine .inr (.inl ⟨?_, ?_⟩) <;> linarith)
         | (refine .inr (.inr (.inl ⟨?_, ?_⟩)) <;> linarith)
         | (refine .inr (.inr ⟨?_, ?_⟩) <;> linarith))

/-- Near the centre the triple line model is a union of half planes. -/
theorem mem_tripleLine_iff_of_norm_lt {x : Fin 3 → ℝ} (hx : ‖x‖ < 1) :
    x ∈ tripleLine ↔ ∃ t : ℝ, ∃ k : Fin 3, ∃ s : ℝ, 0 ≤ s ∧
      x = t • ![1, 0, 0] + s • wingEnd k := by
  constructor
  · rintro ⟨t, k, s, -, hs, -, e⟩
    exact ⟨t, k, s, hs, e⟩
  · rintro ⟨t, k, s, hs, rfl⟩
    have h := fun i => (norm_le_pi_norm (t • ![1, 0, 0] + s • wingEnd k : Fin 3 → ℝ) i).trans hx.le
    refine ⟨t, k, s, ?_, hs, ?_, rfl⟩
    · have := h 0
      fin_cases k <;> simpa [wingEnd] using this
    · have h1 := h 1
      have h2 := h 2
      fin_cases k <;> simp [wingEnd, abs_of_nonneg hs] at h1 h2 <;> linarith

/-- Near the centre the vertex model is a union of sectors. -/
theorem mem_vertexCone_iff_of_norm_lt {x : Fin 3 → ℝ} (hx : ‖x‖ < 1) :
    x ∈ vertexCone ↔ ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      x = a • tetrahedronCorner i + b • tetrahedronCorner j := by
  constructor
  · intro h
    simp only [vertexCone, mem_iUnion] at h
    obtain ⟨i, j, hij, h⟩ := h
    refine ⟨i, j, hij, ?_⟩
    have hc : Convex ℝ {y : Fin 3 → ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        y = a • tetrahedronCorner i + b • tetrahedronCorner j} := by
      rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ s t hs ht -
      exact ⟨s * a + t * a', s * b + t * b', by positivity, by positivity, by module⟩
    refine convexHull_min ?_ hc h
    rintro y (rfl | rfl | rfl)
    · exact ⟨0, 0, le_rfl, le_rfl, by simp⟩
    · exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩
    · exact ⟨0, 1, le_rfl, zero_le_one, by simp⟩
  · rintro ⟨i, j, hij, a, b, ha, hb, rfl⟩
    have h := fun l => (norm_le_pi_norm
      (a • tetrahedronCorner i + b • tetrahedronCorner j : Fin 3 → ℝ) l).trans hx.le
    have hab : a + b ≤ 1 := by
      have h0 := abs_le.1 (h 0)
      have h1 := abs_le.1 (h 1)
      have h2 := abs_le.1 (h 2)
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp [tetrahedronCorner] at h0 h1 h2; linarith)
    simp only [vertexCone, mem_iUnion]
    refine ⟨i, j, hij, ?_⟩
    have := (convex_convexHull ℝ
      ({0, tetrahedronCorner i, tetrahedronCorner j} : Set (Fin 3 → ℝ))).sum_mem
        (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - a - b, a, b])
        (z := ![0, tetrahedronCorner i, tetrahedronCorner j])
        (fun l _ => by fin_cases l <;> simp [ha, hb]; linarith)
        (by simp [Fin.sum_univ_three]; ring)
        fun l _ => subset_convexHull ℝ _ (by fin_cases l <;> simp)
    simpa [Fin.sum_univ_three] using this

/-- Coordinates for the triple line model seen from the wing `k`. -/
theorem exists_linearEquiv_tripleLine (k : Fin 3) :
    ∃ T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ, T ![1, 0, 0] = wingEnd k ∧ T ![0, 1, 0] = ![1, 0, 0] ∧
      ∀ x, ‖T x‖ < 1 → (T x ∈ tripleLine ↔ x ∈ sideModel 1) := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  let T := frameMap (wingEnd (π 0)) ![1, 0, 0] (wingEnd (π 1) + (1 / 2 : ℝ) • wingEnd (π 0))
  have hsum : wingEnd (π 0) + wingEnd (π 1) + wingEnd (π 2) = 0 := by
    rw [← Fin.sum_univ_three (fun m => wingEnd (π m)), Equiv.sum_comp π wingEnd, Fin.sum_univ_three]
    ext i; fin_cases i <;> simp [wingEnd]
  have he : ∀ m, T (sideEnd m) = wingEnd (π m) := fun m => by
    ext l
    have h2 : wingEnd (π 0) l + wingEnd (π 1) l + wingEnd (π 2) l = 0 := congrFun hsum l
    fin_cases m
    · simp only [T, frameMap_apply]; simp [sideEnd]
    · simp only [T, frameMap_apply]; simp [sideEnd]
    · simp only [T, frameMap_apply]; simp [sideEnd]; linarith
  have hline : T ![0, 1, 0] = ![1, 0, 0] := by simp [T, frameMap]
  have hsurj : Function.Surjective T := fun y => by
    have : y = y 0 • ![1, 0, 0] + y 1 • wingEnd 0 + y 2 • wingEnd 1 := by
      ext i; fin_cases i <;> simp [wingEnd]
    refine ⟨y 0 • ![0, 1, 0] + y 1 • sideEnd (π.symm 0) + y 2 • sideEnd (π.symm 1), ?_⟩
    simp only [map_add, map_smul, hline, he, Equiv.apply_symm_apply]
    exact this.symm
  let Te := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨Te, ?_, hline, fun x hx => ?_⟩
  · show T ![1, 0, 0] = wingEnd k
    simpa [sideEnd, π] using he 0
  · rw [mem_tripleLine_iff_of_norm_lt hx, mem_sideModel_one]
    constructor
    · rintro ⟨t, m, s, hs, e⟩
      refine ⟨t, π.symm m, s, hs, Te.injective ?_⟩
      rw [e]
      show _ = T _
      simp only [map_add, map_smul, hline, he, Equiv.apply_symm_apply]
    · rintro ⟨t, m, s, hs, rfl⟩
      refine ⟨t, π m, s, hs, ?_⟩
      show T _ = _
      simp only [map_add, map_smul, hline, he]

/-- Coordinates for the vertex model seen from the sector on the corners `i` and `j`. -/
theorem exists_linearEquiv_vertexCone {i j : Fin 4} (hij : i ≠ j) :
    ∃ T : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ, T ![1, 0, 0] = tetrahedronCorner i ∧
      T ![0, 1, 0] = tetrahedronCorner j ∧
      ∀ x, ‖T x‖ < 1 → (T x ∈ vertexCone ↔ x ∈ sideModel 2) := by
  obtain ⟨π, hπ0, hπ1⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = j :=
    ⟨(Equiv.swap 0 i).trans (Equiv.swap (Equiv.swap 0 i 1) j), by
      have h : Equiv.swap 0 i 1 ≠ i := fun e => by
        have := congrArg (Equiv.swap 0 i) e
        simp at this
      simp [Equiv.swap_apply_of_ne_of_ne h.symm hij], by simp⟩
  let c := fun m => tetrahedronCorner (π m)
  let T := frameMap (c 0) (c 1) (c 2 + (1 / 2 : ℝ) • (c 0 + c 1))
  have hsum : c 0 + c 1 + c 2 + c 3 = 0 := by
    rw [← Fin.sum_univ_four c, Equiv.sum_comp π tetrahedronCorner, Fin.sum_univ_four]
    ext l; fin_cases l <;> simp [tetrahedronCorner]
  have he : ∀ m, T (sideCorner m) = c m := fun m => by
    ext l
    have h2 : c 0 l + c 1 l + c 2 l + c 3 l = 0 := congrFun hsum l
    fin_cases m
    · simp only [T, frameMap_apply]; simp [sideCorner]
    · simp only [T, frameMap_apply]; simp [sideCorner]
    · simp only [T, frameMap_apply]; simp [sideCorner]; linarith
    · simp only [T, frameMap_apply]; simp [sideCorner]; linarith
  have hsurj : Function.Surjective T := fun y => by
    have : y = ((y 0 + y 1) / 2) • tetrahedronCorner 0 + ((y 0 - y 2) / 2) • tetrahedronCorner 1 +
        ((y 1 - y 2) / 2) • tetrahedronCorner 2 := by
      ext l; fin_cases l <;> simp [tetrahedronCorner] <;> ring
    refine ⟨((y 0 + y 1) / 2) • sideCorner (π.symm 0) + ((y 0 - y 2) / 2) • sideCorner (π.symm 1) +
      ((y 1 - y 2) / 2) • sideCorner (π.symm 2), ?_⟩
    simp only [map_add, map_smul, he, c, Equiv.apply_symm_apply]
    exact this.symm
  let Te := LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨Te, ?_, ?_, fun x hx => ?_⟩
  · show T ![1, 0, 0] = _
    rw [← hπ0]; exact he 0
  · show T ![0, 1, 0] = _
    rw [← hπ1]; exact he 1
  · rw [mem_vertexCone_iff_of_norm_lt hx, mem_sideModel_two]
    constructor
    · rintro ⟨m, m', hne, a, b, ha, hb, e⟩
      refine ⟨π.symm m, π.symm m', π.symm.injective.ne hne, a, b, ha, hb, Te.injective ?_⟩
      rw [e]
      show _ = T _
      simp only [map_add, map_smul, he, c, Equiv.apply_symm_apply]
    · rintro ⟨m, m', hne, a, b, ha, hb, rfl⟩
      refine ⟨π m, π m', π.injective.ne hne, a, b, ha, hb, ?_⟩
      show T _ = _
      simp only [map_add, map_smul, he, c]

end HandleCalculus.LineField

end

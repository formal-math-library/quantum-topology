/-
Coordinates at a cusp placed at infinity.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.Hyperbolic.CuspBound
import Canon.Lemmas.Hyperbolic.CuspHoroball

/-!
# Coordinates at infinity

A vector of the hyperboloid model has a height weight and a horizontal moment at `∞`; their
quotient is the horizontal coordinate of the point on the sheet, or of the ideal point of a null
vector.  So the horizontal coordinate of a straightened point of a tetrahedron with a vertex at
`∞` is an average of the other three vertices, whatever the weight of that vertex.  A point of the
truncation triangle at that vertex is the limit of the points with the same three weights.

## Main definitions

* `TuraevViro.IdealDeveloping.horizontalPoint`: the average of the vertices.
* `TuraevViro.IdealDeveloping.triangleWeight`: the weights of a point of a truncation triangle.
* `TuraevViro.IdealDeveloping.translationLattice`: the translations in the group of a structure.

## Main results

* `TuraevViro.IdealDeveloping.straighten_z`, `TuraevViro.IdealDeveloping.straighten_t`: the
  coordinates of a straightened point.
* `TuraevViro.IdealDeveloping.exists_translation_eq`: the isometries of the group that fix a null
  vector of `∞` are translations.
* `TuraevViro.IdealDeveloping.exists_triangle_point`: three weights give a point of the triangle.
-/

noncomputable section

open Set Topology Complex
open Hyperbolic Hyperbolic.UpperHalfSpace
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_add_left minkowskiPairing_add_right)
open scoped MatrixGroups OnePoint

namespace TuraevViro.IdealDeveloping

/-- Twice the pairing with the null vector of `∞`. -/
def planeWeight (v : Fin 4 → ℝ) : ℝ := v 0 - v 3

/-- The two middle entries as a complex number. -/
def planeMoment (v : Fin 4 → ℝ) : ℂ := ⟨v 1, v 2⟩

/-- The quotient of a weighted sum of moments by that of the height weights. -/
def horizontalPoint (V : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) : ℂ :=
  (∑ b, (w b : ℂ) * planeMoment (V b)) / ((∑ b, w b * planeWeight (V b) : ℝ) : ℂ)

theorem planeWeight_eq (v : Fin 4 → ℝ) :
    planeWeight v = 2 * minkowskiPairing v (nullVector ∞) := by
  rw [nullVector_infty, planeWeight]
  simp [minkowskiPairing]
  ring

theorem planeWeight_smul (r : ℝ) (v : Fin 4 → ℝ) : planeWeight (r • v) = r * planeWeight v := by
  simp [planeWeight, mul_sub]

theorem planeMoment_smul (r : ℝ) (v : Fin 4 → ℝ) : planeMoment (r • v) = r * planeMoment v := by
  apply Complex.ext <;> simp [planeMoment]

theorem planeWeight_sum (w : Fin 4 → ℝ) (V : Fin 4 → Fin 4 → ℝ) :
    planeWeight (∑ b, w b • V b) = ∑ b, w b * planeWeight (V b) := by
  simp [planeWeight, mul_sub]

theorem planeMoment_sum (w : Fin 4 → ℝ) (V : Fin 4 → Fin 4 → ℝ) :
    planeMoment (∑ b, w b • V b) = ∑ b, (w b : ℂ) * planeMoment (V b) := by
  apply Complex.ext <;> simp [planeMoment]

theorem planeWeight_infty (c : ℝ) : planeWeight (c • nullVector ∞) = 0 := by
  simp [planeWeight, nullVector_infty]

theorem planeMoment_infty (c : ℝ) : planeMoment (c • nullVector ∞) = 0 := by
  apply Complex.ext <;> simp [planeMoment, nullVector_infty]

theorem planeWeight_coe (v : ℂ) : planeWeight (nullVector (v : OnePoint ℂ)) = 1 := by
  simp [planeWeight, nullVector_coe]
  ring

theorem planeMoment_coe (v : ℂ) : planeMoment (nullVector (v : OnePoint ℂ)) = v := by
  apply Complex.ext <;> simp [planeMoment, nullVector_coe]

/-- The height and the horizontal coordinate of a point of the sheet. -/
theorem planeWeight_sheetVector (p : Hyperbolic.UpperHalfSpace) :
    planeWeight (sheetVector p) = 1 / p.t ∧ planeMoment (sheetVector p) = p.z / (p.t : ℂ) := by
  have h : sheetVector p = ![(p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + 1) / (2 * p.t), p.z.re / p.t,
      p.z.im / p.t, (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1) / (2 * p.t)] := rfl
  have := p.t_pos
  refine ⟨?_, ?_⟩
  · simp only [planeWeight, h]
    simp
    field_simp
    ring
  · apply Complex.ext <;> simp [planeMoment, h, Complex.div_ofReal_re, Complex.div_ofReal_im]

/-- A translation adds a multiple of the height weight to the moment. -/
theorem planeWeight_translation (l : ℂ) (v : Fin 4 → ℝ) :
    planeWeight (linearOf (translation l) v) = planeWeight v ∧
      planeMoment (linearOf (translation l) v) = planeMoment v + (planeWeight v : ℂ) * l := by
  rw [← moebius_translationMatrix, linearOf_moebius]
  have h := herm_moebiusLinear (translationMatrix l) v
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  have e00 : translationMatrix l 0 0 = 1 := rfl
  have e01 : translationMatrix l 0 1 = l := rfl
  have e10 : translationMatrix l 1 0 = 0 := rfl
  have e11 : translationMatrix l 1 1 = 1 := rfl
  simp [Turnover.herm, Matrix.mul_apply, Fin.sum_univ_two, e00, e01, e10, e11,
    Matrix.conjTranspose_apply, Complex.ext_iff] at h11 h01
  refine ⟨?_, ?_⟩
  · simp only [planeWeight]
    linarith [h11]
  · apply Complex.ext <;> simp [planeMoment, planeWeight] <;> linarith [h01.1, h01.2]

/-- A permutation of the weights and a translation of the vertices translate the average. -/
theorem horizontalPoint_translate {V V' : Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ}
    {σ : Equiv.Perm (Fin 4)} {l : ℂ}
    (h : ∀ b, w b ≠ 0 → V' (σ b) = linearOf (translation l) (V b))
    (h0 : ∑ b, w b * planeWeight (V b) ≠ 0) :
    horizontalPoint V' (w ∘ σ.symm) = horizontalPoint V w + l := by
  have hd : ∑ b, (w ∘ σ.symm) b * planeWeight (V' b) = ∑ b, w b * planeWeight (V b) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne (w b) 0 with e | e
    · simp [e]
    · simp [h b e, (planeWeight_translation l (V b)).1]
  have hn : ∑ b, ((w ∘ σ.symm) b : ℂ) * planeMoment (V' b) =
      (∑ b, (w b : ℂ) * planeMoment (V b)) +
        ((∑ b, w b * planeWeight (V b) : ℝ) : ℂ) * l := by
    rw [← Equiv.sum_comp σ, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne (w b) 0 with e | e
    · simp [e]
    · simp [h b e, (planeWeight_translation l (V b)).2]
      ring
  rw [horizontalPoint, horizontalPoint, hd, hn, add_div, mul_div_cancel_left₀]
  exact_mod_cast h0

/-- Multiples of the weights off a vertex at `∞` give the same average. -/
theorem horizontalPoint_congr {V : Fin 4 → Fin 4 → ℝ} {a : Fin 4}
    (ha : planeWeight (V a) = 0) (ha' : planeMoment (V a) = 0) {w w' : Fin 4 → ℝ} {ν : ℝ}
    (hν : ν ≠ 0) (h : ∀ b ≠ a, w' b = ν * w b) :
    horizontalPoint V w' = horizontalPoint V w := by
  have hd : ∑ b, w' b * planeWeight (V b) = ν * ∑ b, w b * planeWeight (V b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne b a with rfl | e
    · simp [ha]
    · rw [h b e, mul_assoc]
  have hn : ∑ b, (w' b : ℂ) * planeMoment (V b) =
      (ν : ℂ) * ∑ b, (w b : ℂ) * planeMoment (V b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases eq_or_ne b a with rfl | e
    · simp [ha']
    · rw [h b e, Complex.ofReal_mul, mul_assoc]
  rw [horizontalPoint, horizontalPoint, hd, hn, Complex.ofReal_mul, mul_div_mul_left]
  exact_mod_cast hν

/-- The average for one weight is the point of its vertex. -/
theorem horizontalPoint_single {V : Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ} {b : Fin 4}
    (hb : w b ≠ 0) (h : ∀ c ≠ b, w c = 0) :
    horizontalPoint V w = planeMoment (V b) / (planeWeight (V b) : ℂ) := by
  rw [horizontalPoint, Finset.sum_eq_single b (fun c _ hc => by simp [h c hc]) (by simp),
    Finset.sum_eq_single b (fun c _ hc => by simp [h c hc]) (by simp), Complex.ofReal_mul,
    mul_div_mul_left]
  exact_mod_cast hb

variable {E : Fin 4 → Fin 4 → ℝ}

/-- The image of a decoration under an isometry keeps the combination. -/
theorem linearOf_combination (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (x : OpenTruncated) :
    linearOf f (combination E x) = ∑ b, weight x b • linearOf f (E b) := by
  simp [combination]

/-- **The horizontal coordinate of a straightened point.** -/
theorem straighten_z (hE : IsDecoration E)
    (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (x : OpenTruncated) :
    (f (straighten hE x)).z = horizontalPoint (fun b => linearOf f (E b)) (weight x) := by
  set X := f (straighten hE x)
  set s := (√(minkowskiPairing (combination E x) (combination E x)))⁻¹
  have hs : s ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos hE x))).ne'
  have h : sheetVector X = s • ∑ b, weight x b • linearOf f (E b) := by
    rw [← linearOf_sheetVector, sheetVector_straighten, map_smul, linearOf_combination]
  obtain ⟨h1, h2⟩ := planeWeight_sheetVector X
  rw [h, planeWeight_smul, planeWeight_sum] at h1
  rw [h, planeMoment_smul, planeMoment_sum] at h2
  have ht : (X.t : ℂ) ≠ 0 := by exact_mod_cast X.t_pos.ne'
  have hn : X.z = (s : ℂ) * (∑ b, (weight x b : ℂ) * planeMoment (linearOf f (E b))) * (X.t : ℂ) :=
    by rw [h2, div_mul_cancel₀ _ ht]
  have hd : (s : ℂ) * ((∑ b, weight x b * planeWeight (linearOf f (E b)) : ℝ) : ℂ) =
      1 / (X.t : ℂ) := by exact_mod_cast h1
  have hd0 : ((∑ b, weight x b * planeWeight (linearOf f (E b)) : ℝ) : ℂ) ≠ 0 := fun e => by
    rw [e, mul_zero] at hd
    exact one_div_ne_zero ht hd.symm
  have hd' : (s : ℂ) * ((∑ b, weight x b * planeWeight (linearOf f (E b)) : ℝ) : ℂ) * (X.t : ℂ) =
      1 := by rw [hd, one_div_mul_cancel ht]
  rw [hn, horizontalPoint, eq_div_iff hd0]
  linear_combination (∑ b, (weight x b : ℂ) * planeMoment (linearOf f (E b))) * hd'

/-- **The height of a straightened point.** -/
theorem straighten_t (hE : IsDecoration E)
    (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (x : OpenTruncated) :
    (f (straighten hE x)).t ^ 2 * (∑ b, weight x b * planeWeight (linearOf f (E b))) ^ 2 =
      minkowskiPairing (combination E x) (combination E x) := by
  set X := f (straighten hE x)
  have hB := combination_sq_pos hE x
  have h : sheetVector X = (√(minkowskiPairing (combination E x) (combination E x)))⁻¹ •
      ∑ b, weight x b • linearOf f (E b) := by
    rw [← linearOf_sheetVector, sheetVector_straighten, map_smul, linearOf_combination]
  obtain ⟨h1, -⟩ := planeWeight_sheetVector X
  rw [h, planeWeight_smul, planeWeight_sum, ← div_eq_inv_mul,
    div_eq_div_iff (Real.sqrt_pos.2 hB).ne' X.t_pos.ne', one_mul] at h1
  rw [← mul_pow, mul_comm, h1, Real.sq_sqrt hB.le]

/-- The horizontal coordinate of a translate. -/
theorem translation_apply (l : ℂ) (p : Hyperbolic.UpperHalfSpace) :
    (translation l p).z = p.z + l ∧ (translation l p).t = p.t :=
  ⟨rfl, rfl⟩

section Structure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The translations in the group. -/
def translationLattice : AddSubgroup ℂ where
  carrier := {l | translation l ∈ S.Γ}
  zero_mem' := by simp [translation_zero, S.Γ.one_mem]
  add_mem' {a b} ha hb := by
    simpa [translation_add] using S.Γ.mul_mem ha hb
  neg_mem' {a} ha := by
    have h : translation a * translation (-a) = 1 := by
      rw [← translation_add, add_neg_cancel, translation_zero]
    show translation (-a) ∈ S.Γ
    rw [eq_inv_of_mul_eq_one_right h]
    exact S.Γ.inv_mem ha

theorem mem_translationLattice {l : ℂ} :
    l ∈ translationLattice S ↔ translation l ∈ S.Γ := Iff.rfl

/-- The translations of a structure are discrete. -/
theorem discreteTopology_translationLattice : DiscreteTopology (translationLattice S) := by
  obtain ⟨δ, hδ, hb⟩ := exists_displacement_bound S
    (isCompact_singleton (x := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h : ({0} : Set (translationLattice S)) = (fun l : translationLattice S =>
      dist (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)
        (Hyperbolic.UpperHalfSpace.mk (l : ℂ) 1 one_pos)) ⁻¹' Iio δ := by
    ext l
    have e : translation (l : ℂ) (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) =
        Hyperbolic.UpperHalfSpace.mk (l : ℂ) 1 one_pos :=
      Hyperbolic.UpperHalfSpace.ext (by simp) rfl
    simp only [mem_singleton_iff, mem_preimage, mem_Iio]
    refine ⟨fun hl => by simp [hl, hδ], fun hl => ?_⟩
    have h1 := hb _ rfl _ l.2 (by rw [e]; exact hl)
    exact Subtype.ext (translation_injective (h1.trans translation_zero.symm))
  rw [h]
  refine isOpen_Iio.preimage (continuous_const.dist (continuous_of_continuous_sheetVector ?_))
  have hs : ∀ l : translationLattice S,
      sheetVector (Hyperbolic.UpperHalfSpace.mk (l : ℂ) 1 one_pos) =
      ![((l : ℂ).re ^ 2 + (l : ℂ).im ^ 2 + 1 ^ 2 + 1) / (2 * 1), (l : ℂ).re / 1,
        (l : ℂ).im / 1, ((l : ℂ).re ^ 2 + (l : ℂ).im ^ 2 + 1 ^ 2 - 1) / (2 * 1)] := fun l => rfl
  simp only [hs]
  fun_prop

/-- **An element of the group that fixes a null vector of `∞` is a translation.** -/
theorem exists_translation_eq (hS : S.Γ ≤ orientationPreserving)
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hg : g ∈ S.Γ) {c : ℝ}
    (hc : c ≠ 0) (hfix : linearOf g (c • nullVector ∞) = c • nullVector ∞) :
    ∃ l ∈ translationLattice S, g = translation l := by
  obtain ⟨C, rfl⟩ := hS hg
  rw [map_smul, linearOf_moebius] at hfix
  obtain ⟨h10, h00⟩ := eq_one_of_fix_infty (smul_right_injective _ hc hfix)
    fun p hp => S.free _ hg p hp
  have hd : C 1 1 * C 1 1 = 1 := by
    have := C.det_coe
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero, h00] at this
  have hn : normSq (C 1 1) = 1 := by
    have := congrArg normSq hd
    rw [map_mul, map_one] at this
    nlinarith [normSq_nonneg (C 1 1)]
  have hcc : C 1 1 * (starRingEnd ℂ) (C 1 1) = 1 := by rw [mul_conj, hn]; simp
  have h : moebius C = translation (C 0 1 / C 1 1) := IsometryEquiv.ext fun p => by
    have hne : C 1 1 ≠ 0 := fun e => by simp [e] at hd
    refine Hyperbolic.UpperHalfSpace.ext ?_ ?_
    · rw [(translation_apply _ p).1]
      show (C • p).z = _
      rw [smul_z_eq, h10, h00]
      simp [hn]
      field_simp
      linear_combination (C 1 1 * p.z + C 0 1) * hcc
    · rw [(translation_apply _ p).2]
      show (C • p).t = _
      rw [smul_t_eq, h10]
      simp [hn]
  exact ⟨_, show translation (C 0 1 / C 1 1) ∈ S.Γ from h ▸ hg, h⟩

end Structure

/-- The weights of a point of a truncation triangle; the one at its vertex is zero. -/
def triangleWeight (p : Fin 4 → ℝ) (b : Fin 4) : ℝ := p b / (2 / 3 - p b)

/-- The points of the truncation triangle at the vertex `a`. -/
def triangle (I : Fin 4 → Prop) (a : Fin 4) : Set (Fin 4 → ℝ) :=
  {p | p ∈ truncatedTetrahedron I ∧ p a = 2 / 3}

variable {I : Fin 4 → Prop} {a : Fin 4} {p p' : Fin 4 → ℝ}

theorem triangle_le (hp : p ∈ triangle I a) {b : Fin 4} (hb : b ≠ a) : p b ≤ 1 / 3 := by
  have h : p a + p b ≤ ∑ c, p c := by
    rw [← Finset.sum_pair hb.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hp.1.1.1 c
  rw [hp.1.1.2, hp.2] at h
  linarith

theorem triangle_sum (hp : p ∈ triangle I a) : ∑ b ∈ Finset.univ.erase a, p b = 1 / 3 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), hp.1.1.2, hp.2]
  norm_num

theorem triangle_exists_pos (hp : p ∈ triangle I a) : ∃ b ≠ a, 0 < p b := by
  by_contra h
  push Not at h
  have := triangle_sum hp
  rw [Finset.sum_eq_zero fun b hb =>
    le_antisymm (h b (Finset.ne_of_mem_erase hb)) (hp.1.1.1 b)] at this
  norm_num at this

theorem triangleWeight_self (hp : p ∈ triangle I a) : triangleWeight p a = 0 := by
  simp [triangleWeight, hp.2]

theorem triangleWeight_mem (hp : p ∈ triangle I a) (b : Fin 4) :
    triangleWeight p b ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_ne b a with rfl | hb
  · simp [triangleWeight_self hp]
  · have h1 := triangle_le hp hb
    have h0 := hp.1.1.1 b
    refine ⟨div_nonneg h0 (by linarith), ?_⟩
    rw [triangleWeight, div_le_one (by linarith)]
    linarith

theorem triangleWeight_ne_zero_iff (hp : p ∈ triangle I a) {b : Fin 4} :
    triangleWeight p b ≠ 0 ↔ p b ≠ 0 ∧ b ≠ a := by
  rcases eq_or_ne b a with rfl | hb
  · simp [triangleWeight_self hp]
  · have h1 := triangle_le hp hb
    simp [triangleWeight, hb, (show (2 : ℝ) / 3 - p b ≠ 0 by linarith)]

theorem apply_eq_triangleWeight (hp : p ∈ triangle I a) {b : Fin 4} (hb : b ≠ a) :
    p b = 2 / 3 * triangleWeight p b / (1 + triangleWeight p b) := by
  have h1 := triangle_le hp hb
  have h : (2 : ℝ) / 3 - p b ≠ 0 := by linarith
  have h' : 1 + triangleWeight p b = (2 / 3) / (2 / 3 - p b) := by
    rw [triangleWeight, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
    ring
  rw [h', triangleWeight, ← mul_div_assoc, div_div_div_cancel_right₀ h]
  ring

/-- **Proportional weights give one point of the triangle.** -/
theorem triangle_eq_of_weight (hp : p ∈ triangle I a) (hp' : p' ∈ triangle I a) {ν : ℝ}
    (h : ∀ b ≠ a, triangleWeight p' b = ν * triangleWeight p b) : p' = p := by
  have hmono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → 2 / 3 * x / (1 + x) ≤ 2 / 3 * y / (1 + y) := by
    intro x y hx hxy
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  suffices hs : ∀ {q q' : Fin 4 → ℝ}, q ∈ triangle I a → q' ∈ triangle I a →
      (∀ b ≠ a, triangleWeight q b ≤ triangleWeight q' b) → q = q' by
    rcases le_total 1 ν with hν | hν
    · refine (hs hp hp' fun b hb => ?_).symm
      rw [h b hb]
      exact le_mul_of_one_le_left (triangleWeight_mem hp b).1 hν
    · refine hs hp' hp fun b hb => ?_
      rw [h b hb]
      exact mul_le_of_le_one_left (triangleWeight_mem hp b).1 hν
  intro q q' hq hq' hle
  have hle' : ∀ b ∈ Finset.univ.erase a, q b ≤ q' b := fun b hb => by
    rw [apply_eq_triangleWeight hq (Finset.ne_of_mem_erase hb),
      apply_eq_triangleWeight hq' (Finset.ne_of_mem_erase hb)]
    exact hmono (triangleWeight_mem hq b).1 (hle b (Finset.ne_of_mem_erase hb))
  have heq := (Finset.sum_eq_sum_iff_of_le hle').1 ((triangle_sum hq).trans (triangle_sum hq').symm)
  funext b
  rcases eq_or_ne b a with rfl | hb
  · rw [hq.2, hq'.2]
  · exact heq b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)

/-- **Three weights give a point of the triangle.** -/
theorem exists_triangle_point {w : Fin 4 → ℝ} (hw : ∀ b, 0 ≤ w b) {b₀ : Fin 4} (hb₀ : b₀ ≠ a)
    (h₀ : 0 < w b₀) : ∃ p ∈ triangle I a, ∃ ν : ℝ, 0 < ν ∧
      ∀ b ≠ a, triangleWeight p b = ν * w b := by
  classical
  let g : ℝ → Fin 4 → ℝ := fun μ b =>
    if b = a then 0 else 2 / 3 * (μ * w b) / (1 + μ * w b)
  let F : ℝ → ℝ := fun μ => ∑ b, g μ b
  have hcont : ContinuousOn F (Ici 0) := continuousOn_finsetSum _ fun b _ => by
    simp only [g]
    split_ifs
    · exact continuousOn_const
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun μ hμ => ?_
      nlinarith [hw b, mem_Ici.1 hμ]
  have hg : ∀ μ, 0 ≤ μ → ∀ b, 0 ≤ g μ b := fun μ hμ b => by
    simp only [g]
    split_ifs
    · exact le_rfl
    · have := mul_nonneg hμ (hw b)
      positivity
  have hF : 1 / 3 ≤ F (1 / w b₀) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun b _ => hg _ (by positivity) b)
      (Finset.mem_univ b₀))
    simp only [g, if_neg hb₀, one_div_mul_cancel h₀.ne']
    norm_num
  obtain ⟨μ, hμI, hμ⟩ := intermediate_value_Icc (f := F) (show (0 : ℝ) ≤ 1 / w b₀ by positivity)
    (hcont.mono Icc_subset_Ici_self) (show (1 / 3 : ℝ) ∈ Icc (F 0) (F (1 / w b₀)) from
      ⟨by simp [F, g], hF⟩)
  have hμ0 : 0 < μ := hμI.1.lt_of_ne fun e => by
    subst e
    simp [F, g] at hμ
  have hle : ∀ b, g μ b ≤ 1 / 3 := fun b =>
    hμ ▸ Finset.single_le_sum (fun b _ => hg _ hμ0.le b) (Finset.mem_univ b)
  let q : Fin 4 → ℝ := fun b => if b = a then 2 / 3 else g μ b
  have hsum : ∑ b, q b = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have e : ∑ b ∈ Finset.univ.erase a, q b = 1 / 3 := by
      rw [← hμ, show F μ = ∑ b ∈ Finset.univ.erase a, g μ b by
        simp only [F]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp [g]]
      exact Finset.sum_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb)
    rw [e]
    simp only [q, if_pos]
    norm_num
  refine ⟨q, ⟨⟨⟨fun b => ?_, hsum⟩, fun b _ => ?_⟩, if_pos rfl⟩, μ, hμ0, fun b hb => ?_⟩
  · simp only [q]
    split_ifs
    · norm_num
    · exact hg _ hμ0.le b
  · simp only [q]
    split_ifs
    · exact le_rfl
    · linarith [hle b]
  · have h1 : 0 < 1 + μ * w b := by nlinarith [hw b]
    simp only [triangleWeight, q, if_neg hb, g]
    field_simp
    ring

/-- The edge parameters of a positively oriented shape have positive imaginary part. -/
theorem edgeParameters_im_pos {w : ℂ} (hw : 0 < w.im) (j : Fin 3) :
    0 < (UpperHalfSpace.edgeParameters w j).im := by
  have h0 : w ≠ 0 := fun e => by simp [e] at hw
  have h1 : 1 - w ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp at this
    linarith
  fin_cases j
  · simpa [UpperHalfSpace.edgeParameters] using hw
  · simp [UpperHalfSpace.edgeParameters, Complex.inv_im]
    exact div_pos hw (normSq_pos.2 h1)
  · simp [UpperHalfSpace.edgeParameters, Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.2 h0)

end TuraevViro.IdealDeveloping

end

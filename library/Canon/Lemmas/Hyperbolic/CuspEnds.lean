/-
Complete hyperbolic structures whose ends are cusps: finite volume, compactness, and cusp
neighbourhoods.
-/
import Canon.Hyperbolic.Cusp
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.MeasureTheory.DisjointTranslates
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Structures whose ends are cusps

Let `S` be a complete hyperbolic structure with group `Γ`, and suppose that the translates under
`Γ` of a compact set and of finitely many horoballs cover `H³`, where two elements of `Γ` act on
each horoball as linearly independent translations. This file proves, for explicit horoballs and
group elements:

* `Hyperbolic.UpperHalfSpace.volume_setOf_z_mem_and_lt_t`: the region over a plane set `A` above
  the height `a` has hyperbolic volume `area(A) / (2 a²)`.
* `Hyperbolic.CompleteStructure.volume_le_of_forall_exists_mem`: the volume of `S` is at most the
  volume of a measurable set that meets every orbit.
* `Hyperbolic.CompleteStructure.volume_lt_top_of_cusps`: the structure has finite volume.
* `Hyperbolic.CompleteStructure.isCuspHoroball_mul_dilationMatrix_of_cusps`,
  `Hyperbolic.CompleteStructure.exists_isCuspNeighbourhood_of_cusps`: the closed horoballs of
  height two in the coordinates of the horoballs project to pairwise disjoint cusp neighbourhoods,
  which together with a compact set cover the quotient.
* `Hyperbolic.CompleteStructure.eq_of_cusps`: the number of horoballs is determined by the
  structure. The proof compares displacements: deep inside a horoball the generating
  translations move points by little, while on the translates of a compact set every nontrivial
  element of the group moves points by a definite amount
  (`Hyperbolic.CompleteStructure.exists_pos_forall_le_dist_apply`).
-/

open Complex MeasureTheory Metric Set Matrix
open scoped ENNReal

noncomputable section

/-! ### Two general facts -/

/-- A preconnected nonempty set that is covered by open sets, any two of which are equal or
disjoint, lies in one of them. -/
theorem IsPreconnected.exists_subset_of_subset_iUnion {α ι : Type*} [TopologicalSpace α]
    {B : Set α} (hB : IsPreconnected B) (hne : B.Nonempty) {U : ι → Set α}
    (hU : ∀ i, IsOpen (U i)) (hd : ∀ i j, U i = U j ∨ Disjoint (U i) (U j))
    (hcov : B ⊆ ⋃ i, U i) : ∃ i, B ⊆ U i := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
  refine ⟨i, ?_⟩
  set V : Set α := ⋃ (j : ι) (_ : Disjoint (U i) (U j)), U j with hV
  have hVo : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j
  have hsub : B ⊆ U i ∪ V := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hx)
    rcases hd i j with h | h
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hj⟩)
  have hdisj : B ∩ (U i ∩ V) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨j, h, hj⟩ := mem_iUnion₂.1 hx.2.2
    exact disjoint_left.1 h hx.2.1 hj
  rcases isPreconnected_iff_subset_of_disjoint.1 hB (U i) V (hU i) hVo hsub hdisj with h | h
  · exact h
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (h hy)
    exact absurd hyj (disjoint_left.1 hj hi)

/-- Finitely many positive numbers have a positive lower bound, which can be taken at most
one. -/
theorem Set.Finite.exists_pos_forall_le_of_pos {α : Type*} {Φ : Set α} (hΦ : Φ.Finite) {f : α → ℝ}
    (hf : ∀ x ∈ Φ, 0 < f x) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x ∈ Φ, ρ ≤ f x := by
  classical
  have hne : (insert 1 (hΦ.toFinset.image f)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert 1 (hΦ.toFinset.image f)).min' hne, ?_, ?_, fun x hx => ?_⟩
  · have h := Finset.min'_mem _ hne
    rcases Finset.mem_insert.1 h with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h
      rw [← hxe]
      exact hf x (hΦ.mem_toFinset.1 hx)
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · exact Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (hΦ.mem_toFinset.2 hx)))

namespace Hyperbolic

namespace UpperHalfSpace

/-! ### The volume of the region above a plane set -/

/-- The integral of `t⁻³` over the half-line `t > a` is `1 / (2 a²)`. -/
theorem lintegral_Ioi_inv_cube {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (1 / t ^ 3) = ENNReal.ofReal (1 / (2 * a ^ 2)) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have h2 : ∫ t in Ioi a, t ^ (-3 : ℝ) = 1 / (2 * a ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
    have h3 : a ^ ((-3 : ℝ) + 1) = (a ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ha.le]
      norm_cast
    rw [h3]
    field_simp
    norm_num
  rw [← h2, ofReal_integral_eq_lintegral_ofReal h1]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans ha ht
    rw [Real.rpow_neg ht0.le, one_div]
    norm_cast
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact Real.rpow_nonneg (lt_trans ha ht).le _

/-- The region of the upper half-space over a measurable set `A` of the plane and above the
height `a` is measurable. -/
theorem measurableSet_setOf_z_mem_and_lt_t {A : Set ℂ} (hA : MeasurableSet A) (a : ℝ) :
    MeasurableSet {p : UpperHalfSpace | p.z ∈ A ∧ a < p.t} := by
  have h : {p : UpperHalfSpace | p.z ∈ A ∧ a < p.t} = coords ⁻¹' (A ×ˢ Ioi a) := by
    ext p
    simp [coords]
  rw [h]
  exact continuous_coords.measurable (hA.prod measurableSet_Ioi)

/-- The region of the upper half-space over a measurable set `A` of the plane and above the
height `a > 0` has hyperbolic volume `area(A) / (2 a²)`. -/
theorem volume_setOf_z_mem_and_lt_t {A : Set ℂ} (hA : MeasurableSet A) {a : ℝ} (ha : 0 < a) :
    volume {p : UpperHalfSpace | p.z ∈ A ∧ a < p.t} =
      volume A * ENNReal.ofReal (1 / (2 * a ^ 2)) := by
  have himg : coords '' {p : UpperHalfSpace | p.z ∈ A ∧ a < p.t} = A ×ˢ Ioi a := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · rintro ⟨h1, h2⟩
      exact ⟨mk q.1 q.2 (lt_trans ha h2), ⟨h1, h2⟩, rfl⟩
  rw [volume_eq_lintegral (measurableSet_setOf_z_mem_and_lt_t hA a), himg]
  have hprod : (volume : Measure (ℂ × ℝ)) = (volume : Measure ℂ).prod (volume : Measure ℝ) := rfl
  rw [hprod, setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_Ioi_inv_cube ha, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  rw [mul_comm]

end UpperHalfSpace

open UpperHalfSpace


/-! ### Lattices of translations -/

/-- Every complex number differs from a point of the lattice spanned by two complex numbers `a`,
`b` that are linearly independent over `ℝ` by at most `‖a‖ + ‖b‖`. -/
theorem exists_int_norm_sub_le {a b : ℂ} (h : LinearIndependent ℝ ![a, b]) (z : ℂ) :
    ∃ x y : ℤ, ‖z - (x * a + y * b)‖ ≤ ‖a‖ + ‖b‖ := by
  obtain ⟨s, t, hz⟩ : ∃ s t : ℝ, z = s * a + t * b := by
    set B := basisOfLinearIndependentOfCardEqFinrank h (by simp) with hB
    have hz := B.sum_repr z
    rw [Fin.sum_univ_two, hB, coe_basisOfLinearIndependentOfCardEqFinrank] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hz
    exact ⟨_, _, hz.symm⟩
  refine ⟨⌊s⌋, ⌊t⌋, ?_⟩
  have e : z - ((⌊s⌋ : ℂ) * a + (⌊t⌋ : ℂ) * b) =
      ((Int.fract s : ℝ) : ℂ) * a + ((Int.fract t : ℝ) : ℂ) * b := by
    rw [hz]
    simp only [Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

/-- If the isometries `m` and `l` are, in the coordinate `g`, the translations by `a` and `b`,
then `m ^ x * l ^ y` is the translation by `x a + y b` in this coordinate. -/
theorem zpow_mul_zpow_apply_smul {m l : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ}
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p) (x y : ℤ) (p : UpperHalfSpace) :
    (m ^ x * l ^ y) (g • p) = g • UpperHalfSpace.shift (x * a + y * b) p := by
  rw [eq_conj_translation hm, eq_conj_translation hl, conj_zpow, conj_zpow, translation_zpow,
    translation_zpow]
  have e : moebius g * translation (x * a) * (moebius g)⁻¹ *
      (moebius g * translation (y * b) * (moebius g)⁻¹) =
      moebius g * translation (x * a + y * b) * (moebius g)⁻¹ := by
    rw [translation_add]
    group
  rw [e]
  show (moebius g) (translation (x * a + y * b) ((moebius g)⁻¹ (moebius g p))) = _
  rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
  rfl


/-! ### Horoballs -/

/-- The horoball with coordinate `g` is the image of the horoball of height one about the point
at infinity under the isometry of `g`. -/
theorem horoball_eq_image_moebius (g : SpecialLinearGroup (Fin 2) ℂ) :
    horoball g = moebius g '' {p | 1 < p.t} :=
  rfl

/-- Horoballs are open. -/
theorem isOpen_horoball (g : SpecialLinearGroup (Fin 2) ℂ) : IsOpen (horoball g) := by
  rw [horoball_eq_image_moebius]
  refine (moebius g).toHomeomorph.isOpenMap _ ?_
  exact isOpen_lt continuous_const (continuous_snd.comp continuous_coords)

/-- Horoballs are not empty. -/
theorem horoball_nonempty (g : SpecialLinearGroup (Fin 2) ℂ) : (horoball g).Nonempty :=
  ⟨g • UpperHalfSpace.mk 0 2 two_pos, UpperHalfSpace.mk 0 2 two_pos, by simp, rfl⟩

/-- An isometry that is a translation in the coordinate `g` maps the horoball with coordinate
`g` onto itself. -/
theorem image_horoball_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) : γ '' horoball g = horoball g := by
  rw [horoball_eq_image_moebius, image_image]
  have e : (fun p => γ (moebius g p)) = fun p => moebius g (translation w p) :=
    funext fun p => h p
  rw [e, ← image_image (moebius g) (translation w),
    image_setOf_lt_t_of_forall_t_eq (translation w) (translation_apply_t w) 1]

/-- The elements of the group generated by two isometries that are translations in the
coordinate `g` map the horoball with coordinate `g` onto itself. -/
theorem image_horoball_of_mem_closure {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ}
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p)
    (hγ : γ ∈ Subgroup.closure {m, l}) : γ '' horoball g = horoball g := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact image_horoball_of_shift hm
    · exact image_horoball_of_shift hl
  | one => exact image_id _
  | mul x y _ _ hx hy =>
    have e : (fun p => (x * y) p) = fun p => x (y p) := rfl
    rw [show ((x * y : UpperHalfSpace ≃ᵢ UpperHalfSpace) : UpperHalfSpace → UpperHalfSpace) =
      fun p => x (y p) from rfl, ← image_image x y, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [image_image]
    have e : (fun p => x⁻¹ (x p)) = id := funext fun p => x.symm_apply_apply p
    rw [e, image_id]

/-! ### Displacements of translations in a coordinate -/

/-- The hyperbolic cosine of a nonnegative number `x` is at least `1 + x² / 2`. -/
theorem one_add_sq_div_two_le_cosh {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    rw [this, Real.cosh_sq]
    ring
  have h2 : x / 2 ≤ Real.sinh (x / 2) := Real.self_le_sinh_iff.2 (by positivity)
  have h3 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  rw [h1]
  nlinarith

/-- The displacement of an isometry that is the translation by `w` in the coordinate `g`: the
point with coordinates `q` is moved by the distance `d` with `cosh d = 1 + |w|² / (2 t²)`, where
`t` is the height of `q`. -/
theorem cosh_dist_smul_apply_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (q : UpperHalfSpace) :
    Real.cosh (dist (g • q) (γ (g • q))) = 1 + Complex.normSq w / (2 * q.t ^ 2) := by
  rw [h, dist_smul]
  exact cosh_dist_mk_add q w

/-- The elements of the group generated by two isometries that are translations in the
coordinate `g` are translations in this coordinate. -/
theorem exists_shift_of_mem_closure {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ}
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p)
    (hγ : γ ∈ Subgroup.closure {m, l}) :
    ∃ w : ℂ, ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p := by
  have e1 := eq_conj_translation hm
  have e2 := eq_conj_translation hl
  rw [e1, e2] at hγ
  have key : Subgroup.closure {moebius g * translation a * (moebius g)⁻¹,
      moebius g * translation b * (moebius g)⁻¹} ≤
      (Subgroup.closure {translation a, translation b}).map
        (MulAut.conj (moebius g)).toMonoidHom := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨translation a, Subgroup.subset_closure (mem_insert _ _), rfl⟩
    · exact ⟨translation b, Subgroup.subset_closure (mem_insert_of_mem _ rfl), rfl⟩
  obtain ⟨τ, hτ, rfl⟩ := key hγ
  obtain ⟨x, y, rfl⟩ := mem_closure_pair_translation.1 hτ
  refine ⟨x * a + y * b, fun p => ?_⟩
  show (moebius g) (translation (x * a + y * b) ((moebius g)⁻¹ (moebius g p))) = _
  rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
  rfl

/-- The part of a horoball above a height `T ≥ 0` of its coordinate is preconnected. -/
theorem isPreconnected_image_smul_setOf_lt_t (g : SpecialLinearGroup (Fin 2) ℂ) {T : ℝ}
    (hT : 0 ≤ T) : IsPreconnected ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t}) := by
  have hc : Continuous fun x : ℂ × ℝ =>
      UpperHalfSpace.mk x.1 (T + Real.exp x.2) (add_pos_of_nonneg_of_pos hT (Real.exp_pos _)) :=
    Continuous.subtype_mk (by fun_prop) _
  have hr : {p : UpperHalfSpace | T < p.t} = range fun x : ℂ × ℝ =>
      UpperHalfSpace.mk x.1 (T + Real.exp x.2)
        (add_pos_of_nonneg_of_pos hT (Real.exp_pos _)) := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.z, Real.log (p.t - T)), UpperHalfSpace.ext rfl ?_⟩
      show T + Real.exp (Real.log (p.t - T)) = p.t
      rw [Real.exp_log (sub_pos.2 hp)]
      ring
    · rintro ⟨x, rfl⟩
      show T < T + Real.exp x.2
      linarith [Real.exp_pos x.2]
  rw [hr]
  exact (isPreconnected_range hc).image _ (moebius g).continuous.continuousOn

/-! ### Closed horoballs inside a horoball -/

/-- An isometry that is a translation in the coordinate `g` maps the set of the points whose
height in this coordinate lies in `s` onto itself. -/
theorem image_smul_setOf_t_mem_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (s : Set ℝ) :
    γ '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t ∈ s}) =
      (fun p : UpperHalfSpace => g • p) '' {p | p.t ∈ s} := by
  rw [image_image]
  have e : (fun p => γ (g • p)) = fun p => g • translation w p := funext fun p => h p
  rw [e, ← image_image (fun p : UpperHalfSpace => g • p) (translation w),
    image_setOf_t_mem_of_forall_t_eq (translation w) (translation_apply_t w) s]

/-- The elements of the group generated by two isometries that are translations in the
coordinate `g` map the set of the points whose height in this coordinate lies in `s` onto
itself. -/
theorem image_smul_setOf_t_mem_of_mem_closure {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {a b : ℂ}
    (hm : ∀ p, m (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, l (g • p) = g • UpperHalfSpace.shift b p)
    (hγ : γ ∈ Subgroup.closure {m, l}) (s : Set ℝ) :
    γ '' ((fun p : UpperHalfSpace => g • p) '' {p | p.t ∈ s}) =
      (fun p : UpperHalfSpace => g • p) '' {p | p.t ∈ s} := by
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure hm hl hγ
  exact image_smul_setOf_t_mem_of_shift hw s

/-- The closed horoball with coordinate `g * dilationMatrix c hc` is the set of the points of
height at least `c` in the coordinate `g`. -/
theorem closedHoroball_mul_dilationMatrix (g : SpecialLinearGroup (Fin 2) ℂ) (c : ℝ)
    (hc : 0 < c) :
    closedHoroball (g * dilationMatrix c hc) =
      (fun p : UpperHalfSpace => g • p) '' {p | c ≤ p.t} := by
  unfold closedHoroball
  rw [← image_dilationMatrix_smul c hc, image_image]
  exact image_congr fun p _ => mul_smul g (dilationMatrix c hc) p

/-- For `1 < c` the closed horoball with coordinate `g * dilationMatrix c hc` lies in the open
horoball with coordinate `g`. -/
theorem closedHoroball_mul_dilationMatrix_subset (g : SpecialLinearGroup (Fin 2) ℂ) {c : ℝ}
    (hc : 1 < c) :
    closedHoroball (g * dilationMatrix c (one_pos.trans hc)) ⊆ horoball g := by
  rw [closedHoroball_mul_dilationMatrix]
  exact image_mono fun p (hp : c ≤ p.t) => lt_of_lt_of_le hc hp

/-- An isometry that is the translation by `w` in the coordinate `g` is the translation by
`w / c` in the coordinate `g * dilationMatrix c hc`. -/
theorem apply_mul_dilationMatrix_smul {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p, γ (g • p) = g • UpperHalfSpace.shift w p) (c : ℝ) (hc : 0 < c)
    (p : UpperHalfSpace) :
    γ ((g * dilationMatrix c hc) • p) =
      (g * dilationMatrix c hc) • UpperHalfSpace.shift (w / c) p := by
  rw [mul_smul, h, mul_smul]
  exact congrArg (fun q => g • q) (translation_dilationMatrix_smul c hc w p)

/-- The set of the points `(z, t)` of `H³` with `|z| ≤ R` and `c ≤ t ≤ d` is compact, for
`c > 0`. -/
theorem isCompact_setOf_norm_z_le_and_t_mem_Icc (R : ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    IsCompact {p : UpperHalfSpace | ‖p.z‖ ≤ R ∧ p.t ∈ Icc c d} := by
  have hcont : Continuous fun x : ℂ × ℝ =>
      UpperHalfSpace.mk x.1 (max x.2 c) (lt_of_lt_of_le hc (le_max_right _ _)) :=
    Continuous.subtype_mk (by fun_prop) _
  have himg : {p : UpperHalfSpace | ‖p.z‖ ≤ R ∧ p.t ∈ Icc c d} =
      (fun x : ℂ × ℝ => UpperHalfSpace.mk x.1 (max x.2 c)
        (lt_of_lt_of_le hc (le_max_right _ _))) '' (closedBall (0 : ℂ) R ×ˢ Icc c d) := by
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      refine ⟨(p.z, p.t), ⟨mem_closedBall_zero_iff.2 hp1, hp2⟩, UpperHalfSpace.ext rfl ?_⟩
      exact max_eq_left hp2.1
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.1 hx1, ?_⟩
      show max x.2 c ∈ Icc c d
      rw [max_eq_left hx2.1]
      exact hx2
  rw [himg]
  exact ((isCompact_closedBall (0 : ℂ) R).prod isCompact_Icc).image hcont

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-! ### Volume -/

/-- The volume of a complete hyperbolic structure is at most the volume of any measurable subset
of `H³` that meets every orbit of the group. -/
theorem volume_le_of_forall_exists_mem {F : Set UpperHalfSpace} (hF : MeasurableSet F)
    (hcov : ∀ p : UpperHalfSpace, ∃ γ ∈ S.Γ, γ p ∈ F) : S.volume ≤ MeasureTheory.volume F := by
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  have hfin : ∀ (c : UpperHalfSpace) (r : ℝ),
      {γ : S.Γ | ((fun p => γ • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
      fun γ hγ => ⟨γ.2, hγ⟩
  have : Countable S.Γ := countable_of_finite_closedBall hfin
  have : MeasurableConstSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.continuous.measurable⟩
  have : SMulInvariantMeasure S.Γ UpperHalfSpace (MeasureTheory.volume : Measure UpperHalfSpace) :=
    ⟨fun γ _ hs => (UpperHalfSpace.measurePreserving_isometryEquiv γ.1).measure_preimage
      hs.nullMeasurableSet⟩
  refine iSup₂_le fun B hB => ?_
  refine measure_le_of_forall_disjoint_of_covers (G := S.Γ) hB.1
    (fun γ hγ => hB.2 γ γ.2 fun h => hγ (Subtype.ext h)) hF fun p => ?_
  obtain ⟨γ, hγ, h⟩ := hcov p
  exact ⟨⟨γ, hγ⟩, h⟩

/-- A complete hyperbolic structure whose ends are cusps has finite volume: if the translates of
a compact set and of finitely many horoballs cover `H³`, and on each horoball two elements of the
group act as translations by complex numbers that are linearly independent over `ℝ`, then the
volume is finite. -/
theorem volume_lt_top_of_cusps {k : ℕ} (g : Fin k → SpecialLinearGroup (Fin 2) ℂ)
    (a b : Fin k → ℂ) (m l : Fin k → S.Γ) (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)) : S.volume < ⊤ := by
  set E : Fin k → Set UpperHalfSpace :=
    fun i => {p | p.z ∈ closedBall (0 : ℂ) (‖a i‖ + ‖b i‖) ∧ 1 < p.t} with hE
  have hEm : ∀ i, MeasurableSet (E i) :=
    fun i => measurableSet_setOf_z_mem_and_lt_t measurableSet_closedBall 1
  have hFm : MeasurableSet (K ∪ ⋃ i, moebius (g i) '' E i) :=
    hK.measurableSet.union
      (MeasurableSet.iUnion fun i => measurableSet_image_isometryEquiv _ (hEm i))
  have hEfin : ∀ i, MeasureTheory.volume (E i) < ⊤ := fun i => by
    rw [hE, volume_setOf_z_mem_and_lt_t measurableSet_closedBall one_pos]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top ENNReal.ofReal_lt_top
  have hFfin : MeasureTheory.volume (K ∪ ⋃ i, moebius (g i) '' E i) < ⊤ := by
    refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, ?_⟩)
    refine (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    rw [volume_image_isometryEquiv]
    exact hEfin i
  refine (S.volume_le_of_forall_exists_mem hFm fun p => ?_).trans_lt hFfin
  obtain ⟨γ, hγ, hp⟩ := hcov p
  rcases hp with hp | hp
  · exact ⟨γ, hγ, Or.inl hp⟩
  · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hab i) q.z
    refine ⟨((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
      (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y)) * γ,
      S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.zpow_mem (m i).2 _) (S.Γ.zpow_mem (l i).2 _)) hγ,
      Or.inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
    have hqp' : γ p = g i • q := hqp.symm
    rw [IsometryEquiv.mul_apply, hqp', zpow_mul_zpow_apply_smul (hm i) (hl i)]
    refine ⟨UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q, ⟨?_, hq⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q).z =
        q.z - (x * a i + y * b i) := by
      show q.z + _ = _
      push_cast
      ring
    rw [e]
    exact hxy

/-! ### Compactness -/

/-- If the translates of a compact subset of `H³` under the group of a complete hyperbolic
structure cover `H³`, then the space is compact. -/
theorem compactSpace_of_forall_exists_mem {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K) : CompactSpace X := by
  refine ⟨?_⟩
  have h : (univ : Set X) = S.proj '' K := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨γ, hγ, hp⟩ := hcov p
    exact ⟨γ p, hp, S.proj_apply_of_mem hγ p⟩
  rw [h]
  exact hK.image S.proj_continuous

/-- If a space with a complete hyperbolic structure is compact, then the translates of some
closed ball of `H³` under the group cover `H³`. -/
theorem exists_isCompact_forall_exists_mem [CompactSpace X] :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧ ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K := by
  set c : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos with hc
  have hopen : ∀ n : ℕ, IsOpen (S.proj '' ball c n) := fun n => S.proj_isOpenMap _ isOpen_ball
  have hcover : (univ : Set X) ⊆ ⋃ n : ℕ, S.proj '' ball c n := by
    intro x _
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨n, hn⟩ := exists_nat_gt (dist p c)
    exact mem_iUnion.2 ⟨n, p, hn, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  obtain ⟨N, hN⟩ := t.exists_le
  refine ⟨closedBall c N, isCompact_closedBall c N, fun p => ?_⟩
  obtain ⟨n, hn, q, hq, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ (S.proj p)))
  obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact ⟨γ, hγ, ball_subset_closedBall (ball_subset_ball (Nat.cast_le.2 (hN n hn)) hq)⟩

/-! ### Images in the quotient -/

/-- Two subsets of `H³` such that no element of the group maps a point of the first to a point of
the second have disjoint images in the quotient. -/
theorem disjoint_proj_image {B B' : Set UpperHalfSpace}
    (h : ∀ γ ∈ S.Γ, ¬(γ '' B ∩ B').Nonempty) : Disjoint (S.proj '' B) (S.proj '' B') := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
  obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp.symm
  exact h γ hγ ⟨γ p, ⟨p, hp, rfl⟩, hq⟩

/-- If the translates under the group of a compact set and of a family of open sets cover `H³`,
then the complement of the images of the open sets in the quotient is compact. -/
theorem isCompact_compl_iUnion_proj_image {ι : Type*} {B : ι → Set UpperHalfSpace}
    (hB : ∀ i, IsOpen (B i)) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, B i) : IsCompact (⋃ i, S.proj '' B i)ᶜ := by
  refine (hK.image S.proj_continuous).of_isClosed_subset
    (isOpen_iUnion fun i => S.proj_isOpenMap _ (hB i)).isClosed_compl fun x hx => ?_
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨γ, hγ, hp⟩ := hcov p
  rcases hp with hp | hp
  · exact ⟨γ p, hp, S.proj_apply_of_mem hγ p⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact absurd (mem_iUnion.2 ⟨i, ⟨γ p, hi, S.proj_apply_of_mem hγ p⟩⟩ :
      S.proj p ∈ ⋃ i, S.proj '' B i) hx

/-! ### The number of cusps -/

/-- On a compact subset of `H³` the nontrivial elements of the group of a complete hyperbolic
structure move every point by at least a fixed positive distance. -/
theorem exists_pos_forall_le_dist_apply {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ δ ∈ S.Γ, δ ≠ 1 → ε ≤ dist x (δ x) := by
  refine hK.induction_on (p := fun s => ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ δ ∈ S.Γ, δ ≠ 1 →
    ε ≤ dist x (δ x)) ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', fun x hx δ hδ hδ1 => ?_⟩
    rcases hx with hx | hx
    · exact (min_le_left _ _).trans (h x hx δ hδ hδ1)
    · exact (min_le_right _ _).trans (h' x hx δ hδ hδ1)
  · intro x _
    have hfin : {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace | (δ ∈ S.Γ ∧
        (δ '' closedBall x 1 ∩ closedBall x 1).Nonempty) ∧ δ ≠ 1}.Finite :=
      (S.properlyDiscontinuous x 1).subset fun δ hδ => hδ.1
    obtain ⟨ρ, hρ, hρ1, hρle⟩ := hfin.exists_pos_forall_le_of_pos
      (f := fun δ => dist x (δ x)) fun δ hδ => by
        refine dist_pos.2 fun h => hδ.2 (S.free δ hδ.1.1 x h.symm)
    refine ⟨ball x (ρ / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),
      ρ / 2, by positivity, fun y hy δ hδ hδ1 => ?_⟩
    have hy' : dist y x < ρ / 4 := hy
    by_cases hmeet : (δ '' closedBall x 1 ∩ closedBall x 1).Nonempty
    · have h1 : ρ ≤ dist x (δ x) := hρle δ ⟨⟨hδ, hmeet⟩, hδ1⟩
      have h2 : dist x (δ x) ≤ dist x y + dist y (δ y) + dist (δ y) (δ x) := dist_triangle4 _ _ _ _
      rw [δ.dist_eq, dist_comm x y] at h2
      linarith
    · have hyb : y ∈ closedBall x 1 := mem_closedBall.2 (by linarith)
      have h1 : δ y ∉ closedBall x 1 := fun h => hmeet ⟨δ y, ⟨y, hyb, rfl⟩, h⟩
      rw [mem_closedBall, not_le] at h1
      have h2 : dist (δ y) x ≤ dist (δ y) y + dist y x := dist_triangle _ _ _
      rw [dist_comm (δ y) y] at h2
      linarith

/-- Far enough inside a horoball on which a nontrivial element of the group acts as a
translation, no point has a translate in a given compact set. -/
theorem exists_forall_lt_t_apply_notMem {g : SpecialLinearGroup (Fin 2) ℂ} {a : ℂ} {m : S.Γ}
    (ha : a ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift a p)
    {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ q : UpperHalfSpace, T < q.t → ∀ γ ∈ S.Γ, γ (g • q) ∉ K := by
  obtain ⟨ε, hε, hle⟩ := S.exists_pos_forall_le_dist_apply hK
  refine ⟨max 1 (‖a‖ / ε), le_max_left _ _, fun q hq γ hγ hmem => ?_⟩
  have hq0 := q.t_pos
  have hm1 : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ≠ 1 := fun h => by
    have h1 := hm (UpperHalfSpace.mk 0 1 one_pos)
    rw [h] at h1
    have h2 : UpperHalfSpace.mk 0 1 one_pos =
        UpperHalfSpace.shift a (UpperHalfSpace.mk 0 1 one_pos) :=
      smul_left_cancel g h1
    have h3 := congrArg UpperHalfSpace.z h2
    exact ha (by simpa [UpperHalfSpace.shift] using h3.symm)
  have hconj : γ * m * γ⁻¹ ∈ S.Γ := S.Γ.mul_mem (S.Γ.mul_mem hγ m.2) (S.Γ.inv_mem hγ)
  have hconj1 : γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹ ≠ 1 := fun h => hm1 (by
    have : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) = γ⁻¹ * (γ * m * γ⁻¹) * γ := by group
    rw [this, h]
    group)
  have h1 := hle _ hmem _ hconj hconj1
  have h2 : dist (γ (g • q)) ((γ * (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) (γ (g • q))) =
      dist (g • q) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • q)) := by
    show dist (γ (g • q)) (γ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ⁻¹ (γ (g • q))))) = _
    rw [show γ⁻¹ (γ (g • q)) = g • q from γ.symm_apply_apply _, γ.dist_eq]
  rw [h2] at h1
  have h3 := cosh_dist_smul_apply_of_shift hm q
  have h4 : ‖a‖ / q.t < ε := by
    rw [div_lt_iff₀ hq0]
    have : ‖a‖ / ε < q.t := lt_of_le_of_lt (le_max_right _ _) hq
    rw [div_lt_iff₀ hε] at this
    linarith
  have h5 : Real.cosh (dist (g • q) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • q))) <
      Real.cosh ε := by
    rw [h3]
    have h6 : Complex.normSq a / (2 * q.t ^ 2) = (‖a‖ / q.t) ^ 2 / 2 := by
      rw [Complex.normSq_eq_norm_sq]
      field_simp
    rw [h6]
    have h7 : (‖a‖ / q.t) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ h4 (div_nonneg (norm_nonneg _) hq0.le) two_ne_zero
    have h8 : 1 + ε ^ 2 / 2 ≤ Real.cosh ε := one_add_sq_div_two_le_cosh hε.le
    linarith
  rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos hε] at h5
  linarith

/-- The deep part of a horoball on which a nontrivial element of the group acts as a translation
is mapped, by some element of the group, into one of the horoballs of a system of cusps. -/
theorem exists_forall_lt_t_apply_mem_horoball {g : SpecialLinearGroup (Fin 2) ℂ} {a : ℂ}
    {m : S.Γ} (ha : a ≠ 0)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift a p)
    {k' : ℕ} (g' : Fin k' → SpecialLinearGroup (Fin 2) ℂ) (a' b' : Fin k' → ℂ)
    (m' l' : Fin k' → S.Γ)
    (hm' : ∀ i p, (m' i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (a' i) p)
    (hl' : ∀ i p, (l' i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (b' i) p)
    (hsep' : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g' i) ∩ horoball (g' j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m' i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l' i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K' : Set UpperHalfSpace} (hK' : IsCompact K')
    (hcov' : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K' ∪ ⋃ i, horoball (g' i)) :
    ∃ (j : Fin k') (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (T : ℝ), γ ∈ S.Γ ∧ 1 ≤ T ∧
      ∀ q : UpperHalfSpace, T < q.t → γ (g • q) ∈ horoball (g' j) := by
  obtain ⟨T, hT, hnot⟩ := S.exists_forall_lt_t_apply_notMem ha hm hK'
  have hpre := isPreconnected_image_smul_setOf_lt_t g (zero_le_one.trans hT)
  have hne : ((fun p : UpperHalfSpace => g • p) '' {p | T < p.t}).Nonempty :=
    ⟨_, UpperHalfSpace.mk 0 (T + 1) (by linarith), (by simp : T < T + 1), rfl⟩
  have hd : ∀ x y : S.Γ × Fin k',
      (x.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' x.2) =
        (y.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' y.2) ∨
      Disjoint ((x.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' x.2))
        ((y.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' y.2)) := by
    rintro ⟨γ₁, j₁⟩ ⟨γ₂, j₂⟩
    by_cases hmeet : ((γ₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' j₁) ∩
        (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' j₂)).Nonempty
    · left
      obtain ⟨_, ⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, h12⟩⟩ := hmeet
      have hmem : (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ₁ ∈ S.Γ :=
        S.Γ.mul_mem (S.Γ.inv_mem γ₂.2) γ₁.2
      have h3 : ((γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ * γ₁) p₁ = p₂ := by
        show (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ ((γ₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p₁)
          = p₂
        rw [← h12]
        exact (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply p₂
      obtain ⟨rfl, hcl⟩ := hsep' j₁ j₂ _ hmem ⟨p₂, ⟨p₁, hp₁, h3⟩, hp₂⟩
      have h4 := image_horoball_of_mem_closure (hm' j₁) (hl' j₁) hcl
      show (γ₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' j₁) =
        (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' j₁)
      conv_rhs => rw [← h4]
      rw [image_image]
      refine image_congr fun p _ => ?_
      show (γ₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p = (γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
        ((γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ ((γ₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p))
      exact ((γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace).apply_symm_apply _).symm
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))
  have hcov : (fun p : UpperHalfSpace => g • p) '' {p | T < p.t} ⊆ ⋃ x : S.Γ × Fin k',
      (x.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' x.2) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, hmem⟩ := hcov' (g • q)
    rcases hmem with hmem | hmem
    · exact absurd hmem (hnot q hq γ hγ)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      refine mem_iUnion.2 ⟨(⟨γ⁻¹, S.Γ.inv_mem hγ⟩, j), γ (g • q), hj, ?_⟩
      exact γ.symm_apply_apply _
  obtain ⟨⟨γ, j⟩, hsub⟩ := hpre.exists_subset_of_subset_iUnion hne
    (U := fun x : S.Γ × Fin k' => (x.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g' x.2))
    (fun x => (x.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace).toHomeomorph.isOpenMap _
      (isOpen_horoball _)) hd hcov
  refine ⟨j, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹, T, S.Γ.inv_mem γ.2, hT, fun q hq => ?_⟩
  obtain ⟨p, hp, hpq⟩ := hsub ⟨q, hq, rfl⟩
  have hpq' : g • q = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p := hpq.symm
  rw [hpq']
  show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) ∈ _
  rw [show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)
    = p from (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply p]
  exact hp

/-- If the deep part of a first horoball, on which a nontrivial element of the group acts as a
translation, is mapped by an element of the group into a second horoball, which covers a cusp,
and the deep part of the second is mapped by an element of the group into a third horoball, then
some element of the group maps a point of the first horoball into the third. -/
theorem exists_image_horoball_inter_horoball_nonempty {g₁ : SpecialLinearGroup (Fin 2) ℂ}
    {a₁ : ℂ} {m₁ : S.Γ} (ha₁ : a₁ ≠ 0)
    (hm₁ : ∀ p, (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₁ • p) =
      g₁ • UpperHalfSpace.shift a₁ p)
    {g' : SpecialLinearGroup (Fin 2) ℂ} {a' b' : ℂ} {m' l' : S.Γ}
    (hm' : ∀ p, (m' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' • p) =
      g' • UpperHalfSpace.shift a' p)
    (hl' : ∀ p, (l' : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' • p) =
      g' • UpperHalfSpace.shift b' p)
    (hsep' : ∀ γ ∈ S.Γ, (γ '' horoball g' ∩ horoball g').Nonempty →
      γ ∈ Subgroup.closure
        {(m' : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l' : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {g₂ : SpecialLinearGroup (Fin 2) ℂ}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) {T : ℝ} (hT : 1 ≤ T)
    (h : ∀ q : UpperHalfSpace, T < q.t → γ (g₁ • q) ∈ horoball g')
    {γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ' : γ' ∈ S.Γ) {T' : ℝ}
    (h' : ∀ q : UpperHalfSpace, T' < q.t → γ' (g' • q) ∈ horoball g₂) :
    ∃ δ ∈ S.Γ, (δ '' horoball g₁ ∩ horoball g₂).Nonempty := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have ha0 : 0 < ‖a₁‖ := norm_pos_iff.2 ha₁
  -- the conjugate of `m₁` by `γ` preserves the second horoball
  set q₀ : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith) with hq₀
  have hδ₀ : γ * (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹ ∈ S.Γ :=
    S.Γ.mul_mem (S.Γ.mul_mem hγ m₁.2) (S.Γ.inv_mem hγ)
  have hy : γ (g₁ • q₀) ∈ horoball g' := h q₀ (by simp [hq₀])
  have hy' : (γ * (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) (γ (g₁ • q₀)) ∈ horoball g' := by
    show γ ((m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ⁻¹ (γ (g₁ • q₀)))) ∈ _
    rw [show γ⁻¹ (γ (g₁ • q₀)) = g₁ • q₀ from γ.symm_apply_apply _, hm₁]
    exact h _ (by simp [hq₀, UpperHalfSpace.shift])
  obtain ⟨w, hw⟩ := exists_shift_of_mem_closure hm' hl'
    (hsep' _ hδ₀ ⟨_, ⟨_, hy, rfl⟩, hy'⟩)
  -- a point far inside the second horoball
  set s : ℝ := max T' (T * (‖w‖ + 1) / ‖a₁‖) + 1 with hs
  have hsT' : T' < s := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hs2 : T * (‖w‖ + 1) / ‖a₁‖ < s := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hs0 : 0 < s := lt_trans (by positivity) hs2
  set x : UpperHalfSpace := g' • UpperHalfSpace.mk 0 s hs0 with hx
  set q : UpperHalfSpace := g₁⁻¹ • γ⁻¹ x with hq
  have hgq : g₁ • q = γ⁻¹ x := smul_inv_smul g₁ _
  have hdist : dist (g₁ • q) ((m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g₁ • q)) =
      dist x ((γ * (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) x) := by
    rw [hgq]
    show _ = dist x (γ ((m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (γ⁻¹ x)))
    conv_rhs => rw [← γ.apply_symm_apply x]
    rw [show γ.symm x = γ⁻¹ x from rfl, γ.dist_eq]
    congr 2
    exact (γ.symm_apply_apply _).symm
  have e1 := cosh_dist_smul_apply_of_shift hm₁ q
  have e2 : Real.cosh (dist x ((γ * (m₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * γ⁻¹) x)) =
      1 + Complex.normSq w / (2 * s ^ 2) :=
    cosh_dist_smul_apply_of_shift hw (UpperHalfSpace.mk 0 s hs0)
  rw [hdist, e2] at e1
  have hqt := q.t_pos
  have e3 : Complex.normSq w * q.t ^ 2 = Complex.normSq a₁ * s ^ 2 := by
    field_simp at e1
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow, ← mul_pow] at e3
  have e4 : ‖w‖ * q.t = ‖a₁‖ * s :=
    (pow_left_inj₀ (mul_nonneg (norm_nonneg _) hqt.le) (mul_nonneg (norm_nonneg _) hs0.le)
      two_ne_zero).1 e3
  have hwT : ‖w‖ * T < ‖a₁‖ * s := by
    rw [div_lt_iff₀ ha0] at hs2
    nlinarith [norm_nonneg w]
  have hqT : T < q.t := by
    by_contra hle
    rw [not_lt] at hle
    have : ‖w‖ * q.t ≤ ‖w‖ * T := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    linarith
  refine ⟨γ' * γ, S.Γ.mul_mem hγ' hγ, (γ' * γ) (g₁ • q), ⟨g₁ • q, ⟨q, ?_, rfl⟩, rfl⟩, ?_⟩
  · exact lt_of_le_of_lt hT hqT
  · show γ' (γ (g₁ • q)) ∈ _
    rw [hgq, show γ (γ⁻¹ x) = x from γ.apply_symm_apply x]
    exact h' _ hsT'

/-- The number of cusps of a complete hyperbolic structure does not depend on the system of
cusps: if the translates of a compact set and of `k` horoballs cover `H³`, where the `i`-th
horoball is preserved by two elements of the group that act on it as linearly independent
translations and generate the group of the elements that map one of its points into one of the
horoballs, and the same holds for a second compact set and `k'` horoballs, then `k = k'`. -/
theorem eq_of_cusps {k k' : ℕ} (g : Fin k → SpecialLinearGroup (Fin 2) ℂ) (a b : Fin k → ℂ)
    (m l : Fin k → S.Γ) (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    (hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i))
    (g' : Fin k' → SpecialLinearGroup (Fin 2) ℂ) (a' b' : Fin k' → ℂ)
    (m' l' : Fin k' → S.Γ) (hab' : ∀ i, LinearIndependent ℝ ![a' i, b' i])
    (hm' : ∀ i p, (m' i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (a' i) p)
    (hl' : ∀ i p, (l' i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g' i • p) =
      g' i • UpperHalfSpace.shift (b' i) p)
    (hsep' : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g' i) ∩ horoball (g' j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m' i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l' i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K' : Set UpperHalfSpace} (hK' : IsCompact K')
    (hcov' : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K' ∪ ⋃ i, horoball (g' i)) : k = k' := by
  have ha : ∀ i, a i ≠ 0 := fun i => (hab i).ne_zero 0
  have ha' : ∀ i, a' i ≠ 0 := fun i => (hab' i).ne_zero 0
  choose f γf Tf hγf hTf hf using fun i =>
    S.exists_forall_lt_t_apply_mem_horoball (ha i) (hm i) g' a' b' m' l' hm' hl' hsep' hK' hcov'
  choose f' γf' Tf' hγf' hTf' hf' using fun j =>
    S.exists_forall_lt_t_apply_mem_horoball (ha' j) (hm' j) g a b m l hm hl hsep hK hcov
  have h1 : ∀ i, f' (f i) = i := fun i => by
    obtain ⟨δ, hδ, hne⟩ := S.exists_image_horoball_inter_horoball_nonempty (ha i) (hm i)
      (hm' (f i)) (hl' (f i)) (fun γ hγ hne => (hsep' _ _ γ hγ hne).2) (hγf i) (hTf i) (hf i)
      (hγf' (f i)) (hf' (f i))
    exact (hsep i (f' (f i)) δ hδ hne).1.symm
  have h2 : ∀ j, f (f' j) = j := fun j => by
    obtain ⟨δ, hδ, hne⟩ := S.exists_image_horoball_inter_horoball_nonempty (ha' j) (hm' j)
      (hm (f' j)) (hl (f' j)) (fun γ hγ hne => (hsep _ _ γ hγ hne).2) (hγf' j) (hTf' j) (hf' j)
      (hγf (f' j)) (hf (f' j))
    exact (hsep' j (f (f' j)) δ hδ hne).1.symm
  exact Fin.equiv_iff_eq.1 ⟨⟨f, f', h1, h2⟩⟩

/-! ### Cusp neighbourhoods -/

/-- Let two elements `m`, `l` of the group act on the open horoball with coordinate `g` as
linearly independent translations, and suppose that only the elements of the group generated by
`m` and `l` map a point of this horoball into it. Then the closed horoball of height two in the
coordinate `g`, which is the closed horoball with coordinate `g * dilationMatrix 2 two_pos`,
covers a rank two cusp. -/
theorem isCuspHoroball_mul_dilationMatrix_of_cusps {g : SpecialLinearGroup (Fin 2) ℂ}
    {a b : ℂ} {m l : S.Γ} (hab : LinearIndependent ℝ ![a, b])
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift a p)
    (hl : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift b p)
    (hsep : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty →
      γ ∈ Subgroup.closure
        {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) :
    S.IsCuspHoroball (g * dilationMatrix 2 two_pos) := by
  have hsub := closedHoroball_mul_dilationMatrix_subset g one_lt_two
  have himg : ∀ γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)},
      γ '' closedHoroball (g * dilationMatrix 2 two_pos) =
        closedHoroball (g * dilationMatrix 2 two_pos) := fun γ hγ => by
    rw [closedHoroball_mul_dilationMatrix]
    exact image_smul_setOf_t_mem_of_mem_closure hm hl hγ (Ici 2)
  have hne : (closedHoroball (g * dilationMatrix 2 two_pos)).Nonempty :=
    ⟨_, UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), rfl⟩
  refine ⟨fun γ hγ => ?_, m, l, a / (2 : ℝ), b / (2 : ℝ),
    apply_mul_dilationMatrix_smul hm 2 two_pos, apply_mul_dilationMatrix_smul hl 2 two_pos,
    linearIndependent_pair_div hab two_ne_zero, fun γ =>
    ⟨fun h => hsep γ h.1 ?_, fun hγ => ⟨?_, himg γ hγ⟩⟩⟩
  · by_cases hmeet : (γ '' closedHoroball (g * dilationMatrix 2 two_pos) ∩
        closedHoroball (g * dilationMatrix 2 two_pos)).Nonempty
    · exact Or.inl (himg γ (hsep γ hγ (hmeet.mono (inter_subset_inter (image_mono hsub) hsub))))
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet))
  · have h2 : (γ '' closedHoroball (g * dilationMatrix 2 two_pos) ∩
        closedHoroball (g * dilationMatrix 2 two_pos)).Nonempty := by
      rw [h.2, inter_self]
      exact hne
    exact h2.mono (inter_subset_inter (image_mono hsub) hsub)
  · refine (Subgroup.closure_le S.Γ).2 ?_ hγ
    rintro _ (rfl | rfl)
    · exact m.2
    · exact l.2

/-- A system of cusps gives cusp neighbourhoods: let `g i`, for `i < k`, be coordinates of open
horoballs such that two elements `m i`, `l i` of the group act on the `i`-th horoball as
translations by complex numbers that are linearly independent over `ℝ`, an element of the group
maps a point of the `i`-th horoball into the `j`-th only if `i = j` and it lies in the group
generated by `m i` and `l i`, and the translates of a compact set and of the horoballs cover
`H³`. Then the images in the quotient of the closed horoballs of height two in these coordinates
are pairwise disjoint cusp neighbourhoods, and together with a compact set they cover the
quotient. -/
theorem exists_isCuspNeighbourhood_of_cusps {k : ℕ} (g : Fin k → SpecialLinearGroup (Fin 2) ℂ)
    (a b : Fin k → ℂ) (m l : Fin k → S.Γ) (hab : ∀ i, LinearIndependent ℝ ![a i, b i])
    (hm : ∀ i p, (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (a i) p)
    (hl : ∀ i p, (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift (b i) p)
    (hsep : ∀ i j, ∀ γ ∈ S.Γ, (γ '' horoball (g i) ∩ horoball (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure
        {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)})
    {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g i)) :
    ∃ (C : Fin k → Set X) (L : Set X), (∀ i, S.IsCuspNeighbourhood (C i)) ∧
      Pairwise (Function.onFun Disjoint C) ∧ IsCompact L ∧ L ∪ ⋃ i, C i = univ := by
  set E : Fin k → Set UpperHalfSpace :=
    fun i => {p | ‖p.z‖ ≤ ‖a i‖ + ‖b i‖ ∧ p.t ∈ Icc (1 : ℝ) 2} with hE
  have hEc : ∀ i, IsCompact (moebius (g i) '' E i) := fun i =>
    (isCompact_setOf_norm_z_le_and_t_mem_Icc _ one_pos 2).image (moebius (g i)).continuous
  refine ⟨fun i => S.proj '' closedHoroball (g i * dilationMatrix 2 two_pos),
    S.proj '' (K ∪ ⋃ i, moebius (g i) '' E i), fun i => ⟨_,
      S.isCuspHoroball_mul_dilationMatrix_of_cusps (hab i) (hm i) (hl i)
        fun γ hγ hne => (hsep i i γ hγ hne).2, rfl⟩, fun i j hij => ?_, ?_, ?_⟩
  · exact (S.disjoint_proj_image fun γ hγ hne => hij (hsep i j γ hγ hne).1).mono
      (image_mono (closedHoroball_mul_dilationMatrix_subset (g i) one_lt_two))
      (image_mono (closedHoroball_mul_dilationMatrix_subset (g j) one_lt_two))
  · exact (hK.union (isCompact_iUnion hEc)).image S.proj_continuous
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨γ, hγ, hp⟩ := hcov p
    rcases hp with hp | hp
    · exact Or.inl ⟨γ p, Or.inl hp, S.proj_apply_of_mem hγ p⟩
    · obtain ⟨i, q, hq, hqp⟩ := mem_iUnion.1 hp
      have hqp' : γ p = g i • q := hqp.symm
      by_cases h2 : 2 ≤ q.t
      · refine Or.inr (mem_iUnion.2 ⟨i, γ p, ?_, S.proj_apply_of_mem hγ p⟩)
        rw [closedHoroball_mul_dilationMatrix, hqp']
        exact ⟨q, h2, rfl⟩
      · rw [not_le] at h2
        obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le (hab i) q.z
        have hδ : (m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
            (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y) ∈ S.Γ :=
          S.Γ.mul_mem (S.Γ.zpow_mem (m i).2 _) (S.Γ.zpow_mem (l i).2 _)
        refine Or.inl ⟨((m i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-x) *
            (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ (-y)) (γ p), Or.inr (mem_iUnion.2 ⟨i, ?_⟩),
          (S.proj_apply_of_mem hδ (γ p)).trans (S.proj_apply_of_mem hγ p)⟩
        rw [hqp', zpow_mul_zpow_apply_smul (hm i) (hl i)]
        refine ⟨UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q,
          ⟨?_, ⟨le_of_lt hq, le_of_lt h2⟩⟩, rfl⟩
        have e : (UpperHalfSpace.shift (((-x : ℤ) : ℂ) * a i + ((-y : ℤ) : ℂ) * b i) q).z =
            q.z - (x * a i + y * b i) := by
          show q.z + _ = _
          push_cast
          ring
        rw [e]
        exact hxy

end CompleteStructure

end Hyperbolic

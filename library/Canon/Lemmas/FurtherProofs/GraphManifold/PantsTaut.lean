/-
Taut foliations of the product of the pair of pants and the circle.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsHeights

/-!
# Taut foliations of the pair of pants times the circle

The heights `pantsHeights ε f` define a taut foliation of the pair of pants times the circle:
outside the strips the fibres are closed curves that cross the leaves upwards, and in the strips the
leaves lead to the inner boundary torus, near which there are such curves.

## Main results

* `GraphManifold.IsPantsFamily.isTautFoliation`: the foliation.
-/

open Topology Set Real Manifold3

noncomputable section

namespace FurtherProofs.GraphManifold

variable {ρ : Lattice →* (ℝ ≃o ℝ)} {v : Fin 2 → ℤ} {f : (Fin 2 → ℝ) → ℝ} {ε : ℝ}
  {g : Fin 3 → (Fin 2 → ℝ) → ℝ}

/-! ### Leaves in the strips -/

/-- The point is in the interior of the pair of pants. -/
def IsInner (p : ℂ) : Prop :=
  1 / 4 < ‖p‖ ∧ ‖p‖ < 2 ∧ 1 / 4 < ‖p - 3 / 4‖

/-- Discs about `0`. -/
theorem norm_lt_iff {r : ℝ} (hr : 0 ≤ r) (p : ℂ) : ‖p‖ < r ↔ p.re ^ 2 + p.im ^ 2 < r ^ 2 := by
  rw [← sq_lt_sq₀ (norm_nonneg p) hr, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]

theorem lt_norm_iff {r : ℝ} (hr : 0 ≤ r) (p : ℂ) : r < ‖p‖ ↔ r ^ 2 < p.re ^ 2 + p.im ^ 2 := by
  rw [← sq_lt_sq₀ hr (norm_nonneg p), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]

/-- The point with real part `r` on the leaf of slope `T` in the pair of pants. -/
def leafPoint (T r : ℝ) : ℂ :=
  ⟨r, foldedRe r * T⟩

theorem isInner_leafPoint_iff {T r : ℝ} : IsInner (leafPoint T r) ↔
    1 / 16 < r ^ 2 + (foldedRe r * T) ^ 2 ∧ r ^ 2 + (foldedRe r * T) ^ 2 < 4 ∧
      1 / 16 < (r - 3 / 4) ^ 2 + (foldedRe r * T) ^ 2 := by
  have h : ((3 / 4 : ℂ)).re = 3 / 4 := by norm_num
  rw [IsInner, lt_norm_iff (by norm_num), norm_lt_iff (by norm_num), lt_norm_iff (by norm_num),
    Complex.sub_re, Complex.sub_im, h]
  norm_num [leafPoint]

/-- The leaves in the strip to the outer circle are radial. -/
theorem isInner_leafPoint_of_neg {T r : ℝ} (hr : r < 0) : IsInner (leafPoint T r) ↔
    1 / 16 < r ^ 2 * (1 + T ^ 2) ∧ r ^ 2 * (1 + T ^ 2) < 4 := by
  rw [isInner_leafPoint_iff, foldedRe_of_le (by linarith),
    show r ^ 2 + (r * T) ^ 2 = r ^ 2 * (1 + T ^ 2) by ring]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  nlinarith [sq_nonneg (r * T)]

/-- The leaves in the strip to the hole consist of two radial parts. -/
theorem isInner_leafPoint_of_pos {T r : ℝ} (hT : |T| ≤ 1) (hr : 0 < r) (hr' : r < 3 / 4) :
    IsInner (leafPoint T r) ↔
      1 / 16 < r ^ 2 * (1 + T ^ 2) ∧ 1 / 16 < (3 / 4 - r) ^ 2 * (1 + T ^ 2) := by
  have h1 : T ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one T).2 hT
  have h2 := sq_nonneg T
  rw [isInner_leafPoint_iff]
  rcases le_total r (3 / 8) with h | h
  · rw [foldedRe_of_le h, show r ^ 2 + (r * T) ^ 2 = r ^ 2 * (1 + T ^ 2) by ring]
    refine and_congr_right fun _ => ⟨fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
    · nlinarith
    · nlinarith
    · nlinarith [sq_nonneg (r * T)]
  · rw [foldedRe_of_ge h, show (r - 3 / 4) ^ 2 + ((3 / 4 - r) * T) ^ 2 =
      (3 / 4 - r) ^ 2 * (1 + T ^ 2) by ring]
    refine ⟨fun h3 => ⟨?_, h3.2.2⟩, fun h3 => ⟨?_, ?_, h3.2⟩⟩
    · nlinarith
    · nlinarith [sq_nonneg ((3 / 4 - r) * T)]
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (3 / 4 - r))]

/-- The part of a leaf between two inner points is in the interior. -/
theorem isInner_leafPoint_of_mem {T a b r : ℝ} (hT : |T| ≤ 1) (ha : IsInner (leafPoint T a))
    (hb : IsInner (leafPoint T b)) (h : a < 0 ∧ b < 0 ∨ (0 < a ∧ a < 3 / 4) ∧ 0 < b ∧ b < 3 / 4)
    (hr : r ∈ uIcc a b) : IsInner (leafPoint T r) := by
  have h2 : 0 < 1 + T ^ 2 := by positivity
  wlog hab : a ≤ b generalizing a b
  · exact this hb ha (h.imp And.symm And.symm) (uIcc_comm a b ▸ hr) (le_of_not_ge hab)
  rw [uIcc_of_le hab] at hr
  obtain ⟨h3, h4⟩ := hr
  rcases h with h | h
  · have h5 : r < 0 := by linarith
    rw [isInner_leafPoint_of_neg h.1] at ha
    rw [isInner_leafPoint_of_neg h.2] at hb
    rw [isInner_leafPoint_of_neg h5]
    have h6 : b ^ 2 * (1 + T ^ 2) ≤ r ^ 2 * (1 + T ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2.le
    have h7 : r ^ 2 * (1 + T ^ 2) ≤ a ^ 2 * (1 + T ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2.le
    exact ⟨by linarith, by linarith⟩
  · rw [isInner_leafPoint_of_pos hT h.1.1 h.1.2] at ha
    rw [isInner_leafPoint_of_pos hT h.2.1 h.2.2] at hb
    rw [isInner_leafPoint_of_pos hT (by linarith) (by linarith)]
    have h6 : a ^ 2 * (1 + T ^ 2) ≤ r ^ 2 * (1 + T ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2.le
    have h7 : (3 / 4 - b) ^ 2 * (1 + T ^ 2) ≤ (3 / 4 - r) ^ 2 * (1 + T ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2.le
    exact ⟨by linarith, by linarith⟩

/-- The interior of the pair of pants times the circle. -/
theorem notMem_pantsTorus_iff {x : holedAnnulus 1 × Circle} :
    x ∉ ⋃ i, range (pantsTorus i) ↔ IsInner x.1 := by
  constructor
  · intro h
    rw [mem_iUnion, not_exists] at h
    obtain ⟨h1, h2, h3⟩ := mem_pants.1 x.1.2
    refine ⟨lt_of_le_of_ne h1 fun h4 => h 1 ?_, lt_of_le_of_ne h2 fun h4 => h 0 ?_,
      lt_of_le_of_ne h3 fun h4 => h 2 ?_⟩
    · obtain ⟨u, hu⟩ := exists_circle_mul (x.1 : ℂ)
      refine ⟨(u⁻¹, x.2), Prod.ext (Subtype.ext ?_) rfl⟩
      rw [pantsTorus, boundaryCircle_one, inv_inv, hu, ← h4]
      norm_num
    · obtain ⟨u, hu⟩ := exists_circle_mul (x.1 : ℂ)
      refine ⟨(u, x.2), Prod.ext (Subtype.ext ?_) rfl⟩
      rw [pantsTorus, boundaryCircle_zero, hu, h4]
      norm_num
    · obtain ⟨u, hu⟩ := exists_circle_mul ((x.1 : ℂ) - 3 / 4)
      refine ⟨(u⁻¹, x.2), Prod.ext (Subtype.ext ?_) rfl⟩
      rw [← h4, sub_eq_iff_eq_add'] at hu
      rw [pantsTorus, boundaryCircle_two, inv_inv, hu]
      norm_num
  · rintro ⟨h1, h2, h3⟩ h
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 h
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact h2.ne (norm_boundaryCircle_zero y.1)
    · exact h1.ne' (norm_boundaryCircle_one y.1)
    · exact h3.ne' (norm_boundaryCircle_two y.1)

theorem IsInner.mem {p : ℂ} (h : IsInner p) : p ∈ holedAnnulus 1 :=
  mem_pants.2 ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem IsInner.ne_zero {p : ℂ} (h : IsInner p) : p ≠ 0 := fun h0 => by
  have := h.1
  rw [h0] at this
  norm_num at this

theorem IsInner.ne_centre {p : ℂ} (h : IsInner p) : p ≠ 3 / 4 := fun h0 => by
  have := h.2.2
  rw [h0] at this
  norm_num at this

/-- The foliation of the interior. -/
theorem isFoliatedAt_pants (hε : ε ^ 2 = 1) (hf : IsTorusFunction ρ v f)
    (h : IsPantsFamily ε f g) {x : holedAnnulus 1 × Circle} (hx : IsInner x.1) :
    IsFoliatedAt (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      x := by
  have ho : IsOpen {p | IsInner p} :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))
  have hU : IsOpen {x : holedAnnulus 1 × Circle | IsInner x.1} :=
    ho.preimage (continuous_subtype_val.comp continuous_fst)
  refine (isFoliatedAt_iff_of_isOpen (i := fun x : holedAnnulus 1 × Circle => ((x.1 : ℂ), x.2))
    (H' := pantsHeights ε f) hU ⟨?_, ?_⟩ (fun x _ => .refl _ _) hx).1
    (isFoliatedAt_pantsHeights hε hf h.flat hx.ne_zero hx.ne_centre)
  · exact (IsEmbedding.subtypeVal.prodMap .id).comp .subtypeVal
  · convert ho.preimage (continuous_fst (X := ℂ) (Y := Circle))
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · exact fun hq => ⟨⟨(⟨q.1, IsInner.mem hq⟩, q.2), hq⟩, rfl⟩

/-- Near the inner boundary torus there are closed curves that cross the leaves upwards. -/
theorem IsPantsFamily.exists_isUpCurve {ρ' : Lattice →* (ℝ ≃o ℝ)} {v' : Fin 2 → ℤ}
    (hg : IsTorusFunction ρ' v' (g 1)) (h : IsPantsFamily ε f g) (u w : Circle) :
    ∃ γ : ℝ → holedAnnulus 1 × Circle,
      IsUpCurve (fun x y => pantsHeights ε f (x.1, x.2) (y.1, y.2)) γ ∧ (∀ t, IsInner (γ t).1) ∧
        ((γ 0).1 : ℂ) = (5 / 16 : ℝ) * u ∧ (γ 0).2 = w := by
  obtain ⟨z, hz⟩ := surjective_torusOfAngles (u⁻¹, w)
  have hγ := hg.isUpCurve z
  set γ := fun t : ℝ => torusOfAngles (z + t • fun i => (v' i : ℝ)) with hγ'
  let r : CollarHeight := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Circle → ℂ := fun u => 0 + ((1 / 4 + 1 / 8 * r : ℝ) : ℂ) * (u⁻¹ : Circle)
  have hP : ∀ u, P u = (5 / 16 : ℝ) * (u⁻¹ : Circle) := fun u => by
    change 0 + ((1 / 4 + 1 / 8 * (1 / 2 : ℝ) : ℝ) : ℂ) * _ = _
    rw [zero_add]
    norm_num
  have hi : ∀ u, IsInner (P u) := fun u => by
    have h1 : ‖P u‖ = 5 / 16 := by
      rw [hP, norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    have h2 := norm_sub_bounds (P u)
    rw [IsInner, h1] at *
    exact ⟨by norm_num, by norm_num, by linarith⟩
  refine ⟨fun t => (⟨P (γ t).1, (hi _).mem⟩, (γ t).2), ⟨?_, fun t => ?_, fun t => ?_⟩,
    fun t => hi _, ?_, ?_⟩
  · have := hγ.continuous
    fun_prop
  · simp only [hγ.periodic t]
  · exact ((h.sameOrder_one (γ t) r).comp (q := fun s => (γ s, r))
      (hγ.continuous.prodMk continuous_const).continuousAt).trans (hγ.sameOrder t)
  · change P (γ 0).1 = _
    rw [hP, hγ']
    simp [hz]
  · simp [hγ', hz]

/-- Where the leaves are horizontal the fibres cross them upwards. -/
theorem isTautAt_of_isFlat (hε : ε ^ 2 = 1) (f : (Fin 2 → ℝ) → ℝ) {x : holedAnnulus 1 × Circle}
    (hx : IsInner x.1) (h : IsFlat x.1) :
    IsTautAt (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (⋃ i, range (pantsTorus i)) x := by
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp (2 * π * θ) = x.2 := ⟨_, exp_angleNear 1 x.2⟩
  have h1 : IsUpCurve (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      fun t => (x.1, Circle.exp (2 * π * (θ + ε * t))) := by
    refine ⟨by fun_prop, fun t => Prod.ext rfl ?_, fun t => ?_⟩
    · rcases sq_eq_one_iff.1 hε with rfl | rfl
      · exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
      · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · obtain ⟨n, hn⟩ := exists_angleNear_exp (θ + ε * t)
      have h2 : ContinuousAt (fun s : ℝ => θ + ε * s) t := by fun_prop
      refine .trans (.of_eventuallyEq ?_) (.of_strictMono (u := fun s => s + ε * (θ + n))
        (fun _ _ h => by simpa using h) t id)
      filter_upwards [h2.eventually hn] with s hs
      simp only [Function.comp_apply, pantsHeights, if_pos h, hs, id]
      linear_combination s * hε
  have h2 := h1.isTautAt (E := ⋃ i, range (pantsTorus i)) (disjoint_left.2 ?_) 0
  · simpa [hθ] using h2
  · rintro _ ⟨t, rfl⟩
    exact notMem_pantsTorus_iff.2 hx

/-- In the strips the leaves lead to the inner boundary torus. -/
theorem IsPantsFamily.isTautAt {ρ' : Lattice →* (ℝ ≃o ℝ)} {v' : Fin 2 → ℤ}
    (hg : IsTorusFunction ρ' v' (g 1)) (h : IsPantsFamily ε f g) {x : holedAnnulus 1 × Circle}
    (hx : IsInner x.1) (hx' : ¬ IsFlat x.1) :
    IsTautAt (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (⋃ i, range (pantsTorus i)) x := by
  obtain ⟨hx1, hm, hx2⟩ := bounds_of_not_isFlat hx.ne_zero hx.ne_centre hx'
  set a := (x.1 : ℂ).re
  set T := (x.1 : ℂ).im / foldedRe a with hT
  set u := circleDir (folded x.1)
  have hT1 : |T| ≤ 1 := by
    rw [hT, abs_div]
    exact div_le_one_of_le₀ hx2 (abs_nonneg _)
  have h0 : folded x.1 ≠ 0 := fun h => hm (congrArg Complex.re h)
  have hN : 0 < ‖folded x.1‖ := norm_pos_iff.2 h0
  have hu : (u : ℂ).re = foldedRe a / ‖folded x.1‖ := by
    rw [coe_circleDir h0, Complex.div_ofReal_re]
    rfl
  have hu' : (u : ℂ).im = (u : ℂ).re * T := by
    rw [hu, coe_circleDir h0, Complex.div_ofReal_im]
    change (x.1 : ℂ).im / _ = _
    rw [hT]
    field_simp
  have hxT : leafPoint T a = x.1 := Complex.ext rfl (mul_div_cancel₀ _ hm)
  obtain ⟨γ, hγ, hγi, hγ0, hγ0'⟩ := h.exists_isUpCurve hg u x.2
  set b := 5 / 16 * (u : ℂ).re with hb
  have hu1 : (u : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe u).le
  have hbT : leafPoint T b = (γ 0).1 := by
    rw [hγ0, leafPoint, foldedRe_of_le (by linarith)]
    refine Complex.ext ?_ ?_
    · simp [hb]
    · simp [hb, hu']
      ring
  have hcase : a < 0 ∧ (u : ℂ).re < 0 ∨ 0 < a ∧ 0 < (u : ℂ).re := by
    rcases lt_trichotomy a 0 with h1 | h1 | h1
    · refine Or.inl ⟨h1, ?_⟩
      rw [hu, foldedRe_of_le (by linarith)]
      exact div_neg_of_neg_of_pos h1 hN
    · exact absurd (by norm_num [h1, foldedRe]) hm
    · exact Or.inr ⟨h1, hu ▸ div_pos (lt_min h1 (by linarith)) hN⟩
  have hab : a < 0 ∧ b < 0 ∨ (0 < a ∧ a < 3 / 4) ∧ 0 < b ∧ b < 3 / 4 :=
    hcase.imp (fun h1 => ⟨h1.1, by linarith⟩) fun h1 => ⟨⟨h1.1, hx1⟩, by linarith, by linarith⟩
  have hS : ∀ r ∈ uIcc a b, IsInner (leafPoint T r) := fun r hr =>
    isInner_leafPoint_of_mem hT1 (hxT ▸ hx) (hbT ▸ hγi 0) hab hr
  have hSm : ∀ r ∈ uIcc a b, 0 < foldedRe r / (u : ℂ).re ∧ r ≤ 3 / 4 := fun r hr => by
    rcases hcase with h1 | h1
    · have h2 : r < 0 := hr.2.trans_lt (max_lt h1.1 (by linarith))
      rw [foldedRe_of_le (by linarith)]
      exact ⟨div_pos_of_neg_of_neg h2 h1.2, by linarith⟩
    · have h2 : 0 < r := (lt_min h1.1 (by linarith)).trans_le hr.1
      have h3 : r < 3 / 4 := hr.2.trans_lt (max_lt hx1 (by linarith))
      exact ⟨div_pos (lt_min h2 (by linarith)) h1.2, h3.le⟩
  have hu0 : (u : ℂ).re ≠ 0 := hcase.elim (fun h1 => h1.2.ne) fun h1 => h1.2.ne'
  have hSu : ∀ r ∈ uIcc a b, circleDir (folded (leafPoint T r)) = u := fun r hr => by
    convert circleDir_mul (hSm r hr).1 u using 2
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ hu0]
      rfl
    · rw [Complex.im_ofReal_mul, hu', ← mul_assoc, div_mul_cancel₀ _ hu0]
      rfl
  have hSf : ∀ r ∈ uIcc a b, ¬ IsFlat (leafPoint T r) := fun r hr => by
    refine not_or.2 ⟨not_lt.2 (hSm r hr).2, not_lt.2 ?_⟩
    change |foldedRe r * T| ≤ |foldedRe r|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hT1
  let s : uIcc a b → holedAnnulus 1 × Circle := fun r => (⟨leafPoint T r, (hS r r.2).mem⟩, x.2)
  have hs : Continuous s := by
    have h1 : Continuous fun r : uIcc a b => ((r : ℝ), foldedRe r * T) := by
      have := continuous_foldedRe
      fun_prop
    exact .prodMk (.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp h1) _)
      continuous_const
  refine ⟨range s, γ, ⟨?_, ?_⟩, hγ, ⟨⟨a, left_mem_uIcc⟩, Prod.ext (Subtype.ext hxT) rfl⟩,
    ⟨0, ⟨b, right_mem_uIcc⟩, Prod.ext (Subtype.ext hbT) hγ0'.symm⟩, disjoint_left.2 ?_,
    disjoint_left.2 ?_⟩
  · have := Subtype.preconnectedSpace (isPreconnected_uIcc (a := a) (b := b))
    exact isPreconnected_range hs
  · rintro _ ⟨r, rfl⟩
    refine eventually_nhdsWithin_of_forall ?_
    rintro _ ⟨r', rfl⟩
    simp only [s, pantsHeights, if_neg (hSf r r.2), hSu r r.2, hSu r' r'.2]
  · rintro _ ⟨r, rfl⟩
    exact notMem_pantsTorus_iff.2 (hS r r.2)
  · rintro _ ⟨t, rfl⟩
    exact notMem_pantsTorus_iff.2 (hγi t)

/-- **The foliation of the pair of pants times the circle.** -/
theorem IsPantsFamily.isTautFoliation (hε : ε ^ 2 = 1) (hf : IsTorusFunction ρ v f)
    {ρ' : Lattice →* (ℝ ≃o ℝ)} {v' : Fin 2 → ℤ} (hg : IsTorusFunction ρ' v' (g 1))
    (h : IsPantsFamily ε f g) :
    IsTautFoliation
      (fun x y : holedAnnulus 1 × Circle => pantsHeights ε f (x.1, x.2) (y.1, y.2))
      (⋃ i, range (pantsTorus i)) := fun x hx => by
  rw [notMem_pantsTorus_iff] at hx
  refine ⟨isFoliatedAt_pants hε hf h hx, ?_⟩
  by_cases h1 : IsFlat x.1
  · exact isTautAt_of_isFlat hε f hx h1
  · exact h.isTautAt hg hx h1

end FurtherProofs.GraphManifold

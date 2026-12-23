/-
The circles pushed off the holes of the standard solid, with their tubes and tori.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyBasic
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyDisc
import Canon.Lemmas.Surface.TorusType
import Canon.TopManifold.FramedSurface
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The cores of the standard solid

Around every hole of the standard solid of genus `g` runs a circle of radius `5 r / 4` in the plane
`z = 0`, inside the solid.  It has an open tube in the interior of the solid, so its product with
the circle is a torus in `H × S¹` with a trivialised open tube.  The circle meets only the
meridian disc of its own hole, in one point, and there the torus crosses that disc transversely.

## Main definitions

* `Surface.StandardSolid.coreTube k`: the tube, with zero section `corePoint k`.
* `Surface.StandardSolid.coreTorus k`, `torusTube k`: the torus and its tube.
* `Surface.StandardSolid.discSlice k θ`: the meridian disc at the height `θ`.

## Main results

* `Surface.StandardSolid.meetOnceTransversely_discSlice_coreTorus`.
* `Surface.StandardSolid.disjoint_discSlice_coreTorus`, `disjoint_range_coreTube`.
-/

open Set Metric Real Topology

noncomputable section

namespace Surface.StandardSolid

variable {g : ℕ}

/-- The radius `5 r / 4` of a core. -/
def coreRadius (g : ℕ) : ℝ := 5 / 4 * holeRadius g

/-- The width of the tube of a core: small enough for the tube to stay inside the solid. -/
def coreWidth (g : ℕ) : ℝ := min (holeRadius g / 8) ((holeRadius g / 2) ^ (g + 1))

/-- The width of the tube of a core is positive. -/
theorem coreWidth_pos (k : Fin g) : 0 < coreWidth g := by
  have := holeRadius_pos k
  unfold coreWidth
  positivity

/-- The width of the tube of a core is less than its radius. -/
theorem coreWidth_lt_coreRadius (k : Fin g) : coreWidth g < coreRadius g := by
  have := holeRadius_pos k
  have := min_le_left (holeRadius g / 8) ((holeRadius g / 2) ^ (g + 1))
  unfold coreWidth coreRadius
  linarith

/-- The horizontal offset from the centre of the hole `k`, as a complex number. -/
def offset (k : Fin g) (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨q 0 - holeCentre g k, q 1⟩

/-- The offset is continuous. -/
theorem continuous_offset (k : Fin g) : Continuous (offset k) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun q : EuclideanSpace ℝ (Fin 3) => (q 0 - holeCentre g k, q 1)) (by fun_prop)

/-- The solid torus of the points near the core of the hole `k`. -/
def coreRegion (k : Fin g) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | (‖offset k q‖ - coreRadius g) ^ 2 + q 2 ^ 2 < coreWidth g ^ 2}

/-- The region near a core is open. -/
theorem isOpen_coreRegion (k : Fin g) : IsOpen (coreRegion k) :=
  isOpen_lt (((continuous_offset k).norm.sub continuous_const).pow 2 |>.add (by fun_prop))
    continuous_const

/-- The distances from the centre of the hole near a core. -/
theorem norm_offset_bounds (k : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ coreRegion k) :
    9 / 8 * holeRadius g < ‖offset k q‖ ∧ ‖offset k q‖ < 11 / 8 * holeRadius g := by
  have hδ := coreWidth_pos k
  have hle : coreWidth g ≤ holeRadius g / 8 := min_le_left _ _
  have h : |‖offset k q‖ - coreRadius g| < coreWidth g := by
    have h2 : |‖offset k q‖ - coreRadius g| ^ 2 < coreWidth g ^ 2 := by
      have : (‖offset k q‖ - coreRadius g) ^ 2 + q 2 ^ 2 < coreWidth g ^ 2 := hq
      rw [sq_abs]
      linarith [sq_nonneg (q 2)]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le h2
  unfold coreRadius at h
  constructor <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]

/-- The region near a core stays away from the centres of the other holes. -/
theorem radius_lt_abs_sub_of_mem_coreRegion {j k : Fin g} (hjk : j ≠ k)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ coreRegion k) :
    3 / 2 * holeRadius g < |q 0 - holeCentre g j| := by
  have h1 := (norm_offset_bounds k hq).2
  have h2 : |q 0 - holeCentre g k| ≤ ‖offset k q‖ := Complex.abs_re_le_norm (offset k q)
  have h : 3 * holeRadius g < |holeCentre g k - holeCentre g j| :=
    StandardModel.three_radius_lt_abs_centre_sub hjk.symm
  have := abs_sub_le (holeCentre g k) (q 0) (holeCentre g j)
  rw [abs_sub_comm (holeCentre g k) (q 0)] at this
  linarith [holeRadius_pos k]

/-- **The region near a core lies inside the solid.** -/
theorem coreRegion_subset_interior (k : Fin g) :
    coreRegion k ⊆ interior (Manifold3.smoothHandlebody g) := by
  intro q hq
  rw [Manifold3.interior_smoothHandlebody]
  show q 2 ^ 2 - (1 - q 0 ^ 2 - q 1 ^ 2) *
    ∏ j : Fin g, ((q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) < 0
  have hr := holeRadius_pos k
  have h3 := holeRadius_le_third k
  obtain ⟨hlo, hhi⟩ := norm_offset_bounds k hq
  set a := (holeRadius g / 2) ^ 2 with ha
  have ha0 : 0 ≤ a := sq_nonneg _
  have hn : ‖offset k q‖ ^ 2 = (q 0 - holeCentre g k) ^ 2 + q 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [offset]
    ring
  have hholes : ∀ j : Fin g,
      a ≤ (q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2 := fun j => by
    by_cases hjk : j = k
    · subst hjk
      have := pow_le_pow_left₀ (by linarith) hlo.le 2
      rw [← hn]
      nlinarith
    · have := pow_le_pow_left₀ (by linarith) (radius_lt_abs_sub_of_mem_coreRegion hjk hq).le 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (q 1)]
  have hunit : a ≤ 1 - q 0 ^ 2 - q 1 ^ 2 := by
    have hc := abs_holeCentre_le k
    have e : (⟨q 0, q 1⟩ : ℂ) = offset k q + (holeCentre g k : ℝ) := by
      apply Complex.ext <;> simp [offset]
    have h : ‖(⟨q 0, q 1⟩ : ℂ)‖ ≤ 1 - holeRadius g := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    nlinarith
  have hprod : a ^ g ≤ ∏ j : Fin g,
      ((q 0 - holeCentre g j) ^ 2 + q 1 ^ 2 - holeRadius g ^ 2) := by
    calc a ^ g = ∏ _j : Fin g, a := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => ha0) fun j _ => hholes j
  have hmul := mul_le_mul hunit hprod (pow_nonneg ha0 g) (ha0.trans hunit)
  have hw : coreWidth g ^ 2 ≤ a * a ^ g := by
    rw [← pow_succ', ha, ← pow_mul, mul_comm 2 (g + 1), pow_mul]
    exact pow_le_pow_left₀ (coreWidth_pos k).le (min_le_right _ _) 2
  have hz : (‖offset k q‖ - coreRadius g) ^ 2 + q 2 ^ 2 < coreWidth g ^ 2 := hq
  linarith [sq_nonneg (‖offset k q‖ - coreRadius g)]

/-- The distance from the axis of the hole at a parameter of the tube. -/
def tubeRadius (g : ℕ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coreRadius g + coreWidth g * (Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 2)) 0

/-- The ambient tube of a core. -/
def coreTubeVal (k : Fin g) (p : Circle × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[holeCentre g k + tubeRadius g p.2 * (p.1 : ℂ).re, tubeRadius g p.2 * (p.1 : ℂ).im,
    coreWidth g * (Homeomorph.unitBall p.2 : EuclideanSpace ℝ (Fin 2)) 1]

/-- The distance from the axis is positive. -/
theorem tubeRadius_pos (k : Fin g) (v : EuclideanSpace ℝ (Fin 2)) : 0 < tubeRadius g v := by
  have hb := mem_ball_zero_iff.1 (Homeomorph.unitBall v).2
  have h := (PiLp.norm_apply_le (Homeomorph.unitBall v : EuclideanSpace ℝ (Fin 2)) 0).trans hb.le
  rw [Real.norm_eq_abs, abs_le] at h
  have := coreWidth_lt_coreRadius k
  have := coreWidth_pos k
  unfold tubeRadius
  nlinarith

/-- The offset of a point of the tube. -/
theorem offset_coreTubeVal (k : Fin g) (p : Circle × EuclideanSpace ℝ (Fin 2)) :
    offset k (coreTubeVal k p) = (tubeRadius g p.2 : ℂ) * p.1 := by
  apply Complex.ext <;> simp [offset, coreTubeVal]

/-- The tube lies near the core. -/
theorem coreTubeVal_mem (k : Fin g) (p : Circle × EuclideanSpace ℝ (Fin 2)) :
    coreTubeVal k p ∈ coreRegion k := by
  have hδ := coreWidth_pos k
  show (‖offset k _‖ - _) ^ 2 + _ < _
  rw [offset_coreTubeVal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (tubeRadius_pos k p.2), tubeRadius, add_sub_cancel_left,
    show coreTubeVal k p 2 =
      coreWidth g * (Homeomorph.unitBall p.2 : EuclideanSpace ℝ (Fin 2)) 1 from rfl]
  set u := (Homeomorph.unitBall p.2 : EuclideanSpace ℝ (Fin 2))
  have hu : ‖u‖ ^ 2 < 1 :=
    (sq_lt_one_iff₀ (norm_nonneg u)).2 (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hu
  nlinarith [mul_lt_mul_of_pos_left hu (sq_pos_of_pos hδ)]

/-- The parameters of a point near a core. -/
theorem coreCoord_mem (k : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ coreRegion k) :
    (!₂[(‖offset k q‖ - coreRadius g) / coreWidth g, q 2 / coreWidth g] :
      EuclideanSpace ℝ (Fin 2)) ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, div_lt_one (pow_pos (coreWidth_pos k) 2)]
  exact hq

/-- The direction of a point near a core has norm one. -/
theorem coreDirection_mem (k : Fin g) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ coreRegion k) :
    offset k q / (‖offset k q‖ : ℂ) ∈ sphere (0 : ℂ) 1 := by
  have h : (0 : ℝ) < ‖offset k q‖ := by linarith [(norm_offset_bounds k hq).1, holeRadius_pos k]
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_self h.ne']

/-- The tube as a homeomorphism onto the region near the core. -/
def coreHomeomorph (k : Fin g) : Circle × EuclideanSpace ℝ (Fin 2) ≃ₜ coreRegion k where
  toFun p := ⟨coreTubeVal k p, coreTubeVal_mem k p⟩
  invFun q := (⟨_, coreDirection_mem k q.2⟩, Homeomorph.unitBall.symm ⟨_, coreCoord_mem k q.2⟩)
  left_inv p := by
    have hR := tubeRadius_pos k p.2
    have hn : ‖offset k (coreTubeVal k p)‖ = tubeRadius g p.2 := by
      rw [offset_coreTubeVal, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR]
    refine Prod.ext (Subtype.ext ?_) ((Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_))
    · show offset k (coreTubeVal k p) / (‖offset k (coreTubeVal k p)‖ : ℂ) = _
      rw [hn, offset_coreTubeVal, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]
    · have hδ := (coreWidth_pos k).ne'
      ext i
      fin_cases i
      · show (‖offset k (coreTubeVal k p)‖ - coreRadius g) / coreWidth g = _
        rw [hn, tubeRadius, add_sub_cancel_left, mul_div_cancel_left₀ _ hδ]
        rfl
      · show coreWidth g * _ / coreWidth g = _
        rw [mul_div_cancel_left₀ _ hδ]
        rfl
  right_inv q := by
    have hδ := (coreWidth_pos k).ne'
    have hn : (0 : ℝ) < ‖offset k q.1‖ := by
      linarith [(norm_offset_bounds k q.2).1, holeRadius_pos k]
    have hR : tubeRadius g (Homeomorph.unitBall.symm ⟨_, coreCoord_mem k q.2⟩) =
        ‖offset k q.1‖ := by
      rw [tubeRadius, Homeomorph.apply_symm_apply]
      show coreRadius g + coreWidth g * ((‖offset k q.1‖ - coreRadius g) / coreWidth g) = _
      rw [mul_div_cancel₀ _ hδ, add_sub_cancel]
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · show holeCentre g k + tubeRadius g (Homeomorph.unitBall.symm _) *
        (offset k q.1 / (‖offset k q.1‖ : ℂ)).re = q.1 0
      rw [hR, Complex.div_ofReal_re, mul_div_cancel₀ _ hn.ne']
      simp [offset]
    · show tubeRadius g (Homeomorph.unitBall.symm _) *
        (offset k q.1 / (‖offset k q.1‖ : ℂ)).im = q.1 1
      rw [hR, Complex.div_ofReal_im, mul_div_cancel₀ _ hn.ne']
      rfl
    · show coreWidth g * (Homeomorph.unitBall (Homeomorph.unitBall.symm
        ⟨_, coreCoord_mem k q.2⟩) : EuclideanSpace ℝ (Fin 2)) 1 = q.1 2
      rw [Homeomorph.apply_symm_apply]
      exact mul_div_cancel₀ _ hδ
  continuous_toFun := by
    unfold coreTubeVal tubeRadius
    fun_prop
  continuous_invFun := by
    have ho : Continuous fun q : coreRegion k => offset k q.1 :=
      (continuous_offset k).comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk (ho.div (by fun_prop) fun q => ?_) _)
      (Homeomorph.unitBall.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    · exact Complex.ofReal_ne_zero.2 (by
        linarith [(norm_offset_bounds k q.2).1, holeRadius_pos k] : ‖offset k q.1‖ ≠ 0)
    · fun_prop

/-- The tube of a core, in the solid. -/
def coreTube (k : Fin g) (p : Circle × EuclideanSpace ℝ (Fin 2)) : Manifold3.smoothHandlebody g :=
  ⟨coreTubeVal k p, interior_subset (coreRegion_subset_interior k (coreTubeVal_mem k p))⟩

/-- **The tube is an open embedding.** -/
theorem isOpenEmbedding_coreTube (k : Fin g) : IsOpenEmbedding (coreTube k) := by
  have h : IsOpenEmbedding fun p => (coreTube k p : EuclideanSpace ℝ (Fin 3)) :=
    (isOpen_coreRegion k).isOpenEmbedding_subtypeVal.comp (coreHomeomorph k).isOpenEmbedding
  refine ⟨IsEmbedding.of_comp ?_ continuous_subtype_val h.isEmbedding, ?_⟩
  · exact h.continuous.subtype_mk _
  · convert h.isOpen_range.preimage
      (continuous_subtype_val : Continuous (Subtype.val : Manifold3.smoothHandlebody g → _))
      using 1
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩

/-- The tube stays in the interior of the solid. -/
theorem coreTube_mem_interior (k : Fin g) (p : Circle × EuclideanSpace ℝ (Fin 2)) :
    (coreTube k p : EuclideanSpace ℝ (Fin 3)) ∈ interior (Manifold3.smoothHandlebody g) :=
  coreRegion_subset_interior k (coreTubeVal_mem k p)

/-- **Tubes of different holes are disjoint.** -/
theorem disjoint_range_coreTube {j k : Fin g} (hjk : j ≠ k) :
    Disjoint (range (coreTube j)) (range (coreTube k)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨p', hp'⟩
  have hmem := coreTubeVal_mem j p
  have hk : coreTubeVal j p ∈ coreRegion k := by
    have := coreTubeVal_mem k p'
    rwa [show coreTubeVal k p' = coreTubeVal j p from congrArg Subtype.val hp'] at this
  have h1 := radius_lt_abs_sub_of_mem_coreRegion hjk hk
  have h2 : |coreTubeVal j p 0 - holeCentre g j| ≤ ‖offset j (coreTubeVal j p)‖ :=
    Complex.abs_re_le_norm (offset j (coreTubeVal j p))
  linarith [(norm_offset_bounds j hmem).2, holeRadius_pos k]

/-- A tube misses the bands of meridian discs of the other holes. -/
theorem disjoint_range_coreTube_bandSet {j k : Fin g} (hjk : j ≠ k) :
    Disjoint (range (coreTube k)) (bandSet j) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨hb, -⟩
  have h := radius_lt_abs_sub_of_mem_coreRegion hjk (coreTubeVal_mem k p)
  have : |coreTubeVal k p 0 - holeCentre g j| < bandWidth g := hb
  unfold bandWidth at this
  linarith [holeRadius_pos k]

/-- The point of the core at the angle `z`. -/
def corePoint (k : Fin g) (z : Circle) : Manifold3.smoothHandlebody g := coreTube k (z, 0)

/-- The coordinates of a point of the core. -/
theorem corePoint_val (k : Fin g) (z : Circle) :
    (corePoint k z : EuclideanSpace ℝ (Fin 3)) =
      !₂[holeCentre g k + coreRadius g * (z : ℂ).re, coreRadius g * (z : ℂ).im, 0] := by
  show coreTubeVal k (z, 0) = _
  simp [coreTubeVal, tubeRadius]

/-- The core is embedded. -/
theorem isEmbedding_corePoint (k : Fin g) : IsEmbedding (corePoint k) :=
  (isOpenEmbedding_coreTube k).isEmbedding.comp (isEmbedding_prodMkLeft _)

/-- The torus over the core. -/
def coreTorus (k : Fin g) : Set (Manifold3.smoothHandlebody g × Circle) :=
  range (corePoint k) ×ˢ univ

/-- The torus is parametrised by two circles. -/
def coreTorusHomeomorph (k : Fin g) : Circle × Circle ≃ₜ coreTorus k :=
  (((isEmbedding_corePoint k).toHomeomorph).prodCongr (Homeomorph.Set.univ Circle).symm).trans
    (Homeomorph.Set.prod _ _).symm

/-- **The torus has type one.** -/
theorem isOfType_coreTorus (k : Fin g) : IsOfType (coreTorus k) 1 0 0 :=
  isOfType_torus.of_homeomorph (coreTorusHomeomorph k)

/-- The tube of the torus. -/
def torusTube (k : Fin g) (p : coreTorus k × EuclideanSpace ℝ (Fin 2)) :
    Manifold3.smoothHandlebody g × Circle :=
  (coreTube k (((coreTorusHomeomorph k).symm p.1).1, p.2), ((coreTorusHomeomorph k).symm p.1).2)

/-- **The torus is framed.** -/
theorem isOpenEmbedding_torusTube (k : Fin g) : IsOpenEmbedding (torusTube k) := by
  let σ : (Circle × Circle) × EuclideanSpace ℝ (Fin 2) ≃ₜ
      (Circle × EuclideanSpace ℝ (Fin 2)) × Circle :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun q => ((q.1.1, q.2), q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h := ((isOpenEmbedding_coreTube k).prodMap (IsOpenEmbedding.id (X := Circle))).comp
    (σ.isOpenEmbedding.comp ((coreTorusHomeomorph k).symm.prodCongr
      (Homeomorph.refl (EuclideanSpace ℝ (Fin 2)))).isOpenEmbedding)
  convert h using 1
  funext p
  simp only [Function.comp_apply, torusTube]
  rfl

/-- The tube restricts to the inclusion of the torus. -/
theorem torusTube_zero (k : Fin g) (s : coreTorus k) : torusTube k (s, 0) = s := by
  obtain ⟨p, rfl⟩ := (coreTorusHomeomorph k).surjective s
  simp only [torusTube, Homeomorph.symm_apply_apply]
  rfl

/-- The meridian disc of the hole `k` at the height `θ`. -/
def discSlice (k : Fin g) (θ : Circle) : Set (Manifold3.smoothHandlebody g × Circle) :=
  {x | (x.1 : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre g k ∧
    0 < (x.1 : EuclideanSpace ℝ (Fin 3)) 1 ∧ x.2 = θ}

/-- A torus misses the meridian discs of the other holes. -/
theorem disjoint_discSlice_coreTorus {j k : Fin g} (hjk : j ≠ k) (θ : Circle) :
    Disjoint (discSlice j θ) (coreTorus k) := by
  refine disjoint_left.2 ?_
  rintro x ⟨h0, -, -⟩ ⟨⟨z, hz⟩, -⟩
  have h := radius_lt_abs_sub_of_mem_coreRegion hjk (coreTubeVal_mem k (z, 0))
  rw [show coreTubeVal k (z, 0) = x.1.1 from congrArg Subtype.val hz, h0, sub_self, abs_zero] at h
  linarith [holeRadius_pos k]

/-- The upper arc of a core. -/
theorem mem_range_corePoint_iff (k : Fin g) {x : Manifold3.smoothHandlebody g}
    (h1 : 0 < (x : EuclideanSpace ℝ (Fin 3)) 1)
    (h0 : |(x : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k| < coreRadius g) :
    x ∈ range (corePoint k) ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 ∧
      (x : EuclideanSpace ℝ (Fin 3)) 1 =
        √(coreRadius g ^ 2 - ((x : EuclideanSpace ℝ (Fin 3)) 0 - holeCentre g k) ^ 2) := by
  have hρ : 0 < coreRadius g := by have := holeRadius_pos k; unfold coreRadius; linarith
  set q := (x : EuclideanSpace ℝ (Fin 3)) with hqdef
  constructor
  · rintro ⟨z, hz⟩
    have e := congrArg Subtype.val hz
    rw [corePoint_val, ← hqdef] at e
    rw [← e] at h1 ⊢
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      add_sub_cancel_left] at h1 ⊢
    refine ⟨trivial, ((Real.sqrt_eq_iff_eq_sq ?_ h1.le).2 ?_).symm⟩
    all_goals
      have hz1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := StandardCut.circle_re_sq_add_im_sq z
    · nlinarith [sq_nonneg (z : ℂ).im]
    · linear_combination (-coreRadius g ^ 2) * hz1
  · rintro ⟨h2, hy⟩
    have hrad : 0 ≤ coreRadius g ^ 2 - (q 0 - holeCentre g k) ^ 2 := by
      nlinarith [abs_lt.1 h0]
    have hsq : q 1 ^ 2 = coreRadius g ^ 2 - (q 0 - holeCentre g k) ^ 2 := by
      rw [hy, Real.sq_sqrt hrad]
    have hz : (⟨(q 0 - holeCentre g k) / coreRadius g, q 1 / coreRadius g⟩ : ℂ) ∈
        sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp
      linear_combination hsq
    refine ⟨⟨_, hz⟩, Subtype.ext ((corePoint_val k _).trans ?_)⟩
    ext i
    fin_cases i
    · show holeCentre g k + coreRadius g * ((q 0 - holeCentre g k) / coreRadius g) = q 0
      rw [mul_div_cancel₀ _ hρ.ne', add_sub_cancel]
    · exact mul_div_cancel₀ _ hρ.ne'
    · exact h2.symm

/-- **A meridian disc and its torus meet once, transversely.** -/
theorem meetOnceTransversely_discSlice_coreTorus (k : Fin g) (θ : Circle) :
    TopManifold.MeetOnceTransversely (discSlice k θ) (coreTorus k) := by
  classical
  set ρ := coreRadius g with hρdef
  have hρ : 0 < ρ := by have := holeRadius_pos k; unfold coreRadius at hρdef; linarith
  set c := holeCentre g k
  have hI : (corePoint k (Circle.exp (π / 2)) : EuclideanSpace ℝ (Fin 3)) = !₂[c, ρ, 0] := by
    rw [corePoint_val]
    simp [c, hρdef]
  set p₀ := corePoint k (Circle.exp (π / 2))
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective θ
  obtain ⟨e, he, hexp⟩ := isLocalHomeomorph_circleExp t₀
  have heθ : θ ∈ e.target := by rw [← ht₀, hexp]; exact e.map_source he
  have hes : e.symm θ = t₀ := by rw [← ht₀, hexp, e.left_inv he]
  let S : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => √(ρ ^ 2 - (q 0 - c) ^ 2)
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    interior (Manifold3.smoothHandlebody g) ∩ {q | 0 < q 1 ∧ |q 0 - c| < ρ}
  have hU : IsOpen U := isOpen_interior.inter (IsOpen.inter
    (isOpen_lt (g := fun q : EuclideanSpace ℝ (Fin 3) => q 1) continuous_const (by fun_prop))
    (isOpen_lt (f := fun q : EuclideanSpace ℝ (Fin 3) => |q 0 - c|) (by fun_prop) continuous_const))
  let G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
    fun y => !₂[c + y 2, y 0 + √(ρ ^ 2 - y 2 ^ 2), y 1]
  have hG : Continuous G := by fun_prop
  let Φ : OpenPartialHomeomorph (Manifold3.smoothHandlebody g × Circle)
      (EuclideanSpace ℝ (Fin 4)) :=
    { toFun := fun x => !₂[x.1.1 1 - S x.1.1, x.1.1 2, x.1.1 0 - c, e.symm x.2 - t₀]
      invFun := fun y => (if h : G y ∈ Manifold3.smoothHandlebody g then ⟨G y, h⟩ else p₀,
        e (y 3 + t₀))
      source := {x | x.1.1 ∈ U ∧ x.2 ∈ e.target}
      target := {y | G y ∈ U ∧ y 3 + t₀ ∈ e.source}
      map_source' := fun x hx => by
        refine ⟨?_, ?_⟩
        · convert hx.1 using 1
          ext i
          fin_cases i <;> simp [G, S]
        · simpa using e.map_target hx.2
      map_target' := fun y hy => by
        rw [mem_ofPred_eq, dif_pos (interior_subset hy.1.1)]
        exact ⟨hy.1, e.map_source hy.2⟩
      left_inv' := fun x hx => by
        have hx' : G !₂[x.1.1 1 - S x.1.1, x.1.1 2, x.1.1 0 - c, e.symm x.2 - t₀] = x.1.1 := by
          ext i
          fin_cases i <;> simp [G, S]
        refine Prod.ext ?_ ?_
        · refine (dif_pos (by rw [hx']; exact x.1.2)).trans (Subtype.ext hx')
        · simpa using e.right_inv hx.2
      right_inv' := fun y hy => by
        simp only [dif_pos (interior_subset hy.1.1), e.left_inv hy.2]
        ext i
        fin_cases i <;> simp [G, S]
      open_source := (hU.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (e.open_target.preimage continuous_snd)
      open_target := (hU.preimage hG).inter (e.open_source.preimage (by fun_prop))
      continuousOn_toFun := by
        have he : ContinuousOn (fun x : Manifold3.smoothHandlebody g × Circle => e.symm x.2)
            {x | x.1.1 ∈ U ∧ x.2 ∈ e.target} :=
          e.continuousOn_symm.comp continuousOn_snd fun x hx => hx.2
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        fin_cases i
        · exact (by fun_prop : Continuous fun x : Manifold3.smoothHandlebody g × Circle =>
            x.1.1 1 - S x.1.1).continuousOn
        · exact (by fun_prop : Continuous fun x : Manifold3.smoothHandlebody g × Circle =>
            x.1.1 2).continuousOn
        · exact (by fun_prop : Continuous fun x : Manifold3.smoothHandlebody g × Circle =>
            x.1.1 0 - c).continuousOn
        · exact he.sub continuousOn_const
      continuousOn_invFun := by
        refine ContinuousOn.prodMk ?_ (e.continuousOn.comp (by fun_prop) fun y hy => hy.2)
        refine IsInducing.subtypeVal.continuousOn_iff.2 (hG.continuousOn.congr fun y hy => ?_)
        rw [Function.comp_apply, dif_pos (interior_subset hy.1.1)] }
  have hT : ∀ x ∈ Φ.source, (x ∈ coreTorus k ↔ Φ x 0 = 0 ∧ Φ x 1 = 0) := fun x hx => by
    rw [coreTorus, mem_prod, and_iff_left (mem_univ _),
      mem_range_corePoint_iff k hx.1.2.1 hx.1.2.2, and_comm]
    exact and_congr sub_eq_zero.symm Iff.rfl
  have hL : ∀ x ∈ Φ.source, (x ∈ discSlice k θ ↔ Φ x 2 = 0 ∧ Φ x 3 = 0) := fun x hx => by
    show _ ↔ x.1.1 0 - c = 0 ∧ e.symm x.2 - t₀ = 0
    rw [sub_eq_zero, sub_eq_zero, ← hes,
      (e.symm.injOn.eq_iff hx.2 heθ)]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.1.2.1, h.2⟩⟩
  have key : ∀ A : Set (Manifold3.smoothHandlebody g × Circle),
      ∀ P : Set (EuclideanSpace ℝ (Fin 4)), (∀ x ∈ Φ.source, (x ∈ A ↔ Φ x ∈ P)) →
      Φ '' (Φ.source ∩ A) = Φ.target ∩ P := fun A P h => by
    rw [Φ.image_source_inter_eq']
    ext y
    exact and_congr_right fun hy => by
      rw [mem_preimage, h _ (Φ.map_target hy), Φ.right_inv hy]
  have hp0 : (p₀, θ) ∈ Φ.source := by
    refine ⟨⟨coreTube_mem_interior k _, ?_⟩, heθ⟩
    rw [mem_ofPred_eq, hI]
    simp [hρ]
  refine ⟨(p₀, θ), ?_, Φ, hp0, key _ _ hL, key _ _ hT⟩
  ext ⟨x, a⟩
  simp only [mem_inter_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h0, h1, ha⟩, ⟨z, hz⟩, -⟩
    refine ⟨Subtype.ext ?_, ha⟩
    have hx := (mem_range_corePoint_iff k h1 (by rw [h0, sub_self, abs_zero]; exact hρ)).1 ⟨z, hz⟩
    rw [h0, sub_self, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hρ.le] at hx
    rw [hI]
    ext i
    fin_cases i
    · exact h0
    · exact hx.2
    · exact hx.1
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨?_, ?_, rfl⟩, ⟨_, rfl⟩, mem_univ _⟩
    · simp [hI, c]
    · simp [hI, hρ]

end Surface.StandardSolid

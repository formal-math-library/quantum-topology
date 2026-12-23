/-
Collars of tori in closures of knots and in products of surfaces with the circle.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TorusBand

/-!
# Collars of tori

In the closure of the exterior of a knot by an annulus there is a torus over the middle circle of
the annulus, and in the product of a torus with handles and the circle there is one over a circle
of the torus.  Each has a collar, and what lies outside a thick part of it is known: the exterior of
the knot, and the product of the circle and the surface without an annulus.

## Main definitions and results

* `InstantonKnot.middleCollar T`, `InstantonKnot.handleCollar J Q`: the collars.
* `InstantonKnot.surfaceDual_middleCollar`: the surface of the closure is straight in the collar.
* `InstantonKnot.thickness`: where the thick parts end.
* `InstantonKnot.mem_range_inclM_iff`, `InstantonKnot.apply_mem_image_handleCollar`: what lies
  outside them.
-/

open scoped Manifold ContDiff
open Set Topology Function Real
open Manifold (FlatTorus)
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The height at which the thick collars end. -/
def thickness : ℝ := Real.tan (2 * π / 5)

theorem thickness_pos : 0 < thickness :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [pi_pos])

theorem arctan_thickness : arctan thickness = 2 * π / 5 :=
  Real.arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])

/-- The part of the circle that a thick collar covers. -/
theorem exists_exp_mul_arctan_iff {k : ℝ} (h0 : 0 < k) (h2 : k ≤ 2) (z : Circle) :
    (∃ t ∈ Ioo (-thickness) thickness, z = Circle.exp (k * arctan t)) ↔
      Real.cos (k * (2 * π / 5)) < (z : ℂ).re := by
  have h3 : ∀ t, t ∈ Ioo (-thickness) thickness ↔ |arctan t| < 2 * π / 5 := fun t => by
    rw [abs_lt, ← arctan_thickness, ← arctan_neg, arctan_strictMono.lt_iff_lt,
      arctan_strictMono.lt_iff_lt, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (k * arctan t), abs_mul,
      abs_of_pos h0]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (mul_lt_mul_of_pos_left ((h3 t).1 ht) h0)
  · intro hz
    have h4 : |Complex.arg z| < k * (2 * π / 5) := by
      by_contra h4
      refine hz.not_ge ?_
      rw [← Circle.exp_arg z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        ← Real.cos_abs (Complex.arg z)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi _)
        (not_lt.1 h4)
    have h5 : |Complex.arg z / k| < 2 * π / 5 := by
      rwa [abs_div, abs_of_pos h0, div_lt_iff₀' h0]
    have h6 : arctan (Real.tan (Complex.arg z / k)) = Complex.arg z / k := Real.arctan_tan
      (by linarith [(abs_lt.1 h5).1, pi_pos]) (by linarith [(abs_lt.1 h5).2, pi_pos])
    refine ⟨Real.tan (Complex.arg z / k), (h3 _).2 (h6.symm ▸ h5), ?_⟩
    rw [h6, mul_div_cancel₀ _ h0.ne', Circle.exp_arg]

section Middle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

theorem re_torusBand (x : FlatTorus 2) (s : ℝ) :
    ((torusBand π (5 / 4) (x, s)).1.2 : ℂ).re = -Real.cos (5 / 4 * arctan s) := by
  rw [torusBand, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]

/-- The collar stays away from the core of the exterior. -/
theorem re_torusBand_le (p : FlatTorus 2 × ℝ) :
    ((torusBand π (5 / 4) p).1.2 : ℂ).re ≤ Real.cos (3 * π / 8) := by
  have h1 := arctan_lt_pi_div_two p.2
  have h2 := neg_pi_div_two_lt_arctan p.2
  have h3 : |5 / 4 * arctan p.2| ≤ π - 3 * π / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [re_torusBand p.1 p.2, neg_le, ← Real.cos_pi_sub, ← Real.cos_abs (5 / 4 * arctan p.2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h3

theorem torusBand_mem_piece (p : FlatTorus 2 × ℝ) : torusPoint (torusBand π (5 / 4) p).1.1
    (torusBand π (5 / 4) p).1.2 (torusBand π (5 / 4) p).2 ∈ piece := by
  refine mem_piece_of_re_le ?_
  rw [torusCoord_one]
  refine (re_torusBand_le p).trans (Real.cos_pi_div_three ▸ ?_)
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (by linarith [pi_pos])

variable (T) in
/-- The collar of the torus over the middle circle of the annulus. -/
def middleCollar (p : FlatTorus 2 × ℝ) : Closed T :=
  (gluing T).inr ⟨_, torusBand_mem_piece p⟩

variable (T) in
theorem isLocalDiffeomorph_middleCollar :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (middleCollar T) := fun p => by
  refine IsLocalDiffeomorphAt.comp (𝓡 3) _ (Manifold.isLocalDiffeomorphAt_of_comp_left
    Subtype.val_injective (Manifold.isLocalDiffeomorph_subtype_val _ _) ?_)
    ((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) _)
  exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (isLocalDiffeomorph_torusBand π (k := 5 / 4)
    (by norm_num) p) (isLocalDiffeomorph_torusPoint _)

variable (T) in
theorem injective_middleCollar : Injective (middleCollar T) := fun p q h => by
  have h1 := congrArg Subtype.val ((gluing T).inr_injective h)
  refine injective_torusBand π (k := 5 / 4) (by norm_num) (by norm_num)
    (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simpa using congrArg (torusCoord 0) h1
  · simpa using congrArg (torusCoord 1) h1
  · simpa using congrArg (torusCoord 2) h1

/-- Away from the core of the exterior the map dual to the surface is minus the last coordinate. -/
theorem innerDual_of_re_le {y : T3} (hy : (torusCoord 1 y : ℂ).re ≤ Real.cos (3 * π / 8)) :
    innerDual y = -(torusCoord 2 y : ℂ) := by
  refine innerDual_of_notMem fun h => ?_
  obtain ⟨h1, h2⟩ := (mem_squareSublevel_iff (by norm_num)).1 h
  obtain ⟨h3, h4⟩ := (squareCoord_mem h1).1
  rw [← (exp_squareCoord y).1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs] at hy
  refine hy.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ?_)
  have h5 : |(squareCoord y).re| < 3 / 4 := by
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    unfold squareLevel at h2
    nlinarith
  rw [abs_mul, abs_of_pos (by positivity)]
  nlinarith [pi_pos]

/-- The map dual to the surface of the closure is constant along the collar. -/
theorem surfaceDual_middleCollar (p : FlatTorus 2 × ℝ) :
    surfaceDual T (middleCollar T p) = -(FlatTorus.piCircle p.1 1 : ℂ) := by
  rw [surfaceDual, middleCollar, glueFun_inr T fun x hx => innerDual_toPiece T hx,
    innerDual_of_re_le ((torusCoord_one _ _ _).symm ▸ re_torusBand_le p), torusCoord_two]
  rfl

theorem inr_mem_image_middleCollar (y : piece) :
    (gluing T).inr y ∈ middleCollar T '' (univ ×ˢ Ioo (-thickness) thickness) ↔
      (torusCoord 1 y.1 : ℂ).re < 0 := by
  have h1 : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have h2 := exists_exp_mul_arctan_iff (k := 5 / 4) (by norm_num) (by norm_num)
    (Circle.exp π * torusCoord 1 y.1)
  rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re,
    show 5 / 4 * (2 * π / 5) = π / 2 by ring, Real.cos_pi_div_two, neg_pos] at h2
  rw [← h2]
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, h⟩
    refine ⟨t, ht, ?_⟩
    rw [← congrArg Subtype.val ((gluing T).inr_injective h), torusCoord_one, torusBand,
      Circle.exp_add, ← mul_assoc, h1, one_mul]
  · rintro ⟨t, ht, h⟩
    obtain ⟨p, hp⟩ := exists_torusBand_eq π (k := 5 / 4) (s := t)
      ((torusCoord 0 y.1, torusCoord 1 y.1), torusCoord 2 y.1)
      (by rw [Circle.exp_add, ← h, ← mul_assoc, h1, one_mul])
    refine ⟨(p, t), ⟨mem_univ _, ht⟩, congrArg (gluing T).inr (Subtype.ext ?_)⟩
    change torusPoint _ _ _ = y.1
    rw [← hp, torusPoint_torusCoord]

/-- **The image of the exterior** is what the thick collar leaves over. -/
theorem mem_range_inclM_iff (y : Closed T) : y ∈ range (inclM : Shell T → Closed T) ↔
    y ∉ middleCollar T '' (univ ×ˢ Ioo (-thickness) thickness) := by
  have h1 : ∀ y : piece, (gluing T).inr y ∈ range (inclM : Shell T → Closed T) ↔
      (gluing T).inr y ∉ middleCollar T '' (univ ×ˢ Ioo (-thickness) thickness) := fun y => by
    rw [inr_mem_image_middleCollar, not_lt, inr_mem_range_inclM_iff]
  rcases (range_union_range (T := T)).ge (mem_univ y) with hy | ⟨q, rfl⟩
  · refine iff_of_true hy ?_
    rintro ⟨p, hp, rfl⟩
    exact (h1 _).1 hy ⟨p, hp, rfl⟩
  · exact h1 _

end Middle

section Handles

variable {F Y : Type} {h : ℕ} {N : Set (Circle × Circle)} {J : Circle × Circle → F}
  {Q : F × Circle → Y}

/-- The collar of the torus over a circle of a torus with handles. -/
def handleCollar (J : Circle × Circle → F) (Q : F × Circle → Y) (p : FlatTorus 2 × ℝ) : Y :=
  Q (J (torusBand 0 (1 / 4) p).1, (torusBand 0 (1 / 4) p).2)

/-- The annulus of a torus with handles that is taken out. -/
def handleBand (J : Circle × Circle → F) : Set F := J '' {x | Real.cos (π / 10) < (x.2 : ℂ).re}

theorem lt_re_torusBand (p : FlatTorus 2 × ℝ) :
    7 / 8 < ((torusBand 0 (1 / 4) p).1.2 : ℂ).re := by
  have h1 := arctan_lt_pi_div_two p.2
  have h2 := neg_pi_div_two_lt_arctan p.2
  rw [torusBand, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, zero_add]
  refine lt_of_lt_of_le ?_ (Real.one_sub_sq_div_two_le_cos (x := 1 / 4 * arctan p.2))
  have h3 : (1 / 4 * arctan p.2) ^ 2 < (1 / 2) ^ 2 :=
    sq_lt_sq' (by linarith [pi_lt_four]) (by linarith [pi_lt_four])
  linarith

/-- The thick collar covers the product of the annulus and the circle. -/
theorem apply_mem_image_handleCollar (hQ : Injective Q) (y : F) (b : Circle) :
    Q (y, b) ∈ handleCollar J Q '' (univ ×ˢ Ioo (-thickness) thickness) ↔ y ∈ handleBand J := by
  have h2 := exists_exp_mul_arctan_iff (k := 1 / 4) (by norm_num) (by norm_num)
  rw [show 1 / 4 * (2 * π / 5) = π / 10 by ring] at h2
  constructor
  · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, h⟩
    exact ⟨_, (h2 _).1 ⟨t, ht, by rw [torusBand, zero_add]⟩, congrArg Prod.fst (hQ h)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, h⟩ := (h2 _).2 hx
    obtain ⟨p, hp⟩ := exists_torusBand_eq 0 (k := 1 / 4) (s := t) (x, b) (by rw [zero_add, ← h])
    exact ⟨(p, t), ⟨mem_univ _, ht⟩, by rw [handleCollar, ← hp]⟩

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

theorem IsHandledTorus.notMem_torusBand (hJ : IsHandledTorus h N J) (p : FlatTorus 2 × ℝ) :
    (torusBand 0 (1 / 4) p).1 ∉ N := fun hp => by
  linarith [(hJ.neg _ hp).2.1, lt_re_torusBand p]

theorem IsHandledTorus.injective_handleCollar (hJ : IsHandledTorus h N J) (hQ : Injective Q) :
    Injective (handleCollar J Q) := fun p q h => by
  have h1 := Prod.ext_iff.1 (hQ h)
  exact injective_torusBand 0 (k := 1 / 4) (by norm_num) (by norm_num)
    (Prod.ext (hJ.injOn (hJ.notMem_torusBand p) (hJ.notMem_torusBand q) h1.1) h1.2)

theorem IsHandledTorus.isLocalDiffeomorph_handleCollar [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (hJ : IsHandledTorus h N J)
    (hQ : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (handleCollar J Q) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡 3) _ (g := fun x => Q (J x.1, x.2))
    (isLocalDiffeomorph_torusBand 0 (k := 1 / 4) (by norm_num) p) <|
    IsLocalDiffeomorphAt.comp (𝓡 3) _ ((hJ.isLocalDiffeomorphAt _ (hJ.notMem_torusBand p)).prodMap
      ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)) (hQ _)

end Handles

end FurtherProofs.InstantonKnot

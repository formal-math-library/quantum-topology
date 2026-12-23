import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.StandardHole

/-!
# Curves on the standard surface of genus two

The standard closed surface of genus two, `z² = (1 - x² - y²) E₀ E₁` with `Eᵢ = (x ± 1/2)² + y² -
1/36`, is the double of the unit disc with two round holes. This file studies four simple closed
curves on it: the boundary circles of the two holes (`Surface.holeLoop 2 i`), the outer seam, which
is the unit circle of the plane `z = 0` (`FurtherProofs.DInvariant.Surface.GenusTwo.outerLoop`),
and the section by the plane `x = 0`, which separates the two handles
(`FurtherProofs.DInvariant.Surface.GenusTwo.sepLoop`).

## Main results

* `FurtherProofs.DInvariant.Surface.GenusTwo.not_ambientIsotopic_of_comp`: a map to the circle
  that is essential along one loop and inessential along another shows that the two loops are not
  ambient isotopic.
* `FurtherProofs.DInvariant.Surface.GenusTwo.not_isContractibleCurve_range_outerLoop`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.not_isContractibleCurve_range_holeLoop`: the outer
  seam and the boundary circles of the holes are essential.
* `FurtherProofs.DInvariant.Surface.GenusTwo.not_ambientIsotopic_range_holeLoop`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.not_ambientIsotopic_range_outerLoop_holeLoop`,
  `FurtherProofs.DInvariant.Surface.GenusTwo.not_ambientIsotopic_range_holeLoop_sepLoop`: the
  curves are pairwise not ambient isotopic.

This file contains lemmas only; the definitions are auxiliary constructions for them.
-/

open Topology Set

noncomputable section

namespace FurtherProofs.DInvariant.Surface.GenusTwo

open _root_.Surface

/-! ### Two general facts on loops -/

section General

variable {X : Type*} [TopologicalSpace X]

/-- A map homotopic to a null-homotopic map is null-homotopic. -/
theorem nullhomotopic_of_homotopic {Y : Type*} [TopologicalSpace Y] {f f' : C(Y, X)}
    (h : f.Homotopic f') (hf' : f'.Nullhomotopic) : f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hf'
  exact ⟨y, h.trans hy⟩

/-- **A criterion against isotopy.**  Let `γ` be a loop and `δ` an embedded loop of a space, and
let `r` be a map from the space to the circle such that `r ∘ γ` is not null-homotopic and `r ∘ δ`
is null-homotopic.  Then the image of `γ` is not ambient isotopic to the image of `δ`. -/
theorem not_ambientIsotopic_of_comp (γ δ : C(Circle, X)) (hδ : IsEmbedding δ) (r : C(X, Circle))
    (hγ : ¬ (r.comp γ).Nullhomotopic) (hδr : (r.comp δ).Nullhomotopic) :
    ¬ Knot.AmbientIsotopic (range γ) (range δ) := by
  intro h
  obtain ⟨γ', hγ', hh⟩ :=
    (IsotopicB.of_ambientIsotopic h).exists_homotopic γ fun z => mem_range_self z
  -- the loop `γ'` runs in the image of `δ`, so it factors through `δ`
  let φ : C(Circle, Circle) :=
    ⟨fun z => hδ.toHomeomorph.symm ⟨γ' z, hγ' z⟩,
      hδ.toHomeomorph.symm.continuous.comp (γ'.continuous.subtype_mk _)⟩
  have hφ : γ' = δ.comp φ := by
    ext z
    have : ((hδ.toHomeomorph (hδ.toHomeomorph.symm ⟨γ' z, hγ' z⟩) : range δ) : X) = γ' z := by
      rw [Homeomorph.apply_symm_apply]
    exact this.symm
  refine hγ (nullhomotopic_of_homotopic (f' := r.comp γ') ?_ ?_)
  · exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl r) hh
  · rw [hφ, ← ContinuousMap.comp_assoc]
    exact hδr.comp_left φ

end General

section Direction

variable {Y : Type*} [TopologicalSpace Y]

/-- The direction `w / ‖w‖` of a nowhere vanishing complex function, as a map to the circle. -/
def dirMap (w : C(Y, ℂ)) (hw : ∀ y, w y ≠ 0) : C(Y, Circle) :=
  Circle.ofNonzero.comp ⟨fun y => ⟨w y, hw y⟩, w.continuous.subtype_mk _⟩

/-- The value of the direction map, as a complex number. -/
theorem coe_dirMap (w : C(Y, ℂ)) (hw : ∀ y, w y ≠ 0) (y : Y) :
    (dirMap w hw y : ℂ) = w y / ‖w y‖ := rfl

/-- The directions of the two ends of a family of nowhere vanishing functions are homotopic. -/
theorem dirMap_homotopic_of_family (W : C(unitInterval × Y, ℂ)) (hW : ∀ p, W p ≠ 0) :
    (dirMap (W.comp ⟨fun y => (0, y), by fun_prop⟩) fun y => hW _).Homotopic
      (dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) fun y => hW _) :=
  ⟨{ toFun := dirMap W hW
     continuous_toFun := (dirMap W hW).continuous
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- If the segment between the values of two nowhere vanishing functions never meets the
origin, their directions are homotopic. -/
theorem dirMap_homotopic (w₀ w₁ : C(Y, ℂ)) (h₀ : ∀ y, w₀ y ≠ 0) (h₁ : ∀ y, w₁ y ≠ 0)
    (hseg : ∀ (t : unitInterval) (y : Y), (1 - (t : ℝ)) • w₀ y + (t : ℝ) • w₁ y ≠ 0) :
    (dirMap w₀ h₀).Homotopic (dirMap w₁ h₁) := by
  let W : C(unitInterval × Y, ℂ) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • w₀ p.2 + (p.1 : ℝ) • w₁ p.2, by fun_prop⟩
  have hW : ∀ p, W p ≠ 0 := fun p => hseg p.1 p.2
  have key := dirMap_homotopic_of_family W hW
  have e₀ : dirMap (W.comp ⟨fun y => (0, y), by fun_prop⟩) (fun y => hW _) = dirMap w₀ h₀ := by
    ext y
    simp [coe_dirMap, W]
  have e₁ : dirMap (W.comp ⟨fun y => (1, y), by fun_prop⟩) (fun y => hW _) = dirMap w₁ h₁ := by
    ext y
    simp [coe_dirMap, W]
  rwa [e₀, e₁] at key

/-- The direction of a constant function is a constant map. -/
theorem dirMap_const_nullhomotopic (c : ℂ) (hc : c ≠ 0) :
    (dirMap (ContinuousMap.const Y c) fun _ => hc).Nullhomotopic :=
  ⟨Circle.ofNonzero ⟨c, hc⟩, ContinuousMap.Homotopic.refl _⟩

/-- The direction of the inclusion of the circle into the plane is the identity. -/
theorem dirMap_coe :
    dirMap (⟨fun z : Circle => (z : ℂ), by fun_prop⟩ : C(Circle, ℂ)) (fun z => z.coe_ne_zero) =
      ContinuousMap.id Circle := by
  ext z
  show (z : ℂ) / ‖(z : ℂ)‖ = z
  rw [Circle.norm_coe]
  simp

end Direction

section Loops

/-- The centre of the left hole of the surface of genus two is `(-1/2, 0)`. -/
theorem holeCentre_zero : holeCentre 2 0 = -1 / 2 := by
  simp [holeCentre]; norm_num

/-- The centre of the right hole of the surface of genus two is `(1/2, 0)`. -/
theorem holeCentre_one : holeCentre 2 1 = 1 / 2 := by
  simp [holeCentre]; norm_num

/-- The holes of the surface of genus two have radius `1/6`. -/
theorem holeRadius_two : holeRadius 2 = 1 / 6 := by
  simp [holeRadius]; norm_num

/-- The equation of the standard surface of genus two. -/
theorem mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ standard 2 ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) *
      (((q 0 + 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36) * ((q 0 - 1 / 2) ^ 2 + q 1 ^ 2 - 1 / 36)) := by
  rw [mem_standard_iff, Fin.prod_univ_two, holeCentre_zero, holeCentre_one, holeRadius_two]
  constructor <;> intro h <;> rw [h] <;> ring

/-- The point `(Re z, Im z, 0)` of the outer seam of the standard surface of genus two. -/
def outerParam (z : Circle) : EuclideanSpace ℝ (Fin 3) := !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The coordinates of a point of the unit circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- The unit circle of the plane `z = 0` lies on the surface. -/
theorem outerParam_mem (z : Circle) : outerParam z ∈ standard 2 := by
  rw [mem_iff]
  have hz := re_sq_add_im_sq z
  show (0 : ℝ) ^ 2 = (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) * _
  have : 1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2 = 0 := by linarith
  rw [this]
  ring

/-- A point of `ℝ³` with continuous coordinates depends continuously on the parameter. -/
theorem continuous_vec3 {Y : Type*} [TopologicalSpace Y] {a b c : Y → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun y => (!₂[a y, b y, c y] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · simpa using ha
  · simpa using hb
  · simpa using hc

/-- The outer seam of the standard surface of genus two, the unit circle of the plane `z = 0`,
parametrised by the unit circle. -/
def outerLoop : C(Circle, standard 2) :=
  ⟨fun z => ⟨outerParam z, outerParam_mem z⟩,
    (continuous_vec3 (by fun_prop) (by fun_prop) continuous_const).subtype_mk _⟩

/-- The parametrisation of the outer seam is injective. -/
theorem outerLoop_injective : Function.Injective outerLoop := by
  intro z w h
  have h' : outerParam z = outerParam w := congrArg Subtype.val h
  have h0 : (z : ℂ).re = (w : ℂ).re :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 0
  have h1 : (z : ℂ).im = (w : ℂ).im :=
    congrFun (congrArg (fun q : EuclideanSpace ℝ (Fin 3) => (q : Fin 3 → ℝ)) h') 1
  exact Circle.ext (Complex.ext h0 h1)

/-- The outer seam is an embedded circle. -/
theorem isEmbedding_outerLoop : IsEmbedding outerLoop :=
  (outerLoop.continuous.isClosedEmbedding outerLoop_injective).isEmbedding

end Loops

section Angles

/-- The position of a point of the surface relative to the centre of a hole, as a continuous
map. -/
def holeVec (i : Fin 2) : C(standard 2, ℂ) := ⟨holeVector 2 i, continuous_holeVector 2 i⟩

/-- The angle around a hole along a map into the surface is the direction of the position
relative to the centre of the hole. -/
theorem holeAngle_comp {Y : Type*} [TopologicalSpace Y] (i : Fin 2) (γ : C(Y, standard 2)) :
    (holeAngle 2 i).comp γ =
      dirMap ((holeVec i).comp γ) fun y => holeVector_ne_zero 2 i (γ y) := rfl

/-- Both holes of the surface of genus two have their centres at distance `1/2` from the
origin. -/
theorem holeCentre_sq (i : Fin 2) : holeCentre 2 i ^ 2 = 1 / 4 := by
  fin_cases i
  · show holeCentre 2 0 ^ 2 = 1 / 4
    rw [holeCentre_zero]; norm_num
  · show holeCentre 2 1 ^ 2 = 1 / 4
    rw [holeCentre_one]; norm_num

/-- The centres of the two holes are at distance `1` from each other. -/
theorem holeCentre_sub_sq {i j : Fin 2} (hij : i ≠ j) :
    (holeCentre 2 j - holeCentre 2 i) ^ 2 = 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
  · show (holeCentre 2 1 - holeCentre 2 0) ^ 2 = 1
    rw [holeCentre_zero, holeCentre_one]; norm_num
  · show (holeCentre 2 0 - holeCentre 2 1) ^ 2 = 1
    rw [holeCentre_zero, holeCentre_one]; norm_num

/-- The angle around either hole is not null-homotopic along the outer seam. -/
theorem not_nullhomotopic_holeAngle_comp_outerLoop (i : Fin 2) :
    ¬ ((holeAngle 2 i).comp outerLoop).Nullhomotopic := by
  intro hn
  have hc := holeCentre_sq i
  have key : ((holeAngle 2 i).comp outerLoop).Homotopic (ContinuousMap.id Circle) := by
    rw [holeAngle_comp, ← dirMap_coe]
    refine dirMap_homotopic _ _ _ _ fun t z h => ?_
    have hz := re_sq_add_im_sq z
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h' : (1 - (t : ℝ)) • holeVector 2 i (outerLoop z) + (t : ℝ) • (z : ℂ) = 0 := h
    have hre : (1 - (t : ℝ)) * ((z : ℂ).re - holeCentre 2 i) + (t : ℝ) * (z : ℂ).re = 0 := by
      simpa [holeVector, outerLoop, outerParam] using congrArg Complex.re h'
    have him : (1 - (t : ℝ)) * (z : ℂ).im + (t : ℝ) * (z : ℂ).im = 0 := by
      simpa [holeVector, outerLoop, outerParam] using congrArg Complex.im h'
    have him' : (z : ℂ).im = 0 := by linarith
    have hre' : (z : ℂ).re = (1 - (t : ℝ)) * holeCentre 2 i := by linarith
    rw [him', hre'] at hz
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0]
  exact Circle.not_nullhomotopic_id (nullhomotopic_of_homotopic key.symm hn)

/-- The angle around a hole is null-homotopic along the boundary circle of the other hole. -/
theorem nullhomotopic_holeAngle_comp_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    ((holeAngle 2 i).comp (holeLoop 2 j)).Nullhomotopic := by
  have hc := holeCentre_sub_sq hij
  have hne : ((holeCentre 2 j - holeCentre 2 i : ℝ) : ℂ) ≠ 0 := by
    intro h
    have : holeCentre 2 j - holeCentre 2 i = 0 := by exact_mod_cast h
    rw [this] at hc
    norm_num at hc
  rw [holeAngle_comp]
  refine nullhomotopic_of_homotopic ?_ (dirMap_const_nullhomotopic _ hne)
  refine dirMap_homotopic _ _ _ _ fun t z h => ?_
  have hz := re_sq_add_im_sq z
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hre : (1 - (t : ℝ)) * (holeCentre 2 j + holeRadius 2 * (z : ℂ).re - holeCentre 2 i) +
      (t : ℝ) * (holeCentre 2 j - holeCentre 2 i) = 0 := by
    simpa [holeVec, holeVector, holeLoop, holeParam] using congrArg Complex.re h
  have him : (1 - (t : ℝ)) * (holeRadius 2 * (z : ℂ).im) = 0 := by
    simpa [holeVec, holeVector, holeLoop, holeParam] using congrArg Complex.im h
  rw [holeRadius_two] at hre him
  have hd : holeCentre 2 j - holeCentre 2 i = -((1 - (t : ℝ)) * (1 / 6 * (z : ℂ).re)) := by
    linarith
  rw [hd] at hc
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) ht0, sq_nonneg ((z : ℂ).im),
    sq_nonneg ((1 - (t : ℝ)) * (z : ℂ).re), sq_nonneg (z : ℂ).re]

end Angles

section Curves

/-- The boundary circle of a hole is a simple closed curve. -/
theorem isSimpleClosedCurve_range_holeLoop (i : Fin 2) :
    IsSimpleClosedCurve (range (holeLoop 2 i)) :=
  ⟨holeLoop 2 i, isEmbedding_holeLoop 2 i, rfl⟩

/-- The outer seam is a simple closed curve. -/
theorem isSimpleClosedCurve_range_outerLoop : IsSimpleClosedCurve (range outerLoop) :=
  ⟨outerLoop, isEmbedding_outerLoop, rfl⟩

/-- The boundary circles of the holes are essential. -/
theorem not_isContractibleCurve_range_holeLoop (i : Fin 2) :
    ¬ IsContractibleCurve (range (holeLoop 2 i)) :=
  not_isContractibleCurve_of_retraction (holeLoop 2 i) (isEmbedding_holeLoop 2 i) (holeAngle 2 i)
    (holeAngle_holeLoop 2 i)

/-- The outer seam is essential. -/
theorem not_isContractibleCurve_range_outerLoop : ¬ IsContractibleCurve (range outerLoop) := by
  intro h
  have hn := ((isContractibleCurve_iff_forall_parametrisation _).1 h).2 outerLoop
    isEmbedding_outerLoop rfl
  exact not_nullhomotopic_holeAngle_comp_outerLoop 0 (hn.comp_right _)

/-- The first coordinate of a point of the boundary circle of a hole. -/
theorem holeLoop_coord_zero (i : Fin 2) (z : Circle) :
    (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 0 = holeCentre 2 i + 1 / 6 * (z : ℂ).re := by
  rw [← holeRadius_two]
  rfl

/-- The second coordinate of a point of the boundary circle of a hole. -/
theorem holeLoop_coord_one (i : Fin 2) (z : Circle) :
    (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 1 = 1 / 6 * (z : ℂ).im := by
  rw [← holeRadius_two]
  rfl

/-- The boundary circles of the two holes are disjoint. -/
theorem disjoint_range_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    Disjoint (range (holeLoop 2 i)) (range (holeLoop 2 j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : (holeLoop 2 j w : EuclideanSpace ℝ (Fin 3)) 0 =
      (holeLoop 2 i z : EuclideanSpace ℝ (Fin 3)) 0 := by rw [h]
  rw [holeLoop_coord_zero, holeLoop_coord_zero] at h0
  have hc := holeCentre_sub_sq hij
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have hd : holeCentre 2 j - holeCentre 2 i = 1 / 6 * ((z : ℂ).re - (w : ℂ).re) := by linarith
  rw [hd] at hc
  nlinarith [sq_nonneg ((z : ℂ).re + (w : ℂ).re), sq_nonneg (z : ℂ).im, sq_nonneg (w : ℂ).im]

/-- The outer seam is disjoint from the boundary circles of the holes. -/
theorem disjoint_range_outerLoop_holeLoop (i : Fin 2) :
    Disjoint (range outerLoop) (range (holeLoop 2 i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨w, h⟩
  have h0 : (holeLoop 2 i w : EuclideanSpace ℝ (Fin 3)) 0 = (z : ℂ).re := by rw [h]; rfl
  have h1 : (holeLoop 2 i w : EuclideanSpace ℝ (Fin 3)) 1 = (z : ℂ).im := by rw [h]; rfl
  rw [holeLoop_coord_zero] at h0
  rw [holeLoop_coord_one] at h1
  have hc := holeCentre_sq i
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  rw [← h0, ← h1] at hz
  nlinarith [sq_nonneg (holeCentre 2 i - (w : ℂ).re), sq_nonneg (w : ℂ).im]

/-- The angle around a hole is not null-homotopic along the boundary circle of that hole. -/
theorem not_nullhomotopic_holeAngle_comp_holeLoop (i : Fin 2) :
    ¬ ((holeAngle 2 i).comp (holeLoop 2 i)).Nullhomotopic := by
  rw [show (holeAngle 2 i).comp (holeLoop 2 i) = ContinuousMap.id Circle from
    ContinuousMap.ext (holeAngle_holeLoop 2 i)]
  exact Circle.not_nullhomotopic_id

/-- The boundary circles of the two holes are not isotopic. -/
theorem not_ambientIsotopic_range_holeLoop {i j : Fin 2} (hij : i ≠ j) :
    ¬ Knot.AmbientIsotopic (range (holeLoop 2 i)) (range (holeLoop 2 j)) :=
  not_ambientIsotopic_of_comp (holeLoop 2 i) (holeLoop 2 j) (isEmbedding_holeLoop 2 j)
    (holeAngle 2 i) (not_nullhomotopic_holeAngle_comp_holeLoop i)
    (nullhomotopic_holeAngle_comp_holeLoop hij)

/-- The outer seam is not isotopic to the boundary circle of a hole. -/
theorem not_ambientIsotopic_range_outerLoop_holeLoop (j : Fin 2) :
    ¬ Knot.AmbientIsotopic (range outerLoop) (range (holeLoop 2 j)) := by
  obtain ⟨i, hij⟩ : ∃ i : Fin 2, i ≠ j := by
    fin_cases j
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  exact not_ambientIsotopic_of_comp outerLoop (holeLoop 2 j) (isEmbedding_holeLoop 2 j)
    (holeAngle 2 i) (not_nullhomotopic_holeAngle_comp_outerLoop i)
    (nullhomotopic_holeAngle_comp_holeLoop hij)

end Curves

section Symmetry

/-- The point of the circle with given coordinates. -/
def circleMk (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Circle :=
  ⟨⟨a, b⟩, by
    show (⟨a, b⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    show a * a + b * b = 1 ^ 2
    nlinarith⟩

/-- Two points of `ℝ³` with the same coordinates are equal. -/
theorem vec3_ext {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Symmetry

end FurtherProofs.DInvariant.Surface.GenusTwo

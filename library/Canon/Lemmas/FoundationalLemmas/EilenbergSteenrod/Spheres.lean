import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.Consequences
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cohomology of spheres from the axioms

For every theory in the sense of Eilenberg and Steenrod, with `M = H^0(pt)`: the two-point sphere
has `M × M` in degree `0` and nothing above, and the `n`-sphere, `n ≥ 1`, has `M` in the degrees
`0` and `n` and nothing else.

The step from a sphere to the next one is excision: cut a closed cap out of the sphere of
`ℝ × E`; what remains contracts, and its intersection with the enlarged cap deforms onto the
sphere of `E`.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace FoundationalLemmas.EilenbergSteenrodValues

open TopPair

section Suspension

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit sphere of a normed space. -/
abbrev unitSphere : TopCat.{u} := TopCat.of (Metric.sphere (0 : E) 1)

/-- The unit sphere of `ℝ × E`. -/
abbrev bigSphere : TopCat.{u} := unitSphere (WithLp 2 (ℝ × E))

variable {E}

/-- The height of a point of the sphere of `ℝ × E`. -/
abbrev height (x : bigSphere E) : ℝ := (x : WithLp 2 (ℝ × E)).fst

/-- The horizontal part of a point of the sphere of `ℝ × E`. -/
abbrev horizontal (x : bigSphere E) : E := (x : WithLp 2 (ℝ × E)).snd

omit [NormedSpace ℝ E] in
/-- The equation of the sphere of `ℝ × E`. -/
theorem height_sq_add_norm_sq (x : bigSphere E) : height x ^ 2 + ‖horizontal x‖ ^ 2 = 1 := by
  have hx : ‖(x : WithLp 2 (ℝ × E))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have := WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 (ℝ × E))
  rw [hx, Real.norm_eq_abs, sq_abs, one_pow] at this
  exact this.symm

/-- A pair satisfying the equation of the sphere is a point of it. -/
def spherePoint (c : ℝ) (v : E) (h : c ^ 2 + ‖v‖ ^ 2 = 1) : bigSphere E :=
  ⟨WithLp.toLp 2 (c, v), mem_sphere_zero_iff_norm.2
    ((pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [h]))⟩

omit [NormedSpace ℝ E] in
/-- The height lies between `-1` and `1`. -/
theorem abs_height_le_one (x : bigSphere E) : |height x| ≤ 1 := by
  have := height_sq_add_norm_sq x
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

section Cap

variable (σ : ℝ) (hσ : σ ^ 2 = 1) (W : Set (bigSphere E))
  (hlow : ∀ x ∈ W, -1 < σ * height x)
  (hup : ∀ x ∈ W, ∀ y, σ * height x ≤ σ * height y → y ∈ W)

/-- The height at time `s` of the contraction of a cap to its pole. -/
def capHeight (s : ℝ) (x : bigSphere E) : ℝ := (1 - s) * height x + s * σ

/-- The factor by which the horizontal part shrinks at time `s`. -/
def capScale (s : ℝ) (x : bigSphere E) : ℝ :=
  √((1 - s) * (1 + σ * capHeight σ s x) / (1 + σ * height x))

include hσ in
/-- The contraction of a cap stays on the sphere and moves towards the pole. -/
theorem cap_bounds (s : unitInterval) (x : bigSphere E) (hx : -1 < σ * height x) :
    capHeight σ s x ^ 2 + ‖capScale σ s x • horizontal x‖ ^ 2 = 1 ∧
      σ * height x ≤ σ * capHeight σ s x := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hh := abs_height_le_one x
  have hσh : σ * height x ≤ 1 := by
    nlinarith [sq_nonneg (σ - height x), height_sq_add_norm_sq x, sq_nonneg ‖horizontal x‖]
  have hc : σ * capHeight σ s x = (1 - (s : ℝ)) * (σ * height x) + s := by
    unfold capHeight; linear_combination (s : ℝ) * hσ
  have hle : σ * height x ≤ σ * capHeight σ s x := by rw [hc]; nlinarith
  refine ⟨?_, hle⟩
  have hd : 0 < 1 + σ * height x := by linarith
  have hnum : 0 ≤ (1 - (s : ℝ)) * (1 + σ * capHeight σ s x) / (1 + σ * height x) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
  rw [capScale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hnum,
    show ‖horizontal x‖ ^ 2 = (1 - σ * height x) * (1 + σ * height x) by
      linear_combination height_sq_add_norm_sq x + height x ^ 2 * hσ]
  have e : (1 - (s : ℝ)) * (1 + σ * capHeight σ s x) / (1 + σ * height x) *
      ((1 - σ * height x) * (1 + σ * height x)) =
        (1 + σ * capHeight σ s x) * (1 - σ * capHeight σ s x) := by
    field_simp
    linear_combination (1 + σ * capHeight σ s x) * hc
  rw [e]
  linear_combination -(capHeight σ s x) ^ 2 * hσ

/-- The pole of a cap. -/
def pole (hσ : σ ^ 2 = 1) : bigSphere E := spherePoint σ 0 (by simp [hσ])

include hσ hlow hup in
/-- A cap that avoids the opposite pole, and with a point all higher points, contracts to its
pole. -/
theorem exists_cap_contraction (hp : pole σ hσ ∈ W) :
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id W)
      (ContinuousMap.const W (⟨pole σ hσ, hp⟩ : W))) := by
  refine ⟨{
    toFun := fun p => ⟨spherePoint (capHeight σ p.1 p.2.1) (capScale σ p.1 p.2.1 • horizontal p.2.1)
      (cap_bounds σ hσ p.1 p.2.1 (hlow _ p.2.2)).1,
      hup _ p.2.2 _ (cap_bounds σ hσ p.1 p.2.1 (hlow _ p.2.2)).2⟩
    continuous_toFun := ?_
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · have hne : ∀ p : unitInterval × W, 1 + σ * height p.2.1 ≠ 0 := fun p => by
      have := hlow _ p.2.2
      linarith
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    unfold capScale capHeight
    fun_prop (disch := assumption)
  · apply Subtype.ext
    apply Subtype.ext
    have hx := hlow _ x.2
    have hne : 1 + σ * height x.1 ≠ 0 := by linarith
    simp [spherePoint, capHeight, capScale, hne]
    rfl
  · apply Subtype.ext
    apply Subtype.ext
    simp [spherePoint, capHeight, capScale, pole]

end Cap

variable (E)

/-- The enlarged southern cap. -/
def southCap : Set (bigSphere E) := {x | height x < 1 / 2}

/-- The closed southern cap that is cut out. -/
def cutCap : Set (bigSphere E) := {x | height x ≤ -(1 / 2)}

/-- The band between the two caps, as a subset of what is left. -/
abbrev band : Set ↥(cutCap E)ᶜ := Subtype.val ⁻¹' southCap E

/-- What is left of the pair after excision. -/
abbrev cutPair : TopPair.{u} := ofSubset (X := TopCat.of ↥(cutCap E)ᶜ) (band E)

/-- The pair of the sphere and its enlarged southern cap. -/
abbrev capPair : TopPair.{u} := ofSubset (southCap E)

variable {E}

omit [NormedSpace ℝ E] in
/-- The height on the band lies strictly between `-1/2` and `1/2`. -/
theorem band_height (x : band E) : -(1 / 2) < height x.1.1 ∧ height x.1.1 < 1 / 2 :=
  ⟨not_le.1 x.1.2, x.2⟩

omit [NormedSpace ℝ E] in
/-- The horizontal part does not vanish on the band. -/
theorem band_horizontal_ne_zero (x : band E) : ‖horizontal x.1.1‖ ≠ 0 := by
  intro h
  have := height_sq_add_norm_sq x.1.1
  rw [h] at this
  obtain ⟨h1, h2⟩ := band_height x
  nlinarith

variable (E)

/-- The projection of the band to the sphere of `E`. -/
def bandToEquator : TopCat.of (band E) ⟶ unitSphere E :=
  TopCat.ofHom ⟨fun x => ⟨‖horizontal x.1.1‖⁻¹ • horizontal x.1.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (band_horizontal_ne_zero x)])⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop (disch := exact band_horizontal_ne_zero)⟩

/-- The sphere of `E` as the equator of the band. -/
def equatorToBand : unitSphere E ⟶ TopCat.of (band E) :=
  TopCat.ofHom ⟨fun v => ⟨⟨spherePoint 0 v.1 (by simp [mem_sphere_zero_iff_norm.1 v.2]),
      fun (h : (0 : ℝ) ≤ -(1 / 2)) => absurd h (by norm_num)⟩,
      show (0 : ℝ) < 1 / 2 by norm_num⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    fun_prop⟩

/-- Squashing the band keeps it in the band. -/
theorem squash_mem (s : unitInterval) (x : band E) :
    ((1 - (s : ℝ)) * height x.1.1) ^ 2 +
        ‖(√(1 - ((1 - (s : ℝ)) * height x.1.1) ^ 2) / ‖horizontal x.1.1‖) • horizontal x.1.1‖ ^ 2
      = 1 ∧
    -(1 / 2) < (1 - (s : ℝ)) * height x.1.1 ∧ (1 - (s : ℝ)) * height x.1.1 < 1 / 2 := by
  obtain ⟨h1, h2⟩ := band_height x
  have h0 := s.2.1
  have hs := s.2.2
  have hlo : -(1 / 2) < (1 - (s : ℝ)) * height x.1.1 := by nlinarith
  have hhi : (1 - (s : ℝ)) * height x.1.1 < 1 / 2 := by nlinarith
  refine ⟨?_, hlo, hhi⟩
  have hsq : 0 ≤ 1 - ((1 - (s : ℝ)) * height x.1.1) ^ 2 := by nlinarith
  rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (band_horizontal_ne_zero x),
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsq]
  ring

/-- The band deforms onto its equator. -/
theorem exists_band_squash :
    Nonempty (TopCat.Homotopy (bandToEquator E ≫ equatorToBand E) (𝟙 (TopCat.of (band E)))) := by
  refine ⟨ContinuousMap.Homotopy.symm {
    toFun := fun p => ⟨⟨spherePoint ((1 - (p.1 : ℝ)) * height p.2.1.1)
        ((√(1 - ((1 - (p.1 : ℝ)) * height p.2.1.1) ^ 2) / ‖horizontal p.2.1.1‖) •
          horizontal p.2.1.1) (squash_mem E p.1 p.2).1,
      fun h => absurd h (not_le.2 (squash_mem E p.1 p.2).2.1)⟩, (squash_mem E p.1 p.2).2.2⟩
    continuous_toFun := ?_
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · have hne : ∀ p : unitInterval × band E, ‖horizontal p.2.1.1‖ ≠ 0 := fun p =>
      band_horizontal_ne_zero p.2
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) _
    fun_prop (disch := assumption)
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hne : ‖horizontal x.1.1‖ ≠ 0 := band_horizontal_ne_zero x
    have h : 1 - height x.1.1 ^ 2 = ‖horizontal x.1.1‖ ^ 2 := by
      linear_combination -height_sq_add_norm_sq x.1.1
    simp [spherePoint, h, Real.sqrt_sq (norm_nonneg _), hne]
    rfl
  · apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simp [spherePoint, bandToEquator, equatorToBand]

/-- The equator followed by the projection is the identity. -/
theorem equatorToBand_bandToEquator : equatorToBand E ≫ bandToEquator E = 𝟙 _ := by
  ext v : 1
  apply Subtype.ext
  show ‖(v.1 : E)‖⁻¹ • (v.1 : E) = v.1
  simp [mem_sphere_zero_iff_norm.1 v.2]

/-- The enlarged southern cap contracts. -/
theorem exists_southCap_contraction :
    ∃ a : southCap E, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id (southCap E))
      (ContinuousMap.const _ a)) :=
  ⟨_, exists_cap_contraction (-1) (by norm_num) (southCap E)
    (fun x (hx : height x < 1 / 2) => by linarith)
    (fun x (hx : height x < 1 / 2) y h => show height y < 1 / 2 by linarith)
    (show (-1 : ℝ) < 1 / 2 by norm_num)⟩

/-- What is left after cutting contracts. -/
theorem exists_cutCap_compl_contraction :
    ∃ a : ↥(cutCap E)ᶜ, Nonempty (ContinuousMap.Homotopy (ContinuousMap.id ↥(cutCap E)ᶜ)
      (ContinuousMap.const _ a)) :=
  ⟨_, exists_cap_contraction 1 (one_pow 2) (cutCap E)ᶜ
    (fun x (hx : ¬height x ≤ -(1 / 2)) => by linarith)
    (fun x (hx : ¬height x ≤ -(1 / 2)) y h => show ¬height y ≤ -(1 / 2) by linarith)
    (show ¬(1 : ℝ) ≤ -(1 / 2) by norm_num)⟩

variable {E} {R : Type u} [Ring R] (T : EilenbergSteenrodCohomology.{u} R)

/-- The projection of the band induces bijections. -/
theorem restrict_bandToEquator_bijective (q : ℕ) :
    Function.Bijective (restrict T q (bandToEquator E)) :=
  restrict_bijective_of_homotopyEquiv T q (bandToEquator E) (equatorToBand E)
    (exists_band_squash E).some
    (by rw [equatorToBand_bandToEquator]; exact TopCat.Homotopy.refl _)

variable (E)

/-- Excision of the cut cap. -/
def excisionEquiv (q : ℕ) :
    (T.H q).obj (op (capPair E)) ≃ₗ[R] (T.H q).obj (op (cutPair E)) :=
  have : IsIso ((T.H q).map
      (GeneralizedCohomologyTheory.excisionMap (bigSphere E) (southCap E) (cutCap E)).op) :=
    T.excision q (bigSphere E) (southCap E) (cutCap E) (by
      have hc : Continuous (height (E := E)) := by fun_prop
      have hU : IsClosed (cutCap E) := isClosed_le hc continuous_const
      have hA : IsOpen (southCap E) := isOpen_lt hc continuous_const
      rw [hU.closure_eq, hA.interior_eq]
      exact fun x (hx : height x ≤ -(1 / 2)) => show height x < 1 / 2 by linarith)
  (asIso ((T.H q).map
    (GeneralizedCohomologyTheory.excisionMap (bigSphere E) (southCap E)
      (cutCap E)).op)).toLinearEquiv

/-- Above degree one the cohomology of the sphere of `ℝ × E` is that of the sphere of `E` one
degree lower. -/
theorem nonempty_bigSphere_equiv {q : ℕ} (hq : q ≠ 0) :
    Nonempty (absolute T (q + 1) (bigSphere E) ≃ₗ[R] absolute T q (unitSphere E)) := by
  obtain ⟨a, ⟨F⟩⟩ := exists_southCap_contraction E
  obtain ⟨b, ⟨G⟩⟩ := exists_cutCap_compl_contraction E
  exact ⟨(LinearEquiv.ofBijective (jStar T (q + 1) (capPair E))
      (jStar_bijective_of_snd T (capPair E) a F q.succ_ne_zero)).symm.trans
    ((excisionEquiv E T (q + 1)).trans
      ((LinearEquiv.ofBijective (delta T q (cutPair E))
          (delta_bijective_of_fst T (cutPair E) b G hq)).symm.trans
        (LinearEquiv.ofBijective (restrict T q (bandToEquator E))
          (restrict_bandToEquator_bijective T q)).symm))⟩

/-- In degree zero the sphere of `ℝ × E` has the group of the point, if `E` is not zero. -/
theorem bigSphere_zero_bijective (v : unitSphere E) :
    Function.Bijective (restrict T 0 (toPoint (bigSphere E))) := by
  obtain ⟨a, ⟨F⟩⟩ := exists_southCap_contraction E
  obtain ⟨b, ⟨G⟩⟩ := exists_cutCap_compl_contraction E
  have := subsingleton_H_zero_of_fst T (cutPair E) b G (equatorToBand E v)
  exact restrict_toPoint_bijective_of_snd T (capPair E) a F
    (excisionEquiv E T 0).toEquiv.subsingleton

/-- `H^1` of the sphere of `ℝ × E` is `H^0` of the sphere of `E` modulo the constants. -/
theorem nonempty_bigSphere_one_equiv {N : Type u} [AddCommGroup N] [Module R N]
    (f : absolute T 0 (unitSphere E) →ₗ[R] N) (hf : Function.Surjective f)
    (hker : LinearMap.ker f = LinearMap.range (restrict T 0 (toPoint (unitSphere E)))) :
    Nonempty (absolute T 1 (bigSphere E) ≃ₗ[R] N) := by
  obtain ⟨a, ⟨F⟩⟩ := exists_southCap_contraction E
  obtain ⟨b, ⟨G⟩⟩ := exists_cutCap_compl_contraction E
  let e := LinearEquiv.ofBijective (restrict T 0 (bandToEquator E))
    (restrict_bandToEquator_bijective T 0)
  have he : ∀ m, e (restrict T 0 (toPoint (unitSphere E)) m) =
      restrict T 0 (toPoint (TopCat.of (band E))) m := fun m =>
    (restrict_comp_apply T 0 (bandToEquator E) (toPoint (unitSphere E)) m).symm
  obtain ⟨k⟩ := nonempty_H_one_equiv_of_fst T (cutPair E) b G
    (f.comp e.symm.toLinearMap) (hf.comp e.symm.surjective) (by
      ext y
      show e.symm y ∈ LinearMap.ker f ↔ _
      rw [hker]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, (he m).symm.trans ((congrArg e hm).trans (e.apply_symm_apply y))⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m, (e.symm_apply_apply _).symm.trans (congrArg e.symm (he m))⟩)
  exact ⟨(LinearEquiv.ofBijective (jStar T 1 (capPair E))
      (jStar_bijective_of_snd T (capPair E) a F one_ne_zero)).symm.trans
    ((excisionEquiv E T 1).trans k)⟩

end Suspension

end FoundationalLemmas.EilenbergSteenrodValues

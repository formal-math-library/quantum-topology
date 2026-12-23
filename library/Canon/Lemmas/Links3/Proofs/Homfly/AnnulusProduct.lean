import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Homfly.CrossingCurlPush
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# The product of the skein of the annulus

`Homfly.CrossingCurlSkein.stackMap` multiplies links over the planar annulus by placing one outside
the other, in the skein of the crossing and curl relations.  It induces the official product
`Homfly.Annulus.mul` of the skein in which the circle beside the empty diagram has its value too,
for all parameters.  For `x = 1`, invertible `z` and the value `δ = (v⁻¹ - v) / z` of the circle
this is the product `Homfly.FramedSkeinAlgebra.mul` of the framed skein algebra of the annulus,
which places one link above the other.

## Main definitions and results

* `toClosedSkein_stackMap`: `stackMap` induces `Homfly.Annulus.mul`.
* `skeinMap`: the map from the framed skein algebra of the annulus to the skein of the planar
  annulus, which takes bands to their framed centre lines (`skeinMap_mk`).
* `skeinMap_mul`, `skeinMap_mul_eq_stackMap`: it takes `Homfly.FramedSkeinAlgebra.mul` to the
  product induced by `stackMap`.
-/

noncomputable section

namespace Published3.Links.AnnulusProduct

open Homfly Homfly.Annulus Homfly.CrossingCurlSkein Skein SkeinStructure.BandBridge
open Braid Braid.ClosedBraid
open scoped ContDiff Manifold

variable {R : Type*} [CommRing R] {x v : Rˣ} {z : R}

/-- **The product of the skein of the annulus.**  The quotient map to the skein in which the circle
beside the empty diagram has its value takes `stackMap` to the official product. -/
theorem toClosedSkein_stackMap (a b : CrossingCurlSkein region x v z) :
    toClosedSkein region x v z (stackMap x v z a b) =
      Annulus.mul x v z (toClosedSkein region x v z a) (toClosedSkein region x v z b) := by
  induction a using induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul r' E => simp only [map_smul, LinearMap.smul_apply, stackMap_mk, toClosedSkein_mk, mul_mk]

/-! ### The halves of the thickened annulus -/

/-- The change of the coordinate across the annulus that moves it to its outer half. -/
def outer (y : ℝ) : ℝ := -Real.log (1 + 2 * Real.exp (-y))

/-- The change of the coordinate across the annulus that moves it to its inner half. -/
def inner (y : ℝ) : ℝ := Real.log (1 + 2 * Real.exp y)

/-- The outer half has negative coordinates. -/
theorem outer_neg (y : ℝ) : outer y < 0 :=
  neg_lt_zero.2 (Real.log_pos (by linarith [Real.exp_pos (-y)]))

/-- The inner half has positive coordinates. -/
theorem inner_pos (y : ℝ) : 0 < inner y :=
  Real.log_pos (by linarith [Real.exp_pos y])

/-- The move to the inner half is smooth. -/
theorem contDiff_inner : ContDiff ℝ ∞ inner :=
  (contDiff_const.add (contDiff_const.mul Real.contDiff_exp)).log fun y => by positivity

/-- The move to the outer half is smooth. -/
theorem contDiff_outer : ContDiff ℝ ∞ outer := (contDiff_inner.comp contDiff_neg).neg

/-- The derivative of the move to the inner half. -/
theorem hasDerivAt_inner (y : ℝ) :
    HasDerivAt inner (2 * Real.exp y / (1 + 2 * Real.exp y)) y :=
  (((Real.hasDerivAt_exp y).const_mul 2).const_add 1).log (by positivity)

/-- The move to the inner half keeps the direction. -/
theorem deriv_inner_pos (y : ℝ) : 0 < deriv inner y := by
  rw [(hasDerivAt_inner y).deriv]
  positivity

/-- The move to the outer half keeps the direction. -/
theorem deriv_outer_pos (y : ℝ) : 0 < deriv outer y := by
  have h : HasDerivAt outer _ y := ((hasDerivAt_inner (-y)).scomp y (hasDerivAt_neg y)).neg
  rw [h.deriv]
  simp
  positivity

/-- The outer half of the annulus in the plane. -/
theorem planeRadius_outer (y : ℝ) : planeRadius (outer y) = (planeRadius y + 2) / 2 := by
  have h : 0 < Real.exp (-y) := Real.exp_pos _
  rw [planeRadius, planeRadius, outer, neg_neg, Real.exp_log (by positivity),
    Homfly.AnnulusLoop.squash, Homfly.AnnulusLoop.squash]
  field_simp
  ring

/-- The inner half of the annulus in the plane. -/
theorem planeRadius_inner (y : ℝ) : planeRadius (inner y) = (planeRadius y + 1) / 2 := by
  have h : 0 < Real.exp y := Real.exp_pos _
  rw [planeRadius, planeRadius, inner, Real.exp_neg, Real.exp_log (by positivity), Real.exp_neg,
    Homfly.AnnulusLoop.squash, Homfly.AnnulusLoop.squash]
  field_simp
  ring

/-- Off the axis a radial map moves a point in cylindrical coordinates along its radius. -/
theorem radialHalf_cyl (a : ℝ) {r : ℝ} (hr : 0 < r) (h θ : ℝ) :
    radialHalf a (cyl (r, h) θ) = cyl ((r + a) / 2, h) θ := by
  have hs : shadow (cyl (r, h) θ) = r * Complex.exp (θ * Complex.I) := by
    apply Complex.ext <;> simp [shadow, cyl_apply_zero, cyl_apply_one,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hn : ‖shadow (cyl (r, h) θ)‖ = r := by
    rw [hs, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  have hne : shadow (cyl (r, h) θ) ≠ 0 := norm_pos_iff.1 (hr.trans_eq hn.symm)
  rw [radialHalf_eq a hne, ← norm_shadow, hn]
  ext i
  fin_cases i
  · simp [cyl_apply_zero]
    field_simp
  · simp [cyl_apply_one]
    field_simp
  · simp [cyl_apply_two]

/-- The outer half of the thickened annulus in the plane. -/
theorem annulusPlane_outer (p : (Circle × ℝ) × ℝ) :
    annulusPlane (FramedSkeinAlgebra.planeChange outer id p) = outerHalf (annulusPlane p) := by
  obtain ⟨⟨ζ, y⟩, h⟩ := p
  rw [← Circle.exp_arg ζ]
  simp only [FramedSkeinAlgebra.planeChange, annulusPlane_exp, outerHalf, id]
  rw [radialHalf_cyl 2 (by linarith [(planeRadius_mem y).1]), planeRadius_outer]

/-- The inner half of the thickened annulus in the plane. -/
theorem annulusPlane_inner (p : (Circle × ℝ) × ℝ) :
    annulusPlane (FramedSkeinAlgebra.planeChange inner id p) = innerHalf (annulusPlane p) := by
  obtain ⟨⟨ζ, y⟩, h⟩ := p
  rw [← Circle.exp_arg ζ]
  simp only [FramedSkeinAlgebra.planeChange, annulusPlane_exp, innerHalf, id]
  rw [radialHalf_cyl 1 (by linarith [(planeRadius_mem y).1]), planeRadius_inner]

variable {n m : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ} {c : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ}

/-- Two families of bands moved to the two halves of the thickened annulus. -/
def halves (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ) (c : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ) :
    Fin (n + m) → ℝ × ℝ → (Circle × ℝ) × ℝ :=
  Fin.append (fun i p => FramedSkeinAlgebra.planeChange outer id (b i p))
    fun i p => FramedSkeinAlgebra.planeChange inner id (c i p)

/-- Two families of bands moved to the two halves form a family of bands. -/
theorem isBandFamily_halves (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c) :
    IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (halves b c) :=
  FramedSkeinAlgebra.isBandFamily_append_planeChange hb hc contDiff_outer deriv_outer_pos
    contDiff_id Height.deriv_id_pos contDiff_inner deriv_inner_pos contDiff_id Height.deriv_id_pos
    (Or.inl fun s t => ((outer_neg s).trans (inner_pos t)).ne)

/-- **The stack in the annulus.**  One link above another is isotopic to one link outside
another. -/
theorem mk_stack_eq_mk_halves (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c) :
    OrientedLinkClass.mk _ (hb.stack hc) = OrientedLinkClass.mk _ (isBandFamily_halves hb hc) := by
  have hid : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  have di := Height.deriv_id_pos
  have du := Height.deriv_up_pos
  have dd := Height.deriv_down_pos
  have cu := Height.contDiff_up
  have cd := Height.contDiff_down
  have a1 := FramedSkeinAlgebra.isBandFamily_append_planeChange hb hc contDiff_outer
    deriv_outer_pos cu du contDiff_inner deriv_inner_pos cd dd (Or.inr Height.up_ne_down)
  refine (FramedSkeinAlgebra.mk_planeChange_eq hb hc hid contDiff_outer cu cu hid contDiff_inner cd
    cd di deriv_outer_pos du du di deriv_inner_pos dd dd
    (fun u => Or.inr (FramedSkeinAlgebra.mix_up_ne_mix_down u)) (hb.stack hc) a1).trans
    (FramedSkeinAlgebra.mk_planeChange_eq hb hc contDiff_outer contDiff_outer cu hid contDiff_inner
      contDiff_inner cd hid deriv_outer_pos deriv_outer_pos du di deriv_inner_pos deriv_inner_pos dd
      di (fun u => Or.inl fun s t => ?_) a1 (isBandFamily_halves hb hc))
  exact ((Height.mix_lt (outer_neg s) (outer_neg s) u).trans
    (Height.lt_mix (inner_pos t) (inner_pos t) u)).ne

/-- The framed closed curves over the planar annulus of a family of bands. -/
def planeLink (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) : ClosedLink region :=
  ⟨closedCurves (level (fun i p => annulusPlane (b i p)) 0)
    (side (fun i p => annulusPlane (b i p)) 0),
    ((isBandsIn_annulusPlane hb).isCurvesIn_level abs_zero_le_one).isSurfaceTangle⟩

/-- The framed points of one half. -/
theorem framedPointsOn_half (k : Fin 2) (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (i : Fin n) {B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : ∀ p, B p = ![outerHalf, innerHalf] k (annulusPlane (b i p))) :
    framedPointsOn (fun s => B (s, 0)) (fun s => fderiv ℝ B (s, 0) (0, 1)) Set.univ =
      pushPoints (![outerHalf, innerHalf] k) ''
        framedPointsOn (level (fun i p => annulusPlane (b i p)) 0 i)
          (side (fun i p => annulusPlane (b i p)) 0 i) Set.univ := by
  have h := isBandsIn_annulusPlane hb
  have hm : ∀ s, level (fun i p => annulusPlane (b i p)) 0 i s ∈ thickening region := fun s =>
    annulusPlane_mem_thickening _
  rw [← isEmbeddingFamily_halves.framedPointsOn_comp k
    (((h.isCurvesIn_level abs_zero_le_one).1.contDiff i).differentiable (by simp)) hm]
  congr 1
  · exact funext fun s => hB _
  · funext s
    rw [show B = ![outerHalf, innerHalf] k ∘ fun p => annulusPlane (b i p) from funext hB]
    have h1 := (isEmbeddingFamily_halves.differentiableAt k (hm s)).hasFDerivAt
    have h2 := ((h.contDiff i).differentiable (by simp) (s, 0)).hasFDerivAt
    exact congrArg (fun D => D (0, 1)) (h1.comp (s, (0 : ℝ)) h2).fderiv

/-- **The class of the two halves** is that of the stack of the planar annulus. -/
theorem bandClass_halves (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c) :
    bandClass region _ (isBandsIn_annulusPlane (isBandFamily_halves hb hc)) =
      Quot.mk _ (stack (planeLink b hb) (planeLink c hc)) := by
  refine IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_
  have h2 : ∀ i : Fin 2, IsSurfaceTangle region ∅ ∅ (![planeLink b hb, planeLink c hc] i).1 :=
    fun i => (![planeLink b hb, planeLink c hc] i).2
  have hl : ∀ i : Fin n, _ := fun i => framedPointsOn_half 0 hb i
    (B := fun p => annulusPlane (halves b c (Fin.castAdd m i) p)) fun p => by
      rw [halves, Fin.append_left]
      exact annulusPlane_outer _
  have hr : ∀ i : Fin m, _ := fun i => framedPointsOn_half 1 hc i
    (B := fun p => annulusPlane (halves b c (Fin.natAdd n i) p)) fun p => by
      rw [halves, Fin.append_right]
      exact annulusPlane_inner _
  refine (points_closedCurves _ _).trans (Eq.trans ?_
    (isEmbeddingFamily_halves.points_pushUnion h2).symm)
  rw [show (⋃ i : Fin 2, pushPoints (![outerHalf, innerHalf] i) ''
      (![planeLink b hb, planeLink c hc] i).1.points) =
      pushPoints outerHalf '' (planeLink b hb).1.points ∪
        pushPoints innerHalf '' (planeLink c hc).1.points from by
    ext q; simp [Fin.exists_fin_two]]
  rw [planeLink, planeLink, points_closedCurves, points_closedCurves, Set.image_iUnion,
    Set.image_iUnion]
  ext q
  simp only [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (hl i).subset hi⟩
    | right i => exact Or.inr ⟨i, (hr i).subset hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd m i, (hl i).superset hi⟩
    · exact ⟨Fin.natAdd n i, (hr i).superset hi⟩

/-! ### The framed skein algebra of the annulus -/

variable {δ : R} (hz : IsUnit z) (hδ : δ * z = (↑v⁻¹ : R) - v)

/-- The map from the framed skein algebra of the annulus, the three-manifold `(S¹ × ℝ) × ℝ`, to
the skein of the planar annulus. -/
def skeinMap : FramedSkeinAlgebra annulusOrientation (↑v⁻¹ : R) z δ →ₗ[R]
    ClosedSkein region 1 v z :=
  (exists_planeMap isPlacement_annulusPlane hz hδ).choose

/-- The class of a family of bands goes to the class of its centre lines, framed by the bands. -/
theorem skeinMap_mk (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    skeinMap hz hδ (FramedSkein.mk _ _ _ _ b hb) = ClosedSkein.mk 1 v z (planeLink b hb) :=
  (exists_planeMap isPlacement_annulusPlane hz hδ).choose_spec n b hb

/-- **The two products of the annulus.**  The map takes the official product, one link above
another, to the official product of the planar annulus, one link outside another. -/
theorem skeinMap_mul (a a' : FramedSkeinAlgebra annulusOrientation (↑v⁻¹ : R) z δ) :
    skeinMap hz hδ (FramedSkeinAlgebra.mul annulusOrientation _ _ _ a a') =
      Annulus.mul 1 v z (skeinMap hz hδ a) (skeinMap hz hδ a') := by
  have h : (LinearMap.llcomp R _ _ _ (skeinMap hz hδ)).comp
      (FramedSkeinAlgebra.mul annulusOrientation _ _ _) =
      (Annulus.mul 1 v z).compl₁₂ (skeinMap hz hδ) (skeinMap hz hδ) := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
    rw [LinearMap.comp_apply, LinearMap.llcomp_apply, FramedSkeinAlgebra.mul_mk,
      FramedSkein.mk_congr _ _ _ _ (mk_stack_eq_mk_halves hb hc), LinearMap.compl₁₂_apply,
      skeinMap_mk, skeinMap_mk, skeinMap_mk, mul_mk]
    exact congrArg (classValue region v z) (bandClass_halves hb hc)
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) a'

/-- **Agreement.**  If elements of the framed skein algebra of the annulus and of the skein of the
crossing and curl relations have the same images, so have their official product and their product
`stackMap`. -/
theorem skeinMap_mul_eq_stackMap {a a' : FramedSkeinAlgebra annulusOrientation (↑v⁻¹ : R) z δ}
    {p p' : CrossingCurlSkein region 1 v z} (h : skeinMap hz hδ a = toClosedSkein region 1 v z p)
    (h' : skeinMap hz hδ a' = toClosedSkein region 1 v z p') :
    skeinMap hz hδ (FramedSkeinAlgebra.mul annulusOrientation _ _ _ a a') =
      toClosedSkein region 1 v z (stackMap 1 v z p p') := by
  rw [skeinMap_mul, toClosedSkein_stackMap, h, h']

end Published3.Links.AnnulusProduct

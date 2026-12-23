import Canon.Lemmas.HigherFusion.Ribbon.FramedFamily
import Canon.Lemmas.HigherFusion.Ribbon.HyperplaneSet
import Canon.Lemmas.HigherFusion.Ribbon.TangleLines
import Canon.Lemmas.Bordism.Higher.Reparametrize
import Canon.Lemmas.Bordism.ExtendedSimplex
import Canon.Lemmas.Bordism.Higher.BoxImage

/-!
# Families of curves read off simplices of embedded curves in boxes

A simplex of the spaces of curves embedded in boxes of `ℝ³` is read along a path in its parameters:
at each parameter and height a point of the simplex and a height in its box are given, and the
first two coordinates are affine on a rectangle that contains the gaps between the outer intervals
there.  Where the height
climbs, with a given speed, the point and the rectangle rest, and where it waits, the speed is
zero and the height keeps inside an interval, so that the moving curves are transverse to it.
The result is a family of curves over the line.  It contains both the cuts of a simplex and the
traces of moving configurations.

## Main definitions

* `HigherFusion.Ribbon.PathChart l`: the paths along which simplices are read.
* `HigherFusion.Ribbon.IsPathChart I D`: their conditions in the boxes of `I`.
* `HigherFusion.Ribbon.chartFamily D M`: the family read along one.

## Main results

* `HigherFusion.Ribbon.IsPathChart.isCurveFamily`, `HigherFusion.Ribbon.IsPathChart.inside`.
* `HigherFusion.Ribbon.IsPathChart.isTangent_iff`: tangent vectors in the coordinates.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- A path along which simplices are read: at a parameter and a height the point of the simplex,
the height in its box, the speed at which it climbs, and a rectangle. -/
structure PathChart (l : ℕ) where
  /-- The height in the box. -/
  level : ℝ × ℝ → ℝ
  /-- The speed of climbing. -/
  speed : ℝ × ℝ → ℝ
  /-- The point of the simplex. -/
  point : ℝ × ℝ → ExtSimplex l
  /-- The lower corner of the rectangle. -/
  left : Fin 2 → ℝ × ℝ → ℝ
  /-- The sides of the rectangle. -/
  width : Fin 2 → ℝ × ℝ → ℝ

/-- The conditions on a path in the boxes of `I`: the rectangle contains the gaps of the box, and
the height
climbs with the speed while the rest rests, or the speed is zero and the height is in an interval
of the point. -/
structure IsPathChart (I : ∀ i, IntSimplex (k i) l) (D : PathChart l) : Prop where
  smooth : ContDiff ℝ ∞ D.level
  smooth_point : ContDiff ℝ ∞ fun p => (D.point p).1
  smooth_left : ∀ j, ContDiff ℝ ∞ (D.left j)
  smooth_width : ∀ j, ContDiff ℝ ∞ (D.width j)
  continuous_speed : Continuous D.speed
  width_pos : ∀ j p, 0 < D.width j p
  contains : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ j : Fin 2,
    D.left j (u, t) ≤ (I j.castSucc).b 0 (D.point (u, t)) ∧
      (I j.castSucc).a (Fin.last _) (D.point (u, t)) ≤ D.left j (u, t) + D.width j (u, t)
  climb_or_wait : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2,
    (0 < D.speed (u, t) ∧ fderiv ℝ D.level (u, t) (0, 1) = D.speed (u, t) ∧
      fderiv ℝ (fun p => (D.point p).1) (u, t) (0, 1) = 0 ∧
      ∀ j, fderiv ℝ (D.left j) (u, t) (0, 1) = 0 ∧ fderiv ℝ (D.width j) (u, t) (0, 1) = 0) ∨
    (D.speed (u, t) = 0 ∧
      ∃ m, D.level (u, t) ∈ Icc ((I 2).a m (D.point (u, t))) ((I 2).b m (D.point (u, t))))
  between : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2,
    D.level (u, t) ∈ Ioo ((I 2).a 0 (D.point (u, t))) ((I 2).b (Fin.last _) (D.point (u, t)))
  waits : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 2, t ∉ Ioo (0 : ℝ) 1 →
    ∃ m, D.level (u, t) ∈ Icc ((I 2).a m (D.point (u, t))) ((I 2).b m (D.point (u, t)))

/-- The parameter and the height of a point. -/
def paramHeight : EuclideanThree × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).prod
    (height.comp (ContinuousLinearMap.fst ℝ EuclideanThree ℝ))

/-- The parameter and the height, spelled out. -/
theorem paramHeight_apply (y : EuclideanThree × ℝ) : paramHeight y = (y.2, y.1 2) :=
  rfl

/-- The coordinates in the boxes of a point in coordinates, affine on the rectangles in the first
two directions. -/
def boxCoord (D : PathChart l) (i : Fin 3) (y : EuclideanThree × ℝ) : ℝ :=
  ![D.left 0 (paramHeight y) + D.width 0 (paramHeight y) * y.1 0,
    D.left 1 (paramHeight y) + D.width 1 (paramHeight y) * ((y.1 1 + 1) / 2),
    D.level (paramHeight y)] i

/-- The factors of the three coordinates along a path. -/
def pathFactor (D : PathChart l) (y : EuclideanThree × ℝ) (i : Fin 3) : ℝ :=
  ![D.width 0 (paramHeight y), D.width 1 (paramHeight y) / 2, D.speed (paramHeight y)] i

/-- The point of the boxes with the given coordinates. -/
def boxTotal (D : PathChart l) (y : EuclideanThree × ℝ) : Total 0 3 l :=
  (0, fun i => boxCoord D i y, D.point (paramHeight y))

/-- A set of points of the boxes read in coordinates, over the heights between `-1` and `2`. -/
def chartFamily (D : PathChart l) (M : Set (Total 0 3 l)) : Set (EuclideanThree × ℝ) :=
  {y | boxTotal D y ∈ M ∧ height y.1 ∈ Ioo (-1 : ℝ) 2}

/-- The derivative of the coordinates of the boxes. -/
def chartVelocity (D : PathChart l) (y e : EuclideanThree × ℝ) : Ambient 0 3 l :=
  (0, fun i => fderiv ℝ (boxCoord D i) y e,
    fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (paramHeight e))

/-- The height is the last coordinate. -/
theorem height_apply (x : EuclideanThree) : height x = x 2 :=
  rfl

/-- A linear map on pairs splits. -/
theorem apply_prod_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × ℝ →L[ℝ] F) (w s : ℝ) : L (w, s) = L (w, 0) + s • L (0, 1) := by
  rw [← map_smul, ← map_add]
  simp

namespace IsPathChart

variable {I : ∀ i, IntSimplex (k i) l} {D : PathChart l} (hg : IsPathChart I D)
include hg

/-- The coordinates are smooth. -/
theorem contDiff_boxCoord (i : Fin 3) : ContDiff ℝ ∞ (boxCoord D i) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun y : EuclideanThree × ℝ => y.1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_fst
  have hl := fun j => (hg.smooth_left j).comp paramHeight.contDiff
  have hw := fun j => (hg.smooth_width j).comp paramHeight.contDiff
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  · exact (hl 0).add ((hw 0).mul (hc 0))
  · exact (hl 1).add ((hw 1).mul (((hc 1).add contDiff_const).div_const 2))
  · exact hg.smooth.comp paramHeight.contDiff

/-- The map to the boxes is continuous. -/
theorem continuous_boxTotal : Continuous (boxTotal D) :=
  continuous_const.prodMk ((continuous_pi fun i => (hg.contDiff_boxCoord i).continuous).prodMk
    ((hg.smooth_point.continuous.comp paramHeight.continuous).subtype_mk _))

/-- The derivative of the first two coordinates along the axes. -/
theorem fderiv_boxCoord (y : EuclideanThree × ℝ) (i : Fin 3) (hi : i ≠ 2) (c₀ c₁ s w : ℝ) :
    fderiv ℝ (boxCoord D i) y (!₂[c₀, c₁, s], w) =
      fderiv ℝ (boxCoord D i) y (!₂[0, 0, s], w) + ![c₀, c₁, 0] i * pathFactor D y i := by
  have hd := ((hg.contDiff_boxCoord i).differentiable (by simp) y).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => y + r • ((!₂[c₀, c₁, 0], 0) : EuclideanThree × ℝ))
      (!₂[c₀, c₁, 0], 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const
      ((!₂[c₀, c₁, 0], 0) : EuclideanThree × ℝ) |>.const_add y
  have h1 := hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hpar : ∀ r : ℝ, paramHeight (y + r • ((!₂[c₀, c₁, 0], 0) : EuclideanThree × ℝ)) =
      paramHeight y := fun r => by
    rw [map_add, map_smul, paramHeight_apply (!₂[c₀, c₁, 0], 0)]
    simp
  have h2 : HasDerivAt (fun r : ℝ => boxCoord D i
      (y + r • ((!₂[c₀, c₁, 0], 0) : EuclideanThree × ℝ)))
      (![c₀, c₁, 0] i * pathFactor D y i) 0 := by
    simp only [boxCoord, hpar]
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    · simpa [pathFactor, mul_comm] using ((((hasDerivAt_id (0 : ℝ)).mul_const c₀).const_add
        (y.1 0)).const_mul (D.width 0 (paramHeight y))).const_add (D.left 0 (paramHeight y))
    · have h := (((((hasDerivAt_id (0 : ℝ)).mul_const c₁).const_add (y.1 1)).add_const
        (1 : ℝ)).div_const 2).const_mul (D.width 1 (paramHeight y)) |>.const_add
        (D.left 1 (paramHeight y))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv ?_
      · simp [mul_comm]
      · simp [pathFactor]
        ring
    · exact absurd rfl hi
  rw [← h1.unique h2, ← map_add]
  simp [← WithLp.toLp_add]

/-- The derivative of the third coordinate. -/
theorem fderiv_boxCoord_two (y e : EuclideanThree × ℝ) :
    fderiv ℝ (boxCoord D 2) y e = fderiv ℝ D.level (paramHeight y) (paramHeight e) := by
  change fderiv ℝ (D.level ∘ paramHeight) y e = _
  rw [fderiv_comp _ (hg.smooth.differentiable (by simp) _) paramHeight.differentiableAt,
    paramHeight.fderiv]
  rfl

/-- The derivative of the parameters has coordinates of sum zero. -/
theorem sum_fderiv_point (p e : ℝ × ℝ) :
    ∑ j, fderiv ℝ (fun p => (D.point p).1) p e j = 0 := by
  have h := ((∑ j, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => ℝ) j :
    (Fin (l + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp p
      (hg.smooth_point.differentiable (by simp) p).hasFDerivAt)
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => ∑ j, (D.point p).1 j) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    simp only [fun p => (D.point p).2]
    exact hasFDerivAt_const _ _
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L e)
    ((h.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp)).unique h0)
  simpa using this

/-- Solving for a vector with given images of the coordinates. -/
theorem exists_chartVelocity {y : EuclideanThree × ℝ} {a : Fin 3 → ℝ} {w s : ℝ}
    (h2 : fderiv ℝ D.level (paramHeight y) (w, s) = a 2) :
    ∃ e : EuclideanThree × ℝ, e.2 = w ∧ height e.1 = s ∧
      chartVelocity D y e =
        (0, a, fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (w, s)) := by
  have h0 : pathFactor D y 0 ≠ 0 := (hg.width_pos 0 _).ne'
  have h1 : pathFactor D y 1 ≠ 0 := (div_pos (hg.width_pos 1 _) two_pos).ne'
  set e : EuclideanThree × ℝ := (!₂[
    (a 0 - fderiv ℝ (boxCoord D 0) y (!₂[0, 0, s], w)) / pathFactor D y 0,
    (a 1 - fderiv ℝ (boxCoord D 1) y (!₂[0, 0, s], w)) / pathFactor D y 1, s], w)
  refine ⟨e, rfl, rfl, Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)⟩
  show fderiv ℝ (boxCoord D i) y e = a i
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  · rw [hg.fderiv_boxCoord _ _ (by decide)]
    simp [div_mul_cancel₀ _ h0]
  · rw [hg.fderiv_boxCoord _ _ (by decide)]
    simp [div_mul_cancel₀ _ h1]
  · rw [hg.fderiv_boxCoord_two]
    exact h2

variable {σ : PBordSimplex 0 1 3 k l}

/-- A tangent vector of the simplex over a motion of the parameters, with the height prescribed
up to a climb. -/
theorem exists_lift (hI : I = σ.I) {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M)
    {c : ℕ} {F : Ambient 0 3 l → Fin c → ℝ}
    (hF : IsLocalEquation (Total.toAmbient '' σ.M) (boxTotal D y).toAmbient F) (α : ℝ)
    {d : Fin (l + 1) → ℝ} (hd : d ∈ simplexDirection l) :
    ∃ (k : Ambient 0 3 l) (s : ℝ), fderiv ℝ F (boxTotal D y).toAmbient k = 0 ∧ k.2.2 = d ∧
      fderiv ℝ D.level (paramHeight y) (0, s) = k.2.1 2 - α ∧
      fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (0, s) = 0 := by
  rcases hg.climb_or_wait y.2 _ hy.2 with ⟨hpos, hH, hq, -⟩ | ⟨-, m, hm⟩
  · obtain ⟨-, c₀, F₀, -, hF₀, -, honto₀⟩ := σ.submersion _ hy.1
    obtain ⟨k, hk, hkw⟩ := honto₀ _ hd
    replace hH : fderiv ℝ D.level (paramHeight y) (0, 1) = D.speed (y.2, height y.1) := hH
    replace hq : fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (0, 1) = 0 := hq
    refine ⟨k, (k.2.1 2 - α) / D.speed (y.2, height y.1), LinearMap.mem_ker.1
      ((hF₀.ker_fderiv_eq hF (mem_image_of_mem _ hy.1)).le (LinearMap.mem_ker.2 hk)), hkw, ?_, ?_⟩
    · rw [apply_prod_split, Prod.mk_zero_zero, map_zero, zero_add, smul_eq_mul, hH,
        div_mul_cancel₀ _ hpos.ne']
    · rw [apply_prod_split, Prod.mk_zero_zero, map_zero, zero_add, hq, smul_zero]
  · subst hI
    obtain ⟨-, c₀, F₀, -, hF₀, -, honto⟩ := σ.cut_submersive 2 m _ hy.1 hm.1 hm.2
    obtain ⟨k, hk, hkw⟩ := honto (fun _ => α, d) ⟨trivial, hd⟩
    refine ⟨k, 0, LinearMap.mem_ker.1 ((hF₀.ker_fderiv_eq hF (mem_image_of_mem _ hy.1)).le
      (LinearMap.mem_ker.2 hk)), congrArg Prod.snd hkw, ?_, by rw [Prod.mk_zero_zero, map_zero]⟩
    rw [Prod.mk_zero_zero, map_zero, show k.2.1 2 = α from
      congrFun (congrArg Prod.fst hkw) ⟨2, le_rfl⟩, sub_self]

/-- An equation of a simplex gives one of the family read in coordinates. -/
theorem exists_equation (hI : I = σ.I) {y : EuclideanThree × ℝ}
    (hy : y ∈ chartFamily D σ.M) :
    ∃ (c : ℕ) (G : EuclideanThree × ℝ → Fin c → ℝ),
      c + 2 = finrank ℝ (EuclideanThree × ℝ) ∧ IsLocalEquation (chartFamily D σ.M) y G ∧
      ∀ (c' : ℕ) (F : Ambient 0 3 l → Fin c' → ℝ),
        IsLocalEquation (Total.toAmbient '' σ.M) (boxTotal D y).toAmbient F →
        ∀ e, fderiv ℝ G y e = 0 ↔
          fderiv ℝ F (boxTotal D y).toAmbient (chartVelocity D y e) = 0 := by
  obtain ⟨-, c, F, hc, hF, hmaps, -⟩ := σ.submersion _ hy.1
  let e0 : Fin (l + 1) → ℝ := Pi.single 0 1
  let Φ : (EuclideanThree × ℝ) × ℝ → Ambient 0 3 l := fun z =>
    (0, fun i => boxCoord D i z.1, (D.point (paramHeight z.1)).1 + z.2 • e0)
  let Φ' : (EuclideanThree × ℝ) × ℝ → Ambient 0 3 l := fun e =>
    chartVelocity D y e.1 + (0, 0, e.2 • e0)
  have hqc : ContDiff ℝ ∞ fun z : EuclideanThree × ℝ => (D.point (paramHeight z)).1 :=
    hg.smooth_point.comp paramHeight.contDiff
  have hΦ : ContDiff ℝ ∞ Φ :=
    contDiff_const.prodMk ((contDiff_pi.2 fun i => (hg.contDiff_boxCoord i).comp
      contDiff_fst).prodMk
      ((hqc.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)))
  have hΦy : Φ (y, 0) = (boxTotal D y).toAmbient := by
    simp [Φ, boxTotal, Total.toAmbient]
  have hdΦ : ∀ e, fderiv ℝ Φ (y, 0) e = Φ' e := by
    intro e
    have h1 : HasFDerivAt (fun z : EuclideanThree × ℝ => fun i => boxCoord D i z)
        (ContinuousLinearMap.pi fun i => fderiv ℝ (boxCoord D i) y) y :=
      hasFDerivAt_pi.2 fun i => ((hg.contDiff_boxCoord i).differentiable (by simp) y).hasFDerivAt
    have h2 := (hg.smooth_point.differentiable (by simp) (paramHeight y)).hasFDerivAt.comp y
      paramHeight.hasFDerivAt
    have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := ((y, 0) : (EuclideanThree × ℝ) × ℝ))
    have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := ((y, 0) : (EuclideanThree × ℝ) × ℝ))
    have h := (hasFDerivAt_const (0 : Fin 0 → ℝ) ((y, 0) : (EuclideanThree × ℝ) × ℝ)).prodMk
      ((h1.comp (y, (0 : ℝ)) hfst).prodMk
        ((h2.comp (y, (0 : ℝ)) hfst).add (hsnd.smul_const e0)))
    rw [(h.congr_of_eventuallyEq (f₁ := Φ) (Eventually.of_forall fun z => rfl)).fderiv]
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
    · simp [Φ', chartVelocity]
    · simp [Φ', chartVelocity]
  -- the image of the derivative and the tangent space span the ambient space
  have htrans : ∀ a, ∃ e k, fderiv ℝ F (boxTotal D y).toAmbient k = 0 ∧ a = Φ' e + k := by
    intro a
    set τ : ℝ := ∑ j, a.2.2 j
    have hd : a.2.2 - τ • e0 ∈ simplexDirection l := by
      rw [mem_simplexDirection]
      simp [Finset.sum_sub_distrib, e0, Pi.single_apply, τ]
    obtain ⟨k, s, hk, hks, hs, hs'⟩ := hg.exists_lift hI hy hF (a.2.1 2) hd
    obtain ⟨e, -, -, hev⟩ := hg.exists_chartVelocity (y := y) (a := a.2.1 - k.2.1) (w := 0)
      (s := -s) (by rw [show ((0 : ℝ), -s) = -(0, s) by simp, map_neg, hs, neg_sub]; rfl)
    replace hs' : fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (0, -s) = 0 := by
      rw [show ((0 : ℝ), -s) = -(0, s) by simp, map_neg, hs', neg_zero]
    refine ⟨(e, τ), k, hk, Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)⟩
    · simp [Φ', hev]
    · simp [Φ', hev, hs', hks]
  -- the preimage in the five coordinates lies in a hyperplane
  have hdF : ∀ e, fderiv ℝ (F ∘ Φ) (y, 0) e =
      fderiv ℝ F (boxTotal D y).toAmbient (fderiv ℝ Φ (y, 0) e) := fun e => by
    rw [fderiv_comp _ (hF.1.differentiable (by simp) _) (hΦ.differentiable (by simp) _), hΦy]
    rfl
  have hG : IsLocalEquation (Φ ⁻¹' (Total.toAmbient '' σ.M)) (y, 0) (F ∘ Φ) := by
    obtain ⟨hFs, hFsurj, U, hU, hxU, hMU⟩ := hF
    refine ⟨hFs.comp hΦ, fun w => ?_, Φ ⁻¹' U, hU.preimage hΦ.continuous,
      (show Φ (y, 0) ∈ U from hΦy ▸ hxU), ?_⟩
    · obtain ⟨a, rfl⟩ := hFsurj w
      obtain ⟨e, k, hk, rfl⟩ := htrans a
      exact ⟨e, by rw [map_add _ (Φ' e) k, hk, add_zero, hdF, hdΦ]⟩
    · rw [← preimage_inter, hMU, preimage_inter]
      rfl
  have hzero : ∀ z ∈ Φ ⁻¹' (Total.toAmbient '' σ.M), z.2 = 0 := by
    rintro z ⟨x, -, hxz⟩
    have h := x.2.2.2
    rw [show (x.2.2 : Fin (l + 1) → ℝ) = (Φ z).2.2 from
      congrArg (fun a : Ambient 0 3 l => a.2.2) hxz] at h
    simpa [Φ, e0, Finset.sum_add_distrib, Pi.single_apply, (D.point (paramHeight z.1)).2] using h
  obtain ⟨c', G, hc', hG', hker⟩ := exists_isLocalEquation_hyperplane hG
    (show Φ (y, 0) ∈ Total.toAmbient '' σ.M from hΦy ▸ mem_image_of_mem _ hy.1) hzero
    fun e he => by
      have h := hmaps _ ((hdF e).symm.trans he)
      rw [hdΦ, mem_simplexDirection] at h
      simpa [Φ', chartVelocity, simplexProj, e0, Finset.sum_add_distrib, Pi.single_apply,
        hg.sum_fderiv_point] using h
  have hV : IsOpen ((fun z : EuclideanThree × ℝ => height z.1) ⁻¹' Ioo (-1) 2) :=
    isOpen_Ioo.preimage (height.continuous.comp continuous_fst)
  refine ⟨c', G, ?_, hG'.congr_inter hV hy.2 (Set.ext fun z => ?_), fun c'' F' hF' e => ?_⟩
  · simp [finrank_prod, finrank_euclideanSpace] at hc ⊢
    omega
  · have hz : Φ (z, 0) = (boxTotal D z).toAmbient := by
      simp [Φ, boxTotal, Total.toAmbient]
    refine ⟨fun h => ⟨⟨?_, h.2⟩, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · have h1 : Φ (z, 0) ∈ Total.toAmbient '' σ.M := h.1
      rwa [hz, Total.toAmbient_injective.mem_set_image] at h1
    · show Φ (z, 0) ∈ Total.toAmbient '' σ.M
      exact hz ▸ mem_image_of_mem _ h.1.1
  · rw [hker, hdF, hdΦ]
    have h := hF.ker_fderiv_eq hF' (mem_image_of_mem _ hy.1)
    rw [show Φ' (e, 0) = chartVelocity D y e by simp [Φ']]
    exact Iff.of_eq (congrArg (chartVelocity D y e ∈ ·) h)

/-- A vector is tangent to the family read in coordinates as its image is tangent to the
simplex. -/
theorem isTangent_iff (hI : I = σ.I) {y : EuclideanThree × ℝ}
    (hy : y ∈ chartFamily D σ.M) (e : EuclideanThree × ℝ) :
    IsTangent (chartFamily D σ.M) y e ↔
      IsTangent (Total.toAmbient '' σ.M) (boxTotal D y).toAmbient (chartVelocity D y e) := by
  obtain ⟨c, G, -, hG, hker⟩ := hg.exists_equation hI hy
  refine ⟨fun h c' F hF => (hker c' F hF e).1 (h c G hG), fun h c' F hF => ?_⟩
  obtain ⟨-, c₀, F₀, -, hF₀, -⟩ := σ.submersion _ hy.1
  exact LinearMap.mem_ker.1 ((hG.ker_fderiv_eq hF hy).le
    (LinearMap.mem_ker.2 ((hker c₀ F₀ hF₀ e).2 (h c₀ F₀ hF₀))))

/-- The horizontal coordinates of a point of a simplex are inside the box. -/
theorem inside (hI : I = σ.I) {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M) :
    (toBox y.1).1 ∈ Ioo (0 : ℝ) 1 ∧ (toBox y.1).2.1 ∈ Ioo (-1 : ℝ) 1 := by
  subst hI
  have c0 : D.left 0 (paramHeight y) ≤ (σ.I 0).b 0 (D.point (paramHeight y)) ∧
      (σ.I 0).a (Fin.last _) (D.point (paramHeight y)) ≤
        D.left 0 (paramHeight y) + D.width 0 (paramHeight y) := hg.contains y.2 _ hy.2 0
  have c1 : D.left 1 (paramHeight y) ≤ (σ.I 1).b 0 (D.point (paramHeight y)) ∧
      (σ.I 1).a (Fin.last _) (D.point (paramHeight y)) ≤
        D.left 1 (paramHeight y) + D.width 1 (paramHeight y) := hg.contains y.2 _ hy.2 1
  have key : ∀ i : Fin 3, i ≠ 2 → (σ.I i).b 0 (boxTotal D y).2.2 < (boxTotal D y).2.1 i ∧
      (boxTotal D y).2.1 i < (σ.I i).a (Fin.last _) (boxTotal D y).2.2 := fun i hi =>
    ⟨lt_of_not_ge fun h => not_mem_slab_of_ne_two σ hi hy.1 0
        ⟨(σ.subset_box _ hy.1 i).1.le, h⟩,
      lt_of_not_ge fun h => not_mem_slab_of_ne_two σ hi hy.1 (Fin.last _)
        ⟨h, (σ.subset_box _ hy.1 i).2.le⟩⟩
  have h0 := key 0 (by decide)
  have h1 := key 1 (by decide)
  simp only [boxTotal, boxCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have w0 := hg.width_pos 0 (paramHeight y)
  have w1 := hg.width_pos 1 (paramHeight y)
  show y.1 0 ∈ Ioo (0 : ℝ) 1 ∧ y.1 1 ∈ Ioo (-1 : ℝ) 1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h0.1, h0.2, h1.1, h1.2, c0.1, c0.2, c1.1, c1.2]

/-- A simplex read in coordinates is a family of curves between the heights `0` and `1`. -/
theorem isCurveFamily (hI : I = σ.I) :
    IsCurveFamily (chartFamily D σ.M) height 0 1 (-1) 2 where
  lt_left := by norm_num
  lt := zero_lt_one
  lt_right := by norm_num
  mem_range _ hy := hy.2
  submersion y hy := by
    obtain ⟨c, G, hc, hG, hker⟩ := hg.exists_equation hI hy
    obtain ⟨-, c₀, F₀, -, hF₀, -⟩ := σ.submersion _ hy.1
    refine ⟨hy, c, G, hc, hG, fun _ _ => trivial, fun w _ => ?_⟩
    set v := fderiv ℝ D.level (paramHeight y) (w, 0)
    set L := fderiv ℝ (fun p => (D.point p).1) (paramHeight y)
    have hd : L (w, 0) ∈ simplexDirection l :=
      (mem_simplexDirection _).2 (hg.sum_fderiv_point _ _)
    obtain ⟨k, s, hk, hks, hs, hs'⟩ := hg.exists_lift hI hy hF₀ v hd
    obtain ⟨e, he, -, hev⟩ := hg.exists_chartVelocity (y := y) (a := k.2.1) (w := w) (s := s)
      (by rw [show (w, s) = ((w, 0) : ℝ × ℝ) + (0, s) by simp, map_add, hs]
          exact add_sub_cancel _ _)
    replace hs' : L (w, s) = L (w, 0) := by
      rw [show (w, s) = ((w, 0) : ℝ × ℝ) + (0, s) by simp, map_add, hs', add_zero]
    refine ⟨e, (hker c₀ F₀ hF₀ e).2 ?_, he⟩
    rw [hev, show fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (w, s) = k.2.2 from
      hs'.trans hks.symm]
    convert hk using 2
    exact Prod.ext (Subsingleton.elim _ _) rfl
  proper c' d' p r hc' hd' := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset fun z hz => ?_) ?_
    · have hS : IsClosed ((height ⁻¹' Icc c' d') ×ˢ Icc p r) :=
        (isClosed_Icc.preimage height.continuous).prod isClosed_Icc
      have hz' : z ∈ (height ⁻¹' Icc c' d') ×ˢ Icc p r :=
        hS.closure_subset (closure_mono inter_subset_right hz)
      have hc := hg.continuous_boxTotal
      have hh : height z.1 ∈ Ioo (-1 : ℝ) 2 :=
        ⟨hc'.trans_le hz'.1.1, hz'.1.2.trans_lt hd'⟩
      refine ⟨⟨σ.isClosed _ ?_ fun i => ?_, hh⟩, hz'⟩
      · exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hw.1.1)
          (image_closure_subset_closure_image hc (mem_image_of_mem _ hz))
      subst hI
      by_cases hi : i = 2
      · subst hi
        exact hg.between z.2 _ hh
      -- in the first two directions the points keep away from the intervals
      have hIa := IntSimplex.continuous_b (σ.I i) 0
      have hIb := IntSimplex.continuous_a (σ.I i) (Fin.last _)
      have hmem : (boxTotal D z).2 ∈
          {x | (σ.I i).b 0 x.2 ≤ x.1 i ∧ x.1 i ≤ (σ.I i).a (Fin.last _) x.2} := by
        refine IsClosed.closure_subset_iff ((isClosed_le (hIa.comp continuous_snd)
          ((continuous_apply i).comp continuous_fst)).inter (isClosed_le
          ((continuous_apply i).comp continuous_fst) (hIb.comp continuous_snd))) |>.2 ?_
          (image_closure_subset_closure_image (continuous_snd.comp hc) (mem_image_of_mem _ hz))
        rintro _ ⟨w, ⟨hw, -⟩, rfl⟩
        have hb := σ.subset_box _ hw.1 i
        refine ⟨?_, ?_⟩
        · by_contra hlt
          exact not_mem_slab_of_ne_two σ hi hw.1 0 ⟨hb.1.le, (not_le.1 hlt).le⟩
        · by_contra hlt
          exact not_mem_slab_of_ne_two σ hi hw.1 (Fin.last _) ⟨(not_le.1 hlt).le, hb.2.le⟩
      exact ⟨((σ.I i).lt 0 _).trans_le hmem.1, hmem.2.trans_lt ((σ.I i).lt _ _)⟩
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanThree × ℝ))
        (r := 3 + |c'| + |d'| + |p| + |r|)).subset ?_
      rintro z ⟨hz, hh, hu⟩
      obtain ⟨h0, h1⟩ := hg.inside hI hz
      change z.1 0 ∈ _ at h0
      change z.1 1 ∈ _ at h1
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      refine ⟨?_, by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;>
          linarith [hu.1, hu.2, neg_abs_le p, le_abs_self r, abs_nonneg c', abs_nonneg d',
            abs_nonneg p, abs_nonneg r]⟩
      have hb : |z.1 2| ≤ |c'| + |d'| := by
        rw [abs_le]
        constructor <;>
          linarith [height_apply z.1 ▸ hh.1, height_apply z.1 ▸ hh.2, neg_abs_le c',
            le_abs_self d', abs_nonneg c', abs_nonneg d']
      have e0 : |z.1 0| ≤ 1 := abs_le.2 ⟨by linarith [h0.1], h0.2.le⟩
      have e1 : |z.1 1| ≤ 1 := abs_le.2 ⟨h1.1.le, h1.2.le⟩
      refine (EuclideanSpace.norm_eq z.1).trans_le ((Real.sqrt_le_left (by positivity)).2 ?_)
      simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [abs_nonneg (z.1 0), abs_nonneg (z.1 1), abs_nonneg (z.1 2), abs_nonneg c',
        abs_nonneg d', abs_nonneg p, abs_nonneg r]
  regular y hy hab := by
    obtain ⟨c, G, hc, hG, hker⟩ := hg.exists_equation hI hy
    obtain ⟨m, hm⟩ := hg.waits y.2 _ hy.2 hab
    subst hI
    obtain ⟨-, c₀, F₀, -, hF₀, -, honto⟩ := σ.cut_submersive 2 m _ hy.1 hm.1 hm.2
    refine ⟨hy, c, G, hc, hG, fun _ _ => trivial, fun w _ => ?_⟩
    obtain ⟨k, hk, hkw⟩ := honto (fun _ => fderiv ℝ D.level (paramHeight y) (w.2, w.1),
      fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (w.2, w.1))
      ⟨trivial, (mem_simplexDirection _).2 (hg.sum_fderiv_point _ _)⟩
    obtain ⟨e, he, he', hev⟩ := hg.exists_chartVelocity (y := y) (a := k.2.1) (w := w.2) (s := w.1)
      (congrFun (congrArg Prod.fst hkw) ⟨2, le_rfl⟩).symm
    refine ⟨e, (hker c₀ F₀ hF₀ e).2 ?_, Prod.ext he' he⟩
    rw [hev]
    convert hk using 2
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (congrArg Prod.snd hkw).symm)

end IsPathChart

end HigherFusion.Ribbon

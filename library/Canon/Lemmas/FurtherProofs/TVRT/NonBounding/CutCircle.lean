/-
The unit circle of the plane as a framed bordism.
-/
import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Torus.ModelTuple
import Canon.Lemmas.FurtherProofs.TVRT.NonBounding.RoundModels

/-!
# The unit circle as a framed bordism

The unit circle of the plane with its anticlockwise framing, cut in the second coordinate below and
above the circle, is a framed bordism from the empty set to itself.

## Main definitions

* `FurtherProofs.TVRT.cutCircle`: the bordism.

## Main results

* `FurtherProofs.TVRT.mem_cutCircle_iff`: its points, tangent vectors and speeds.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherBord HigherBord.Torus
open scoped ContDiff

noncomputable section

namespace FurtherProofs.TVRT

/-- The map of the unit circle to the plane, with the first coordinate reflected. -/
def planeMap (z : RoundSpace (Fin 0 → ℝ) × ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => -z.1.1 0 0, fun _ => z.1.1 0 1)

/-- The map of the circle to the plane is smooth. -/
theorem contDiff_planeMap : ContDiff ℝ ∞ planeMap := by
  unfold planeMap
  fun_prop

/-- The map of the circle to the plane is linear. -/
theorem fderiv_planeMap (v u : RoundSpace (Fin 0 → ℝ)) (p : ℝ) :
    fderiv ℝ (fun w => planeMap (w, p)) v u = (fun _ => -u.1 0 0, fun _ => u.1 0 1) := by
  have hd : ContDiff ℝ ∞ fun w => planeMap (w, p) :=
    contDiff_planeMap.comp (contDiff_id.prodMk contDiff_const)
  refine fderiv_apply_eq_of_hasDerivAt_line (hd.differentiable (by simp) v) ?_
  have ha : ∀ j, HasDerivAt (fun s : ℝ => v.1 0 j + s * u.1 0 j) (u.1 0 j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.1 0 j)).const_add (v.1 0 j)
  exact HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => (ha 0).fun_neg) (hasDerivAt_pi.2 fun _ => ha 1)

/-- The map of the circle to the plane is injective. -/
theorem injective_planeMap (p : ℝ) : Injective fun w => planeMap (w, p) := by
  intro v w h
  refine Prod.ext (funext fun i => funext fun j => ?_) (Subsingleton.elim _ _)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases j
  · exact neg_injective (congrFun (congrArg Prod.fst h) 0)
  · exact congrFun (congrArg Prod.snd h) 0

/-- The speed as a vector of the line. -/
def lineFrame (_ : RoundSpace (Fin 0 → ℝ)) : (ℝ × (Fin 0 → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun w := WithLp.toLp 2 fun _ => w.1
  map_add' u w := rfl
  map_smul' c u := rfl
  invFun e := (e 0, 0)
  left_inv w := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv e := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The unit circle with its anticlockwise framing as a model. -/
def circleModel : Model (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1 1 (RoundSpace (Fin 0 → ℝ)) :=
  roundModel (by simp) planeMap contDiff_planeMap
    (fun v _ p _ => (injective_iff_map_eq_zero _).2 fun u hu => by
      rw [fderiv_planeMap] at hu
      exact injective_planeMap 0 (hu.trans (by simp [planeMap]; rfl)))
    (fun p _ => (injective_planeMap p).injOn) lineFrame
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_fst.comp continuous_snd))

/-- The intervals `[-3, -2]` and `[2, 3]`. -/
def cutIntervals (_ : Fin 1) : IntSimplex 1 0 :=
  IntSimplex.constPair 0 (-3) (-2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The circle avoids the two intervals. -/
theorem fits_circleModel : circleModel.Fits cutIntervals fun _ => 0 := by
  have hb : ∀ v ∈ roundSet (Fin 0 → ℝ), |v.1 0 1| ≤ 1 := fun v hv =>
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [mem_roundSet.1 hv, sq_nonneg (v.1 0 0)])
  refine ⟨⟨sphereProd (fun _ : Fin 1 => 1) ×ˢ univ, subset_rfl,
    (isCompact_sphereProd _).prod isCompact_univ, fun v hv _ _ => hv⟩,
    fun i j v hv s _ h1 h2 => ?_⟩
  obtain ⟨k1, k2⟩ := abs_le.1 (hb v hv)
  exfalso
  fin_cases j
  · exact absurd (show v.1 0 1 ≤ -2 from h2) (by linarith)
  · exact absurd (show 2 ≤ v.1 0 1 from h1) (by linarith)

/-- **The unit circle with its anticlockwise framing**, between the intervals `[-3, -2]` and
`[2, 3]`. -/
def cutCircle : (((PBordFrGamma 1 1).obj (1 : ℕ)).obj (op fun _ : Fin 1 => ⦋1⦌)) _⦋0⦌ :=
  circleModel.single cutIntervals (fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
    fits_circleModel

/-- The points of the circle and their tangent vectors with their anticlockwise speeds. -/
theorem mem_cutCircle_iff (z : GraphInf (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) :
    z ∈ cutCircle.1.2 0 ↔ ∃ x t x' t' : ℝ, x ^ 2 + t ^ 2 = 1 ∧ x * x' + t * t' = 0 ∧
      z = (((extendZero 1 fun _ => x, fun _ => t, ExtSimplex.vertex 0),
        (extendZero 1 fun _ => x', fun _ => t')),
          ⟨PUnit.unit, WithLp.toLp 2 fun _ => x * t' - t * x'⟩) := by
  have key : ∀ v u : RoundSpace (Fin 0 → ℝ),
      fderiv ℝ (fun w => circleModel.map (w, 0)) v u = (fun _ => -u.1 0 0, fun _ => u.1 0 1) :=
    fun v u => fderiv_planeMap v u 0
  constructor
  · rintro ⟨v, s, u, -, rfl⟩
    refine ⟨-(v : RoundSpace (Fin 0 → ℝ)).1 0 0, (v : RoundSpace (Fin 0 → ℝ)).1 0 1,
      -(u : RoundSpace (Fin 0 → ℝ)).1 0 0, (u : RoundSpace (Fin 0 → ℝ)).1 0 1, ?_, ?_, ?_⟩
    · have := mem_roundSet.1 v.2
      linear_combination this
    · have := (mem_tangentSpace_roundSet v.2).1 u.2
      linear_combination this
    · rw [key, ExtSimplex.eq_vertex_zero s]
      refine Prod.ext rfl (congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 fun _ => w⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ?_)
      show (v : RoundSpace (Fin 0 → ℝ)).1 0 1 * (u : RoundSpace (Fin 0 → ℝ)).1 0 0 -
        (v : RoundSpace (Fin 0 → ℝ)).1 0 0 * (u : RoundSpace (Fin 0 → ℝ)).1 0 1 = _
      ring
  · rintro ⟨x, t, x', t', h, h', rfl⟩
    refine ⟨⟨(fun _ => ![-x, t], 0), mem_roundSet.2 (by simpa using h)⟩, ExtSimplex.vertex 0,
      ⟨(fun _ => ![-x', t'], 0), (mem_tangentSpace_roundSet (mem_roundSet.2
        (by simpa using h))).2 (by simpa using h')⟩, fun i => ?_, ?_⟩
    · exact ⟨show -3 < t by nlinarith [sq_nonneg x], show t < 3 by nlinarith [sq_nonneg x]⟩
    · rw [key]
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · exact congrArg (fun w => extendZero 1 fun _ : Fin 1 => w) (neg_neg x).symm
      · exact congrArg (fun w => extendZero 1 fun _ : Fin 1 => w) (neg_neg x').symm
      · refine congrArg (fun w => (⟨PUnit.unit, WithLp.toLp 2 fun _ => w⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ?_
        show x * t' - t * x' = t * -x' - -x * t'
        ring

end FurtherProofs.TVRT

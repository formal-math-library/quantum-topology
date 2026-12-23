/-
A composite of two cylinders that meet the middle sphere at an angle.
-/
import Canon.Lemmas.FoamCategories.Ball.AnnuliSigns
import Canon.Lemmas.FoamCategories.Ball.BareShell
import Canon.Lemmas.FoamCategories.Ball.CollarMap
import Canon.Lemmas.FoamCategories.Ball.RadialCylinder
import Canon.Lemmas.FoamCategories.Ball.TurnedShell
import Canon.Lemmas.FoamCategories.Ball.Unframed
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A straightened composite

The radial cylinder, turned by an angle that grows linearly away from the outer sphere, meets that
sphere in the link at a slant.  Followed by the radial cylinder it has the long radial cylinder,
over the radii from a quarter to one, as a composite, once the turn has been undone.  Without
straightening the union of the two surfaces has a corner along the link in the middle sphere, so
it is no surface.

## Main definitions and results

* `FoamCat.UnitBall.shrink`: the radial diffeomorphism with `u ↦ u / (5 - 4 u)` on squared radii.
* `FoamCat.BallCobordism.longRadial K`, `FoamCat.BallCobordism.slanted K`: the two cylinders.
* `FoamCat.BallCobordism.isComposite_longRadial`: the composite.
* `FoamCat.BallCobordism.not_exists_bareUnion`: the bare union is the surface of no cobordism.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

namespace UnitBall

open BareShell

/-- The factor of the shrinking. -/
def shrinkFactor (u : ℝ) : ℝ := (Real.sqrt (5 - 4 * u))⁻¹

/-- The factor of the stretching. -/
def stretchFactor (u : ℝ) : ℝ := Real.sqrt 5 * (Real.sqrt (1 + 4 * u))⁻¹

/-- The scaling of the space by a function of the squared radius. -/
def radialScale (k : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  k (‖x‖ ^ 2) • x

/-- The shrinking keeps the ball. -/
theorem norm_radialScale_shrink {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    ‖radialScale shrinkFactor x‖ ^ 2 = ‖x‖ ^ 2 / (5 - 4 * ‖x‖ ^ 2) ∧
      ‖radialScale shrinkFactor x‖ ≤ 1 := by
  have hu : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  have hd : 0 < 5 - 4 * ‖x‖ ^ 2 := by linarith
  have e : ‖radialScale shrinkFactor x‖ ^ 2 = ‖x‖ ^ 2 / (5 - 4 * ‖x‖ ^ 2) := by
    rw [radialScale, shrinkFactor, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hd.le]
    field_simp
  refine ⟨e, (sq_le_one_iff₀ (norm_nonneg _)).1 ?_⟩
  rw [e, div_le_one hd]
  linarith

/-- The stretching keeps the ball. -/
theorem norm_radialScale_stretch {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    ‖radialScale stretchFactor x‖ ^ 2 = 5 * ‖x‖ ^ 2 / (1 + 4 * ‖x‖ ^ 2) ∧
      ‖radialScale stretchFactor x‖ ≤ 1 := by
  have hu : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  have hd : 0 < 1 + 4 * ‖x‖ ^ 2 := by positivity
  have e : ‖radialScale stretchFactor x‖ ^ 2 = 5 * ‖x‖ ^ 2 / (1 + 4 * ‖x‖ ^ 2) := by
    rw [radialScale, stretchFactor, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt hd.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    field_simp
  refine ⟨e, (sq_le_one_iff₀ (norm_nonneg _)).1 ?_⟩
  rw [e, div_le_one hd]
  linarith

/-- The shrinking is smooth on the closed ball. -/
theorem contDiffAt_shrink {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1) :
    ContDiffAt ℝ ∞ (radialScale shrinkFactor) x := by
  have hd : 0 < 5 - 4 * ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => 5 - 4 * ‖y‖ ^ 2) x :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))).contDiffAt
  exact ((h.sqrt hd.ne').inv (Real.sqrt_pos.2 hd).ne').smul contDiffAt_id

/-- The stretching is smooth. -/
theorem contDiff_stretch : ContDiff ℝ ∞ (radialScale stretchFactor) := by
  have hd : ∀ y : EuclideanSpace ℝ (Fin 4), 0 < 1 + 4 * ‖y‖ ^ 2 := fun y => by positivity
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => 1 + 4 * ‖y‖ ^ 2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact (contDiff_const.mul ((h.sqrt fun y => (hd y).ne').inv fun y =>
    (Real.sqrt_pos.2 (hd y)).ne')).smul contDiff_id

/-- A map of the space that keeps the closed ball and is smooth there is smooth on the ball. -/
theorem contMDiff_retract_comp {G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hG : ∀ x, ‖x‖ ≤ 1 → ContDiffAt ℝ ∞ G x) (h : ∀ x, ‖x‖ ≤ 1 → ‖G x‖ ≤ 1) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ fun x : Pt => retract (G (val x)) :=
  contMDiffOn_retract.comp_contMDiff
    (fun x => (hG _ (norm_val_le x)).contMDiffAt.comp x (contMDiff_val x))
    fun x => mem_closedBall_zero_iff.2 (h _ (norm_val_le x))

/-- The radial diffeomorphism of the ball that halves the sphere of half the radius and fixes the
unit sphere. -/
def shrink : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt where
  toFun x := retract (radialScale shrinkFactor (val x))
  invFun x := retract (radialScale stretchFactor (val x))
  left_inv x := by
    refine val_injective ?_
    have h := norm_radialScale_shrink (norm_val_le x)
    show (retract _ : EuclideanSpace ℝ (Fin 4)) = _
    rw [show val (retract (radialScale shrinkFactor (val x))) =
      radialScale shrinkFactor (val x) from coe_retract h.2,
      coe_retract (norm_radialScale_stretch h.2).2, radialScale, h.1]
    have hd : 0 < 5 - 4 * ‖val x‖ ^ 2 := by nlinarith [norm_nonneg (val x), norm_val_le x]
    rw [stretchFactor, show 1 + 4 * (‖val x‖ ^ 2 / (5 - 4 * ‖val x‖ ^ 2)) =
      5 / (5 - 4 * ‖val x‖ ^ 2) by field_simp; ring, Real.sqrt_div (by norm_num),
      radialScale, shrinkFactor, smul_smul]
    convert one_smul ℝ (val x) using 2
    have := Real.sqrt_pos.2 hd
    field_simp
  right_inv x := by
    refine val_injective ?_
    have h := norm_radialScale_stretch (norm_val_le x)
    show (retract _ : EuclideanSpace ℝ (Fin 4)) = _
    rw [show val (retract (radialScale stretchFactor (val x))) =
      radialScale stretchFactor (val x) from coe_retract h.2,
      coe_retract (norm_radialScale_shrink h.2).2, radialScale, h.1]
    have hd : 0 < 1 + 4 * ‖val x‖ ^ 2 := by positivity
    rw [shrinkFactor, show 5 - 4 * (5 * ‖val x‖ ^ 2 / (1 + 4 * ‖val x‖ ^ 2)) =
      5 / (1 + 4 * ‖val x‖ ^ 2) by field_simp; ring, Real.sqrt_div (by norm_num),
      radialScale, stretchFactor, smul_smul]
    convert one_smul ℝ (val x) using 2
    have := Real.sqrt_pos.2 hd
    field_simp
  contMDiff_toFun :=
    contMDiff_retract_comp (fun _ => contDiffAt_shrink) fun _ h => (norm_radialScale_shrink h).2
  contMDiff_invFun := contMDiff_retract_comp (fun _ _ => contDiff_stretch.contDiffAt)
    fun _ h => (norm_radialScale_stretch h).2

/-- Its value. -/
theorem coe_shrink (x : Pt) : val (shrink x) = radialScale shrinkFactor (val x) :=
  coe_retract (norm_radialScale_shrink (norm_val_le x)).2

/-- It is an immersion. -/
theorem injective_mfderiv_shrink (x : Pt) : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) shrink x) :=
  (shrink.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- It fixes the sphere. -/
theorem shrink_eq_self {x : Pt} (h : ‖val x‖ = 1) : shrink x = x :=
  val_injective (by
    rw [coe_shrink, radialScale, h, shrinkFactor,
      show (5 - 4 * 1 ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one, inv_one, one_smul])

/-- On the sphere of half the radius it is halving. -/
theorem shrink_eq_half {x : Pt} (h : ‖val x‖ = 1 / 2) : shrink x = half x :=
  val_injective (by
    rw [coe_shrink, radialScale, h, shrinkFactor, show (5 - 4 * (1 / 2) ^ 2 : ℝ) = 2 ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num), show val (half x) = _ from coe_half x, one_div])

/-- It carries the ball of half the radius onto that of a quarter. -/
theorem image_shrink_half_interior :
    shrink '' (half '' (𝓡∂ 4).interior Pt) = quarter '' (𝓡∂ 4).interior Pt := by
  rw [image_half_interior, image_quarter_interior]
  ext y
  have key : ∀ x : Pt, ‖val x‖ < 1 / 2 ↔ ‖val (shrink x)‖ < 1 / 4 := fun x => by
    rw [coe_shrink, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      two_ne_zero, (norm_radialScale_shrink (norm_val_le x)).1,
      ← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) two_ne_zero,
      div_lt_iff₀ (by nlinarith [norm_nonneg (val x), norm_val_le x])]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).1 hx
  · intro hy
    exact ⟨shrink.symm y, (key _).2 (by rw [shrink.apply_symm_apply]; exact hy),
      shrink.apply_symm_apply y⟩

/-- It carries the sphere of half the radius onto that of a quarter. -/
theorem image_shrink_half_boundary :
    shrink '' (half '' (𝓡∂ 4).boundary Pt) = quarter '' (𝓡∂ 4).boundary Pt := by
  rw [quarter, image_comp]
  refine image_congr fun x hx => shrink_eq_half ?_
  exact image_half_boundary.le hx

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The points over the link at the radii in `I`. -/
def radialPoints (I : Set ℝ) : Set Pt :=
  {y : Pt | ∃ i t, ∃ ρ ∈ I, val y = ρ • sphereCurve K i t}

/-- The positive bases of the planes over the link at the radii in `I`: outwards, then along the
link. -/
def radialFrames (I : Set ℝ) : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) :=
  {p | ∃ (i : Fin n) (t ρ : ℝ) (y : Pt) (u v : TangentSpace (𝓡∂ 4) y) (a₀ a₁ b₀ b₁ : ℝ),
    ρ ∈ I ∧ val y = ρ • sphereCurve K i t ∧
    dVal y u = a₀ • sphereCurve K i t + a₁ • deriv (sphereCurve K i) t ∧
    dVal y v = b₀ • sphereCurve K i t + b₁ • deriv (sphereCurve K i) t ∧
    0 < a₀ * b₁ - a₁ * b₀ ∧ p = (⟨y, u⟩, ⟨y, v⟩)}

/-- The points over two sets of radii. -/
theorem radialPoints_union (I J : Set ℝ) :
    radialPoints K (I ∪ J) = radialPoints K I ∪ radialPoints K J := by
  ext y
  simp only [radialPoints, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨i, t, ρ, h | h, e⟩
    exacts [Or.inl ⟨i, t, ρ, h, e⟩, Or.inr ⟨i, t, ρ, h, e⟩]
  · rintro (⟨i, t, ρ, h, e⟩ | ⟨i, t, ρ, h, e⟩)
    exacts [⟨i, t, ρ, Or.inl h, e⟩, ⟨i, t, ρ, Or.inr h, e⟩]

/-- The bases over two sets of radii. -/
theorem radialFrames_union (I J : Set ℝ) :
    radialFrames K (I ∪ J) = radialFrames K I ∪ radialFrames K J := by
  ext p
  constructor
  · rintro ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, h | h, e⟩
    exacts [Or.inl ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, h, e⟩,
      Or.inr ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, h, e⟩]
  · rintro (⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, h, e⟩ | ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, h, e⟩)
    exacts [⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, Or.inl h, e⟩,
      ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, Or.inr h, e⟩]

/-- The positive bases of the annuli are those over the radii from one half to one. -/
theorem annuliFrames_eq : annuliFrames K = radialFrames K (Icc (1 / 2) 1) := by
  ext p
  constructor
  · intro hp
    have hsw := swap_notMem_annuliFrames K p hp
    obtain ⟨q, b, -, rfl⟩ := hp
    set i := Sheets.index q
    set t := Complex.arg (RoundAnnulus.plane q)
    have hform : ∀ x : TangentSpace (𝓡∂ 2) q, ∃ A B : ℝ,
        dVal (annuliMap K q) (mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q x) =
          A • sphereCurve K i t + B • deriv (sphereCurve K i) t := fun x =>
      ⟨_, _, (dVal_annuliMap K q x).trans (mfderiv_annuliVal K q x)⟩
    obtain ⟨a₀, a₁, hu⟩ := hform (b 0)
    obtain ⟨b₀, b₁, hv⟩ := hform (b 1)
    have hρ := RoundAnnulus.norm_plane_mem q
    have hy : val (annuliMap K q) = ‖RoundAnnulus.plane q‖ • sphereCurve K i t := coe_annuliMap K q
    refine ⟨i, t, _, _, _, _, a₀, a₁, b₀, b₁, hρ, hy, hu, hv, ?_, rfl⟩
    rcases lt_trichotomy (a₀ * b₁ - a₁ * b₀) 0 with h | h | h
    · exact absurd (mem_annuliFrames K hρ hy hv hu (by linarith)) hsw
    · exfalso
      have zero : ∀ α β : ℝ, α * a₀ + β * b₀ = 0 → α * a₁ + β * b₁ = 0 → α = 0 ∧ β = 0 := by
        intro α β h0 h1
        have hz : mfderiv (𝓡∂ 2) (𝓡∂ 4) (annuliMap K) q (α • b 0 + β • b 1) = 0 := by
          refine (bijective_mfderiv_val _).1 (show dVal _ _ = dVal _ 0 from ?_)
          rw [map_add, map_smul, map_smul]
          erw [map_add, map_smul, map_smul, hu, hv]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_add_add_comm,
            ← add_smul, ← add_smul, h0, h1, zero_smul, zero_smul, add_zero]
          exact (map_zero _).symm
        have hb := injective_mfderiv_annuliMap K q (hz.trans (map_zero _).symm)
        exact ⟨by simpa [Basis.repr_self] using congrArg (fun x => b.repr x 0) hb,
          by simpa [Basis.repr_self] using congrArg (fun x => b.repr x 1) hb⟩
      have e1 := zero b₀ (-a₀) (by ring) (by linarith)
      have e2 := zero b₁ (-a₁) (by linarith) (by ring)
      exact one_ne_zero (zero 1 0 (by simp [neg_eq_zero.1 e1.2]) (by simp [neg_eq_zero.1 e2.2])).1
    · exact h
  · rintro ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, hρ, hy, hu, hv, hd, rfl⟩
    exact mem_annuliFrames K hρ hy hu hv hd

/-- A map of the ball that scales the radii carries the points over `I` onto those over `J`. -/
theorem image_radialPoints {T : Pt → Pt} {r : ℝ → ℝ} {I J : Set ℝ}
    (hT : ∀ i t y, ∀ ρ ∈ I, val y = ρ • sphereCurve K i t → val (T y) = r ρ • sphereCurve K i t)
    (hI : ∀ ρ ∈ I, |ρ| ≤ 1) (hJ : r '' I = J) :
    T '' radialPoints K I = radialPoints K J := by
  subst hJ
  ext y
  constructor
  · rintro ⟨x, ⟨i, t, ρ, hρ, hx⟩, rfl⟩
    exact ⟨i, t, r ρ, ⟨ρ, hρ, rfl⟩, hT i t x ρ hρ hx⟩
  · rintro ⟨i, t, -, ⟨ρ, hρ, rfl⟩, hy⟩
    have hx : val (retract (ρ • sphereCurve K i t)) = ρ • sphereCurve K i t :=
      coe_retract (by rw [norm_smul, norm_sphereCurve, mul_one]; exact hI ρ hρ)
    exact ⟨_, ⟨i, t, ρ, hρ, hx⟩, val_injective ((hT i t _ ρ hρ hx).trans hy.symm)⟩

/-- If its differential scales the radial and tangential components by positive factors, it
carries the bases over `I` onto those over `J`. -/
theorem image_radialFrames {T : Pt → Pt} {r α β : ℝ → ℝ} {I J : Set ℝ}
    (hT : ∀ i t y, ∀ ρ ∈ I, val y = ρ • sphereCurve K i t → val (T y) = r ρ • sphereCurve K i t)
    (hI : ∀ ρ ∈ I, |ρ| ≤ 1) (hJ : r '' I = J) (hpos : ∀ ρ ∈ I, 0 < α ρ ∧ 0 < β ρ)
    (hD : ∀ i t y, ∀ ρ ∈ I, val y = ρ • sphereCurve K i t → ∀ (u : TangentSpace (𝓡∂ 4) y) (a b : ℝ),
      dVal y u = a • sphereCurve K i t + b • deriv (sphereCurve K i) t →
        dVal (T y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y u) =
          (α ρ * a) • sphereCurve K i t + (β ρ * b) • deriv (sphereCurve K i) t) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) '' radialFrames K I =
      radialFrames K J := by
  subst hJ
  ext p
  constructor
  · rintro ⟨-, ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, hρ, hy, hu, hv, hd, rfl⟩, rfl⟩
    refine ⟨i, t, r ρ, T y, _, _, α ρ * a₀, β ρ * a₁, α ρ * b₀, β ρ * b₁, ⟨ρ, hρ, rfl⟩,
      hT i t y ρ hρ hy, hD i t y ρ hρ hy u a₀ a₁ hu, hD i t y ρ hρ hy v b₀ b₁ hv, ?_, rfl⟩
    have := mul_pos (mul_pos (hpos ρ hρ).1 (hpos ρ hρ).2) hd
    linarith
  · rintro ⟨i, t, -, y, u, v, a₀, a₁, b₀, b₁, ⟨ρ, hρ, rfl⟩, hy, hu, hv, hd, rfl⟩
    set x := retract (ρ • sphereCurve K i t)
    have hx : val x = ρ • sphereCurve K i t :=
      coe_retract (by rw [norm_smul, norm_sphereCurve, mul_one]; exact hI ρ hρ)
    obtain rfl : T x = y := val_injective ((hT i t x ρ hρ hx).trans hy.symm)
    have lift : ∀ (w : TangentSpace (𝓡∂ 4) (T x)) (a b : ℝ),
        dVal (T x) w = a • sphereCurve K i t + b • deriv (sphereCurve K i) t →
        ∃ w₀ : TangentSpace (𝓡∂ 4) x,
          dVal x w₀ = (a / α ρ) • sphereCurve K i t + (b / β ρ) • deriv (sphereCurve K i) t ∧
            mfderiv (𝓡∂ 4) (𝓡∂ 4) T x w₀ = w := by
      intro w a b hw
      obtain ⟨w₀, e⟩ := (bijective_mfderiv_val x).2
        ((a / α ρ) • sphereCurve K i t + (b / β ρ) • deriv (sphereCurve K i) t)
      refine ⟨w₀, e, (bijective_mfderiv_val _).1 ((hD i t x ρ hρ hx w₀ _ _ e).trans ?_)⟩
      rw [mul_div_cancel₀ _ (hpos ρ hρ).1.ne', mul_div_cancel₀ _ (hpos ρ hρ).2.ne']
      exact hw.symm
    obtain ⟨u₀, hu₀, rfl⟩ := lift u a₀ a₁ hu
    obtain ⟨v₀, hv₀, rfl⟩ := lift v b₀ b₁ hv
    refine ⟨_, ⟨i, t, ρ, x, u₀, v₀, _, _, _, _, hρ, hx, hu₀, hv₀, ?_, rfl⟩, rfl⟩
    have h := div_pos hd (mul_pos (hpos ρ hρ).1 (hpos ρ hρ).2)
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (β ρ) (α ρ), ← sub_div]
    exact h

/-- The points of the annuli are those over the radii from one half to one. -/
theorem range_annuliMap_eq : range (annuliMap K) = radialPoints K (Icc (1 / 2) 1) :=
  range_annuliMap K

/-- The radii from a quarter to one are those of the annuli and their halves. -/
theorem Icc_quarter_eq :
    Icc (1 / 4 : ℝ) 1 = Icc (1 / 2) 1 ∪ (fun ρ => (1 / 2) * ρ) '' Icc (1 / 2) 1 := by
  rw [image_mul_left_Icc (by norm_num) (by norm_num)]
  norm_num
  rw [Set.union_comm, Icc_union_Icc_eq_Icc] <;> norm_num

/-- The radius after shrinking. -/
def shrinkRadius (ρ : ℝ) : ℝ := shrinkFactor (ρ ^ 2) * ρ

/-- Shrinking carries the radii of the annuli onto those from a quarter to one. -/
theorem image_shrinkRadius : shrinkRadius '' Icc (1 / 2) 1 = Icc (1 / 4) 1 := by
  have sq : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 ≤ shrinkRadius ρ ∧
      shrinkRadius ρ ^ 2 = ρ ^ 2 / (5 - 4 * ρ ^ 2) := fun ρ hρ => by
    have hd : 0 < 5 - 4 * ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    refine ⟨mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (by linarith [hρ.1]), ?_⟩
    rw [shrinkRadius, shrinkFactor, mul_pow, inv_pow, Real.sq_sqrt hd.le]
    field_simp
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    obtain ⟨h0, e⟩ := sq ρ hρ
    have hd : 0 < 5 - 4 * ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    constructor
    · refine (pow_le_pow_iff_left₀ (by norm_num) h0 two_ne_zero).1 ?_
      rw [e, le_div_iff₀ hd]
      nlinarith [hρ.1]
    · refine (pow_le_pow_iff_left₀ h0 zero_le_one two_ne_zero).1 ?_
      rw [e, div_le_iff₀ hd]
      nlinarith [hρ.1, hρ.2]
  · intro hs
    have hd : 0 < 1 + 4 * s ^ 2 := by positivity
    set ρ := Real.sqrt (5 * s ^ 2 / (1 + 4 * s ^ 2)) with hρdef
    have e : ρ ^ 2 = 5 * s ^ 2 / (1 + 4 * s ^ 2) := Real.sq_sqrt (by positivity)
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ : ρ ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor
      · refine (pow_le_pow_iff_left₀ (by norm_num) hρ0 two_ne_zero).1 ?_
        rw [e, le_div_iff₀ hd]
        nlinarith [hs.1]
      · refine (pow_le_pow_iff_left₀ hρ0 zero_le_one two_ne_zero).1 ?_
        rw [e, div_le_iff₀ hd]
        nlinarith [hs.1, hs.2]
    obtain ⟨h0, h⟩ := sq ρ hρ
    refine ⟨ρ, hρ, (pow_left_inj₀ h0 (by linarith [hs.1]) two_ne_zero).1 ?_⟩
    rw [h, e]
    field_simp
    ring

/-- The velocity of a curve in the sphere is orthogonal to its point. -/
theorem inner_sphereCurve_deriv (i : Fin n) (t : ℝ) :
    ⟪sphereCurve K i t, deriv (sphereCurve K i) t⟫ = 0 := by
  have hd := ((contDiff_sphereCurve K i).differentiable (by simp) t).hasDerivAt
  exact (mul_eq_zero.1 (hd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [norm_sphereCurve])))).resolve_left two_ne_zero

/-- The differential of a map of the ball given in the space. -/
theorem dVal_mfderiv_of_eq {T : Pt → Pt} {G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hTs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ T) (h : ∀ x, val (T x) = G (val x)) {y : Pt}
    {G' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hG : HasFDerivAt G G' (val y)) (u : TangentSpace (𝓡∂ 4) y) :
    dVal (T y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) T y u) = G' (dVal y u) := by
  rw [dVal_mfderiv ((hTs y).mdifferentiableAt (by simp))]
  have e : (fun x => val (T x)) = G ∘ val := funext h
  rw [e, mfderiv_comp y hG.hasMFDerivAt.mdifferentiableAt
    ((contMDiff_val y).mdifferentiableAt (by simp)), hG.hasMFDerivAt.mfderiv]
  rfl

/-- Halving carries the annuli to the lower half of the long ones. -/
theorem image_half_radial :
    half '' range (annuliMap K) =
        radialPoints K ((fun ρ => (1 / 2) * ρ) '' Icc (1 / 2) 1) ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
          annuliFrames K = radialFrames K ((fun ρ => (1 / 2) * ρ) '' Icc (1 / 2) 1) := by
  have hT : ∀ i t y, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, val y = ρ • sphereCurve K i t →
      val (half y) = ((1 / 2) * ρ) • sphereCurve K i t := fun i t y ρ _ hy => by
    rw [show val (half y) = _ from coe_half y, ← smul_smul, ← hy]
  have hI : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, |ρ| ≤ 1 := fun ρ h => abs_le.2 ⟨by linarith [h.1], h.2⟩
  rw [range_annuliMap_eq, annuliFrames_eq]
  refine ⟨image_radialPoints K hT hI rfl, image_radialFrames K (α := fun _ => 1 / 2)
    (β := fun _ => 1 / 2) hT hI rfl (fun _ _ => ⟨by norm_num, by norm_num⟩)
    fun i t y ρ _ _ u a b hu => ?_⟩
  rw [show dVal (half y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) half y u) = (1 / 2 : ℝ) • dVal y u from
    dVal_mfderiv_half y u, hu, smul_add, smul_smul, smul_smul]

/-- Shrinking carries the annuli to the long ones. -/
theorem image_shrink_radial :
    shrink '' range (annuliMap K) = radialPoints K (Icc (1 / 4) 1) ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) ''
          annuliFrames K = radialFrames K (Icc (1 / 4) 1) := by
  have hn : ∀ i t (y : Pt), ∀ ρ : ℝ, val y = ρ • sphereCurve K i t → ‖val y‖ ^ 2 = ρ ^ 2 :=
    fun i t y ρ hy => by rw [hy, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, sq_abs]
  have hT : ∀ i t y, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, val y = ρ • sphereCurve K i t →
      val (shrink y) = shrinkRadius ρ • sphereCurve K i t := fun i t y ρ _ hy => by
    rw [coe_shrink, radialScale, hn i t y ρ hy, hy, smul_smul, shrinkRadius]
  have hI : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, |ρ| ≤ 1 := fun ρ h => abs_le.2 ⟨by linarith [h.1], h.2⟩
  rw [range_annuliMap_eq, annuliFrames_eq]
  refine ⟨image_radialPoints K hT hI image_shrinkRadius, image_radialFrames K
    (α := fun ρ => shrinkFactor (ρ ^ 2) * (5 / (5 - 4 * ρ ^ 2)))
    (β := fun ρ => shrinkFactor (ρ ^ 2)) hT hI image_shrinkRadius (fun ρ hρ => ?_)
    fun i t y ρ hρ hy u a b hu => ?_⟩
  · have hd : 0 < 5 - 4 * ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hs : 0 < shrinkFactor (ρ ^ 2) := inv_pos.2 (Real.sqrt_pos.2 hd)
    exact ⟨mul_pos hs (div_pos (by norm_num) hd), hs⟩
  · have hd : 0 < 5 - 4 * ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    have hs := Real.sqrt_pos.2 hd
    have hk : HasDerivAt shrinkFactor (shrinkFactor (ρ ^ 2) * (2 / (5 - 4 * ρ ^ 2)))
        (‖val y‖ ^ 2) := by
      rw [hn i t y ρ hy]
      refine ((((hasDerivAt_id (ρ ^ 2)).const_mul 4).const_sub 5).sqrt hd.ne').inv hs.ne'
        |>.congr_deriv ?_
      have e := Real.sq_sqrt hd.le
      simp only [id, shrinkFactor]
      field_simp
      rw [e]
      ring
    have hG := (hk.comp_hasFDerivAt (val y)
      (hasStrictFDerivAt_norm_sq (val y)).hasFDerivAt).smul (hasFDerivAt_id (val y))
    change HasFDerivAt (radialScale shrinkFactor) _ (val y) at hG
    have e1 : ⟪val y, a • sphereCurve K i t + b • deriv (sphereCurve K i) t⟫ = ρ * a := by
      rw [hy, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, inner_sphereCurve_deriv, real_inner_self_eq_norm_sq,
        norm_sphereCurve]
      ring
    rw [dVal_mfderiv_of_eq shrink.contMDiff coe_shrink hG u, hu]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, e1, Function.comp_apply,
      hn i t y ρ hy, id, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [hy]
    have hne : (5 - ρ ^ 2 * 4 : ℝ) ≠ 0 := by linarith
    match_scalars <;> field_simp
    ring

/-- The turn undone over time is an isotopy. -/
theorem contMDiff_angleTurn_param {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
      fun q : ℝ × Pt => angleTurn (fun u => -(q.1 * a u)) q.2 := by
  refine contMDiff_retract_param
    (F := fun q : ℝ × EuclideanSpace ℝ (Fin 4) => BareShell.turn (-(q.1 * a (‖q.2‖ ^ 2))) q.2) ?_
    fun q => by rw [BareShell.norm_turn]; exact norm_val_le q.2
  have hθ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => -(q.1 * a (‖q.2‖ ^ 2)) :=
    (contDiff_fst.mul (ha.comp ((contDiff_norm_sq ℝ).comp contDiff_snd))).neg
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => q.2 i := fun i =>
    (contDiff_piLp_apply 2 (i := i)).comp contDiff_snd
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((Real.contDiff_cos.comp hθ).mul (hp 0)).sub ((Real.contDiff_sin.comp hθ).mul (hp 3))
  · exact hp 1
  · exact hp 2
  · exact ((Real.contDiff_sin.comp hθ).mul (hp 0)).add ((Real.contDiff_cos.comp hθ).mul (hp 3))

/-- The turn by the high angle. -/
def slant : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := angleTurnDiffeo highAngle highAngle_props.1

/-- It is an immersion. -/
theorem injective_mfderiv_slant (x : Pt) : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x) :=
  (slant.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- A turn by no angle fixes the point. -/
theorem angleTurn_eq_self {a : ℝ → ℝ} {x : Pt} (h : a (‖val x‖ ^ 2) = 0) : angleTurn a x = x :=
  val_injective (by
    rw [show val (angleTurn a x) = _ from coe_angleTurn a x, h]
    ext i
    fin_cases i <;> simp [BareShell.turn])

/-- The high angle vanishes below squared radius `3/5`. -/
theorem highAngle_of_le {u : ℝ} (h : u ≤ 6 / 10) : highAngle u = 0 := by
  rw [highAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The slant fixes the half ball and the sphere. -/
theorem slant_eq_self {x : Pt} (h : ‖val x‖ ≤ 1 / 2 ∨ ‖val x‖ = 1) : slant x = x := by
  refine angleTurn_eq_self ?_
  rcases h with h | h
  · exact highAngle_of_le (by nlinarith [norm_nonneg (val x)])
  · rw [h, one_pow, highAngle_props.2.2]

/-- The slant keeps the radii. -/
theorem norm_slant (x : Pt) : ‖val (slant x)‖ = ‖val x‖ := by
  show ‖val (angleTurn highAngle x)‖ = _
  rw [show val (angleTurn highAngle x) = _ from coe_angleTurn _ x, BareShell.norm_turn]

end UnitBall

namespace BallCobordism

open UnitBall BareShell

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The long radial cylinder: the ball of a quarter of the radius and the annuli of radii from a
quarter to one. -/
def longRadial : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) where
  embedding := quarter
  contMDiff_embedding' := contMDiff_half.comp contMDiff_half
  injective_embedding' := half_injective.comp half_injective
  preserves_embedding' := preserves_quarter
  range_subset_interior' := (range_comp_subset_range half half).trans range_half_subset
  surface := (radialSurface K).mapImmersion shrink shrink.contMDiff shrink.injective
    injective_mfderiv_shrink
  surface_subset' := by
    show shrink '' range (annuliMap K) ⊆ (quarter '' (𝓡∂ 4).interior Pt)ᶜ
    rw [← image_shrink_half_interior, ← image_compl_eq (f := ⇑shrink) shrink.bijective]
    exact image_mono (range_annuliMap_subset K)
  boundary_eq' := by
    show shrink '' (annuliMap K '' _) = (link K).carrier ∪ quarter '' (link K).carrier
    rw [image_annuliMap_boundary, image_union, quarter, image_comp half half]
    congr 1
    · refine (image_congr fun x hx => shrink_eq_self ?_).trans (image_id' _)
      exact (isBoundaryPoint_iff x).1 (link_subset_boundary K hx)
    · refine image_congr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact shrink_eq_half (image_half_boundary.le ⟨x, link_subset_boundary K hx, rfl⟩)
  collar_outer' := by
    have h := IsCollaredAlong.map (radial K).collar_outer' (fun i => (link K).contMDiff i)
      shrink injective_mfderiv_shrink
    have e : ∀ i t, shrink (link K i t) = link K i t := fun i t => shrink_eq_self
      ((isBoundaryPoint_iff _).1 (link_subset_boundary K (mem_iUnion.2 ⟨i, t, rfl⟩)))
    have eb : shrink '' (𝓡∂ 4).boundary Pt = (𝓡∂ 4).boundary Pt :=
      (image_congr fun x hx => shrink_eq_self ((isBoundaryPoint_iff x).1 hx)).trans (image_id' _)
    have eA : shrink '' (half '' (𝓡∂ 4).interior Pt)ᶜ = (quarter '' (𝓡∂ 4).interior Pt)ᶜ := by
      rw [image_compl_eq (f := ⇑shrink) shrink.bijective, image_shrink_half_interior]
    change IsCollaredAlong (shrink '' (half '' (𝓡∂ 4).interior Pt)ᶜ)
      (shrink '' (𝓡∂ 4).boundary Pt) (fun i t => shrink (link K i t)) (-1) _ at h
    rw [eA, eb] at h
    simp only [e] at h
    exact h
  collar_inner' := by
    have h := IsCollaredAlong.map (radial K).collar_inner'
      (fun i => contMDiff_half.comp ((link K).contMDiff i)) shrink injective_mfderiv_shrink
    have e : ∀ i t, shrink (half (link K i t)) = quarter (link K i t) := fun i t =>
      shrink_eq_half (image_half_boundary.le
        ⟨_, link_subset_boundary K (mem_iUnion.2 ⟨i, t, rfl⟩), rfl⟩)
    have eA : shrink '' (half '' (𝓡∂ 4).interior Pt)ᶜ = (quarter '' (𝓡∂ 4).interior Pt)ᶜ := by
      rw [image_compl_eq (f := ⇑shrink) shrink.bijective, image_shrink_half_interior]
    change IsCollaredAlong (shrink '' (half '' (𝓡∂ 4).interior Pt)ᶜ)
      (shrink '' (half '' (𝓡∂ 4).boundary Pt)) (fun i t => shrink (half (link K i t))) 1 _ at h
    rw [eA, image_shrink_half_boundary] at h
    simp only [e] at h
    exact h

/-- The slanted cylinder: the radial cylinder turned by the high angle. -/
def slanted : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) where
  embedding := half
  contMDiff_embedding' := contMDiff_half
  injective_embedding' := half_injective
  preserves_embedding' := preserves_half
  range_subset_interior' := range_half_subset
  surface := (radialSurface K).mapImmersion slant slant.contMDiff slant.injective
    injective_mfderiv_slant
  surface_subset' := by
    show slant '' range (annuliMap K) ⊆ (half '' (𝓡∂ 4).interior Pt)ᶜ
    rintro _ ⟨x, hx, rfl⟩ h
    refine range_annuliMap_subset K hx ?_
    rw [image_half_interior] at h ⊢
    exact (norm_slant x).symm.trans_lt h
  boundary_eq' := by
    show slant '' (annuliMap K '' _) = (link K).carrier ∪ half '' (link K).carrier
    rw [image_annuliMap_boundary]
    refine (image_congr ?_).trans (image_id' _)
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact slant_eq_self (Or.inr ((isBoundaryPoint_iff x).1 (link_subset_boundary K hx)))
    · exact slant_eq_self (Or.inl (by
        rw [show val (half z) = _ from coe_half z, norm_half_smul]
        linarith [norm_val_le z]))
  collar_outer' := by
    have h := IsCollaredAlong.map (radial K).collar_outer' (fun i => (link K).contMDiff i)
      slant injective_mfderiv_slant
    have e : ∀ i t, slant (link K i t) = link K i t := fun i t => slant_eq_self (Or.inr
      ((isBoundaryPoint_iff _).1 (link_subset_boundary K (mem_iUnion.2 ⟨i, t, rfl⟩))))
    have eb : slant '' (𝓡∂ 4).boundary Pt = (𝓡∂ 4).boundary Pt :=
      (image_congr fun x hx => slant_eq_self (Or.inr ((isBoundaryPoint_iff x).1 hx))).trans
        (image_id' _)
    have ei : slant '' (half '' (𝓡∂ 4).interior Pt) = half '' (𝓡∂ 4).interior Pt := by
      refine (image_congr ?_).trans (image_id' _)
      exact fun x hx => slant_eq_self (Or.inl (image_half_interior.le hx).le)
    change IsCollaredAlong (slant '' (half '' (𝓡∂ 4).interior Pt)ᶜ)
      (slant '' (𝓡∂ 4).boundary Pt) (fun i t => slant (link K i t)) (-1) _ at h
    rw [image_compl_eq (f := ⇑slant) slant.bijective, ei, eb] at h
    simp only [e] at h
    exact h
  collar_inner' := by
    have h := IsCollaredAlong.map (radial K).collar_inner'
      (fun i => contMDiff_half.comp ((link K).contMDiff i)) slant injective_mfderiv_slant
    have e : ∀ x, slant (half x) = half x := fun x => slant_eq_self (Or.inl (by
      rw [show val (half x) = _ from coe_half x, norm_half_smul]
      linarith [norm_val_le x]))
    have ei : ∀ s : Set Pt, slant '' (half '' s) = half '' s := fun s => by
      rw [← image_comp]
      exact image_congr fun x _ => e x
    change IsCollaredAlong (slant '' (half '' (𝓡∂ 4).interior Pt)ᶜ)
      (slant '' (half '' (𝓡∂ 4).boundary Pt)) (fun i t => slant (half (link K i t))) 1 _ at h
    rw [image_compl_eq (f := ⇑slant) slant.bijective, ei, ei] at h
    simp only [e] at h
    exact h

/-- The long radial cylinder is a composite of the slanted cylinder and the radial one: the
straightening undoes the slant. -/
theorem isComposite_longRadial : (longRadial K).IsComposite (slanted K) (radial K) := by
  let φ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt := fun τ =>
    angleTurnDiffeo (fun u => -(τ * highAngle u)) (contDiff_const.mul highAngle_props.1).neg
  have hφ : ∀ x, φ 1 (slant x) = x := fun x => by
    have e : (fun u => -(1 * highAngle u)) = -highAngle := funext fun u => by simp
    show angleTurn (fun u => -(1 * highAngle u)) (angleTurn highAngle x) = x
    rw [e]
    simpa using angleTurn_neg (-highAngle) x
  refine ⟨{x : Pt | ‖val x‖ ^ 2 < 6 / 10}, univ, φ, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞,
    isOpen_lt (contMDiff_val.continuous.norm.pow 2) continuous_const, ?_,
    ⟨contMDiff_angleTurn_param highAngle_props.1, fun (x : Pt) => angleTurn_eq_self (by simp),
      fun τ (x : Pt) hx => angleTurn_eq_self ?_⟩,
    isOpen_univ, subset_univ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩,
    fun _ => rfl, ?_, ?_, by simp⟩
  · rintro _ ⟨x, rfl⟩
    show ‖(half x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 < 6 / 10
    rw [coe_half, norm_half_smul]
    nlinarith [norm_val_le x, norm_nonneg (val x)]
  · rcases hx with hx | hx
    · show -(τ * highAngle _) = 0
      rw [highAngle_of_le (show ‖val x‖ ^ 2 ≤ 6 / 10 from le_of_lt hx)]
      simp
    · show -(τ * highAngle _) = 0
      rw [(isBoundaryPoint_iff x).1 hx, one_pow, highAngle_props.2.2]
      simp
  · show shrink '' range (annuliMap K) =
      id '' range (annuliMap K) ∪ (half ∘ φ 1) '' (slant '' range (annuliMap K))
    rw [image_id, ← image_comp, (image_shrink_radial K).1, Icc_quarter_eq, radialPoints_union,
      ← range_annuliMap_eq, ← (image_half_radial K).1]
    exact congrArg _ (image_congr fun x _ => (congrArg half (hφ x)).symm)
  · show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) ''
        annuliFrames K =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) '' annuliFrames K ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ φ 1))
            (tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ φ 1)) ''
          (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) ''
            annuliFrames K)
    have hc : (half ∘ φ 1) ∘ slant = half := funext fun x => congrArg half (hφ x)
    rw [← image_comp (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ φ 1)) _), Prod.map_comp_map,
      ← tangentMap_comp ((contMDiff_half.comp (φ 1).contMDiff).mdifferentiable (by simp))
        (slant.mdifferentiable (by simp)), hc, (image_shrink_radial K).2, Icc_quarter_eq,
      radialFrames_union, ← annuliFrames_eq, ← (image_half_radial K).2]
    simp [tangentMap_id]

/-- Three independent directions at one point never lie in one surface. -/
theorem not_linearIndependent_frames {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (S : OrientedSurface (𝓡∂ 4) W) {y : W} {u v u' v' : TangentSpace (𝓡∂ 4) y}
    (h : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ S.frames)
    (h' : ((⟨y, u'⟩, ⟨y, v'⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ S.frames) :
    ¬ LinearIndependent ℝ ![u, v, u'] := by
  obtain ⟨T, _, _, _, _, _, _, ι, -, hι, -, -, -, e⟩ := S.exists_parametrization'
  rw [e] at h h'
  obtain ⟨s, b, -, hb⟩ := h
  obtain ⟨s', b', -, hb'⟩ := h'
  simp only [Prod.mk.injEq] at hb hb'
  have hy : y = ι s := congrArg Bundle.TotalSpace.proj hb.1
  obtain rfl : s = s' := hι (hy.symm.trans (congrArg Bundle.TotalSpace.proj hb'.1))
  subst hy
  obtain rfl := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hb.1).2
  obtain rfl := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hb.2).2
  obtain rfl := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hb'.1).2
  intro hli
  have hli' : LinearIndependent ℝ ((mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s) ∘ ![b 0, b 1, b' 0]) := by
    convert hli using 1
    exact funext fun j => by fin_cases j <;> rfl
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have hcard := (LinearIndependent.of_comp
    (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s).toLinearMap hli').fintype_card_le_finrank
  have hf : finrank ℝ (TangentSpace (𝓡∂ 2) s) = 2 := finrank_euclideanSpace_fin
  simp [hf] at hcard

/-- The slanted cylinder of the unknot, carried into the half ball, and the radial one do not
form a surface: they have a corner along the link in the middle sphere. -/
theorem not_exists_bareUnion :
    ¬ ∃ S : OrientedSurface (𝓡∂ 4) Pt,
      S.frames = annuliFrames Knot.unknot ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
          (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) (tangentMap (𝓡∂ 4) (𝓡∂ 4) slant) ''
            annuliFrames Knot.unknot) := by
  rintro ⟨S, hS⟩
  let c := sphereCurve Knot.unknot 0 0
  let c' := deriv (sphereCurve Knot.unknot 0) 0
  have hn : ‖c‖ = 1 := norm_sphereCurve _ _ _
  let x : Pt := link Knot.unknot 0 0
  have hx : val x = c := rfl
  have hhx : val (half x) = (1 / 2 : ℝ) • c := coe_half x
  obtain ⟨u, hu⟩ := (bijective_mfderiv_val x).2 c
  obtain ⟨v, hv⟩ := (bijective_mfderiv_val x).2 c'
  obtain ⟨u', hu'⟩ := (bijective_mfderiv_val (half x)).2 c
  obtain ⟨v', hv'⟩ := (bijective_mfderiv_val (half x)).2 c'
  have hr : dVal (half x) u' = (1 : ℝ) • c + (0 : ℝ) • c' :=
    Eq.trans hu' (by rw [one_smul, zero_smul, add_zero])
  have ha : dVal (half x) v' = (0 : ℝ) • c + (1 : ℝ) • c' :=
    Eq.trans hv' (by rw [one_smul, zero_smul, zero_add])
  have h1 := mem_annuliFrames Knot.unknot (i := 0) (t := 0) (ρ := 1 / 2) (by norm_num) hhx hr ha
    (by norm_num)
  have h2 := mem_annuliFrames Knot.unknot (i := 0) (t := 0) (ρ := 1) (by norm_num)
    (hx.trans (one_smul ℝ c).symm) (u := u) (v := v) (a₀ := 1) (a₁ := 0) (b₀ := 0) (b₁ := 1)
    (Eq.trans hu (by rw [one_smul, zero_smul, add_zero]))
    (Eq.trans hv (by rw [one_smul, zero_smul, zero_add])) (by norm_num)
  let w : TangentSpace (𝓡∂ 4) (half x) := mfderiv (𝓡∂ 4) (𝓡∂ 4) half (slant x)
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x u)
  let z : TangentSpace (𝓡∂ 4) (half x) := mfderiv (𝓡∂ 4) (𝓡∂ 4) half (slant x)
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x v)
  have hsx : slant x = x := slant_eq_self (Or.inr (hx ▸ hn))
  have h3 : ((⟨half x, w⟩, ⟨half x, z⟩) :
      TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt) ∈ S.frames := by
    rw [hS]
    refine Or.inr ⟨_, ⟨_, h2, rfl⟩, ?_⟩
    simp only [Prod.map_apply, tangentMap, w, z]
    generalize mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x u = p
    generalize mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x v = q
    revert p q
    rw [hsx]
    intros
    rfl
  refine not_linearIndependent_frames S (hS.ge (Or.inl h1)) h3 ?_
  have hw : ∀ j : Fin 4, (dVal (half x) w) j =
      (1 / 2 : ℝ) * if j = 3 then -2 * c 0 else if j = 0 then c 0 + 2 * c 3 else c j := by
    intro j
    have hf : HasFDerivAt (angleTurnSpace highAngle) (fderiv ℝ (angleTurnSpace highAngle) c) c :=
      ((contDiff_angleTurnSpace highAngle_props.1).differentiable (by simp) c).hasFDerivAt
    have hd : dVal (half x) w = (1 / 2 : ℝ) • fderiv ℝ (angleTurnSpace highAngle) c c := by
      have hG : ∀ p : Pt, val (slant p) = angleTurnSpace highAngle (val p) := fun p =>
        coe_angleTurn _ p
      have hd' := dVal_mfderiv_of_eq slant.contMDiff hG (y := x) hf u
      rw [show dVal x u = c from hu] at hd'
      rw [← hd']
      show dVal (half x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) half (slant x)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x u)) = _
      generalize mfderiv (𝓡∂ 4) (𝓡∂ 4) slant x u = p
      revert p
      rw [hsx]
      exact fun p => dVal_mfderiv_half x p
    have hang : HasDerivAt highAngle (-1) 1 := by
      have hst : HasDerivAt (fun s => Real.smoothTransition (4 * (s - 6 / 10))) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds (show (9 / 10 : ℝ) < 1 by norm_num)] with s hs
        exact Real.smoothTransition.one_of_one_le (by linarith)
      have := ((hasDerivAt_id (1 : ℝ)).const_sub 1).mul hst
      refine this.congr_deriv ?_
      simp [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * (1 - 6 / 10) by norm_num)]
    have hθ : HasDerivAt (fun s : ℝ => highAngle (s ^ 2)) (-2) 1 := by
      have h := hang.comp_of_eq (1 : ℝ) (hasDerivAt_pow 2 (1 : ℝ)) (by norm_num)
      simpa [Function.comp_def] using h
    have hray : HasDerivAt (fun s : ℝ => BareShell.turn (highAngle (s ^ 2)) (s • c))
        (fderiv ℝ (angleTurnSpace highAngle) c c) 1 := by
      have h := hf.comp_hasDerivAt_of_eq (1 : ℝ)
        (((hasDerivAt_id (1 : ℝ)).smul_const c).congr_deriv (one_smul ℝ c)) (one_smul ℝ c).symm
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
      simp [angleTurnSpace, norm_smul, hn]
    have hj := (hasDerivAt_pi.1 ((PiLp.hasFDerivAt_ofLp 2 _).comp_hasDerivAt _ hray)) j
    rw [hd, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hs : highAngle 1 = 0 := highAngle_props.2.2
    have key : ∀ (a b : ℝ),
        HasDerivAt (fun s : ℝ => Real.cos (highAngle (s ^ 2)) * (s * a) -
          Real.sin (highAngle (s ^ 2)) * (s * b)) (a + 2 * b) 1 ∧
        HasDerivAt (fun s : ℝ => Real.sin (highAngle (s ^ 2)) * (s * a) +
          Real.cos (highAngle (s ^ 2)) * (s * b)) (-2 * a + b) 1 := fun a b => by
      have la := (hasDerivAt_id (1 : ℝ)).mul_const a
      have lb := (hasDerivAt_id (1 : ℝ)).mul_const b
      constructor
      · refine ((hθ.cos.mul la).sub (hθ.sin.mul lb)).congr_deriv ?_
        simp [hs]
      · refine ((hθ.sin.mul la).add (hθ.cos.mul lb)).congr_deriv ?_
        simp [hs]
    refine hj.unique ?_
    fin_cases j
    · simpa [BareShell.turn, Function.comp_def] using (key (c 0) (c 3)).1
    · simpa [BareShell.turn, Function.comp_def] using (hasDerivAt_id (1 : ℝ)).mul_const (c 1)
    · simpa [BareShell.turn, Function.comp_def] using (hasDerivAt_id (1 : ℝ)).mul_const (c 2)
    · have h3c : c 3 = 0 := by
        simp [c, sphereCurve, Knot.stereoInv, Knot.stereoVec, Knot.unknot, Knot.unknotCurve,
          EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simpa [BareShell.turn, Function.comp_def, h3c] using (key (c 0) (c 3)).2
  have hc0 : c 0 ≠ 0 ∧ c 3 = 0 ∧ c' 3 = 0 := by
    have hcurve : ∀ t, (sphereCurve Knot.unknot 0 t) 0 = Real.cos t ∧
        (sphereCurve Knot.unknot 0 t) 3 = 0 := by
      intro t
      have e : (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 2 ^ 2 := by
        linear_combination 4 * Real.sin_sq_add_cos_sq t
      constructor <;>
        simp [sphereCurve, Knot.stereoInv, Knot.stereoVec, Knot.unknot, Knot.unknotCurve,
          EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_four, e]
    refine ⟨?_, (hcurve 0).2, ?_⟩
    · rw [show c 0 = Real.cos 0 from (hcurve 0).1]
      simp
    · have hd := hasDerivAt_pi.1 ((PiLp.hasFDerivAt_ofLp 2 _).comp_hasDerivAt _
        ((contDiff_sphereCurve Knot.unknot 0).differentiable (by simp) (0 : ℝ)).hasDerivAt) 3
      exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (hcurve t).2))
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hg' : g 0 • c + g 1 • c' + g 2 • dVal (half x) w = 0 := by
    have := congrArg (dVal (half x)) hg
    rw [Fin.sum_univ_three] at this
    erw [map_add, map_add, map_smul, map_smul, map_smul, map_zero] at this
    rw [← show dVal (half x) u' = c from hu', ← show dVal (half x) v' = c' from hv']
    exact this
  have hg2 : g 2 = 0 := by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) hg'
    simp [hw, hc0.2.1, hc0.2.2] at h
    exact h.resolve_right hc0.1
  rw [hg2, zero_smul, add_zero] at hg'
  have hgi := independent_sphereCurve Knot.unknot 0 0 hg'
  exact fun j => by fin_cases j <;> [exact hgi.1; exact hgi.2; exact hg2]

end BallCobordism

end FoamCat

end

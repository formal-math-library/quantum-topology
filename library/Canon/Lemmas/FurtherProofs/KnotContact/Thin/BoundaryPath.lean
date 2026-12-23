/-
The boundary of discs of the quadric as a path of coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricCurve
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SineLift
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnLift
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates

/-!
# The boundary of discs of the quadric

The boundary points of a disc have coordinates on the torus over the knot, which are continuous
along the boundary arcs.  So the boundary of the curve in the quadric is the image of a path of
coordinates, and angles that are functions of the coordinates are continuous along the arcs.

## Main definition

* `KnotContact.IsBoundaryPath w x Q lift s t`: the boundary of `w` is the image of a path.

## Main results

* `KnotContact.IsDisc.exists_isBoundaryPath`: the boundary of a disc of the quadric.
* `KnotContact.IsBoundaryPath.isSineLift`, `KnotContact.IsBoundaryPath.isTurnLift`: angles along the
  boundary.
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The covectors of the torus are orthogonal to the knot. -/
theorem inner_torusPoint_deriv {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    (s θ : ℝ) : ⟪(torusPoint K N s θ).2, deriv (K 0) s⟫ = 0 := by
  have h1 : deriv (K 0) s = ‖deriv (K 0) s‖ • unitTangent K s := by
    rw [unitTangent, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)),
      one_smul]
  rw [torusPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left, hN.inner_deriv,
    h1, real_inner_smul_right, real_inner_comm, (inner_self_cross _ _).1]
  ring

open Compactness (Chord stripCylinder)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The coordinates of the ends of a chord. -/
theorem LinkCoordinates.FramedChord.IsOver.torusPoint_eq {c : Chord (conormalCone K)}
    {f : S.FramedChord} (h : f.IsOver (stripCylinder (c, false))) (n : Fin 3 → ℤ) :
    torusPoint K S.normal ((f.right + turns n) 0) ((f.right + turns n) 1) = c.start ∧
      torusPoint K S.normal ((f.left + turns n) 0) ((f.left + turns n) 1) =
        reebFlow c.length c.start := by
  have h1 : ∀ {x : Phase} {g v}, x ∈ conormalCone K → ‖x.2‖ = 1 → S.HasCoordinates x g v →
      torusPoint K S.normal ((v + turns n) 0) ((v + turns n) 1) = x := fun {x g v} hx hx1 hv => by
    have hxp : x.1 ≠ p := fun e => by
      obtain ⟨-, s, hs, -⟩ := hx
      exact S.ne s (hs.trans e)
    refine ((hv.add_turns hxp n).resolve_left fun h => hxp h.1).1.trans ?_
    rw [unitCovector, hx1, inv_one, one_smul]
  have h2 : unitCovector (stripCylinder (c, false) 0) = c.start := by
    simp [unitCovector, stripCylinder, flowCylinder, c.norm_start]
  have h3 : unitCovector (stripCylinder (c, false) (Real.pi * Complex.I)) =
      reebFlow c.length c.start := by
    simp [unitCovector, stripCylinder, flowCylinder, c.norm_start, reebFlow, Real.pi_ne_zero]
  have h4 := (h 0 ⟨by simp, by simp [Real.pi_pos.le]⟩).2
  have h5 := (h (Real.pi * Complex.I) ⟨by simp [Real.pi_pos.le], by simp⟩).2
  rw [h2, Complex.zero_im] at h4
  rw [h3, show (Real.pi * Complex.I).im = Real.pi by simp] at h5
  exact ⟨h1 c.start_mem c.norm_start (h4 ▸ f.right_mem),
    h1 c.finish_mem c.norm_start (h5 ▸ f.left_mem)⟩

/-- The map `w` of the half plane is holomorphic and continuous up to the boundary and at infinity.
Its boundary, cut at the points `x i`, is the image under `Q` of the path `lift`, which runs on the
arc `j` from `s j` to `t j`. -/
structure IsBoundaryPath (w : ℂ → Fin 3 → ℂ) {k : ℕ} (x : Fin k → ℝ)
    (Q : (Fin 3 → ℝ) → Fin 3 → ℂ) (lift : ℝ → Fin 3 → ℝ) (s t : Fin (k + 1) → Fin 3 → ℝ) :
    Prop where
  strictMono : StrictMono x
  continuousOn : ContinuousOn w upperHalf
  differentiableOn : DifferentiableOn ℂ w {z | 0 < z.im}
  tendsto : Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Q (s 0)))
  eq : ∀ y : ℝ, (∀ i, y ≠ x i) → w y = Q (lift y)
  eq_cut : ∀ i, w (x i) = Q (s i.succ)
  continuousAt : ∀ y, (∀ i, y ≠ x i) → ContinuousAt lift y
  tendsto_atBot : Tendsto lift atBot (𝓝 (s 0))
  tendsto_atTop : Tendsto lift atTop (𝓝 (t (Fin.last k)))
  tendsto_left : ∀ i, Tendsto lift (𝓝[<] x i) (𝓝 (t i.castSucc))
  tendsto_right : ∀ i, Tendsto lift (𝓝[>] x i) (𝓝 (s i.succ))

namespace IsBoundaryPath

variable {w : ℂ → Fin 3 → ℂ} {k : ℕ} {x : Fin k → ℝ} {Q : (Fin 3 → ℝ) → Fin 3 → ℂ}
  {lift : ℝ → Fin 3 → ℝ} {s t : Fin (k + 1) → Fin 3 → ℝ} (h : IsBoundaryPath w x Q lift s t)
include h

/-- The third coordinate as a sine. -/
theorem isSineLift {Λ : (Fin 3 → ℝ) → ℂ} (hΛ : Continuous Λ)
    (hQ : ∀ v, Q v 2 = Complex.sin (Λ v)) :
    IsSineLift (fun y => w y 2) x (fun y => Λ (lift y)) (fun j => Λ (s j)) fun j => Λ (t j) where
  strictMono := h.strictMono
  continuousOn := (continuous_apply 2).comp_continuousOn h.continuousOn
  differentiableOn := differentiableOn_pi.1 h.differentiableOn 2
  tendsto := hQ (s 0) ▸ ((continuous_apply 2).tendsto _).comp h.tendsto
  continuousAt y hy := hΛ.continuousAt.comp (h.continuousAt y hy)
  sin_eq y hy := by rw [h.eq y hy, hQ]
  tendsto_atBot := (hΛ.tendsto _).comp h.tendsto_atBot
  tendsto_atTop := (hΛ.tendsto _).comp h.tendsto_atTop
  tendsto_left i := (hΛ.tendsto _).comp (h.tendsto_left i)
  tendsto_right i := (hΛ.tendsto _).comp (h.tendsto_right i)

/-- The turns round the axis. -/
theorem isTurnLift {m : ℕ} (hm : 0 < m) {Ψ θ : (Fin 3 → ℝ) → ℝ} (hΨ : Continuous Ψ)
    (hQ0 : ∀ v, Q v 0 + Q v 1 * Complex.I ≠ 0 ∧ Q v 0 - Q v 1 * Complex.I ≠ 0)
    (hQ : ∀ v, Q v 0 + Q v 1 * Complex.I = (‖Q v 0 + Q v 1 * Complex.I‖ /
      ‖Q v 0 - Q v 1 * Complex.I‖ : ℝ) * (Q v 0 - Q v 1 * Complex.I) *
        Complex.exp (2 * Ψ v * Complex.I))
    (hθ : ∀ v, |Ψ v - θ v| ≤ |Real.sin (2 * m * θ v)| / (4 * m))
    (hQ' : ∀ v, Real.sin (2 * m * θ v) = 0 →
      ‖Q v 0 + Q v 1 * Complex.I‖ = ‖Q v 0 - Q v 1 * Complex.I‖)
    (hst : ∀ j, Real.sin (2 * m * θ (s j)) = 0 ∧ Real.sin (2 * m * θ (t j)) = 0) :
    IsTurnLift (fun y => w y 0 + w y 1 * Complex.I) (fun y => w y 0 - w y 1 * Complex.I) m x
      (fun y => Ψ (lift y)) (fun j => θ (s j)) fun j => θ (t j) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ v, Real.sin (2 * m * θ v) = 0 → Ψ v = θ v := fun v hv => by
    have h2 := hθ v
    rw [hv, abs_zero, zero_div] at h2
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
  have h2 : ∀ v, Real.sin (2 * m * Ψ v) = 0 → Real.sin (2 * m * θ v) = 0 := fun v hv => by
    have h3 : |Real.sin (2 * m * θ v)| ≤ 2 * m * |Ψ v - θ v| := by
      have h4 : Real.sin (2 * m * θ v) =
          Real.sin (2 * m * (θ v - Ψ v)) * Real.cos (2 * m * Ψ v) := by
        rw [show 2 * m * θ v = 2 * m * (θ v - Ψ v) + 2 * m * Ψ v by ring, Real.sin_add, hv,
          mul_zero, add_zero]
      rw [h4, abs_mul, abs_sub_comm]
      refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        ((Real.abs_sin_le_abs).trans_eq ?_)
      rw [abs_mul, abs_of_nonneg (by positivity)]
    have h4 := hθ v
    rw [le_div_iff₀ (by positivity)] at h4
    have h5 : |Ψ v - θ v| = 0 := by nlinarith [abs_nonneg (Ψ v - θ v)]
    rw [h5, mul_zero] at h3
    exact abs_nonpos_iff.1 h3
  have hU : Continuous fun v : Fin 3 → ℂ => v 0 + v 1 * Complex.I := by fun_prop
  have hV : Continuous fun v : Fin 3 → ℂ => v 0 - v 1 * Complex.I := by fun_prop
  have hd := differentiableOn_pi.1 h.differentiableOn
  exact {
    strictMono := h.strictMono
    continuousOn := ⟨hU.comp_continuousOn h.continuousOn, hV.comp_continuousOn h.continuousOn⟩
    differentiableOn := ⟨(hd 0).add ((hd 1).mul_const _), (hd 0).sub ((hd 1).mul_const _)⟩
    exists_tendsto := ⟨_, _, (hQ0 (s 0)).1, hQ' _ (hst 0).1, (hU.tendsto _).comp h.tendsto,
      (hV.tendsto _).comp h.tendsto⟩
    ne_zero := fun y => by
      by_cases hy : ∀ i, y ≠ x i
      · rw [h.eq y hy]
        exact hQ0 _
      · push Not at hy
        obtain ⟨i, rfl⟩ := hy
        rw [h.eq_cut]
        exact hQ0 _
    eq := fun y hy => by
      rw [h.eq y hy]
      exact hQ _
    norm_eq := fun y hy h0 => by
      rw [h.eq y hy]
      exact hQ' _ (h2 _ h0)
    norm_eq_cut := fun i => by
      rw [h.eq_cut]
      exact hQ' _ (hst _).1
    continuousAt := fun y hy => hΨ.continuousAt.comp (h.continuousAt y hy)
    tendsto_atBot := h1 _ (hst 0).1 ▸ (hΨ.tendsto _).comp h.tendsto_atBot
    tendsto_atTop := h1 _ (hst _).2 ▸ (hΨ.tendsto _).comp h.tendsto_atTop
    tendsto_left := fun i => h1 _ (hst _).2 ▸ (hΨ.tendsto _).comp (h.tendsto_left i)
    tendsto_right := fun i => h1 _ (hst _).1 ▸ (hΨ.tendsto _).comp (h.tendsto_right i)
    sin_eq_zero := hst }

end IsBoundaryPath

/-- **The boundary path of a disc of the quadric** in the coordinates of the torus. -/
theorem IsDisc.exists_isBoundaryPath {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R) (h1 : ∀ a ≤ R ^ 2, k₀ a = 1)
    {F : Chord (conormalCone K) → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false)))
    {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {c : Chord (conormalCone K)}
    {e : Fin k → Chord (conormalCone K)}
    (hu : IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (stripCylinder (c, false)) fun i => stripCylinder (e i, false))
    {A : Fin (k + 1) → Fin 3 → ℤ} (hA : S.HasClasses u x (fun i => F (e i)) (F c) A) :
    ∃ w lift, IsBoundaryPath w x (fun v => quadricPoint (torusPoint K S.normal (v 0) (v 1))) lift
      (Fin.cons (F c).left fun i => (F (e i)).right)
      (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) ∧
      (∀ y ∈ upperHalf, ∑ i, w y i ^ 2 = 1) ∧ (∀ y : ℂ, 0 < y.im → w y = quadricPoint (u y)) ∧
      ∀ y : ℝ, (∀ i, y ≠ x i) → K 0 (lift y 0) = (u y).1 := by
  obtain ⟨w, hw, hw', hw1, hwu, hwx, hwt⟩ := hu.exists_quadricCurve hk hk₀ hK h1
  obtain ⟨G, lift, -, -, -, -, hlift, hbot, htop, hpunc⟩ := hA
  have hpt (y : ℝ) (hy : ∀ i, y ≠ x i) :
      torusPoint K S.normal (lift y 0) (lift y 1) = unitCovector (u y) := by
    obtain ⟨-, s, hs, -⟩ := hu.boundary y hy
    exact ((hlift y hy).2.resolve_left fun h => S.ne s (hs.trans h.1)).1
  have h0 : turns 0 = 0 := funext fun j => by simp [turns]
  have hr : ∀ c, torusPoint K S.normal ((F c).right 0) ((F c).right 1) = c.start := fun c => by
    simpa [h0] using ((hF c).torusPoint_eq 0).1
  have hl : ∀ c, torusPoint K S.normal ((F c).left 0) ((F c).left 1) = reebFlow c.length c.start :=
    fun c => by simpa [h0] using ((hF c).torusPoint_eq 0).2
  refine ⟨w, lift, ?_, hw1, fun y hy => hwu y ⟨hy.le, fun i e => by simp [e] at hy⟩,
    fun y hy => congrArg Prod.fst (hpt y hy)⟩
  exact {
    strictMono := hu.strictMono
    continuousOn := hw
    differentiableOn := hw'
    tendsto := by
      rw [Fin.cons_zero, hl, quadricPoint_reebFlow c.norm_start]
      exact hwt
    eq := fun y hy => by
      have h2 : (y : ℂ) ∈ puncturedHalf x :=
        ⟨by simp, fun i e => hy i (Complex.ofReal_injective e)⟩
      rw [hwu y h2, hpt y hy, quadricPoint_unitCovector (hu.boundary y hy).1]
    eq_cut := fun i => by rw [Fin.cons_succ, hr, hwx]
    continuousAt := fun y hy => (hlift y hy).1
    tendsto_atBot := hbot
    tendsto_atTop := by simpa using htop
    tendsto_left := fun i => by simpa using (hpunc i).1
    tendsto_right := fun i => (hpunc i).2 }

end KnotContact

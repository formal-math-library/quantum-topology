import Canon.Lemmas.KhovanovRozansky.FlatStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# A torus in the cylinder over the ball

The product of the circle of radius `1 / 2` in the plane of the first two coordinates and the
circle of radius `1 / 4` about `(0, 1 / 2)` in the plane of the last two is a closed surface in
the interior of the cylinder over the unit ball of `ℝ³`.  This file gives its charts, its
compactness, its tangent planes and an orientation.
-/

open Set Topology

namespace KhovanovRozansky.CliffordTorus

/-! ### Circles in the plane -/

/-- The circle of radius `r` about the origin of the plane. -/
def circle (r : ℝ) : Set (ℝ × ℝ) := {v | v.1 ^ 2 + v.2 ^ 2 = r ^ 2}

/-- The half of a circle on one side of the first axis is homeomorphic to an open interval, by
the first coordinate. -/
noncomputable def halfCircleHomeomorph {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ↥(circle r ∩ {v | 0 < σ * v.2}) ≃ₜ Ioo (-r) r where
  toFun v := ⟨v.1.1, by
    have h1 : v.1.1 ^ 2 + v.1.2 ^ 2 = r ^ 2 := v.2.1
    have h2 : 0 < σ * v.1.2 := v.2.2
    have h3 : v.1.2 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    have h4 : 0 < v.1.2 ^ 2 := by positivity
    exact abs_lt.1 (abs_lt_of_sq_lt_sq (by linarith) hr.le)⟩
  invFun a := ⟨(a.1, σ * √(r ^ 2 - a.1 ^ 2)), by
    have h1 : 0 < r ^ 2 - a.1 ^ 2 := by nlinarith [a.2.1, a.2.2]
    refine ⟨?_, ?_⟩
    · show a.1 ^ 2 + (σ * √(r ^ 2 - a.1 ^ 2)) ^ 2 = r ^ 2
      rw [mul_pow, hσ, Real.sq_sqrt h1.le]
      ring
    · show 0 < σ * (σ * √(r ^ 2 - a.1 ^ 2))
      rw [← mul_assoc, ← sq, hσ, one_mul]
      exact Real.sqrt_pos.2 h1⟩
  left_inv v := by
    have h1 : v.1.1 ^ 2 + v.1.2 ^ 2 = r ^ 2 := v.2.1
    have h2 : 0 < σ * v.1.2 := v.2.2
    refine Subtype.ext (Prod.ext rfl ?_)
    show σ * √(r ^ 2 - v.1.1 ^ 2) = v.1.2
    have h3 : r ^ 2 - v.1.1 ^ 2 = (σ * v.1.2) ^ 2 := by
      rw [mul_pow, hσ]
      linarith
    rw [h3, Real.sqrt_sq h2.le, ← mul_assoc, ← sq, hσ, one_mul]
  right_inv a := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- Every point of a circle has a neighbourhood in the circle that is homeomorphic to the real
line. -/
theorem exists_chart_circle {r : ℝ} (hr : 0 < r) {v : ℝ × ℝ} (hv : v ∈ circle r) :
    ∃ U, IsOpen U ∧ v ∈ U ∧ Nonempty (↥(circle r ∩ U) ≃ₜ ℝ) := by
  obtain ⟨e⟩ := FlatStrip.nonempty_homeomorph_Ioo (neg_lt_self hr)
  have hσ : ∀ x : ℝ, x ≠ 0 → ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := by
      intro h1
      have h : v.1 ^ 2 + v.2 ^ 2 = r ^ 2 := hv
      rw [h1, h2] at h
      nlinarith
    obtain ⟨σ, hσ1, hσ2⟩ := hσ _ h1
    refine ⟨{w | 0 < σ * w.1}, isOpen_lt continuous_const (by fun_prop), hσ2, ?_⟩
    refine ⟨(((Homeomorph.prodComm ℝ ℝ).subtype fun w => ?_).trans
      (halfCircleHomeomorph hr hσ1)).trans e⟩
    show (w.1 ^ 2 + w.2 ^ 2 = r ^ 2 ∧ 0 < σ * w.1) ↔ (w.2 ^ 2 + w.1 ^ 2 = r ^ 2 ∧ 0 < σ * w.1)
    rw [add_comm]
  · obtain ⟨σ, hσ1, hσ2⟩ := hσ _ h2
    exact ⟨{w | 0 < σ * w.2}, isOpen_lt continuous_const (by fun_prop), hσ2,
      ⟨(halfCircleHomeomorph hr hσ1).trans e⟩⟩

/-! ### The torus -/

/-- The torus: the product of the circle of radius `1 / 2` in the first two coordinates and the
circle of radius `1 / 4` about `(0, 1 / 2)` in the last two. -/
def torus : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
  {q | q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 / 4 ∧ q.1.2 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16}

/-- The coordinates of `ℝ³ × ℝ` in which the torus is a product of two circles about the
origin. -/
noncomputable def split : ((ℝ × ℝ) × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × (ℝ × ℝ) :=
  (Homeomorph.prodAssoc (ℝ × ℝ) ℝ ℝ).trans
    ((Homeomorph.refl (ℝ × ℝ)).prodCongr
      ((Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (-(1 / 2 : ℝ)))))

/-- The homeomorphism `split` sends `(((x, y), z), t)` to `((x, y), (z, t - 1 / 2))`. -/
theorem split_apply (q : ((ℝ × ℝ) × ℝ) × ℝ) : split q = (q.1.1, (q.1.2, q.2 + -(1 / 2))) :=
  rfl

/-- A point lies on the torus if and only if `split` sends it to a pair of a point of the circle of
radius `1 / 2` and a point of the circle of radius `1 / 4`. -/
theorem mem_torus_iff (q : ((ℝ × ℝ) × ℝ) × ℝ) :
    q ∈ torus ↔ (split q).1 ∈ circle (1 / 2) ∧ (split q).2 ∈ circle (1 / 4) := by
  rw [split_apply]
  show (q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 / 4 ∧ q.1.2 ^ 2 + (q.2 - 1 / 2) ^ 2 = 1 / 16) ↔
    (q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = (1 / 2) ^ 2 ∧ q.1.2 ^ 2 + (q.2 + -(1 / 2)) ^ 2 = (1 / 4) ^ 2)
  rw [← sub_eq_add_neg]
  norm_num

/-- Every point of the torus has a neighbourhood in the torus that is homeomorphic to the
plane. -/
theorem exists_chart_torus {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ torus) :
    ∃ V, IsOpen V ∧ q ∈ V ∧ Nonempty (↥(torus ∩ V) ≃ₜ ℝ × ℝ) := by
  obtain ⟨h1, h2⟩ := (mem_torus_iff q).1 hq
  obtain ⟨U₁, hU₁, hq₁, ⟨e₁⟩⟩ := exists_chart_circle (by norm_num) h1
  obtain ⟨U₂, hU₂, hq₂, ⟨e₂⟩⟩ := exists_chart_circle (by norm_num) h2
  refine ⟨split ⁻¹' U₁ ×ˢ U₂, (hU₁.prod hU₂).preimage split.continuous, ⟨hq₁, hq₂⟩, ?_⟩
  refine ⟨((split.subtype fun q' => ?_).trans (Homeomorph.Set.prod _ _)).trans
    (e₁.prodCongr e₂)⟩
  show (q' ∈ torus ∧ (split q').1 ∈ U₁ ∧ (split q').2 ∈ U₂) ↔
    ((split q').1 ∈ circle (1 / 2) ∧ (split q').1 ∈ U₁) ∧
      (split q').2 ∈ circle (1 / 4) ∧ (split q').2 ∈ U₂
  rw [mem_torus_iff]
  tauto

/-- The coordinates of a point of the torus are bounded. -/
theorem abs_le_of_mem_torus {q : ((ℝ × ℝ) × ℝ) × ℝ} (hq : q ∈ torus) :
    |q.1.1.1| ≤ 1 / 2 ∧ |q.1.1.2| ≤ 1 / 2 ∧ |q.1.2| ≤ 1 / 4 ∧ |q.2 - 1 / 2| ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := hq
  refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num),
    abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  · nlinarith [sq_nonneg q.1.1.2]
  · nlinarith [sq_nonneg q.1.1.1]
  · nlinarith [sq_nonneg (q.2 - 1 / 2)]
  · nlinarith [sq_nonneg q.1.2]

/-- The torus is compact. -/
theorem isCompact_torus : IsCompact torus := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ((ℝ × ℝ) × ℝ) × ℝ)) (r := 1)).subset
    fun q hq => mem_closedBall_zero_iff.2 ?_
  obtain ⟨h1, h2, h3, h4⟩ := abs_le_of_mem_torus hq
  have h5 : |q.2| ≤ 1 := by
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, h5⟩

/-! ### The tangent planes of the torus -/

/-- The unit tangent vector of the first circle at a point of the torus. -/
noncomputable def uVec (q : ((ℝ × ℝ) × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ :=
  (((-2 * q.1.1.2, 2 * q.1.1.1), 0), 0)

/-- The unit tangent vector of the second circle at a point of the torus. -/
noncomputable def vVec (q : ((ℝ × ℝ) × ℝ) × ℝ) : ((ℝ × ℝ) × ℝ) × ℝ :=
  (((0, 0), -4 * (q.2 - 1 / 2)), 4 * q.1.2)

/-- The velocity at time `0` of a curve in a set is tangent to the set. -/
theorem mem_tangentConeAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {γ' : E} (hγ : ∀ s, γ s ∈ S) (h : HasDerivAt γ γ' 0) :
    γ' ∈ tangentConeAt ℝ S (γ 0) := by
  have h1 := h.hasFDerivAt.hasFDerivWithinAt (s := univ).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ univ 0 by rw [tangentConeAt_univ]; trivial)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact tangentConeAt_mono (image_subset_iff.2 fun s _ => hγ s) h1

/-- The tangent vector of the first circle is tangent to the torus. -/
theorem uVec_mem_span {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ torus) :
    uVec p ∈ Submodule.span ℝ (tangentConeAt ℝ torus p) := by
  have hγ : ∀ s : ℝ, (((p.1.1.1 * Real.cos s - p.1.1.2 * Real.sin s,
      p.1.1.1 * Real.sin s + p.1.1.2 * Real.cos s), p.1.2), p.2) ∈ torus := by
    intro s
    refine ⟨?_, hp.2⟩
    show (p.1.1.1 * Real.cos s - p.1.1.2 * Real.sin s) ^ 2 +
      (p.1.1.1 * Real.sin s + p.1.1.2 * Real.cos s) ^ 2 = 1 / 4
    have h1 := Real.cos_sq_add_sin_sq s
    have h2 : p.1.1.1 ^ 2 + p.1.1.2 ^ 2 = 1 / 4 := hp.1
    linear_combination (p.1.1.1 ^ 2 + p.1.1.2 ^ 2) * h1 + h2
  have hd : HasDerivAt (fun s : ℝ => (((p.1.1.1 * Real.cos s - p.1.1.2 * Real.sin s,
      p.1.1.1 * Real.sin s + p.1.1.2 * Real.cos s), p.1.2), p.2))
      (((p.1.1.1 * -Real.sin 0 - p.1.1.2 * Real.cos 0,
        p.1.1.1 * Real.cos 0 + p.1.1.2 * -Real.sin 0), 0), 0) 0 :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (HasDerivAt.prodMk
      (((Real.hasDerivAt_cos 0).const_mul _).sub ((Real.hasDerivAt_sin 0).const_mul _))
      (((Real.hasDerivAt_sin 0).const_mul _).add ((Real.hasDerivAt_cos 0).const_mul _)))
      (hasDerivAt_const _ _)) (hasDerivAt_const _ _)
  have h := mem_tangentConeAt_of_hasDerivAt hγ hd
  have e0 : ((((p.1.1.1 * Real.cos 0 - p.1.1.2 * Real.sin 0,
      p.1.1.1 * Real.sin 0 + p.1.1.2 * Real.cos 0), p.1.2), p.2) : ((ℝ × ℝ) × ℝ) × ℝ) = p := by
    simp
  rw [e0] at h
  have e : uVec p = (2 : ℝ) • ((((p.1.1.1 * -Real.sin 0 - p.1.1.2 * Real.cos 0,
      p.1.1.1 * Real.cos 0 + p.1.1.2 * -Real.sin 0), 0), 0) : ((ℝ × ℝ) × ℝ) × ℝ) := by
    ext <;> simp [uVec]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h)

/-- The tangent vector of the second circle is tangent to the torus. -/
theorem vVec_mem_span {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ torus) :
    vVec p ∈ Submodule.span ℝ (tangentConeAt ℝ torus p) := by
  have hγ : ∀ s : ℝ, ((p.1.1, p.1.2 * Real.cos s - (p.2 - 1 / 2) * Real.sin s),
      1 / 2 + (p.1.2 * Real.sin s + (p.2 - 1 / 2) * Real.cos s)) ∈ torus := by
    intro s
    refine ⟨hp.1, ?_⟩
    show (p.1.2 * Real.cos s - (p.2 - 1 / 2) * Real.sin s) ^ 2 +
      (1 / 2 + (p.1.2 * Real.sin s + (p.2 - 1 / 2) * Real.cos s) - 1 / 2) ^ 2 = 1 / 16
    have h1 := Real.cos_sq_add_sin_sq s
    have h2 : p.1.2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16 := hp.2
    linear_combination (p.1.2 ^ 2 + (p.2 - 1 / 2) ^ 2) * h1 + h2
  have hd : HasDerivAt (fun s : ℝ => ((p.1.1, p.1.2 * Real.cos s - (p.2 - 1 / 2) * Real.sin s),
      1 / 2 + (p.1.2 * Real.sin s + (p.2 - 1 / 2) * Real.cos s)))
      ((0, p.1.2 * -Real.sin 0 - (p.2 - 1 / 2) * Real.cos 0),
        p.1.2 * Real.cos 0 + (p.2 - 1 / 2) * -Real.sin 0) 0 :=
    HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const _ _)
      (((Real.hasDerivAt_cos 0).const_mul _).sub ((Real.hasDerivAt_sin 0).const_mul _)))
      ((((Real.hasDerivAt_sin 0).const_mul _).add
        ((Real.hasDerivAt_cos 0).const_mul _)).const_add _)
  have h := mem_tangentConeAt_of_hasDerivAt hγ hd
  have e0 : (((p.1.1, p.1.2 * Real.cos 0 - (p.2 - 1 / 2) * Real.sin 0),
      1 / 2 + (p.1.2 * Real.sin 0 + (p.2 - 1 / 2) * Real.cos 0)) : ((ℝ × ℝ) × ℝ) × ℝ) = p := by
    simp
  rw [e0] at h
  have e : vVec p = (4 : ℝ) • (((0, p.1.2 * -Real.sin 0 - (p.2 - 1 / 2) * Real.cos 0),
      p.1.2 * Real.cos 0 + (p.2 - 1 / 2) * -Real.sin 0) : ((ℝ × ℝ) × ℝ) × ℝ) := by
    ext
    · simp [vVec]
    · simp [vVec]
    · simp [vVec]
      ring
    · simp [vVec]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h)

/-- A tangent vector of the torus is orthogonal to the radii of the two circles. -/
theorem of_mem_tangentConeAt {p w : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ torus)
    (hw : w ∈ tangentConeAt ℝ torus p) :
    p.1.1.1 * w.1.1.1 + p.1.1.2 * w.1.1.2 = 0 ∧ p.1.2 * w.1.2 + (p.2 - 1 / 2) * w.2 = 0 := by
  let A : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
  let B : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ))
  let C : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) ℝ)
  let D : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ℝ) ℝ
  have h1 : HasFDerivWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ℝ => A q ^ 2 + B q ^ 2)
      ((2 • A p ^ (2 - 1)) • A + (2 • B p ^ (2 - 1)) • B) torus p :=
    ((A.hasFDerivAt.pow 2).add (B.hasFDerivAt.pow 2)).hasFDerivWithinAt
  have h1' : HasFDerivWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ℝ => A q ^ 2 + B q ^ 2)
      (0 : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ) torus p :=
    (hasFDerivWithinAt_const (1 / 4 : ℝ) p torus).congr (fun q hq => hq.1) hp.1
  have h2 : HasFDerivWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ℝ => C q ^ 2 + (D q - 1 / 2) ^ 2)
      ((2 • C p ^ (2 - 1)) • C + (2 • (D p - 1 / 2) ^ (2 - 1)) • D) torus p :=
    ((C.hasFDerivAt.pow 2).add ((D.hasFDerivAt.sub_const (1 / 2)).pow 2)).hasFDerivWithinAt
  have h2' : HasFDerivWithinAt (fun q : ((ℝ × ℝ) × ℝ) × ℝ => C q ^ 2 + (D q - 1 / 2) ^ 2)
      (0 : ((ℝ × ℝ) × ℝ) × ℝ →L[ℝ] ℝ) torus p :=
    (hasFDerivWithinAt_const (1 / 16 : ℝ) p torus).congr (fun q hq => hq.2) hp.2
  have e1 := h1.unique_on h1' hw
  have e2 := h2.unique_on h2' hw
  have e1' : 2 * p.1.1.1 * w.1.1.1 + 2 * p.1.1.2 * w.1.1.2 = 0 := by
    simpa [A, B] using e1
  have e2' : 2 * p.1.2 * w.1.2 + 2 * (p.2 - 1 / 2) * w.2 = 0 := by
    simpa [C, D] using e2
  constructor <;> linarith

/-- The tangent plane of the torus at a point is spanned by the tangent vectors of the two
circles. -/
theorem span_tangentConeAt_torus {p : ((ℝ × ℝ) × ℝ) × ℝ} (hp : p ∈ torus) :
    Submodule.span ℝ {uVec p, vVec p} = Submodule.span ℝ (tangentConeAt ℝ torus p) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact uVec_mem_span hp
    · exact vVec_mem_span hp
  · rw [Submodule.span_le]
    intro w hw
    obtain ⟨h1, h2⟩ := of_mem_tangentConeAt hp hw
    have hp1 : p.1.1.1 ^ 2 + p.1.1.2 ^ 2 = 1 / 4 := hp.1
    have hp2 : p.1.2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16 := hp.2
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
    refine ⟨2 * (p.1.1.1 * w.1.1.2 - p.1.1.2 * w.1.1.1),
      4 * (p.1.2 * w.2 - (p.2 - 1 / 2) * w.1.2), ?_⟩
    ext
    · simp only [uVec, vVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      linear_combination (-4 * p.1.1.1) * h1 + (4 * w.1.1.1) * hp1
    · simp only [uVec, vVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
      linear_combination (-4 * p.1.1.2) * h1 + (4 * w.1.1.2) * hp1
    · simp only [uVec, vVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
      linear_combination (-16 * p.1.2) * h2 + (16 * w.1.2) * hp2
    · simp only [uVec, vVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
      linear_combination (-16 * (p.2 - 1 / 2)) * h2 + (16 * w.2) * hp2

/-! ### The orientation of the torus -/

/-- The orientation of the torus by the tangent vectors of its two circles, in this order. -/
noncomputable def orientation : Khovanov.SurfaceOrientation torus where
  toFun p := fun i j =>
    ![(uVec p.1).1.1.1, (uVec p.1).1.1.2, (uVec p.1).1.2, (uVec p.1).2] i *
        ![(vVec p.1).1.1.1, (vVec p.1).1.1.2, (vVec p.1).1.2, (vVec p.1).2] j -
      ![(uVec p.1).1.1.1, (uVec p.1).1.1.2, (uVec p.1).1.2, (uVec p.1).2] j *
        ![(vVec p.1).1.1.1, (vVec p.1).1.1.2, (vVec p.1).1.2, (vVec p.1).2] i
  continuous_toFun := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [uVec, vVec] <;> fun_prop
  exists_frame p := by
    have hp1 : p.1.1.1.1 ^ 2 + p.1.1.1.2 ^ 2 = 1 / 4 := p.2.1
    have hp2 : p.1.1.2 ^ 2 + (p.1.2 - 1 / 2) ^ 2 = 1 / 16 := p.2.2
    refine ⟨uVec p.1, vVec p.1, span_tangentConeAt_torus p.2, rfl, ?_⟩
    simp [Fin.sum_univ_four, uVec, vVec]
    linear_combination (128 * (p.1.1.2 ^ 2 + (p.1.2 - 1 / 2) ^ 2)) * hp1 + 32 * hp2
  locally_graph p := by
    have hp1 : p.1.1.1.1 ^ 2 + p.1.1.1.2 ^ 2 = 1 / 4 := p.2.1
    have hp2 : p.1.1.2 ^ 2 + (p.1.2 - 1 / 2) ^ 2 = 1 / 16 := p.2.2
    have hopen : IsOpen {q : torus × torus |
        0 < p.1.1.1.1 * (q.1.1.1.1.1 + q.2.1.1.1.1) + p.1.1.1.2 * (q.1.1.1.1.2 + q.2.1.1.1.2) ∧
          0 < p.1.1.2 * (q.1.1.1.2 + q.2.1.1.2) +
            (p.1.2 - 1 / 2) * (q.1.1.2 - 1 / 2 + (q.2.1.2 - 1 / 2))} :=
      (isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop))
    filter_upwards [hopen.mem_nhds (show (p, p) ∈ _ from ⟨by nlinarith, by nlinarith⟩)]
      with q hq h
    obtain ⟨hq1, hq2⟩ := hq
    have a1 : q.1.1.1.1.1 ^ 2 + q.1.1.1.1.2 ^ 2 = 1 / 4 := q.1.2.1
    have a2 : q.1.1.1.2 ^ 2 + (q.1.1.2 - 1 / 2) ^ 2 = 1 / 16 := q.1.2.2
    have b1 : q.2.1.1.1.1 ^ 2 + q.2.1.1.1.2 ^ 2 = 1 / 4 := q.2.2.1
    have b2 : q.2.1.1.2 ^ 2 + (q.2.1.2 - 1 / 2) ^ 2 = 1 / 16 := q.2.2.2
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [Fin.sum_univ_four, uVec, vVec] at h0 h1 h2 h3
    have hW : p.1.1.2 * (q.1.1.2 - q.2.1.2) - (p.1.2 - 1 / 2) * (q.1.1.1.2 - q.2.1.1.2) = 0 := by
      linear_combination (p.1.1.1.2 / 2) * h0 - (p.1.1.1.1 / 2) * h1 -
        4 * (p.1.1.2 * (q.1.1.2 - q.2.1.2) - (p.1.2 - 1 / 2) * (q.1.1.1.2 - q.2.1.1.2)) * hp1
    have hZ : p.1.1.1.1 * (q.1.1.1.1.2 - q.2.1.1.1.2) -
        p.1.1.1.2 * (q.1.1.1.1.1 - q.2.1.1.1.1) = 0 := by
      linear_combination (2 * p.1.1.2) * h3 - (2 * (p.1.2 - 1 / 2)) * h2 -
        16 * (p.1.1.1.1 * (q.1.1.1.1.2 - q.2.1.1.1.2) -
          p.1.1.1.2 * (q.1.1.1.1.1 - q.2.1.1.1.1)) * hp2
    have ex : (q.1.1.1.1.1 - q.2.1.1.1.1) * (p.1.1.1.1 * (q.1.1.1.1.1 + q.2.1.1.1.1) +
        p.1.1.1.2 * (q.1.1.1.1.2 + q.2.1.1.1.2)) = 0 := by
      linear_combination p.1.1.1.1 * (a1 - b1) - (q.1.1.1.1.2 + q.2.1.1.1.2) * hZ
    have ey : (q.1.1.1.1.2 - q.2.1.1.1.2) * (p.1.1.1.1 * (q.1.1.1.1.1 + q.2.1.1.1.1) +
        p.1.1.1.2 * (q.1.1.1.1.2 + q.2.1.1.1.2)) = 0 := by
      linear_combination p.1.1.1.2 * (a1 - b1) + (q.1.1.1.1.1 + q.2.1.1.1.1) * hZ
    have ez : (q.1.1.1.2 - q.2.1.1.2) * (p.1.1.2 * (q.1.1.1.2 + q.2.1.1.2) +
        (p.1.2 - 1 / 2) * (q.1.1.2 - 1 / 2 + (q.2.1.2 - 1 / 2))) = 0 := by
      linear_combination p.1.1.2 * (a2 - b2) - (q.1.1.2 - 1 / 2 + (q.2.1.2 - 1 / 2)) * hW
    have et : (q.1.1.2 - q.2.1.2) * (p.1.1.2 * (q.1.1.1.2 + q.2.1.1.2) +
        (p.1.2 - 1 / 2) * (q.1.1.2 - 1 / 2 + (q.2.1.2 - 1 / 2))) = 0 := by
      linear_combination (p.1.2 - 1 / 2) * (a2 - b2) + (q.1.1.1.2 + q.2.1.1.2) * hW
    exact Subtype.ext (Prod.ext (Prod.ext (Prod.ext
      (sub_eq_zero.1 ((mul_eq_zero.1 ex).resolve_right hq1.ne'))
      (sub_eq_zero.1 ((mul_eq_zero.1 ey).resolve_right hq1.ne')))
      (sub_eq_zero.1 ((mul_eq_zero.1 ez).resolve_right hq2.ne')))
      (sub_eq_zero.1 ((mul_eq_zero.1 et).resolve_right hq2.ne')))

end KhovanovRozansky.CliffordTorus

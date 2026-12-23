/-
The end of the middle of a closure over the surface on one side.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Bulk
import Canon.Lemmas.GaugeAnalysis.Closure.EndSurface
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.Manifold.ImplantFamily

/-!
# The ends of the middle of a closure

Over the closed surface on the side `ε` the middle of a closure has an end with the parameter
`s ∈ (0, π / 2)`: on the body of the standard surface `s` is the angle from the bottom or from the
top, far out in the side it is the angle with sine equal to the depth, and the elbow map joins the
two.

## Main definitions

* `GaugeAnalysis.Closure.angle`: the angle `θ` as a function of `s`.
* `GaugeAnalysis.Closure.sideMap`: the end over the side.
* `GaugeAnalysis.Closure.endMap`: the end.

## Main results

* `GaugeAnalysis.Closure.isLocalDiffeomorphAt_endMap`, `GaugeAnalysis.Closure.injOn_endMap`,
  `GaugeAnalysis.Closure.endMap_ne_endMap`: the ends are disjoint open copies of products.
* `GaugeAnalysis.Closure.exists_nhds_endMap_notMem`: they leave every point as `s` goes to `0`.
* `GaugeAnalysis.Closure.nonempty_orientation_endSurface`: the surface is orientable.
-/

open Set Function Filter Topology Real
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace GaugeAnalysis.Closure

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The angle at parameter `s` on the side `ε`: `s` for `ε = 1` and `π - s` for `ε = -1`. -/
def angle (ε s : ℝ) : ℝ := π / 2 - ε * (π / 2 - s)

/-- The elbow turned to the side `ε`. -/
def sideElbow (ε : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := ((elbow v).1, ε * (elbow v).2)

/-- The angle is `s` on the side `1`. -/
@[simp] theorem angle_one (s : ℝ) : angle 1 s = s := by simp [angle]

/-- The angle is `π - s` on the side `-1`. -/
@[simp] theorem angle_neg_one (s : ℝ) : angle (-1) s = π - s := by simp [angle]; ring

/-- The two angles of the parameters in `(0, π / 2)` are in `(0, π)`. -/
theorem angle_mem {ε s : ℝ} (hε : ε * ε = 1) (hs : s ∈ Ioo 0 (π / 2)) :
    angle ε s ∈ Ioo 0 π := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp only [angle_one, angle_neg_one] <;>
    constructor <;> linarith [hs.1, hs.2, Real.pi_pos]

/-- The angle of the angle is the parameter. -/
theorem angle_angle {ε : ℝ} (hε : ε * ε = 1) (s : ℝ) : angle ε (angle ε s) = s := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp

/-- The angle is smooth. -/
theorem contDiff_angle (ε : ℝ) : ContDiff ℝ ∞ (angle ε) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id))

/-- The angle as a diffeomorphism of the line. -/
def angleDiffeomorph {ε : ℝ} (hε : ε * ε = 1) : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := ⟨angle ε, angle ε, angle_angle hε, angle_angle hε⟩
  contMDiff_toFun := (contDiff_angle ε).contMDiff
  contMDiff_invFun := (contDiff_angle ε).contMDiff

/-- Below the middle of the band the turned elbow is elliptic at the angle. -/
theorem sideElbow_eq_elliptic {ε r : ℝ} (hε : ε * ε = 1) (hr : r ≤ 1 / 2) (s : ℝ) :
    sideElbow ε (r, s) = elliptic (r, angle ε s) := by
  simp only [sideElbow, elbow_of_le hr]
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp [elliptic]

/-- The turned elbow is smooth. -/
theorem contDiff_sideElbow (ε : ℝ) : ContDiff ℝ ∞ (sideElbow ε) :=
  contDiff_elbow.fst.prodMk (contDiff_const.mul contDiff_elbow.snd)

/-- The turned elbow has injective differential where the elbow is used. -/
theorem injective_fderiv_sideElbow {ε r s : ℝ} (hε : ε ≠ 0) (hr : 0 < r)
    (hs : s ∈ Ioo (-(π / 2)) (π / 2)) : Injective (fderiv ℝ (sideElbow ε) (r, s)) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : Injective L := fun a b h => by
    simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', Prod.mk.injEq,
      smul_eq_mul] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hε h.2)
  have hd : HasFDerivAt (sideElbow ε) (L.comp (fderiv ℝ elbow (r, s))) (r, s) :=
    L.hasFDerivAt.comp _ (contDiff_elbow.differentiable (by simp) _).hasFDerivAt
  rw [hd.fderiv]
  exact hL.comp (injective_fderiv_elbow hr hs)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (K : BoundaryCollar M) (γ : SuturedManifold o)

open Classical in
/-- The depth and the boundary point of the end over a side, also for negative parameters: the
elbow in the collars and the depth `sin s` elsewhere. -/
def sideCoord (ε : ℝ) (v : ℝ × (𝓡∂ 3).boundary M) : ℝ × (𝓡∂ 3).boundary M :=
  if h : ∃ i p, 0 < p.2 ∧ join γ ε i p = v.2 then
    ((sideElbow ε (h.choose_spec.choose.2, v.1)).1, γ.collarToBoundary h.choose
      (h.choose_spec.choose.1, (sideElbow ε (h.choose_spec.choose.2, v.1)).2))
  else (Real.sin v.1, v.2)

/-- The end over a side, in `M`. -/
def sideMap (ε : ℝ) (v : ℝ × (𝓡∂ 3).boundary M) : M :=
  K.lift (sideCoord γ ε v)

variable {γ} {ε : ℝ} {P : Set M}

/-- The coordinates of the end about an annulus. -/
theorem sideCoord_join (hP : γ.IsSide ε P) (i : Fin γ.numAnnuli) {p : Circle × ℝ} (hp : 0 < p.2)
    (s : ℝ) : sideCoord γ ε (s, join γ ε i p) =
      ((sideElbow ε (p.2, s)).1, γ.collarToBoundary i (p.1, (sideElbow ε (p.2, s)).2)) := by
  have h : ∃ j q, 0 < q.2 ∧ join γ ε j q = join γ ε i p := ⟨i, p, hp, rfl⟩
  rw [sideCoord, dif_pos h]
  obtain ⟨hj, hq⟩ := eq_of_join_eq hP h.choose_spec.choose_spec.1.le hp.le
    h.choose_spec.choose_spec.2
  rw [show h.choose_spec.choose = p from hq, show h.choose = i from hj]

/-- Away from the elbow the depth is `sin s`. -/
theorem sideCoord_far (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : ∀ i p, 0 < p.2 → p.2 < 2 / 3 → join γ ε i p ≠ y) (s : ℝ) :
    sideCoord γ ε (s, y) = (Real.sin s, y) := by
  by_cases h : ∃ i p, 0 < p.2 ∧ join γ ε i p = y
  · obtain ⟨i, p, hp, rfl⟩ := h
    have hge : 2 / 3 ≤ p.2 := not_lt.1 fun hlt => hy i p hp hlt rfl
    obtain ⟨z, r⟩ := p
    rw [sideCoord_join hP i hp, sideElbow, elbow_of_ge hge]
    rfl
  · exact dif_neg h

/-- The end in the coordinates about an annulus. -/
theorem sideMap_join (hP : γ.IsSide ε P) (i : Fin γ.numAnnuli) {p : Circle × ℝ} (hp : 0 < p.2)
    (s : ℝ) : sideMap K γ ε (s, join γ ε i p) = K.arm γ (sideElbow ε) i (p, s) := by
  rw [sideMap, sideCoord_join hP i hp]
  rfl

/-- Away from the elbow the end is the depth `sin s`. -/
theorem sideMap_far (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : ∀ i p, 0 < p.2 → p.2 < 2 / 3 → join γ ε i p ≠ y) (s : ℝ) :
    sideMap K γ ε (s, y) = K.lift (Real.sin s, y) := by
  rw [sideMap, sideCoord_far hP hy]

/-- A point of the end over a point of the side is at depth in `(0, s]` over a point which, if it
is in a collar, is on the side `ε` of the suture, and otherwise is the given point. -/
theorem exists_sideMap_eq_lift (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) :
    ∃ v : ℝ × (𝓡∂ 3).boundary M, sideMap K γ ε (s, y) = K.lift v ∧ 0 < v.1 ∧ v.1 ≤ s ∧
      ((∃ i z t, 0 < ε * t ∧ γ.collarToBoundary i (z, t) = v.2 ∧ ∃ r, 0 < r ∧
          join γ ε i (z, r) = y ∧ (v.1, t) = sideElbow ε (r, s)) ∨
        (v = (Real.sin s, y) ∧ ∀ i p, γ.collarToBoundary i p ≠ y)) := by
  by_cases h : ∃ i p, γ.collarToBoundary i p = y
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
    have h1 : 1 ≤ ε * t := (hP.mem_iff i _).1 hy.1
    have h2 : ε * t ≠ 1 := fun e => hy.2 <| mem_iUnion.2 ⟨i, (z, t), by
      have ht : t = ε := by
        calc t = ε * (ε * t) := by rw [← mul_assoc, hP.sq_eq_one, one_mul]
          _ = ε := by rw [e, mul_one]
      rw [ht]
      exact hP.neg_one_le, rfl⟩
    have hr : 0 < arcosh (ε * t) := Real.arcosh_pos (lt_of_le_of_ne h1 h2.symm)
    have hj : join γ ε i (z, arcosh (ε * t)) = γ.collarToBoundary i (z, t) := by
      rw [join, Real.cosh_arcosh h1, ← mul_assoc, hP.sq_eq_one, one_mul]
    have hs' : s ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    refine ⟨((sideElbow ε (arcosh (ε * t), s)).1,
      γ.collarToBoundary i (z, (sideElbow ε (arcosh (ε * t), s)).2)), ?_, elbow_fst_pos hr hs.1 hs.2,
      (le_abs_self _).trans ((abs_elbow_fst_le hr s).trans (abs_of_pos hs.1).le),
      Or.inl ⟨i, z, _, ?_, rfl, _, hr, hj, rfl⟩⟩
    · rw [← hj, sideMap_join K hP i (p := (z, arcosh (ε * t))) hr, BoundaryCollar.arm_apply]
    · show 0 < ε * (ε * (elbow (arcosh (ε * t), s)).2)
      rw [← mul_assoc, hP.sq_eq_one, one_mul]
      exact elbow_snd_pos hs'
  · refine ⟨(Real.sin s, y), sideMap_far K hP (fun i p _ _ e => h ⟨i, _, e⟩) s,
      Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos]),
      Real.sin_le hs.1.le, Or.inr ⟨rfl, fun i p e => h ⟨i, p, e⟩⟩⟩

/-- The end over the side is in the interior. -/
theorem sideMap_mem_interior (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) :
    sideMap K γ ε (s, y) ∈ (𝓡∂ 3).interior M := by
  obtain ⟨v, hv, hv0, -⟩ := exists_sideMap_eq_lift K hP hy hs
  rw [hv]
  exact K.lift_mem_interior hv0

/-- The end over the side is injective. -/
theorem eq_of_sideMap_eq (hP : γ.IsSide ε P) {y y' : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) (hy' : y' ∈ sideOpen γ P) {s s' : ℝ} (hs : s ∈ Ioo 0 (π / 2))
    (hs' : s' ∈ Ioo 0 (π / 2)) (h : sideMap K γ ε (s, y) = sideMap K γ ε (s', y')) :
    s = s' ∧ y = y' := by
  obtain ⟨v, hv, hv0, -, hvc⟩ := exists_sideMap_eq_lift K hP hy hs
  obtain ⟨w, hw, hw0, -, hwc⟩ := exists_sideMap_eq_lift K hP hy' hs'
  rw [hv, hw] at h
  obtain rfl := K.injOn_lift hv0.le hw0.le h
  rcases hvc with ⟨i, z, t, ht, hc, r, hr, hj, he⟩ | ⟨hveq, hout⟩ <;>
    rcases hwc with ⟨i', z', t', ht', hc', r', hr', hj', he'⟩ | ⟨hweq, hout'⟩
  · obtain ⟨rfl, hzt⟩ := γ.eq_of_collarToBoundary_eq (hc.trans hc'.symm)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
    have hε : ε ≠ 0 := fun e => by simpa [e] using hP.sq_eq_one
    have hmem : ∀ {u : ℝ}, u ∈ Ioo 0 (π / 2) → u ∈ Ioo (-(π / 2)) (π / 2) := fun hu =>
      ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he.symm.trans he')
    have := injOn_elbow (x₁ := (r, s)) (x₂ := (r', s')) ⟨hr, hmem hs⟩ ⟨hr', hmem hs'⟩
      (Prod.ext h1 (mul_left_cancel₀ hε h2))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact ⟨rfl, hj.symm.trans hj'⟩
  · exact absurd (hc.trans (congrArg Prod.snd hweq)) (hout' _ _)
  · exact absurd (hc'.trans (congrArg Prod.snd hveq)) (hout _ _)
  · rw [hveq] at hweq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hweq
    exact ⟨Real.injOn_sin ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩
      ⟨by linarith [hs'.1, Real.pi_pos], hs'.2.le⟩ h1, h2⟩

/-- The ends over the two sides are disjoint. -/
theorem sideMap_ne_sideMap {P' : Set M} (hP : γ.IsSide ε P) (hP' : γ.IsSide (-ε) P')
    (hd : Disjoint P P') {y y' : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ P)
    (hy' : y' ∈ sideOpen γ P') {s s' : ℝ} (hs : s ∈ Ioo 0 (π / 2)) (hs' : s' ∈ Ioo 0 (π / 2)) :
    sideMap K γ ε (s, y) ≠ sideMap K γ (-ε) (s', y') := by
  intro h
  obtain ⟨v, hv, hv0, -, hvc⟩ := exists_sideMap_eq_lift K hP hy hs
  obtain ⟨w, hw, hw0, -, hwc⟩ := exists_sideMap_eq_lift K hP' hy' hs'
  rw [hv, hw] at h
  obtain rfl := K.injOn_lift hv0.le hw0.le h
  rcases hvc with ⟨i, z, t, ht, hc, -⟩ | ⟨hveq, hout⟩ <;>
    rcases hwc with ⟨i', z', t', ht', hc', -⟩ | ⟨hweq, hout'⟩
  · obtain ⟨-, hzt⟩ := γ.eq_of_collarToBoundary_eq (hc.trans hc'.symm)
    obtain ⟨-, rfl⟩ := Prod.mk.inj hzt
    linarith
  · exact hout' _ _ (hc.trans (congrArg Prod.snd hweq))
  · exact hout _ _ (hc'.trans (congrArg Prod.snd hveq))
  · exact hd.ne_of_mem hy.1 hy'.1
      (congrArg Subtype.val ((congrArg Prod.snd hveq).symm.trans (congrArg Prod.snd hweq)))

/-- Where the end over the side meets the elliptic coordinates it is glued to the angle. -/
theorem eq_angle_of_arm_eq_sideMap (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s θ : ℝ} (hs : s ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    {i : Fin γ.numAnnuli} {p : Circle × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) (1 / 2))
    (h : K.arm γ elliptic i (p, θ) = sideMap K γ ε (s, y)) :
    θ = angle ε s ∧ y = join γ ε i p := by
  obtain ⟨v, hv, hv0, -, hvc⟩ := exists_sideMap_eq_lift K hP hy hs
  obtain ⟨z, ρ⟩ := p
  rw [hv, BoundaryCollar.arm_apply] at h
  have h' := K.injOn_lift (x₁ := ((elliptic (ρ, θ)).1, γ.collarToBoundary i
    (z, (elliptic (ρ, θ)).2))) (elliptic_fst_pos hp.1 hθ).le hv0.le h
  rcases hvc with ⟨i', z', t, ht, hc, r, hr, hj, he⟩ | ⟨hveq, hout⟩
  swap
  · exact absurd ((congrArg Prod.snd h').trans (congrArg Prod.snd hveq)) (hout _ _)
  obtain ⟨rfl, hzt⟩ := γ.eq_of_collarToBoundary_eq (hc.trans (congrArg Prod.snd h').symm)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzt
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  -- the sign of the height fixes the side of the angle
  have hu : angle ε θ ∈ Ioo 0 (π / 2) := by
    have hc' : 0 < ε * Real.cos θ := by
      have : ε * (cosh ρ * Real.cos θ) = cosh ρ * (ε * Real.cos θ) := by ring
      rw [show (elliptic (ρ, θ)).2 = cosh ρ * Real.cos θ from rfl, this] at ht
      exact (pos_iff_pos_of_mul_pos ht).1 (Real.cosh_pos ρ)
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl
    · rw [angle_one]
      refine ⟨hθ.1, not_le.1 fun hle => ?_⟩
      have := Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hθ.2, Real.pi_pos])
      linarith
    · rw [angle_neg_one]
      refine ⟨by linarith [hθ.2], not_le.1 fun hle => ?_⟩
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ)
        (by linarith [hθ.1, Real.pi_pos]) (by linarith)
      linarith
  have hmem : ∀ {u : ℝ}, u ∈ Ioo 0 (π / 2) → u ∈ Ioo (-(π / 2)) (π / 2) := fun hu =>
    ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have key : sideElbow ε (r, s) = sideElbow ε (ρ, angle ε θ) := by
    rw [sideElbow_eq_elliptic hP.sq_eq_one hp.2.le, angle_angle hP.sq_eq_one, ← he]
    exact Prod.ext (congrArg Prod.fst h').symm rfl
  obtain ⟨k1, k2⟩ := Prod.mk.inj key
  have hε : ε ≠ 0 := fun e => by simpa [e] using hP.sq_eq_one
  have := injOn_elbow (x₁ := (r, s)) (x₂ := (ρ, angle ε θ)) ⟨hr, hmem hs⟩ ⟨hp.1, hmem hu⟩
    (Prod.ext k1 (mul_left_cancel₀ hε k2))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  exact ⟨(angle_angle hP.sq_eq_one θ).symm, hj.symm⟩

/-- The coordinates of the end are a local diffeomorphism, also at parameter zero. -/
theorem isLocalDiffeomorphAt_sideCoord (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo (-(π / 2)) (π / 2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (sideCoord γ ε)
      (s, y) := by
  have hε : ε ≠ 0 := fun e => by simpa [e] using hP.sq_eq_one
  by_cases h : ∃ i p, 0 < p.2 ∧ join γ ε i p = y
  · obtain ⟨i, p, hp, rfl⟩ := h
    let sw : Diffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ((Circle × ℝ) × ℝ) (ℝ × (Circle × ℝ)) ∞ :=
      Diffeomorph.prodComm _ _ _ _ _
    have hj : IsLocalDiffeomorphAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun u : (Circle × ℝ) × ℝ => (u.2, join γ ε i u.1)) (p, s) :=
      (sw.isLocalDiffeomorph (p, s)).comp _ _
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          (isLocalDiffeomorphAt_join hε i hp.ne'))
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := sideCoord γ ε)
      (w := (p, s)) hj ((isLocalDiffeomorphAt_planarLift (contDiff_sideElbow ε) (p := (p, s))
        (injective_fderiv_sideElbow (s := s) hε hp hs)).comp _ _
        (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _).prodMap
          (γ.isLocalDiffeomorph_collarToBoundary i _))) ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).mem_nhds
      (show 0 < ((p, s) : (Circle × ℝ) × ℝ).1.2 from hp)] with u hu
    exact sideCoord_join hP i hu u.2
  · -- a neighbourhood where the depth is `sin s`
    let C : Set ((𝓡∂ 3).boundary M) := ⋃ i, join γ ε i '' (univ ×ˢ Icc (0 : ℝ) (2 / 3))
    have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod isCompact_Icc).image ((γ.contMDiff_collarToBoundary i).continuous.comp
        (continuous_fst.prodMk (continuous_const.mul
          (Real.continuous_cosh.comp continuous_snd))))).isClosed
    have hyC : y ∉ C := by
      simp only [C, mem_iUnion, mem_image, not_exists, not_and]
      rintro i p hp rfl
      rcases hp.2.1.lt_or_eq with hlt | heq
      · exact h ⟨i, p, hlt, rfl⟩
      · exact hy.2 (mem_iUnion.2 ⟨i, (p.1, ε * cosh p.2), by
          show ε * cosh p.2 ∈ Icc (-1 : ℝ) 1
          rw [← heq, Real.cosh_zero, mul_one]
          exact hP.neg_one_le, rfl⟩)
    have hsin : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sin s := by
      have hb : Bijective (ContinuousLinearMap.toSpanSingleton ℝ (Real.cos s)) := by
        have hne : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo hs).ne'
        refine ⟨fun a b e => mul_right_cancel₀ hne (by simpa using e),
          fun b => ⟨b / Real.cos s, ?_⟩⟩
        rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, div_mul_cancel₀ _ hne]
      exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun r => Real.contDiff_sin.contDiffAt)
        (Real.hasDerivAt_sin s).hasFDerivAt hb
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hsin.prodMap ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph y)) ?_
    filter_upwards [(hC.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (s, y).2 ∈ Cᶜ from hyC)] with u hu
    exact (sideCoord_far hP (fun i p hp hp' e =>
      hu (mem_iUnion.2 ⟨i, p, ⟨trivial, hp.le, hp'.le⟩, e⟩)) u.1).symm

/-- The depth of the end has the sign of the parameter and the end starts at the side. -/
theorem sideCoord_fst (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M} {s : ℝ}
    (hs : s ∈ Ioo (-(π / 2)) (π / 2)) :
    (0 < s → 0 < (sideCoord γ ε (s, y)).1) ∧ (s < 0 → (sideCoord γ ε (s, y)).1 < 0) ∧
      sideCoord γ ε (0, y) = (0, y) := by
  by_cases h : ∃ i p, 0 < p.2 ∧ join γ ε i p = y
  · obtain ⟨i, p, hp, rfl⟩ := h
    rw [sideCoord_join hP i hp, sideCoord_join hP i hp]
    refine ⟨fun h0 => elbow_fst_pos hp h0 hs.2, fun h0 => ?_, ?_⟩
    · exact mul_neg_of_pos_of_neg (width_pos hp)
        (Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [hs.1, Real.pi_pos]))
    · simp [sideElbow, elbow, join]
  · have hf : ∀ t, sideCoord γ ε (t, y) = (Real.sin t, y) := fun t =>
      sideCoord_far hP (fun i p hp _ e => h ⟨i, p, hp, e⟩) t
    rw [hf, hf, Real.sin_zero]
    exact ⟨fun h0 => Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [hs.2, Real.pi_pos]),
      fun h0 => Real.sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [hs.1, Real.pi_pos]), rfl⟩

/-- The end over the side is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sideMap (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ (sideMap K γ ε) (s, y) := by
  have hs' : s ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  exact (isLocalDiffeomorphAt_sideCoord hP hy hs').comp _ _
    (K.isLocalDiffeomorphAt_lift ((sideCoord_fst hP (y := y) hs').1 hs.1))

variable {g : ℕ} {d : Discs g γ.numAnnuli} {K} (B : Bulk K γ d) (E : EndSurface γ ε P d)

open Classical in
/-- The end of the middle over the surface on the side. -/
def endMap (u : ℝ × E.S) : B.W :=
  if h : ∃ y ∈ sideOpen γ P, E.kA y = u.2 then B.jA (sideMap K γ ε (u.1, h.choose))
  else B.jB (((E.cover u.2).resolve_left h).choose, angle ε u.1)

/-- The end over the side. -/
theorem endMap_kA {y : (𝓡∂ 3).boundary M} (hy : y ∈ sideOpen γ P) (s : ℝ) :
    endMap B E (s, E.kA y) = B.jA (sideMap K γ ε (s, y)) := by
  have h : ∃ y' ∈ sideOpen γ P, E.kA y' = E.kA y := ⟨y, hy, rfl⟩
  rw [endMap, dif_pos h, show h.choose = y from E.injOn_kA h.choose_spec.1 hy h.choose_spec.2]

/-- The end over the punctured standard surface. -/
theorem endMap_kB (hP : γ.IsSide ε P) {q : Surface.standard g} (hq : q ∈ d.punctured) {s : ℝ}
    (hs : s ∈ Ioo 0 (π / 2)) : endMap B E (s, E.kB q) = B.jB (q, angle ε s) := by
  by_cases h : ∃ y ∈ sideOpen γ P, E.kA y = E.kB q
  · obtain ⟨y, hy, hyq⟩ := h
    rw [← hyq, endMap_kA B E hy]
    obtain ⟨i, p, hp, rfl, rfl⟩ := (E.eq_iff y hy q hq).1 hyq
    refine (B.eq_iff _ (sideMap_mem_interior K hP hy hs) _
      ⟨hq, angle_mem hP.sq_eq_one hs⟩).2 ⟨i, p, hp, rfl, ?_⟩
    obtain ⟨z, r⟩ := p
    rw [sideMap_join K hP i (p := (z, r)) hp.1, BoundaryCollar.arm_apply,
      BoundaryCollar.arm_apply, sideElbow_eq_elliptic hP.sq_eq_one hp.2.le]
  · have h' : ∃ q' ∈ d.punctured, E.kB q' = E.kB q := ⟨q, hq, rfl⟩
    rw [endMap, dif_neg h,
      show ((E.cover (E.kB q)).resolve_left h).choose = q from
        E.injOn_kB h'.choose_spec.1 hq h'.choose_spec.2]

/-- The end over the side meets the chart of the product only over glued points at the angle. -/
theorem eq_angle_of_jA_eq_jB (hP : γ.IsSide ε P) {y : (𝓡∂ 3).boundary M}
    (hy : y ∈ sideOpen γ P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2)) {q : Surface.standard g} {θ : ℝ}
    (hq : (q, θ) ∈ d.slab) (h : B.jA (sideMap K γ ε (s, y)) = B.jB (q, θ)) :
    θ = angle ε s ∧ E.kA y = E.kB q := by
  obtain ⟨i, p, hp, hqp, hm⟩ := (B.eq_iff _ (sideMap_mem_interior K hP hy hs) _ hq).1 h
  obtain ⟨hθ, hyj⟩ := eq_angle_of_arm_eq_sideMap K hP hy hs hq.2 hp hm
  exact ⟨hθ, (E.eq_iff y hy q hq.1).2 ⟨i, p, hp, hqp, hyj⟩⟩

/-- The end is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_endMap (hP : γ.IsSide ε P) {s : ℝ} (hs : s ∈ Ioo 0 (π / 2))
    (x : E.S) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (endMap B E) (s, x) := by
  have hI : ∀ᶠ u : ℝ in 𝓝 s, u ∈ Ioo 0 (π / 2) := isOpen_Ioo.mem_nhds hs
  rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := fun u : ℝ × (𝓡∂ 3).boundary M => (u.1, E.kA u.2)) (w := (s, y))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
        (E.isLocalDiffeomorphAt_kA y hy))
      ((isLocalDiffeomorphAt_sideMap K hP hy hs).comp _ _
        (B.isLocalDiffeomorphAt_jA _ (sideMap_mem_interior K hP hy hs))) ?_
    filter_upwards [((isOpen_sideOpen hP).preimage continuous_snd).mem_nhds
      (show (s, y).2 ∈ sideOpen γ P from hy)] with u hu
    exact endMap_kA B E hu u.1
  · let sw : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (ℝ × Surface.standard g) (Surface.standard g × ℝ) ∞ := Diffeomorph.prodComm _ _ _ _ _
    have hB := (((angleDiffeomorph hP.sq_eq_one).isLocalDiffeomorph s).prodMap
      ((Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph q)).comp _ _ (sw.isLocalDiffeomorph _)
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := fun u : ℝ × Surface.standard g => (u.1, E.kB u.2)) (w := (s, q))
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
        (E.isLocalDiffeomorphAt_kB q hq))
      (hB.comp _ _ (B.isLocalDiffeomorphAt_jB _ ⟨hq, angle_mem hP.sq_eq_one hs⟩)) ?_
    filter_upwards [(d.punctured.isOpen.preimage continuous_snd).mem_nhds
      (show (s, q).2 ∈ d.punctured from hq),
      continuous_fst.continuousAt.eventually hI] with u hu hu'
    exact endMap_kB B E hP hu hu'

/-- The end is injective. -/
theorem injOn_endMap (hP : γ.IsSide ε P) : InjOn (endMap B E) (Ioo 0 (π / 2) ×ˢ univ) := by
  have hinv : ∀ {a b : ℝ}, angle ε a = angle ε b → a = b := fun h => by
    simpa [angle_angle hP.sq_eq_one] using congrArg (angle ε) h
  rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨s', x'⟩ ⟨hs', -⟩ h
  rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    rcases E.cover x' with ⟨y', hy', rfl⟩ | ⟨q', hq', rfl⟩
  · rw [endMap_kA B E hy, endMap_kA B E hy'] at h
    obtain ⟨rfl, rfl⟩ := eq_of_sideMap_eq K hP hy hy' hs hs'
      (B.injOn_jA (sideMap_mem_interior K hP hy hs) (sideMap_mem_interior K hP hy' hs') h)
    rfl
  · rw [endMap_kA B E hy, endMap_kB B E hP hq' hs'] at h
    obtain ⟨ha, he⟩ := eq_angle_of_jA_eq_jB B E hP hy hs
      ⟨hq', angle_mem hP.sq_eq_one hs'⟩ h
    exact Prod.ext (hinv ha).symm he
  · rw [endMap_kA B E hy', endMap_kB B E hP hq hs] at h
    obtain ⟨ha, he⟩ := eq_angle_of_jA_eq_jB B E hP hy' hs'
      ⟨hq, angle_mem hP.sq_eq_one hs⟩ h.symm
    exact Prod.ext (hinv ha) he.symm
  · rw [endMap_kB B E hP hq hs, endMap_kB B E hP hq' hs'] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (B.injOn_jB ⟨hq, angle_mem hP.sq_eq_one hs⟩
      ⟨hq', angle_mem hP.sq_eq_one hs'⟩ h)
    exact Prod.ext (hinv h2) (congrArg E.kB h1)

/-- The ends over the two sides are disjoint. -/
theorem endMap_ne_endMap {P' : Set M} (E' : EndSurface γ (-ε) P' d) (hP : γ.IsSide ε P)
    (hP' : γ.IsSide (-ε) P') (hd : Disjoint P P') {s s' : ℝ} (hs : s ∈ Ioo 0 (π / 2))
    (hs' : s' ∈ Ioo 0 (π / 2)) (x : E.S) (x' : E'.S) :
    endMap B E (s, x) ≠ endMap B E' (s', x') := by
  have hne : ∀ {a b : ℝ}, a ∈ Ioo 0 (π / 2) → b ∈ Ioo 0 (π / 2) →
      angle ε a ≠ angle (-ε) b := fun ha hb e => by
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl
    · simp at e; linarith [ha.2, hb.2]
    · simp at e; linarith [ha.2, hb.2]
  intro h
  rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩ <;>
    rcases E'.cover x' with ⟨y', hy', rfl⟩ | ⟨q', hq', rfl⟩
  · rw [endMap_kA B E hy, endMap_kA B E' hy'] at h
    exact sideMap_ne_sideMap K hP hP' hd hy hy' hs hs'
      (B.injOn_jA (sideMap_mem_interior K hP hy hs) (sideMap_mem_interior K hP' hy' hs') h)
  · rw [endMap_kA B E hy, endMap_kB B E' hP' hq' hs'] at h
    exact hne hs hs' (eq_angle_of_jA_eq_jB B E hP hy hs
      ⟨hq', angle_mem hP'.sq_eq_one hs'⟩ h).1.symm
  · rw [endMap_kA B E' hy', endMap_kB B E hP hq hs] at h
    exact hne hs hs' (eq_angle_of_jA_eq_jB B E' hP' hy' hs'
      ⟨hq, angle_mem hP.sq_eq_one hs⟩ h.symm).1
  · rw [endMap_kB B E hP hq hs, endMap_kB B E' hP' hq' hs'] at h
    exact hne hs hs' (Prod.mk.inj (B.injOn_jB ⟨hq, angle_mem hP.sq_eq_one hs⟩
      ⟨hq', angle_mem hP'.sq_eq_one hs'⟩ h)).2

/-- As the parameter goes to zero the end leaves every point of the middle. -/
theorem exists_nhds_endMap_notMem (hP : γ.IsSide ε P) (w : B.W) :
    ∃ V : Set B.W, IsOpen V ∧ w ∈ V ∧ ∃ δ > 0, ∀ s ∈ Ioo 0 δ, ∀ x,
      s < π / 2 → endMap B E (s, x) ∉ V := by
  rcases B.cover w with ⟨m, hm, rfl⟩ | ⟨⟨q₀, θ₀⟩, hq₀, rfl⟩
  · obtain ⟨δ, hδ, hδm⟩ : ∃ δ > 0, m ∉ K.lift '' (Icc 0 δ ×ˢ univ) := by
      by_cases h : m ∈ K.lift '' (Ici 0 ×ˢ univ)
      · obtain ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩ := h
        have ha0 : 0 < a := lt_of_le_of_ne ha fun h0 => by
          rw [← h0, K.lift_zero] at hm
          exact ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hm b.2 rfl
        refine ⟨a / 2, by linarith, ?_⟩
        rintro ⟨v, ⟨hv, -⟩, hv'⟩
        have := K.injOn_lift (x₂ := (a, b)) hv.1 ha hv'
        subst this
        linarith [hv.2]
      · exact ⟨1, one_pos, fun ⟨v, ⟨hv, _⟩, hv'⟩ => h ⟨v, ⟨hv.1, trivial⟩, hv'⟩⟩
    let O : Set M := (𝓡∂ 3).interior M ∩ (K.lift '' (Icc 0 δ ×ˢ univ))ᶜ
    refine ⟨B.jA '' O, ?_, ⟨m, ⟨hm, hδm⟩, rfl⟩, δ, hδ, ?_⟩
    · exact Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt
        ((ModelWithCorners.isOpen_interior (n := ∞) (by simp)).inter
          (K.isClosed_lift_image δ).isOpen_compl)
        fun z hz => B.isLocalDiffeomorphAt_jA z hz.1
    rintro s hs x hsπ ⟨m', ⟨hm', hmO⟩, he⟩
    refine hmO ?_
    rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [endMap_kA B E hy] at he
      obtain rfl := B.injOn_jA hm' (sideMap_mem_interior K hP hy ⟨hs.1, hsπ⟩) he
      obtain ⟨v, hv, hv0, hvs, -⟩ := exists_sideMap_eq_lift K hP hy ⟨hs.1, hsπ⟩
      exact ⟨v, ⟨⟨hv0.le, hvs.trans hs.2.le⟩, trivial⟩, hv.symm⟩
    · rw [endMap_kB B E hP hq ⟨hs.1, hsπ⟩] at he
      obtain ⟨i, ⟨z, r⟩, hp, -, hm''⟩ :=
        (B.eq_iff m' hm' _ ⟨hq, angle_mem hP.sq_eq_one ⟨hs.1, hsπ⟩⟩).1 he
      rw [BoundaryCollar.arm_apply, ← sideElbow_eq_elliptic hP.sq_eq_one hp.2.le] at hm''
      exact ⟨_, ⟨⟨(elbow_fst_pos hp.1 hs.1 hsπ).le,
        ((le_abs_self _).trans (abs_elbow_fst_le hp.1 s)).trans
          ((abs_of_pos hs.1).le.trans hs.2.le)⟩, trivial⟩, hm''⟩
  · obtain ⟨hq₀', hθ₀⟩ := hq₀
    let δ : ℝ := min (θ₀ / 2) ((π - θ₀) / 2)
    let O : Set (Surface.standard g × ℝ) :=
      (d.punctured : Set (Surface.standard g)) ×ˢ Ioo (θ₀ / 2) ((π + θ₀) / 2)
    have hO : O ⊆ d.slab := fun u hu =>
      ⟨hu.1, by linarith [hu.2.1, hθ₀.1], by linarith [hu.2.2, hθ₀.2]⟩
    refine ⟨B.jB '' O, ?_, ⟨(q₀, θ₀), ⟨hq₀', by linarith [hθ₀.1], by linarith [hθ₀.2]⟩, rfl⟩,
      δ, lt_min (by linarith [hθ₀.1]) (by linarith [hθ₀.2]), ?_⟩
    · exact Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt
        (d.punctured.isOpen.prod isOpen_Ioo) fun z hz => B.isLocalDiffeomorphAt_jB z (hO hz)
    rintro s hs x hsπ ⟨⟨q, θ⟩, hu, he⟩
    have hθ : θ = angle ε s := by
      rcases E.cover x with ⟨y, hy, rfl⟩ | ⟨q', hq', rfl⟩
      · rw [endMap_kA B E hy] at he
        exact (eq_angle_of_jA_eq_jB B E hP hy ⟨hs.1, hsπ⟩ (hO hu) he.symm).1
      · rw [endMap_kB B E hP hq' ⟨hs.1, hsπ⟩] at he
        exact (Prod.mk.inj (B.injOn_jB (hO hu)
          ⟨hq', angle_mem hP.sq_eq_one ⟨hs.1, hsπ⟩⟩ he)).2
    obtain ⟨-, h1, h2⟩ := hu
    have hs1 : s < θ₀ / 2 := hs.2.trans_le (min_le_left _ _)
    have hs2 : s < (π - θ₀) / 2 := hs.2.trans_le (min_le_right _ _)
    rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl
    · rw [angle_one] at hθ; linarith
    · rw [angle_neg_one] at hθ; linarith

/-- The surface on a side is orientable, as a slice of its end. -/
theorem nonempty_orientation_endSurface (B : Bulk K γ d) (hP : γ.IsSide ε P) :
    Nonempty (Manifold.Orientation (𝓡 2) E.S) := by
  let V : TopologicalSpace.Opens (ℝ × E.S) :=
    ⟨Ioo 0 (π / 2) ×ˢ univ, isOpen_Ioo.prod isOpen_univ⟩
  have hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞
      (fun u : V => endMap B E (u : ℝ × E.S)) := fun u =>
    (Manifold.isLocalDiffeomorph_subtype_val V u).comp _ _
      (isLocalDiffeomorphAt_endMap B E hP u.2.1 _)
  obtain ⟨oV, -⟩ := Manifold.Orientation.existsUnique_preserves B.orientation
    (hd.contMDiff.of_le (by simp)) fun u => (hd u).bijective_mfderiv (by simp)
  obtain ⟨oS, -⟩ := Manifold.exists_orientation_slice V oV (π / 4)
    (fun x => ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩)
    ((Module.finBasis ℝ ℝ).orientation)
  exact ⟨oS⟩

end GaugeAnalysis.Closure

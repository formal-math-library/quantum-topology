/-
The self-intersection map of a planar surface by the self-crossings of transverse paths.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcSelfCrossings
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ClosedUp
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.SelfCrossingWords

/-!
# The self-intersection map by self-crossings

The self-intersection map of a planar surface, given by its product rule and its values on a
standard system, is minus the sum over the self-crossings on every immersed path from the side
point to the base point that starts inwards, stops outwards and makes half a turn clockwise.  Every
further turn counts a trivial loop.

## Main results

* `FurtherTheory.GoldmanTuraev.eventually_mu_eq_neg_selfCrossingSum_sub`: any number of turns.
* `FurtherTheory.GoldmanTuraev.eventually_mu_eq_neg_selfCrossingSum`: half a turn.
-/

open Set Filter Topology
open scoped Real
open FreeGroup (of)
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap _root_.GoldmanTuraev.PlanarSurface

variable {n : ℕ} {P : PlanarSurface n}

variable {K : Type*} [Field K] [CharZero K] {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ)
  {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)
  {μ : P.Pi → (Goldman.FreeLoopClass P.carrier × P.Pi →₀ K)}
  (hμ : ∀ x y, μ (x * y) = Finsupp.mapDomain (fun q => (q.1, q.2 * y)) (μ x) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (μ y) +
      Finsupp.mapDomain (fun q => (P.classOf q.1, q.2)) (κ x y))
  (hμ0 : ∀ i, μ (γ i) = 0)

include hγ hl hr hof hμ hμ0

/-- **The self-intersection map by self-crossings**: on an immersed path from the side point to the
base point with transverse self-crossings that starts inwards, stops outwards and turns `q - 1 / 2`
times, `μ` is minus the sum over the self-crossings and `q` times the trivial loop beside the
path. -/
theorem eventually_mu_eq_neg_selfCrossingSum_sub :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (c : Path (P.sidePoint δ) P.basePoint) (q : ℤ), IsImmersedPath c →
      (∃ r : ℝ, 0 < r ∧ velocity c 0 = r • (P.centre - P.basePoint)) →
      (∃ r : ℝ, 0 < r ∧ velocity c 1 = -(r • (P.centre - P.basePoint))) →
      rotationNumber (velocity c) 0 1 = q - 1 / 2 → IsSelfTransverse c →
        μ (element ((P.sideArc δ).symm.trans c)) = -selfCrossingSum K c -
          (q : K) • Finsupp.single (P.classOf 1, element ((P.sideArc δ).symm.trans c)) 1 := by
  obtain ⟨θ, lo, hi, hb, hlh, hrays⟩ := exists_baseRays P
  filter_upwards [Ioo_mem_nhdsGT hb.1] with δ hδ c q hc hv₀ hv₁ hrot hself
  obtain ⟨r₀, hr₀, hv₀⟩ := hv₀
  obtain ⟨r₁, hr₁, hv₁⟩ := hv₁
  set b := P.baseAngle + θ
  have hpi := hb.2
  have hpi' := Real.pi_pos
  let X : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => place P θ (c.extend t)
  let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => turn θ (velocity c t)
  have hXV : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (V t) t := fun t ht => hasDerivAt_place hc θ ht
  have hX : Continuous X :=
    (place P θ).continuous.comp (continuous_subtype_val.comp c.continuous_extend)
  have hV : ContinuousOn V (Icc 0 1) := (turn θ).continuous.comp_continuousOn
    (hc.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, V t ≠ 0 := fun t ht =>
    (LinearIsometryEquiv.map_eq_zero_iff _).not.2 (hc.2 ⟨t, ht⟩)
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≠ t → X s = X t →
      s ∈ Ioo (0 : ℝ) 1 ∧ planeDet (V s) (V t) ≠ 0 := by
    intro s hs t ht hst h
    have h' : c ⟨s, hs⟩ = c ⟨t, ht⟩ := by
      rw [← Path.extend_extends' c, ← Path.extend_extends' c]
      exact Subtype.ext ((place P θ).injective h)
    obtain ⟨h1, h2⟩ := hself _ _ (fun e => hst (congrArg Subtype.val e)) h'
    refine ⟨h1, fun h0 => h2 ?_⟩
    have h0' : planeDet (turn θ (velocity c s)) (turn θ (velocity c t)) = 0 := h0
    rw [planeDet_turn] at h0'
    simp [localSign, h0']
  have hfin := finite_self_crossings hX hXV hV hne hcross
  choose x hx hxbad hreg using fun k => exists_transverse_abscissa (fun _ : Unit => hXV)
    (hfin.image fun z => X z.1 0) (hlh k)
  obtain ⟨B, hB⟩ := hrays x hx
  -- the base points
  have hcirc : ∀ a, place P θ (circlePoint P.centre P.radius (P.baseAngle - a)) =
      circlePoint P.centre P.radius (b - a) := fun a => by
    rw [place_circlePoint]
    congr 1
    ring
  have hbase : place P θ P.basePoint = circlePoint P.centre P.radius b := by
    simpa [PlanarSurface.basePoint] using hcirc 0
  have hX0 : X 0 = circlePoint P.centre P.radius (b - δ) := by
    show place P θ (c.extend 0) = _
    rw [c.extend_zero]
    exact hcirc δ
  have hX1 : X 1 = circlePoint P.centre P.radius b := by simpa [X] using hbase
  have hfirst : ∀ a, circlePoint P.centre P.radius a 0 = P.centre 0 + P.radius * Real.cos a :=
    fun a => by simp [circlePoint]
  have hν : ∀ t, (B.map (P.sideArc δ t)).1 ∈ B.rays.slit := fun t k hk => by
    have h1 := B.foot_lt k
    have h2 : Real.cos b ≤ Real.cos (b - (1 - t) * δ) := Real.cos_le_cos_of_nonneg_of_le_pi
      (by nlinarith [hδ.1, hδ.2, t.2.1, t.2.2]) (by linarith) (by nlinarith [hδ.1, t.2.2])
    rw [B.map_apply, show place P θ (P.sideArc δ t) = _ from hcirc _, hfirst] at hk
    rw [hbase, hfirst, ← hk] at h1
    exact absurd h1 (by nlinarith [P.radius_pos])
  have hturn : ∀ r : ℝ, turn θ (r • (P.centre - P.basePoint)) = r • (P.centre - X 1) := fun r => by
    rw [map_smul, ← neg_sub, map_neg]
    congr 1
    simp [X, place]
  obtain ⟨Y⟩ := exists_closedUp P.radius_pos hb hδ hr₀ hr₁ hX.continuousOn hV hXV hX0 hX1
    ((congrArg (turn θ) hv₀).trans (hturn r₀))
    ((congrArg (turn θ) hv₁).trans ((map_neg _ _).trans (congrArg Neg.neg (hturn r₁))))
  have hends : ∀ t ∈ ({0, 1} : Set ℝ), X t ∈ B.rays.slit := by
    rintro t (rfl | rfl)
    · simpa [X, ← B.map_apply] using hν 0
    · simpa [X, ← B.map_apply] using hν 1
  have hfoot : ∀ k, B.rays.foot k ∈ Metric.closedBall P.centre P.radius ∧
      B.rays.foot k 0 < X 1 0 := fun k =>
    ⟨Metric.ball_subset_closedBall (B.foot_mem k), by simpa [X] using B.foot_lt k⟩
  have hray : ∀ t ∈ Icc (0 : ℝ) 1, X t ∉ B.rays.slit → t ∈ Ioo (0 : ℝ) 1 ∧ ∃ k, X t 0 = x k :=
    fun t ht h => by
      refine ⟨⟨ht.1.lt_of_ne fun e => h (hends t (by simp [← e])),
        ht.2.lt_of_ne fun e => h (hends t (by simp [e]))⟩, ?_⟩
      obtain ⟨k, hk, -⟩ : ∃ k, X t 0 = B.rays.foot k 0 ∧ B.rays.foot k 1 ≤ X t 1 := by
        simpa [Rays.slit] using h
      exact ⟨k, hk.trans (hB k)⟩
  have hZ : ∀ z, z ∈ hfin.toFinset ↔ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ z.1 < z.2 ∧
      X z.1 = X z.2 := fun z => hfin.mem_toFinset
  have hin : ∀ z ∈ hfin.toFinset, z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ X z.1 ∈ B.rays.slit ∧
      planeDet (V z.1) (V z.2) ≠ 0 := fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hZ z).1 hz
      refine ⟨⟨(hcross _ h1 _ h2 h3.ne h4).1, (hcross _ h2 _ h1 h3.ne' h4.symm).1⟩,
        by_contra fun h => ?_, (hcross _ h1 _ h2 h3.ne h4).2⟩
      obtain ⟨-, k, hk⟩ := hray _ h1 h
      exact hxbad k ⟨z, hfin.mem_toFinset.1 hz, hk⟩
  -- the angle
  obtain ⟨φ, hφ⟩ := exists_isAngleOn zero_le_one (hc.1.continuousOn_derivWithin
    (uniqueDiffOn_Icc zero_lt_one) (by simp)) fun t ht => hc.2 ⟨t, ht⟩
  have hrot' := rotationNumber_eq zero_le_one (fun t ht => hc.2 ⟨t, ht⟩) hφ
  obtain ⟨w, a, idx, hidx, hsum⟩ := Y.exists_sum_self_crossings K
    (fun t _ => ⟨by simp [X, ← B.map_apply],
      Metric.mem_closedBall.2 (dist_place_le _ θ)⟩) hne
    (fun t ht h => by
      obtain ⟨h1, k, hk⟩ := hray t ht h
      exact hreg k () t h1 hk)
    hfoot hfin.toFinset hZ hin (ψ := fun t => φ t + θ) (q := q)
    ⟨hφ.1.add continuousOn_const, fun t ht => by
      show turn θ (velocity c t) = ‖turn θ (velocity c t)‖ • _
      rw [LinearIsometryEquiv.norm_map, ← turn_cos_sin, ← map_smul]
      exact congrArg (turn θ) (hφ.2 t ht)⟩
    (by
      have h := hrot'.symm.trans hrot
      field_simp at h
      linarith)
  have hword := coords_element_of_arcCrossings B hν a
  choose j hj using B.hole
  have hμw := mu_symm_eq hγ hj B.outer hl hr hof hμ hμ0 (FreeGroup.mk w)
  rw [← hword, B.coords.symm_apply_apply] at hμw
  rw [hμw, selfCrossingSum_eq_mapDomain B hν a K _ hZ hidx, hsum, hword]
  have hone : Prod.map (classMap B.coords.symm.toMonoidHom) B.coords.symm
      (ConjClasses.mk 1, FreeGroup.mk w) =
        (P.classOf 1, element ((P.sideArc δ).symm.trans c)) := by
    refine Prod.ext (congrArg P.classOf (map_one B.coords.symm)) ?_
    rw [← hword]
    exact B.coords.symm_apply_apply _
  show push K _ _ = -push K _ _ - _
  rw [map_sub, map_neg, map_smul, cutLoop_self, push_single, hone]
  abel

/-- **The self-intersection map by self-crossings**: on an immersed path from the side point to the
base point with transverse self-crossings that starts inwards, stops outwards and has rotation
number `-1 / 2`, `μ` is minus the sum over the self-crossings. -/
theorem eventually_mu_eq_neg_selfCrossingSum :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c : Path (P.sidePoint δ) P.basePoint, IsImmersedPath c →
      (∃ r : ℝ, 0 < r ∧ velocity c 0 = r • (P.centre - P.basePoint)) →
      (∃ r : ℝ, 0 < r ∧ velocity c 1 = -(r • (P.centre - P.basePoint))) →
      rotationNumber (velocity c) 0 1 = -(1 / 2) → IsSelfTransverse c →
        μ (element ((P.sideArc δ).symm.trans c)) = -selfCrossingSum K c := by
  filter_upwards [eventually_mu_eq_neg_selfCrossingSum_sub hγ hl hr hof hμ hμ0] with δ h c hc h₀ h₁
    hrot hself
  rw [h c 0 hc h₀ h₁ (by rw [hrot]; norm_num) hself, Int.cast_zero, zero_smul, sub_zero]

end FurtherTheory.GoldmanTuraev

end

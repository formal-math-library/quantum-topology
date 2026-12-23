/-
The frame of the winding diagrams of the large surgeries on a knot.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingGenerators
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingLift

/-!
# The frame of the winding diagrams

A knot of the three-sphere has a doubly pointed diagram with bands about all upper circles in
which the lower circles are radii.  The band of the meridian is crossed in one radius by a
longitude, and a map to the circle is `1` on the lower circles, has degree one on the meridian and
degree zero on the other cores and on the longitude.  Twisting the longitude `a + b + 1` times in
the band and moving the other cores to sine graphs gives, for all `a` and `b`, the diagram of a
surgery together with a triple with the doubly pointed diagram.  The band is `|t| < 1`, the
winding happens for `|t| < 1/2` outside the middle `|t| ≤ 1/4`, and the basepoints are the ends of
the middle on the radius of the longitude, one on each side of the meridian.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame`: the frame.
* `FloerAnalysis.Surgery.WindingFrame.core`, `longFamily`, `winding`: the three upper families.
* `FloerAnalysis.Surgery.WindingFrame.wPoint`, `zPoint`: the basepoints.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isCurveFamily_core`, `isCurveFamily_winding`: the families.
* `FloerAnalysis.Surgery.WindingFrame.crosses_lower_core`, `crosses_lower_winding`,
  `crosses_winding_core`: they are transverse.
* `FloerAnalysis.Surgery.WindingFrame.isWindingData`: the hypotheses of the label theorems.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand)

/-- The height of the translates of the cores. -/
def translateHeight (s : ℝ) : ℝ :=
  Real.sin s / 4

/-- A *frame for winding diagrams* on the surface `S` with `d` lower circles: bands about the
upper circles of a doubly pointed diagram in which the lower circles are radii, the band `μ`
being that of the meridian, a longitude across it, and a map to the circle reading the meridian. -/
structure WindingFrame (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] (d : ℕ) where
  /-- The lower circles. -/
  lower : Fin d → Circle → S
  /-- The bands about the upper circles. -/
  band : Fin d → ℝ × ℝ → S
  /-- The index of the meridian. -/
  μ : Fin d
  /-- The longitude. -/
  long : Circle → S
  /-- The angles of the radii of the lower circles in each band. -/
  level : Fin d → Fin d → Set ℝ
  /-- The angle of the radius of the longitude. -/
  s₀ : ℝ
  /-- The map to the circle. -/
  map : C(S, Circle)
  /-- The surface is closed of genus `d`. -/
  isOfType : _root_.Surface.IsOfType S d 0 0
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lower i)
  /-- The lower circles are disjoint. -/
  lower_disjoint : Pairwise (Disjoint on (range ∘ lower))
  /-- The bands are bands. -/
  isBand : ∀ j, IsBand (band j)
  /-- The bands are positive. -/
  band_pos : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band j) p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (band j) p ((0 : ℝ), (1 : ℝ)))
  /-- The strips of two bands are disjoint. -/
  band_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → band i p = band j q → i = j
  /-- In the bands the lower circles are radii. -/
  isRadial : ∀ j, IsRadialFamily (band j) lower (level j)
  /-- The translates cross the cores off the lower circles. -/
  zero_notMem : ∀ j i (m : ℤ), j ≠ μ → (m : ℝ) * π ∉ level j i
  /-- The radius of the longitude and the one opposite to it carry no lower circle. -/
  radius_notMem : ∀ i (m : ℤ), s₀ + m * π ∉ level μ i
  /-- The longitude crosses the band of the meridian in the radius at `s₀`. -/
  isRadius : IsBandRadius (band μ) long s₀
  /-- The longitude misses the other bands. -/
  long_notMem_band : ∀ j (p : ℝ × ℝ) u, j ≠ μ → |p.2| < 1 → long u ≠ band j p
  /-- The longitude is transverse to the lower circles. -/
  long_transverse : ∀ i s t, lower i s = long t →
    ((starRingEnd ℂ) (velocity (lower i) s) * velocity long t).im ≠ 0
  /-- The lower circles do not disconnect the surface. -/
  lower_isPreconnected : IsPreconnected (circleSet lower)ᶜ
  /-- The cores do not disconnect the surface. -/
  core_isPreconnected : IsPreconnected (circleSet fun j => graphCircle (band j) 0)ᶜ
  /-- The longitude and the translates of the other cores do not disconnect the surface. -/
  long_isPreconnected : IsPreconnected
    (circleSet (update (fun j => graphCircle (band j) translateHeight) μ long))ᶜ
  /-- The map is `1` on the lower circles. -/
  map_lower : ∀ i u, map (lower i u) = 1
  /-- The map has degree one on the meridian and zero on the other cores. -/
  degree_core : ∀ j H, IsCircleLift map (graphCircle (band j) 0) H →
    ∀ s, H (s + 2 * π) = H s + if j = μ then 2 * π else 0
  /-- The map has degree zero on the longitude. -/
  degree_long : ∀ H, IsCircleLift map long H → ∀ s, H (s + 2 * π) = H s

/-- The height is smooth, periodic and at most a quarter. -/
theorem translateHeight_spec :
    ContDiff ℝ ∞ translateHeight ∧ Periodic translateHeight (2 * π) ∧
      ∀ s, |translateHeight s| ≤ 1 / 4 :=
  ⟨Real.contDiff_sin.div_const _, fun s => by simp [translateHeight],
    fun s => by
      rw [translateHeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one s) (by norm_num)⟩

/-- Halfway through the band the profile has made `a` and a half turns. -/
theorem windingTurns_zero (a b : ℕ) : windingTurns (1 / 2) (1 / 4) a b 0 = a + 1 / 2 := by
  rw [windingTurns, Real.smoothStep_of_ge (by norm_num) (by norm_num),
    Real.smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  simp only [Real.smoothStep, Real.smoothTransition]
  rw [show ((0 : ℝ) - -(1 / 2)) / (1 / 2 - -(1 / 2)) = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- The cores of the bands: the upper circles of the knot's diagram. -/
def core (j : Fin d) : Circle → S :=
  graphCircle (F.band j) 0

/-- The translates of the cores with the longitude in place of the meridian. -/
def longFamily : Fin d → Circle → S :=
  update (fun j => graphCircle (F.band j) translateHeight) F.μ F.long

/-- The translates with the longitude wound `a + b + 1` times. -/
def winding (a b : ℕ) : Fin d → Circle → S :=
  windingFamily (F.band F.μ) F.longFamily F.μ (1 / 2) (1 / 4) a b

/-- The basepoint `w`, below the meridian. -/
def wPoint : S :=
  F.band F.μ (F.s₀, -(1 / 4))

/-- The basepoint `z`, above the meridian. -/
def zPoint : S :=
  F.band F.μ (F.s₀, 1 / 4)

/-- The middle interval. -/
theorem isMiddle : IsMiddle (1 / 2 : ℝ) (1 / 4) :=
  ⟨by norm_num, by norm_num⟩

/-- A core at an angle. -/
theorem core_exp (j : Fin d) (s : ℝ) : F.core j (Circle.exp s) = F.band j (s, 0) :=
  Manifold.circleDescent_exp ((F.isBand j).periodic_graph fun _ => rfl) s

/-- The translate of the core `j ≠ μ` at an angle. -/
theorem winding_exp (a b : ℕ) {j : Fin d} (hj : j ≠ F.μ) (s : ℝ) :
    F.winding a b j (Circle.exp s) = F.band j (s, translateHeight s) := by
  rw [winding, windingFamily, update_of_ne hj, longFamily, update_of_ne hj]
  exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s

/-- The wound longitude. -/
theorem winding_self (a b : ℕ) :
    F.winding a b F.μ = windingCurve (F.band F.μ) F.long (1 / 2) (1 / 4) a b := by
  rw [winding, windingFamily, update_self, longFamily, update_self]

/-- A point of a core is in its band at height zero. -/
theorem exists_core_eq (j : Fin d) (u : Circle) :
    ∃ s, u = Circle.exp s ∧ F.core j u = F.band j (s, 0) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨s, rfl, F.core_exp j s⟩

/-- Off the band of the meridian a point of the winding family is one of a translate or of the
longitude. -/
theorem winding_cases (a b : ℕ) (j : Fin d) (u : Circle) :
    (j ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ F.winding a b j u = F.band j (s, translateHeight s)) ∨
      (j = F.μ ∧ ∃ θ : ℝ, |θ| < 1 / 2 ∧ u = Circle.exp θ ∧
        F.winding a b j u =
          F.band F.μ (F.s₀ + windingShift (1 / 2) (1 / 4) a b θ, θ)) ∨
      j = F.μ ∧ (∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ) ∧ F.winding a b j u = F.long u := by
  rcases eq_or_ne j F.μ with rfl | hj
  · by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ
    · refine Or.inr (Or.inr ⟨rfl, hu, ?_⟩)
      rw [winding_self]
      exact F.isRadius.windingCurve_eq (F.isBand _) a b isMiddle (by norm_num) hu
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      refine Or.inr (Or.inl ⟨rfl, θ, hθ, rfl, ?_⟩)
      rw [winding_self, F.isRadius.windingCurve_exp (F.isBand _) a b (hθ.trans (by norm_num))]
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact Or.inl ⟨hj, s, rfl, F.winding_exp a b hj s⟩

/-- A point of the strip of the meridian's band is on the longitude only on the radius. -/
theorem eq_of_long_eq {u : Circle} {p : ℝ × ℝ} (hp : |p.2| < 1) (h : F.long u = F.band F.μ p) :
    u = Circle.exp p.2 ∧ ∃ k : ℤ, p.1 - F.s₀ = k * (2 * π) := by
  obtain ⟨θ, hθ, rfl⟩ := F.isRadius.eq_exp u p hp h
  obtain ⟨h2, k, hk⟩ :=
    (F.isBand F.μ).injective p (F.s₀, θ) hp hθ (h.symm.trans (F.isRadius.apply_exp θ hθ))
  exact ⟨by rw [show p.2 = θ from h2], k, hk⟩

/-- The radius of the longitude, translated by periods, carries no lower circle. -/
theorem level_ne (i : Fin d) {q : ℝ} (hq : q ∈ F.level F.μ i) (m : ℤ) : q ≠ F.s₀ + m * π :=
  fun h => F.radius_notMem i m (h ▸ hq)

/-- The basepoints are off the lower circles. -/
theorem notMem_lower {t : ℝ} (ht : |t| < 1) :
    F.band F.μ (F.s₀, t) ∉ circleSet F.lower := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact F.level_ne i (((F.isRadial F.μ).mem_iff i (F.s₀, t) ht).1 hi) 0 (by simp)

/-- The points of the middle radius off the core are off the cores. -/
theorem notMem_core {t : ℝ} (ht : |t| < 1) (h0 : t ≠ 0) :
    F.band F.μ (F.s₀, t) ∉ circleSet F.core := by
  intro h
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
  rw [hs] at hu
  obtain rfl := F.band_disjoint j F.μ (s, 0) (F.s₀, t) (by simp) ht hu
  exact h0 ((F.isBand F.μ).injective (s, 0) (F.s₀, t) (by simp) ht hu).1.symm

/-- The points of the middle radius are off the winding family. -/
theorem notMem_winding (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    F.band F.μ (F.s₀, t) ∉ circleSet (F.winding a b) := by
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  intro h
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  rcases F.winding_cases a b j u with ⟨hj, s, -, hs⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, hne, hs⟩ <;>
    rw [hs] at hu
  · exact hj (F.band_disjoint j F.μ _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) ht1 hu)
  · obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) (F.s₀, t) (hθ.trans (by norm_num)) ht1 hu
    obtain rfl : θ = t := h2
    obtain ⟨h3, h4⟩ := isMiddle.windingTurns_mem_middle a b (abs_le.1 ht)
    simp only [add_sub_cancel_left, windingShift] at hk
    have hv : windingTurns (1 / 2) (1 / 4) a b θ = ((-k : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_pos]
    rw [hv] at h3 h4
    have h5 : (a : ℤ) < -k := by exact_mod_cast h3
    have h6 : -k < (a : ℤ) + 1 := by exact_mod_cast h4
    omega
  · exact hne t (ht.trans_lt (by norm_num)) (F.eq_of_long_eq (p := (F.s₀, t)) ht1 hu).1

section Families

variable [RiemannSurface S]

/-- The lower circles are a curve family. -/
theorem isCurveFamily_lower : CurveFamily.IsCurveFamily F.lower :=
  TorusChart.isCurveFamily F.lower_isSmoothEmbedding F.lower_disjoint

/-- The cores are smoothly embedded. -/
theorem isSmoothEmbedding_core (j : Fin d) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core j) :=
  (F.isBand j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp

/-- The cores are a curve family. -/
theorem isCurveFamily_core : CurveFamily.IsCurveFamily F.core :=
  TorusChart.isCurveFamily F.isSmoothEmbedding_core fun i j hij => disjoint_left.2 fun x hi hj => by
    obtain ⟨u, rfl⟩ := hi
    obtain ⟨v, hv⟩ := hj
    obtain ⟨s, -, hs⟩ := F.exists_core_eq i u
    obtain ⟨r, -, hr⟩ := F.exists_core_eq j v
    rw [hs, hr] at hv
    exact hij (F.band_disjoint j i _ _ (by simp) (by simp) hv).symm

/-- The winding family is smoothly embedded. -/
theorem isSmoothEmbedding_winding (a b : ℕ) (j : Fin d) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.winding a b j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [winding_self]
    exact F.isRadius.isSmoothEmbedding_windingCurve (F.isBand _) a b isMiddle (by norm_num)
  · rw [winding, windingFamily, update_of_ne hj, longFamily, update_of_ne hj]
    exact (F.isBand j).isSmoothEmbedding_graph translateHeight_spec.1 translateHeight_spec.2.1
      fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num)

/-- The winding family is a curve family. -/
theorem isCurveFamily_winding (a b : ℕ) : CurveFamily.IsCurveFamily (F.winding a b) := by
  have hsm := fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have hmix : ∀ j, j ≠ F.μ → Disjoint (range (F.winding a b j)) (range (F.winding a b F.μ)) := by
    intro j hj
    rw [winding_self]
    refine (F.isRadius.disjoint_range_windingCurve (F.isBand _) a b isMiddle (by norm_num)
      (fun p hp hx => ?_) (disjoint_left.2 fun x hx hx' => ?_)).symm
    · obtain ⟨u, hu⟩ := hx
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.winding_exp a b hj] at hu
      exact hj (F.band_disjoint j F.μ _ p (hsm s) (hp.trans (by norm_num)) hu)
    · obtain ⟨v, rfl⟩ := hx
      obtain ⟨u, hu⟩ := hx'
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [F.winding_exp a b hj] at hu
      exact F.long_notMem_band j _ v hj (hsm s) hu.symm
  refine TorusChart.isCurveFamily (F.isSmoothEmbedding_winding a b) fun i j hij => ?_
  rcases eq_or_ne i F.μ with rfl | hi
  · exact (hmix j (Ne.symm hij)).symm
  rcases eq_or_ne j F.μ with rfl | hj
  · exact hmix i hij
  refine disjoint_left.2 fun x hx hy => ?_
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [F.winding_exp a b hi, F.winding_exp a b hj] at hv
  exact hij (F.band_disjoint j i _ _ (hsm r) (hsm s) hv).symm

/-- Along a graph of a band the velocity has first band coordinate one. -/
theorem velocity_graph (j : Fin d) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hper : Periodic h (2 * π))
    (hsmall : ∀ s, |h s| < 1) (s : ℝ) :
    velocity (graphCircle (F.band j) h) (Circle.exp s) =
      Isotopy.bandDeriv (F.band j) (s, h s) (1, deriv h s) :=
  (F.isBand j).velocity_eq
    ((((F.isBand j).isSmoothEmbedding_graph hh hper hsmall).contMDiff.comp
      contMDiff_circleExp).of_le (by simp))
    ((hasDerivAt_id s).prodMk ((hh.differentiable (by simp)) s).hasDerivAt)
    (Filter.Eventually.of_forall fun r =>
      Manifold.circleDescent_exp ((F.isBand j).periodic_graph hper) r)

/-- A lower circle is transverse to a graph of a band. -/
theorem im_lower_graph_ne_zero (j : Fin d) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h (2 * π)) (hsmall : ∀ s, |h s| < 1) {i : Fin d} {u v : Circle}
    (he : F.lower i u = graphCircle (F.band j) h v) :
    ((starRingEnd ℂ) (velocity (F.lower i) u) * velocity (graphCircle (F.band j) h) v).im ≠ 0 := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  obtain ⟨c, hc0, hc⟩ := (F.isRadial j).exists_velocity_eq (F.isBand j)
    F.isCurveFamily_lower.velocity_ne_zero (p := (s, h s)) (hsmall s)
    (he.trans (Manifold.circleDescent_exp ((F.isBand j).periodic_graph hper) s))
  rw [hc, F.velocity_graph j hh hper hsmall]
  exact (F.isBand j).im_conj_mul_ne_zero (hsmall s) (by simpa using hc0)

/-- The lower circles are transverse to the cores. -/
theorem crosses_lower_core : CurveFamily.Crosses F.lower F.core := fun _ j _ _ he =>
  F.im_lower_graph_ne_zero j contDiff_const (fun _ => rfl) (fun _ => abs_zero.trans_lt one_pos) he

/-- The lower circles are transverse to the winding family. -/
theorem crosses_lower_winding (a b : ℕ) : CurveFamily.Crosses F.lower (F.winding a b) := by
  intro i j s t he
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [winding_self] at he ⊢
    by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → t ≠ Circle.exp θ
    · by_cases hu' : ∀ θ : ℝ, |θ| ≤ 1 / 2 → t ≠ Circle.exp θ
      · obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
        have hev : ∀ᶠ r in 𝓝 θ, windingCurve (F.band F.μ) F.long (1 / 2) (1 / 4) a b
            (Circle.exp r) = F.long (Circle.exp r) := by
          have hc : IsClosed (Circle.exp '' Icc (-(1 / 2) : ℝ) (1 / 2)) :=
            (isCompact_Icc.image Circle.exp.continuous).isClosed
          have hθ : Circle.exp θ ∈ (Circle.exp '' Icc (-(1 / 2) : ℝ) (1 / 2))ᶜ :=
            fun ⟨r, hr, e⟩ => hu' r (abs_le.2 hr) e.symm
          filter_upwards [(hc.isOpen_compl.preimage Circle.exp.continuous).mem_nhds hθ] with r hr
          exact F.isRadius.windingCurve_eq (F.isBand _) a b isMiddle (by norm_num)
            fun φ hφ e => hr ⟨φ, abs_le.1 hφ.le, e.symm⟩
        have hsm := fun (c : Circle → S) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) =>
          (TorusChart.circle_facts (c := c) hc).2.1.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
        have hv : velocity (windingCurve (F.band F.μ) F.long (1 / 2) (1 / 4) a b) (Circle.exp θ) =
            velocity F.long (Circle.exp θ) := by
          have h1 := CurveFamily.hasDerivAt_velocity
            (hsm _ (F.isRadius.isSmoothEmbedding_windingCurve
            (F.isBand F.μ) a b (isMiddle) (by norm_num))) θ
          have h2 := CurveFamily.hasDerivAt_velocity (hsm _ F.isRadius.isSmoothEmbedding) θ
          rw [hev.self_of_nhds] at h1
          exact h1.unique (h2.congr_of_eventuallyEq (hev.mono fun r hr => congrArg _ hr))
        rw [hv]
        exact F.long_transverse i s _ (he.trans hev.self_of_nhds)
      · push Not at hu'
        obtain ⟨θ, hθ, rfl⟩ := hu'
        rw [F.isRadius.windingCurve_eq (F.isBand _) a b isMiddle (by norm_num) hu,
          F.isRadius.apply_exp θ (hθ.trans_lt (by norm_num))] at he
        exact absurd (((F.isRadial F.μ).mem_iff i (F.s₀, θ) (hθ.trans_lt (by norm_num))).1
          (he ▸ mem_range_self s)) fun h => F.level_ne i h 0 (by simp)
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      exact F.isRadius.im_conj_velocity_windingCurve_ne_zero (F.isBand _) a b isMiddle
        (by norm_num) (F.isRadial F.μ) F.isCurveFamily_lower.velocity_ne_zero hθ he
  · rw [winding, windingFamily, update_of_ne hj, longFamily, update_of_ne hj] at he ⊢
    exact F.im_lower_graph_ne_zero j translateHeight_spec.1 translateHeight_spec.2.1
      (fun r => (translateHeight_spec.2.2 r).trans_lt (by norm_num)) he

omit [RiemannSurface S] in
/-- A common point of the winding family and the cores: a zero of a translate, or the middle of
the band of the meridian. -/
theorem winding_core_cases (a b : ℕ) {i j : Fin d} {u v : Circle}
    (he : F.winding a b i u = F.core j v) :
    i = j ∧ ∃ s r : ℝ, u = Circle.exp s ∧ v = Circle.exp r ∧
      ((i ≠ F.μ ∧ translateHeight s = 0 ∧ ∃ k : ℤ, s - r = k * (2 * π)) ∨
        i = F.μ ∧ s = 0 ∧
          ∃ k : ℤ, F.s₀ + windingShift (1 / 2) (1 / 4) a b 0 - r = k * (2 * π)) := by
  obtain ⟨r, hr, hc⟩ := F.exists_core_eq j v
  rw [hc] at he
  rcases F.winding_cases a b i u with ⟨hi, s, hs, hw⟩ | ⟨hi, θ, hθ, hs, hw⟩ | ⟨hi, hne, hw⟩ <;>
    rw [hw] at he
  · obtain rfl := F.band_disjoint i j _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) (by simp) he
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (_, translateHeight s) (r, 0)
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) (by simp) he
    exact ⟨rfl, s, r, hs, hr, Or.inl ⟨hi, h2, k, hk⟩⟩
  · obtain rfl := F.band_disjoint F.μ j _ _ (hθ.trans (by norm_num)) (by simp) he
    subst hi
    obtain ⟨h2, k, hk⟩ :=
      (F.isBand F.μ).injective (_, θ) (r, 0) (hθ.trans (by norm_num)) (by simp) he
    obtain rfl : θ = 0 := h2
    exact ⟨rfl, 0, r, hs, hr, Or.inr ⟨rfl, rfl, k, hk⟩⟩
  · exfalso
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hne 0 (by norm_num) (F.eq_of_long_eq (p := (r, 0)) (by simp) he).1
    · exact F.long_notMem_band j (r, 0) u hj (by simp) he

/-- The winding family is transverse to the cores. -/
theorem crosses_winding_core (a b : ℕ) : CurveFamily.Crosses (F.winding a b) F.core := by
  intro i j u v he
  obtain ⟨rfl, s, r, rfl, rfl, h⟩ := F.winding_core_cases a b he
  have hcore : velocity (F.core i) (Circle.exp r) =
      Isotopy.bandDeriv (F.band i) (r, 0) (1, 0) := by
    have := F.velocity_graph i (h := 0) contDiff_const (fun _ => rfl)
      (fun _ => abs_zero.trans_lt one_pos) r
    simpa [core] using this
  rcases h with ⟨hi, hs, k, hk⟩ | ⟨rfl, rfl, k, hk⟩
  · have hd : deriv translateHeight s ≠ 0 := by
      have hsin : Real.sin s = 0 := by
        rw [translateHeight, div_eq_zero_iff] at hs
        exact hs.resolve_right (by norm_num)
      have hcos : Real.cos s ≠ 0 := fun hc => by
        have := Real.sin_sq_add_cos_sq s
        rw [hsin, hc] at this
        norm_num at this
      rw [show deriv translateHeight s = Real.cos s / 4 from
        ((Real.hasDerivAt_sin s).div_const 4).deriv]
      exact div_ne_zero hcos (by norm_num)
    have hv : velocity (F.winding a b i) (Circle.exp s) =
        Isotopy.bandDeriv (F.band i) (r, 0) (1, deriv translateHeight s) := by
      rw [winding, windingFamily, update_of_ne hi, longFamily, update_of_ne hi,
        F.velocity_graph i translateHeight_spec.1 translateHeight_spec.2.1
          (fun q => (translateHeight_spec.2.2 q).trans_lt (by norm_num)), hs,
        show s = r + k * (2 * π) by linarith]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L _) ((F.isBand i).bandDeriv_periodic_int k r 0)
    rw [hv, hcore]
    exact (F.isBand i).im_conj_mul_ne_zero (by simp) (by simpa using hd)
  · obtain ⟨d, hd0, hw⟩ := F.isRadius.exists_velocity_windingCurve (F.isBand _) a b
      isMiddle (by norm_num) (θ := 0) (by norm_num)
    have hv : velocity (F.winding a b F.μ) (Circle.exp 0) =
        Isotopy.bandDeriv (F.band F.μ) (r, 0) (d, 1) := by
      rw [winding_self, hw, show F.s₀ + windingShift (1 / 2) (1 / 4) a b 0 = r + k * (2 * π) by
        linarith]
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L _) ((F.isBand _).bandDeriv_periodic_int k r 0)
    rw [hv, hcore]
    exact (F.isBand _).im_conj_mul_ne_zero (by simp) (by simp)

omit [RiemannSurface S] in
/-- No point lies on all three families. -/
theorem notMem_three (a b : ℕ) {i j l : Fin d} {u v t : Circle}
    (he : F.winding a b i u = F.core j v) : F.lower l t ≠ F.core j v := by
  intro hl
  obtain ⟨rfl, s, r, rfl, rfl, h⟩ := F.winding_core_cases a b he
  rw [F.core_exp] at hl
  have hr : r ∈ F.level i l :=
    ((F.isRadial i).mem_iff l (r, 0) (by simp)).1 (hl ▸ mem_range_self t)
  rcases h with ⟨hi, hs, k, hk⟩ | ⟨rfl, rfl, k, hk⟩
  · rw [translateHeight, div_eq_zero_iff, Real.sin_eq_zero_iff] at hs
    obtain ⟨n, hn⟩ := hs.resolve_right (by norm_num)
    refine F.zero_notMem i l (n - 2 * k) hi ?_
    convert hr using 1
    push_cast
    linarith
  · refine F.level_ne l hr (-(2 * (a : ℤ) + 1 + 2 * k)) ?_
    rw [windingShift, windingTurns_zero] at hk
    push_cast
    linarith

/-- The frame has the data of a winding diagram. -/
theorem isWindingData : ∃ Hb H, IsWindingData (F.band F.μ) F.lower F.core F.longFamily
    (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H := by
  have hlift : ∀ j, ∃ M : ℝ × ℝ → ℝ, Continuous M ∧
      (∀ p, Circle.exp (M p) = F.map (F.band j p)) ∧
      ∀ s t, M (s + 2 * π, t) = M (s, t) + if j = F.μ then 2 * π else 0 := by
    intro j
    obtain ⟨L, hL⟩ := exists_isCircleLift F.map (F.isSmoothEmbedding_core j).contMDiff.continuous
    obtain ⟨M, hM, hMG, -, hM2⟩ := exists_bandLift F.map (F.isBand j).contMDiff.continuous
      (F.isBand j).periodic hL.1 (fun s => by rw [hL.2, F.core_exp])
      (n := if j = F.μ then 1 else 0) (fun s => by
        rw [F.degree_core j L hL s]; split_ifs <;> simp)
    exact ⟨M, hM, hMG, fun s t => by rw [hM2]; split_ifs <;> simp⟩
  choose M hM hMG hM2 using hlift
  obtain ⟨H₀, hH₀⟩ := exists_isCircleLift F.map F.isRadius.isSmoothEmbedding.contMDiff.continuous
  have hsm := fun s => (translateHeight_spec.2.2 s).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  have hlong : ∀ j, j ≠ F.μ → ∀ s, F.longFamily j (Circle.exp s) =
      F.band j (s, translateHeight s) := fun j hj s => by
    rw [longFamily, update_of_ne hj]
    exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1) s
  have hiff : ∀ j, j ≠ F.μ → ∀ i u, F.core j u ∈ range (F.lower i) ↔
      F.longFamily j u ∈ range (F.lower i) := fun j hj i u => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [F.core_exp, hlong j hj, (F.isRadial j).mem_iff i (s, 0) (by simp),
      (F.isRadial j).mem_iff i (s, translateHeight s) (hsm s)]
  refine ⟨fun j s => M j (s, 0), update (fun j s => M j (s, translateHeight s)) F.μ H₀,
    F.isBand _, F.isRadial _, F.lower_disjoint, ?_, fun i h => F.level_ne i h 0 (by simp),
    F.core_exp _, F.map_lower,
    ⟨(hM _).comp (by fun_prop), fun s => by rw [hMG, F.core_exp]⟩,
    fun s => by rw [hM2, if_pos rfl], fun j => ?_, fun j s => ?_, fun j hj i => ?_,
    fun j hj i u hu => ?_⟩
  · rw [longFamily, update_self]; exact F.isRadius
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [longFamily, update_self, update_self]; exact hH₀
    · rw [update_of_ne hj]
      exact ⟨(hM _).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
        fun s => by rw [hMG, hlong j hj]⟩
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [update_self]; exact F.degree_long H₀ hH₀ s
    · simp only [update_of_ne hj, translateHeight_spec.2.1 s, hM2, if_neg hj, add_zero]
  · exact ⟨fun u hu => (hiff j hj i u).1 hu, injOn_id _, fun u hu =>
      ⟨u, (hiff j hj i u).2 hu, rfl⟩⟩
  · simp only [update_of_ne hj, turns, id_eq]
    obtain ⟨t, ht⟩ := hu
    rw [← Circle.exp_arg u, F.core_exp] at ht
    rw [bandLift_eq_core (hM j) (hMG j) (fun r hr => ?_) (hsm _)]
    obtain ⟨q, hq⟩ := ((F.isRadial j).mem_iff i (Complex.arg u, r) hr).2
      (((F.isRadial j).mem_iff i (Complex.arg u, 0) (by simp)).1 (ht ▸ mem_range_self t))
    rw [← hq, F.map_lower]

end Families

end WindingFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

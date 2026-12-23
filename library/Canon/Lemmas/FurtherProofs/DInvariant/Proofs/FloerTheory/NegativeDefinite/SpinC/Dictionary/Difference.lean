import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.SameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Annulus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.BandValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Degree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.EndBand

/-!
# Differences of the numbers

The outgoing end of a trace is a filling, and the meridian circle of the filling of radius `ρ` is
carried back along the orbits to a loop of the incoming end.  The number read on the band over
this loop does not depend on `ρ`.  For two glued structures with one map on the incoming end the
numbers therefore differ by twice the turns on the meridian disc of a small radius: they differ
by an even integer, and the structures are equal when the numbers are.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.meridianCircle`: the
  circle of a radius.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.meridianBack`: the loop
  carried back.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_winds_of_values`:
  the turns.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_sub_eq_two_mul`:
  the difference. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree SingularSimplex

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

section Loops

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {D : TraceModel X M N}

/-- Whole orbits over a continuous family of feet. -/
theorem continuous_orbit {Z : Type*} [TopologicalSpace Z] {τ : Z → unitInterval}
    (hτ : Continuous τ) {u : Z → M} (hu : Continuous u) (hc : ∀ x, u x ∉ D.core) :
    Continuous fun x => D.lower.point ((τ x : ℝ) * D.length (u x)) (u x) := by
  refine D.lower.continuousOn_point.comp_continuous
    (f := fun x => ((τ x : ℝ) * D.length (u x), u x))
    (((continuous_subtype_val.comp hτ).mul
      (D.continuousOn_length.comp_continuous hu hc)).prodMk hu) fun x => ?_
  have hL := D.length_pos _ (hc x)
  obtain ⟨h1, h2, h3⟩ := D.point_length _ (hc x) (D.length (u x)) ⟨hL.le, le_rfl⟩
  exact ⟨_, h1, h2, by rw [h3]; exact ⟨mul_nonneg (τ x).2.1 hL.le,
    mul_le_of_le_one_left hL.le (τ x).2.2⟩⟩

variable (D) [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N} (Fi : Surgery.Filling oY T p q r s N oN)

/-- The foot in `M` of the orbit ending at a point of `N`. -/
def backPoint (z : N) : M := D.lower.base (D.upper.point 0 z)

/-- The meridian circle of a radius. -/
def meridianCircle (a ρ : ℝ) : C(Circle, N) :=
  ⟨fun z => meridianPoint Fi a ρ z, Fi.contMDiff_h.continuous.comp
    (f := fun z : Circle => (a, (ρ : ℂ) * (z : ℂ))) (by fun_prop)⟩

/-- A meridian circle of positive radius misses the core. -/
theorem meridianCircle_notMem (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    meridianCircle Fi a ρ z ∉ Fi.coreCircle := fun ⟨t, ht⟩ => by
  have h := (Fi.h_injective ht).1
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero z) h.symm

variable {D Fi} (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)

include hrange

omit [T2Space N] in
/-- A point off the core comes back to the exterior. -/
theorem backPoint_spec {z : N} (hz : z ∉ Fi.coreCircle) :
    D.backPoint z ∉ D.core ∧ D.across (D.backPoint z) = z := by
  obtain ⟨y, hy, rfl⟩ := hrange.superset hz
  rw [show D.backPoint (D.across y) = y from base_point_across hy]
  exact ⟨hy, rfl⟩

omit [T2Space N] in
/-- Going back is continuous off the core. -/
theorem continuousOn_backPoint : ContinuousOn D.backPoint Fi.coreCircleᶜ := by
  refine D.lower.continuousOn_base.comp (D.upper.continuousOn_point.comp
    (continuous_const.prodMk continuous_id).continuousOn fun z _ => ?_) fun z hz => ?_
  · obtain ⟨x, hx, rfl⟩ := D.upper.exists_foot z
    exact ⟨x, hx, rfl, left_mem_Icc.2 (D.upper.time_nonneg x hx)⟩
  · obtain ⟨y, hy, rfl⟩ := hrange.superset hz
    have hL := (D.length_pos _ hy).le
    have h := (D.upper_point_eq hy (right_mem_Icc.2 hL)).2.2.2
    rw [sub_self] at h
    rw [h]
    exact (D.point_length _ hy _ (right_mem_Icc.2 hL)).1

/-- The meridian circle carried back to `M`. -/
def meridianBack (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : C(Circle, M) :=
  ⟨fun z => D.backPoint (meridianCircle Fi a ρ z), (continuousOn_backPoint hrange).comp_continuous
    (meridianCircle Fi a ρ).continuous (meridianCircle_notMem Fi a hρ)⟩

/-- The loop carried back misses the core. -/
theorem meridianBack_notMem (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    meridianBack hrange a hρ z ∉ D.core :=
  (backPoint_spec hrange (meridianCircle_notMem Fi a hρ z)).1

end Loops

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {g : Metric4 W.carrier}
  {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN}

/-- The foot of a whole orbit is the point of `M` on it, and its end that of `N`. -/
theorem band_ends (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0) {z : N.carrier} (hz : z ∉ Fi.coreCircle) :
    D.lower.point 0 (D.backPoint z) = W.inEnd (D.backPoint z) ∧
      D.lower.point (D.length (D.backPoint z)) (D.backPoint z) = W.outEnd z := by
  obtain ⟨hy, hacr⟩ := backPoint_spec hrange hz
  constructor
  · have e := D.lower.point_time _ (hfootM (D.backPoint z)).1
    rwa [(hfootM _).2.1, (hfootM _).2.2] at e
  · obtain ⟨h1, h2, h3⟩ := D.point_length _ hy _
      (right_mem_Icc.2 (D.length_pos _ hy).le)
    set x := D.lower.point (D.length (D.backPoint z)) (D.backPoint z)
    have hu : x ∈ D.upper.domain := (D.mem_upper_iff _ h1).2 (h2.symm ▸ hy)
    have hb : D.upper.base x = z := by rw [D.base_eq _ ⟨h1, hu⟩, h2, hacr]
    have ht : D.upper.time x = 0 := by
      have := D.time_add _ ⟨h1, hu⟩
      rw [h2, h3] at this
      linarith
    have e := D.upper.point_time x hu
    have e' := D.upper.point_time _ (hfootN z).1
    rw [hb, ht] at e
    rw [(hfootN z).2.1, (hfootN z).2.2] at e'
    exact e.symm.trans e'

/-- The boundary of a chain of a band. -/
theorem boundary_push_annulus {X : Type} [TopologicalSpace X]
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (B : C(unitInterval × Circle, X)) :
    singularChainBoundary X 2 (singularChainPush 2 B C) =
      Finsupp.single (ofPath (loopPath (B.comp (annulusRim 1)))) 1 -
        Finsupp.single (ofPath (loopPath (B.comp (annulusRim 0)))) 1 := by
  rw [singularChainBoundary_singularChainPush, hC, map_sub, singularChainPush_single,
    singularChainPush_single]
  congr 2

variable {P₀ P₁ : Finset (ℝ × M.carrier)} {F₀ : D.JoinData (P₀ : Set (ℝ × M.carrier))}
  {F₁ : D.JoinData (P₁ : Set (ℝ × M.carrier))}
  {hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {C : singularChain (unitInterval × Circle) 2} {Λ₀ Λ₁ : ℚ} {a : ℝ}

/-- **The turns on a meridian disc are half the difference of the numbers.** -/
theorem exists_winds_of_values (hD : D.IsRegular)
    (hlow : D.lower.IsPositive W.orientation) (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (ha : F₀.lowerMap = F₁.lowerMap) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (h₀ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₀ hP₀)).spinC Λ₀)
    (h₁ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₁ hP₁)).spinC Λ₁)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hfeet : ∀ q, q ∈ P₀ ∨ q ∈ P₁ → q.2 ∉ D.core →
      D.across q.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ))
    {s₀ s₁ : ℂ → ℂ × ℂ} {S : ℝ × ℂ → ℂ × ℂ} (hs₀ : ContinuousOn s₀ (closedBall 0 1))
    (hs₀p : ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (F₀.upperMap (meridianPoint Fi a ρ w)) (s₀ w) ∧ s₀ w ≠ 0)
    (hs₁ : ContinuousOn s₁ (closedBall 0 1))
    (hs₁p : ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (F₁.upperMap (meridianPoint Fi a ρ w)) (s₁ w) ∧ s₁ w ≠ 0)
    (hS : ContinuousOn S (Icc 0 1 ×ˢ sphere 0 1))
    (hSp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1,
      IsSpinor (F₀.outerPath F₁ p.1 (meridianPoint Fi a ρ p.2)) (S p) ∧ S p ≠ 0)
    (hS0 : ∀ w ∈ sphere (0 : ℂ) 1, S (0, w) = s₀ w) :
    ∃ k : ℤ, Winds (fun θ => spinorFactor (s₁ (rim θ)) (S (1, rim θ))) k ∧
      2 * (k : ℚ) = Λ₀ - Λ₁ := by
  set f₁ := meridianCircle Fi a 1
  set fρ := meridianCircle Fi a ρ
  set l₁ := meridianBack hrange a one_pos
  set lρ := meridianBack hrange a hρ
  have hl₁ := meridianBack_notMem hrange a one_pos
  have hlρ := meridianBack_notMem hrange a hρ
  -- the rims of a band
  have hrims : ∀ {σ : ℝ} (hσ : 0 < σ), (D.band _ (meridianBack_notMem hrange a hσ)).comp
      (annulusRim 0) = W.inEnd.comp (meridianBack hrange a hσ) ∧
      (D.band _ (meridianBack_notMem hrange a hσ)).comp (annulusRim 1) =
        W.outEnd.comp (meridianCircle Fi a σ) := fun {σ} hσ => by
    refine ⟨ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_⟩
    · show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
      rw [Set.Icc.coe_zero, zero_mul]
      exact (band_ends hrange hfootM hfootN (meridianCircle_notMem Fi a hσ z)).1
    · show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
      rw [Set.Icc.coe_one, one_mul]
      exact (band_ends hrange hfootM hfootN (meridianCircle_notMem Fi a hσ z)).2
  have hA : singularChainBoundary W.carrier 2 (singularChainPush 2 (D.band l₁ hl₁) C) =
      Finsupp.single (seg (W.outEnd.comp (circleLoop f₁)) 0 1) 1 -
        Finsupp.single (seg (W.inEnd.comp (circleLoop l₁)) 0 1) 1 := by
    rw [boundary_push_annulus hC, (hrims one_pos).1, (hrims one_pos).2]
    rw [show W.outEnd.comp (circleLoop f₁) = circleLoop (W.outEnd.comp f₁) from rfl,
      show W.inEnd.comp (circleLoop l₁) = circleLoop (W.inEnd.comp l₁) from rfl,
      seg_circleLoop, seg_circleLoop]
  obtain ⟨ψ₀, η₀, ζM₀, ζN₀, hψ₀, hη₀, hζM₀, hζN₀, e₀⟩ := h₀.exists_pairPrimitive hM hN hA
  obtain ⟨ψ₁, η₁, ζM₁, ζN₁, hψ₁, hη₁, hζM₁, hζN₁, e₁⟩ := h₁.exists_pairPrimitive hM hN hA
  -- the family of bands between the radii
  let R : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * ρ + u
  have hR : ∀ u, 0 < R u := fun u => by
    rcases (u.2.1).eq_or_lt with h | h
    · simp [R, ← h, hρ]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) hρ.le) h
  let fN : C(unitInterval × Circle, N.carrier) :=
    ⟨fun x => meridianPoint Fi a (R x.1) x.2, Fi.contMDiff_h.continuous.comp
      (f := fun x : unitInterval × Circle => (a, (R x.1 : ℂ) * (x.2 : ℂ))) (by fun_prop)⟩
  have hfN : ∀ x, fN x ∉ Fi.coreCircle := fun x => meridianCircle_notMem Fi a (hR x.1) x.2
  let lM : C(unitInterval × Circle, M.carrier) :=
    ⟨fun x => D.backPoint (fN x),
      (continuousOn_backPoint hrange).comp_continuous fN.continuous hfN⟩
  let H : C(unitInterval × unitInterval × Circle, W.carrier) :=
    ⟨fun x => D.lower.point ((x.2.1 : ℝ) * D.length (lM (x.1, x.2.2))) (lM (x.1, x.2.2)),
      continuous_orbit (continuous_fst.comp continuous_snd)
        (lM.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
        fun x => (backPoint_spec hrange (hfN (x.1, x.2.2))).1⟩
  have hH₀ : ∀ u z, H (u, 0, z) = W.inEnd (lM (u, z)) := fun u z => by
    show D.lower.point (((0 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_zero, zero_mul]
    exact (band_ends hrange hfootM hfootN (hfN (u, z))).1
  have hH₁ : ∀ u z, H (u, 1, z) = W.outEnd (fN (u, z)) := fun u z => by
    show D.lower.point (((1 : unitInterval) : ℝ) * _) _ = _
    rw [Set.Icc.coe_one, one_mul]
    exact (band_ends hrange hfootM hfootN (hfN (u, z))).2
  have hlow' : fN.comp (annulusRim 0) = fρ ∧ fN.comp (annulusRim 1) = f₁ ∧
      lM.comp (annulusRim 0) = lρ ∧ lM.comp (annulusRim 1) = l₁ ∧
      H.comp ⟨fun x => (0, x), by fun_prop⟩ = D.band lρ hlρ ∧
      H.comp ⟨fun x => (1, x), by fun_prop⟩ = D.band l₁ hl₁ := by
    have e0 : R 0 = ρ := by simp [R]
    have e1 : R 1 = 1 := by simp [R]
    refine ⟨ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_,
      ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_,
      ContinuousMap.ext fun x => ?_, ContinuousMap.ext fun x => ?_⟩
    · show meridianPoint Fi a (R 0) z = meridianPoint Fi a ρ z
      rw [e0]
    · show meridianPoint Fi a (R 1) z = meridianPoint Fi a 1 z
      rw [e1]
    · show D.backPoint (meridianPoint Fi a (R 0) z) = D.backPoint (meridianPoint Fi a ρ z)
      rw [e0]
    · show D.backPoint (meridianPoint Fi a (R 1) z) = D.backPoint (meridianPoint Fi a 1 z)
      rw [e1]
    · show D.lower.point ((x.1 : ℝ) * D.length (D.backPoint (meridianPoint Fi a (R 0) x.2)))
        (D.backPoint (meridianPoint Fi a (R 0) x.2)) =
        D.lower.point ((x.1 : ℝ) * D.length (D.backPoint (meridianPoint Fi a ρ x.2)))
          (D.backPoint (meridianPoint Fi a ρ x.2))
      rw [e0]
    · show D.lower.point ((x.1 : ℝ) * D.length (D.backPoint (meridianPoint Fi a (R 1) x.2)))
        (D.backPoint (meridianPoint Fi a (R 1) x.2)) =
        D.lower.point ((x.1 : ℝ) * D.length (D.backPoint (meridianPoint Fi a 1 x.2)))
          (D.backPoint (meridianPoint Fi a 1 x.2))
      rw [e1]
  obtain ⟨ef0, ef1, el0, el1, eH0, eH1⟩ := hlow'
  have v₀ := value_eq_of_homotopy hψ₀ hζM₀ hζN₀ H lM fN hH₀ hH₁ hC
  have v₁ := value_eq_of_homotopy hψ₁ hζM₁ hζN₁ H lM fN hH₀ hH₁ hC
  rw [ef0, ef1, el0, el1, eH0, eH1] at v₀ v₁
  -- the degree at the radius
  have hav₀ : ∀ z σ, (σ, lρ z) ∉ P₀ := fun z σ h => hfeet _ (Or.inl h) (hlρ z)
    ⟨(a, (ρ : ℂ) * (z : ℂ)), ⟨mem_univ _, by simp [abs_of_pos hρ, Circle.norm_coe]⟩,
      (backPoint_spec hrange (meridianCircle_notMem Fi a hρ z)).2.symm⟩
  have hav₁ : ∀ z σ, (σ, lρ z) ∉ P₁ := fun z σ h => hfeet _ (Or.inr h) (hlρ z)
    ⟨(a, (ρ : ℂ) * (z : ℂ)), ⟨mem_univ _, by simp [abs_of_pos hρ, Circle.norm_coe]⟩,
      (backPoint_spec hrange (meridianCircle_notMem Fi a hρ z)).2.symm⟩
  have houtM : ∀ {P : Finset (ℝ × M.carrier)} (F : D.JoinData (P : Set (ℝ × M.carrier)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)) (y : M.carrier),
      W.inEnd y ∉ (gluedFields F hP).points := fun F hP y h =>
    hD.lower_end _ (hfootM y).1 (hfootM y).2.2 ((gluedFields F hP).isInterior _ h)
  have houtN : ∀ {P : Finset (ℝ × M.carrier)} (F : D.JoinData (P : Set (ℝ × M.carrier)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)) (y : N.carrier),
      W.outEnd y ∉ (gluedFields F hP).points := fun F hP y h =>
    hD.upper_end _ (hfootN y).1 (hfootN y).2.2 ((gluedFields F hP).isInterior _ h)
  have hloop : ∀ c : singularCochain M.carrier ℚ 1, singularCoboundary ℚ M.carrier ℚ 1 c = 0 →
      ∀ f : C(Circle, M.carrier), loopValue c f = 0 := fun c hc f => by
    have h := apply_seg_eq_zero hM hc (circleLoop f)
      (show f (Circle.exp _) = f (Circle.exp _) by
        rw [mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi])
    rwa [seg_circleLoop] at h
  let d : C(closedBall (0 : ℂ) 1, N.carrier) :=
    ⟨fun w => meridianPoint Fi a ρ w, Fi.contMDiff_h.continuous.comp
      (f := fun w : closedBall (0 : ℂ) 1 => (a, (ρ : ℂ) * (w : ℂ))) (by fun_prop)⟩
  have hrim : ∀ θ, ((discRim (Circle.exp θ) : closedBall (0 : ℂ) 1) : ℂ) = rim θ := fun θ =>
    Circle.coe_exp θ
  have hsph : ∀ θ, rim θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    simp [rim, Complex.norm_exp_ofReal_mul_I]
  have hrimc : Continuous rim := by unfold rim; fun_prop
  obtain ⟨k, hk, he⟩ := exists_winds_half_sub (g := g) (hP₀ := hP₀) (hP₁ := hP₁) ha hup
    (fun y hy => (ContinuousLinearMap.isUnit_iff_bijective.1 (D.isUnit_transfer hy)).1)
    hη₀ hη₁ (l := lρ) (hl := hlρ) hav₀ hav₁
    (z₀ := loopValue ζM₀ lρ) (z₁ := loopValue ζM₁ lρ)
    (fun u hu u' huu => defect_band_eq_of_acyclic ha hlow hfootM (houtM F₀ hP₀) (houtM F₁ hP₁)
      hη₀ hη₁ hζM₀ hζM₁ hloop hav₀ hav₁ u hu u' huu)
    hζN₀ hζN₁ (d := d) (fun w => ⟨(hfootN _).1, (hfootN _).2.2, (hfootN _).2.1⟩)
    (fun z => (DFunLike.congr_fun (hrims hρ).2 z).symm) (fun w => houtN F₀ hP₀ _)
    (fun w => houtN F₁ hP₁ _)
    (s₀ := fun w => s₀ w) (s₁ := fun w => s₁ w)
    (hs₀.comp_continuous continuous_subtype_val fun w => w.2) (fun w => hs₀p _ w.2)
    (hs₁.comp_continuous continuous_subtype_val fun w => w.2) (fun w => hs₁p _ w.2)
    (S := fun τ θ => S (τ, rim θ))
    (hS.comp (f := fun x : ℝ × ℝ => (x.1, rim x.2))
      (continuous_fst.prodMk (hrimc.comp continuous_snd)).continuousOn fun x hx => ⟨hx.1, hsph _⟩)
    (fun τ _ θ => congrArg (fun w => S (τ, w)) (by
      rw [← hrim, ← hrim, Circle.periodic_exp θ]))
    (fun τ hτ θ => by
      have h := hSp (τ, rim θ) ⟨hτ, hsph θ⟩
      simp only [JoinData.outerPath, ← hrim] at h ⊢
      exact h)
    (fun θ => by rw [hrim]; exact hS0 _ (hsph θ)) hC
  refine ⟨k, by simpa only [hrim] using hk, ?_⟩
  rw [he, e₀, e₁, ← v₀, ← v₁]
  rfl

/-- **The difference of the numbers.**  It is an even integer, and the structures are equal when
the numbers are. -/
theorem exists_sub_eq_two_mul (hD : D.IsRegular)
    (hlow : D.lower.IsPositive W.orientation) (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (ha : F₀.lowerMap = F₁.lowerMap) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hlines : ∀ E : Finset M.carrier, (∀ y ∈ E, y ∉ D.core) → ∃ C : Set W.carrier,
      IsEmbeddedOneManifold C ∧ D.centre ∈ C ∧
      (∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C) ∧
      ∀ x ∈ D.upper.domain, D.upper.base x = Fi.h (a + π, 0) → x ∈ C)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (h₀ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₀ hP₀)).spinC Λ₀)
    (h₁ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₁ hP₁)).spinC Λ₁) :
    ∃ d : ℤ, Λ₁ - Λ₀ = 2 * d ∧ (d = 0 → (pairOfFields W.orientation g (gluedFields F₁ hP₁)).spinC =
      (pairOfFields W.orientation g (gluedFields F₀ hP₀)).spinC) := by
  classical
  -- lifts at a radius which misses the feet
  let E : Finset M.carrier := ((P₀ ∪ P₁).filter fun q => q.2 ∉ D.core).image Prod.snd
  have hE : ∀ y ∈ E, y ∉ D.core := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 hq).2
  obtain ⟨ρ, hρ, -, hρE⟩ := Fi.exists_radius (E.image D.across) fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact hrange.subset ⟨y, hE y hy, rfl⟩
  have hfeet : ∀ q, q ∈ P₀ ∨ q ∈ P₁ → q.2 ∉ D.core →
      D.across q.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := fun q hq hy h =>
    hρE _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_union.2 hq, hy⟩))) h
  have hmc : Continuous (meridianPoint Fi a ρ) :=
    Fi.contMDiff_h.continuous.comp (f := fun w : ℂ => (a, (ρ : ℂ) * w)) (by fun_prop)
  obtain ⟨s₀, hs₀, hs₀p⟩ := exists_hasPoleDegree_lift
    (f := fun w => F₀.upperMap (meridianPoint Fi a ρ w))
    (F₀.continuous_upperMap.comp hmc).continuousOn fun w _ => F₀.upperMap_ne_zero _
  obtain ⟨s₁, hs₁, hs₁p⟩ := exists_hasPoleDegree_lift
    (f := fun w => F₁.upperMap (meridianPoint Fi a ρ w))
    (F₁.continuous_upperMap.comp hmc).continuousOn fun w _ => F₁.upperMap_ne_zero _
  -- the joinings over the circle
  obtain ⟨hpc, hp0⟩ := backForth_spec F₀ F₁ ha (E := E)
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp
      (fun hy => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hq, hy⟩))
      id)
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp
      (fun hy => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ hq, hy⟩))
      id)
  have hback : ∀ w ∈ sphere (0 : ℂ) 1, meridianPoint Fi a ρ w ∉ Fi.coreCircle ∧
      D.backPoint (meridianPoint Fi a ρ w) ∈ (D.core ∪ (E : Set M.carrier))ᶜ := fun w hw => by
    have hw' : meridianPoint Fi a ρ w ∉ Fi.coreCircle :=
      meridianCircle_notMem Fi a hρ ⟨w, hw⟩
    refine ⟨hw', fun h => h.elim (backPoint_spec hrange hw').1 fun h' => ?_⟩
    refine hρE _ (Finset.mem_image_of_mem _ (Finset.mem_coe.1 h')) ?_
    rw [(backPoint_spec hrange hw').2]
    exact ⟨(a, (ρ : ℂ) * w), ⟨mem_univ _, by
      simp [abs_of_pos hρ, mem_sphere_zero_iff_norm.1 hw]⟩, rfl⟩
  have hu : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → 2 * τ - 1 ∈ Icc (-1 : ℝ) 1 := fun hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hbc : ContinuousOn (fun w : ℂ => D.backPoint (meridianPoint Fi a ρ w)) (sphere 0 1) :=
    (continuousOn_backPoint hrange).comp hmc.continuousOn fun w hw => (hback w hw).1
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - u) * τ ∈ Icc (0 : ℝ) 1 :=
    fun u hu τ hτ => ⟨mul_nonneg (sub_nonneg.2 hu.2) hτ.1,
      mul_le_one₀ (sub_le_self _ hu.1) hτ.1 hτ.2⟩
  obtain ⟨S, hS, hSp, hrel⟩ := exists_lift_rel
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : ℂ) 1))
    (f := fun p : ℝ × (ℝ × ℂ) =>
      F₀.outerPath F₁ ((1 - p.1) * p.2.1) (meridianPoint Fi a ρ p.2.2))
    (((D.continuousOn_transfer.comp hbc fun w hw h => (hback w hw).2 (Or.inl h)).comp
        (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp.2.2).clm_apply
      (hpc.comp (f := fun p : ℝ × (ℝ × ℂ) =>
          (2 * ((1 - p.1) * p.2.1) - 1, D.backPoint (meridianPoint Fi a ρ p.2.2)))
        ((by fun_prop : Continuous fun p : ℝ × (ℝ × ℂ) =>
          2 * ((1 - p.1) * p.2.1) - 1).continuousOn.prodMk
          (hbc.comp (continuous_snd.comp continuous_snd).continuousOn fun p hp => hp.2.2))
        fun p hp => ⟨hu (hmem _ hp.1 _ hp.2.1), (hback _ hp.2.2).2⟩))
    (fun p hp h0 => hp0 _ (hu (hmem _ hp.1 _ hp.2.1)) _
      (fun h => (hback _ hp.2.2).2 (Or.inl h)) (fun h => (hback _ hp.2.2).2 (Or.inr h))
      ((ContinuousLinearMap.isUnit_iff_bijective.1 (D.isUnit_transfer
        fun h => (hback _ hp.2.2).2 (Or.inl h))).1 (h0.trans (map_zero _).symm)))
    (hs₀.comp continuous_snd.continuousOn fun p hp => sphere_subset_closedBall hp.2)
    (fun p hp => by
      obtain ⟨hy, hacr⟩ := backPoint_spec hrange (hback _ hp.2).1
      have e : F₀.outerPath F₁ ((1 - 1) * p.1) (meridianPoint Fi a ρ p.2) =
          F₀.upperMap (meridianPoint Fi a ρ p.2) := by
        show D.transfer (D.backPoint _) (F₀.backForth F₁ _ (D.backPoint _)) = _
        norm_num [JoinData.backForth]
        rw [F₀.joining_one _ hy, hacr]
      rw [e]
      exact hs₀p _ (sphere_subset_closedBall hp.2))
  have hSp' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1,
      IsSpinor (F₀.outerPath F₁ p.1 (meridianPoint Fi a ρ p.2)) (S p) ∧ S p ≠ 0 := fun p hp => by
    simpa using hSp p hp
  obtain ⟨k, -, hk⟩ := exists_winds_of_values hD hlow hup hfootM hfootN hM hN ha hrange hC h₀ h₁
    hρ hfeet hs₀ hs₀p hs₁ hs₁p hS hSp' fun w hw => hrel (0, w) ⟨left_mem_Icc.2 zero_le_one, hw⟩
      fun u _ => by
        show F₀.outerPath F₁ ((1 - u) * 0) _ = F₀.outerPath F₁ ((1 - 1) * 0) _
        simp only [mul_zero]
  refine ⟨-k, by push_cast; linarith, fun hd => ?_⟩
  obtain rfl : k = 0 := by simpa using hd
  refine (gluedFields_spinC_eq_of_degree Fi F₀ F₁ hD hP₀ hP₁ ha hrange a hlines
    fun ρ' hρ' _ hfeet' t₀ t₁ S' ht₀ ht₀p ht₁ ht₁p hS' hS'p hS'0 => ?_).symm
  obtain ⟨k', hk', he⟩ := exists_winds_of_values hD hlow hup hfootM hfootN hM hN ha hrange hC h₀
    h₁ hρ' hfeet' ht₀ ht₀p ht₁ ht₁p hS' hS'p hS'0
  obtain rfl : k' = 0 := by
    have h : ((k' : ℤ) : ℚ) = 0 := by
      rw [Int.cast_zero, mul_zero] at hk
      linarith
    exact_mod_cast h
  exact hk'

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end

/-
Lifts, markings and critical points carried along isomorphisms of bifold bundles.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebCovariance

/-!
# Lifts carried along isomorphisms of bundles

An isomorphism of bundles carries each lift of the first to a lift of the second: near each point
the rotations of the frames have continuous quaternions over them.  Markings go to markings.  Where
the gradient of the perturbation is covariant, critical points go to critical points of the same
class.

## Main results

* `GaugeAnalysis.exists_spinPush`: the lift carried along an isomorphism.
* `GaugeAnalysis.exists_markingPush`: markings are carried to markings.
* `GaugeAnalysis.exists_criticalPoint_push`: critical points are carried within their class.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w R R' T : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ τ' : FrameZeroForm A}

/-- An isomorphism of lifts uses the rotations on the chart domains only. -/
theorem isCompatible_congr {L : SpinLift P R} {L' : SpinLift Q R'}
    (h : L.IsCompatible L' T τ) (he : ∀ i, ∀ x ∈ A.domain i, τ i x = τ' i x) :
    L.IsCompatible L' T τ' := by
  obtain ⟨u, h1, h2, h3⟩ := h
  refine ⟨u, fun p hp q hq x hx y hy e hm => ?_, h2, h3⟩
  rw [← he p.1 x ((L.isOpen_piece p hp).2 x hx).1.1]
  exact h1 p hp q hq x hx y hy e hm

/-- **Lifts carried along isomorphisms.**  An isomorphism of bundles carries a lift of the first to
a lift of the second over the same set, to which it extends. -/
theorem exists_spinPush (hτ : P.IsBundleIso Q τ) (L : SpinLift P R) :
    ∃ L' : SpinLift Q R, L.IsCompatible L' R τ := by
  classical
  let good : A.Index × Set (Coord n) → Prop := fun q => IsOpen q.2 ∧ ∃ (V : Set (Coord n))
    (c : Coord n → ℍ[ℝ]), (q.1, V) ∈ L.pieces ∧ q.2 ⊆ V ∧ ContinuousOn c q.2 ∧
      ∀ x ∈ q.2, LiftsRotation (c x) (τ q.1 x)
  let d : A.Index × Set (Coord n) → Set (Coord n) × (Coord n → ℍ[ℝ]) := fun q =>
    if h : good q then (h.2.choose, h.2.choose_spec.choose) else (∅, 0)
  have hd : ∀ q, good q → (q.1, (d q).1) ∈ L.pieces ∧ q.2 ⊆ (d q).1 ∧
      ContinuousOn (d q).2 q.2 ∧ ∀ x ∈ q.2, LiftsRotation ((d q).2 x) (τ q.1 x) := fun q h => by
    simp only [d, dif_pos h]
    exact h.2.choose_spec.choose_spec
  have hQ : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
      A.chart i x = A.chart j y →
        τ j y * P.transition i j x y * star (τ i x) = Q.transition i j x y :=
    fun i j x y hx hy e => by
      rw [← hτ.2.2 i j x y hx hy e, mul_assoc, mul_star_of_isRotation (hτ.2.1 i x hx.1), mul_one]
  refine ⟨{
    pieces := {q | good q}
    isOpen_piece := fun q hq => ⟨hq.1, fun x hx =>
      (L.isOpen_piece _ (hd q hq).1).2 x ((hd q hq).2.1 hx)⟩
    exists_piece := fun m hm => by
      obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
      obtain ⟨N, c, hNo, hxN, hNp, hc, hcl⟩ := Marking.exists_continuousOn_lifts
        (L.isOpen_piece p hp).1
        ((hτ.1 p.1).continuousOn.mono fun r hr => ((L.isOpen_piece p hp).2 r hr).1.1)
        (fun r hr => hτ.2.1 p.1 r ((L.isOpen_piece p hp).2 r hr).1.1) hx
      exact ⟨(p.1, N), ⟨hNo, p.2, c, hp, hNp, hc, hcl⟩, x, hxN, rfl⟩
    lift := fun q o x y =>
      (d o).2 y * L.lift (q.1, (d q).1) (o.1, (d o).1) x y * star ((d q).2 x)
    liftsRotation := fun q hq o ho x hx y hy e => by
      obtain ⟨h1, h2, -, h4⟩ := hd q hq
      obtain ⟨k1, k2, -, k4⟩ := hd o ho
      have hxr := ((L.isOpen_piece _ h1).2 x (h2 hx)).1
      have hyr := ((L.isOpen_piece _ k1).2 y (k2 hy)).1
      rw [← hQ q.1 o.1 x y hxr hyr e]
      exact lifts_mul (lifts_mul (k4 y hy)
        (L.liftsRotation _ h1 _ k1 x (h2 hx) y (k2 hy) e))
        (liftsRotation_star (hτ.2.1 q.1 x hxr.1) (h4 x hx))
    lift_comp := fun q hq o ho o' ho' x hx y hy z hz e e' => by
      obtain ⟨h1, h2, -, -⟩ := hd q hq
      obtain ⟨k1, k2, -, k4⟩ := hd o ho
      obtain ⟨l1, l2, -, -⟩ := hd o' ho'
      rw [← L.lift_comp _ h1 _ k1 _ l1 x (h2 hx) y (k2 hy) z (l2 hz) e e']
      simp only [mul_assoc]
      rw [← mul_assoc (star ((d o).2 y)), (unit_mul_star (k4 y hy).1).2, one_mul]
    continuousOn_lift := fun q hq o ho V ψ hψ => by
      obtain ⟨h1, h2, h3, -⟩ := hd q hq
      obtain ⟨k1, k2, k3, -⟩ := hd o ho
      refine ((k3.comp ?_ fun r hr => hr.2).mul ?_).mul (h3.mono fun r hr => hr.1.2).star
      · exact hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1
      · exact (L.continuousOn_lift _ h1 _ k1 V ψ hψ).mono fun r hr =>
          ⟨⟨hr.1.1, h2 hr.1.2⟩, k2 hr.2⟩ },
    fun p q x y => (d q).2 y * L.lift p (q.1, (d q).1) x y,
    fun p hp q hq x hx y hy e _ => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' _ => ?_,
    fun p hp q hq V ψ hψ => ?_⟩
  · obtain ⟨k1, k2, -, k4⟩ := hd q hq
    have hxr := ((L.isOpen_piece p hp).2 x hx).1
    have hyr := ((L.isOpen_piece _ k1).2 y (k2 hy)).1
    rw [hτ.2.2 p.1 q.1 x y hxr hyr e]
    exact lifts_mul (k4 y hy) (L.liftsRotation p hp _ k1 x hx y (k2 hy) e)
  · obtain ⟨h1, h2, -, h4⟩ := hd q hq
    obtain ⟨k1, k2, -, -⟩ := hd q' hq'
    show (d q').2 y' * L.lift p' (q'.1, (d q').1) x' y' * L.lift p p' x x' =
      (d q').2 y' * L.lift (q.1, (d q).1) (q'.1, (d q').1) y y' * star ((d q).2 y) *
        ((d q).2 y * L.lift p (q.1, (d q).1) x y)
    simp only [mul_assoc]
    rw [← mul_assoc (star ((d q).2 y)), (unit_mul_star (h4 y hy).1).2, one_mul,
      L.lift_comp p hp p' hp' _ k1 x hx x' hx' y' (k2 hy') e (e.symm.trans e''),
      L.lift_comp p hp _ h1 _ k1 x hx y (h2 hy) y' (k2 hy') e' (e'.symm.trans e'')]
  · obtain ⟨k1, k2, k3, -⟩ := hd q hq
    refine (k3.comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) fun r hr => hr.2.1).mul ?_
    exact (L.continuousOn_lift p hp _ k1 V ψ hψ).mono fun r hr => ⟨hr.1, k2 hr.2.1⟩

/-- **Markings carried along isomorphisms.**  An isomorphism of bundles carries a marking by
`(U, w)` to a marking by `(U, w)`. -/
theorem isMarking_of_isCompatible_iso {L : SpinLift P R} {L' : SpinLift Q R}
    (hτ : P.IsBundleIso Q τ) (h : L.IsCompatible L' R τ) (hL : L.IsMarking U w) :
    L'.IsMarking U w := by
  obtain ⟨eR, hm⟩ := id hL
  refine ⟨eR, fun m hmw => ⟨(hm m hmw).1, fun N hN hmN hNU L₁ hc => ?_⟩⟩
  have hs : N \ w ⊆ R := by
    rw [eR]
    exact fun p hp => ⟨(hNU hp.1).1, fun h' => h'.elim (hNU hp.1).2 hp.2⟩
  have hτ' := isBundleIso_star hτ
  obtain ⟨L₂, h₂⟩ := exists_spinPush hτ' L₁
  have k := isCompatible_trans hτ' (fun p hp => hp.1)
    (isCompatible_trans (isBundleIso_refl Q) hs (isCompatible_mono hs h) hc)
    (isCompatible_mono (fun p hp => hp.1) h₂)
  exact (hm m hmw).2 N hN hmN hNU L₂
    (isCompatible_congr k fun i x hx => by rw [one_mul]; exact (hτ.2.1 i x hx).1)

/-- An isomorphism of bundles carries each marking to a marking to which it extends. -/
theorem exists_markingPush (hτ : P.IsBundleIso Q τ) {L : SpinLift P R} (hL : L.IsMarking U w) :
    ∃ L' : SpinLift Q R, L'.IsMarking U w ∧ L.IsCompatible L' R τ :=
  let ⟨L', h⟩ := exists_spinPush hτ L
  ⟨L', isMarking_of_isCompatible_iso hτ h hL, h⟩

section Critical

variable {A : BifoldAtlas 3 I M S} {U w : Set M}

/-- The Hodge star of a 2-form conjugated by rotations is the conjugate of the Hodge star. -/
theorem starTwo_conj (g : BifoldMetric A) {β β' : FrameTwoForm A} {i : A.Index} {x : Coord 3}
    {t : End3} (h : ∀ μ ν, β' i x μ ν = t * β i x μ ν * star t) (μ : Fin 3) :
    starTwo g β' i x μ = t * starTwo g β i x μ * star t := by
  simp only [starTwo, h, Finset.mul_sum, Finset.sum_mul, GaugeAnalysis.mul_smul_end3,
    GaugeAnalysis.smul_mul_end3]

/-- **Critical points carried along isomorphisms.**  If the gradient of the perturbation at the
carried connection, read in the marking `L₀` of the second bundle, is the conjugate of the gradient
at a critical point, then the carried connection is critical, and it has the class of the point. -/
theorem exists_criticalPoint_push (a : FloerData I S U w) (c : a.CriticalPoint)
    {Q : BifoldBundle a.atlas} {τ : FrameZeroForm a.atlas} (hτ : c.1.bundle.IsBundleIso Q τ)
    {L₀ : SpinLift Q (U \ (S ∪ w))} (hL₀ : L₀.IsMarking U w)
    (hc : c.1.spin.IsCompatible L₀ (U \ (S ∪ w)) τ)
    (hgrad : ∀ i, ∀ x ∈ a.atlas.domain i, ∀ μ,
      a.perturbation.gradient a.metric L₀ (Marking.carriedForm τ c.1.form) i x μ =
        τ i x * a.perturbation.gradient a.metric c.1.spin c.1.form i x μ * star (τ i x)) :
    Marking.carriedForm τ c.1.form ∈ criticalForms a.metric a.perturbation L₀ ∧
      ∃ c' : a.CriticalPoint,
        c'.1 = ⟨Q, Marking.carriedForm τ c.1.form,
            Marking.isConnection_carriedForm hτ c.1.isConnection, L₀, hL₀⟩ ∧
          (Quot.mk _ c' : a.CriticalClass) = Quot.mk _ c := by
  have hB' := Marking.isConnection_carriedForm hτ c.1.isConnection
  have hcar := Marking.carries_carriedForm (B := c.1.form) hτ
  have hcrit : Marking.carriedForm τ c.1.form ∈ criticalForms a.metric a.perturbation L₀ := by
    refine ⟨hB', fun i x hx => funext fun μ => ?_⟩
    have hF : ∀ μ ν, curvature (Marking.carriedForm τ c.1.form) i x μ ν =
        τ i x * curvature c.1.form i x μ ν * star (τ i x) := fun μ ν => by
      rw [← curvature_mul_of_carries hτ.1 c.1.isConnection.1 hB'.1 hcar hx μ ν, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]
    have h0 := congrFun (c.2.2 i x hx) μ
    show starTwo a.metric (curvature (Marking.carriedForm τ c.1.form)) i x μ +
      a.perturbation.gradient a.metric L₀ (Marking.carriedForm τ c.1.form) i x μ = 0
    rw [starTwo_conj a.metric hF μ, hgrad i x hx μ, ← add_mul, ← mul_add]
    rw [show starTwo a.metric (curvature c.1.form) i x μ +
      a.perturbation.gradient a.metric c.1.spin c.1.form i x μ = 0 from h0, mul_zero, zero_mul]
  exact ⟨hcrit, ⟨⟨_, _, hB', L₀, hL₀⟩, hcrit⟩, rfl, (Quot.sound ⟨τ, hτ, hcar, hc⟩).symm⟩

end Critical

end GaugeAnalysis

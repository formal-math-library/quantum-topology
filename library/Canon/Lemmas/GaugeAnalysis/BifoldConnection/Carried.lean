/-
Markings carried along isomorphisms of bifold bundles.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.GaugeAnalysis.Marking.Transport

/-!
# Identifications of bundles as markings

An identification of the frames of two bundles over the regular part of a set carries a lift of the
first to a lift of the second, on finer pieces, and the lift is determined up to isomorphism over
the identity.  Carried along an isomorphism of bundles a marking stays one.  So the markings of a
bundle by data are the identifications with a marked model, up to those that lift.

## Main results

* `GaugeAnalysis.BifoldConnection.exists_carriedLift`: a lift is carried along an identification.
* `GaugeAnalysis.BifoldConnection.isCompatible_unique`: the carried lift is unique up to isomorphism.
* `GaugeAnalysis.BifoldConnection.exists_carriedMarking`: carried markings.
* `GaugeAnalysis.BifoldConnection.exists_isIso_carried`: carried marked connections.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace GaugeAnalysis.BifoldConnection

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A} {R R' U w : Set M}
  {τ : FrameZeroForm A}

/-- Continuous rotations of the frames at the regular points over `R` which commute with the
changes of frames carry a lift of `P` over `R` to one of `Q`. -/
theorem exists_carriedLift (L : SpinLift P R)
    (hc : ∀ i, ContinuousOn (τ i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ R})
    (hrot : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ R → IsRotation (τ i x))
    (hn : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x ∈ R →
      A.chart i x = A.chart j y →
        Q.transition i j x y * τ i x = τ j y * P.transition i j x y) :
    ∃ L' : SpinLift Q R, L.IsCompatible L' R τ := by
  let good : Set (A.Index × Set (Coord n)) := {p | IsOpen p.2 ∧
    ∃ (p₀ : A.Index × Set (Coord n)) (v : Coord n → ℍ[ℝ]), p₀ ∈ L.pieces ∧ p₀.1 = p.1 ∧
      p.2 ⊆ p₀.2 ∧ ContinuousOn v p.2 ∧ ∀ x ∈ p.2, LiftsRotation (v x) (τ p.1 x)}
  choose par v hpar hi hsub hv hlift using fun p (hp : p ∈ good) => hp.2
  have hreg : ∀ p (hp : p ∈ good), ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R :=
    fun p hp x hx => hi p hp ▸ (L.isOpen_piece _ (hpar p hp)).2 x (hsub p hp hx)
  have hcar : ∀ p (hp : p ∈ good) (x), A.chart (par p hp).1 x = A.chart p.1 x :=
    fun p hp x => by rw [hi p hp]
  open Classical in
  let lift : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p q x y => if h : p ∈ good ∧ q ∈ good then
      v q h.2 y * L.lift (par p h.1) (par q h.2) x y * star (v p h.1 x) else 0
  have hL : ∀ p (hp : p ∈ good) q (hq : q ∈ good) (x y), lift p q x y =
      v q hq y * L.lift (par p hp) (par q hq) x y * star (v p hp x) :=
    fun p hp q hq x y => dif_pos ⟨hp, hq⟩
  let L' : SpinLift Q R :=
  { pieces := good
    isOpen_piece := fun p hp => ⟨hp.1, hreg p hp⟩
    exists_piece := fun m hm => by
      obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
      have hsub' : p.2 ⊆ {x | A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R} :=
        (L.isOpen_piece p hp).2
      obtain ⟨N, c, hN, hxN, hNp, hcN, hcl⟩ := Marking.exists_continuousOn_lifts
        (L.isOpen_piece p hp).1 ((hc p.1).mono hsub')
        (fun y hy => hrot _ y (hsub' hy).1 (hsub' hy).2) hx
      exact ⟨(p.1, N), ⟨hN, p, c, hp, rfl, hNp, hcN, hcl⟩, x, hxN, rfl⟩
    lift := lift
    liftsRotation := fun p hp q hq x hx y hy h => by
      obtain ⟨hxr, hxR⟩ := hreg p hp x hx
      have hyr := (hreg q hq y hy).1
      have a := L.liftsRotation _ (hpar p hp) _ (hpar q hq) x (hsub p hp hx) y (hsub q hq hy)
        (by rw [hcar p hp, hcar q hq]; exact h)
      rw [hi p hp, hi q hq] at a
      have b := lifts_mul (lifts_mul (hlift q hq y hy) a)
        (liftsRotation_star (hrot _ x hxr hxR) (hlift p hp x hx))
      rw [← hn p.1 q.1 x y hxr hyr hxR h, mul_assoc (Q.transition p.1 q.1 x y),
        mul_star_of_isRotation (hrot _ x hxr hxR),
        mul_one, ← hL p hp q hq] at b
      exact b
    lift_comp := fun p hp q hq o ho x hx y hy z hz h1 h2 => by
      obtain ⟨-, hu⟩ := unit_mul_star (hlift q hq y hy).1
      rw [hL q hq o ho, hL p hp q hq, hL p hp o ho,
        ← L.lift_comp _ (hpar p hp) _ (hpar q hq) _ (hpar o ho) x (hsub p hp hx) y (hsub q hq hy)
          z (hsub o ho hz) (by rw [hcar p hp, hcar q hq]; exact h1)
          (by rw [hcar q hq, hcar o ho]; exact h2)]
      simp only [mul_assoc]
      rw [← mul_assoc (star (v q hq y)), hu, one_mul]
    continuousOn_lift := fun p hp q hq V ψ hl => by
      have hψ : MapsTo ψ {r ∈ V ∩ p.2 | ψ r ∈ q.2} q.2 := fun r hr => hr.2
      have hl' : A.IsLift (par p hp).1 (par q hq).1 V ψ := by rw [hi p hp, hi q hq]; exact hl
      refine ((((hv q hq).comp (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1) hψ).mul
        ((L.continuousOn_lift _ (hpar p hp) _ (hpar q hq) V ψ hl').mono fun r hr =>
          ⟨⟨hr.1.1, hsub p hp hr.1.2⟩, hsub q hq hr.2⟩)).mul
          (continuous_star.comp_continuousOn ((hv p hp).mono fun r hr => hr.1.2))).congr
          fun r _ => hL p hp q hq r (ψ r) }
  open Classical in
  refine ⟨L', fun p q x y => if h : q ∈ good then v q h y * L.lift p (par q h) x y else 0,
    fun p hp q hq x hx y hy h hm => ?_, fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy'
      h1 h2 h3 hm => ?_, fun p hp q hq V ψ hl => ?_⟩
  · replace hq : q ∈ good := hq
    have a := L.liftsRotation p hp _ (hpar q hq) x hx y (hsub q hq hy)
      (by rw [hcar q hq]; exact h)
    rw [hi q hq] at a
    have b := lifts_mul (hlift q hq y hy) a
    rw [← hn p.1 q.1 x y ((L.isOpen_piece p hp).2 x hx).1 (hreg q hq y hy).1 hm h] at b
    simp only [dif_pos hq]
    exact b
  · replace hq : q ∈ good := hq
    replace hq' : q' ∈ good := hq'
    obtain ⟨-, hu⟩ := unit_mul_star (hlift q hq y hy).1
    show (dite _ _ _) * _ = lift q q' y y' * (dite _ _ _)
    rw [dif_pos hq, dif_pos hq', hL q hq q' hq']
    simp only [mul_assoc]
    rw [← mul_assoc (star (v q hq y)), hu, one_mul,
      L.lift_comp p hp p' hp' _ (hpar q' hq') x hx x' hx' y' (hsub q' hq' hy') h1
        (by rw [hcar q' hq']; exact h1.symm.trans h3),
      L.lift_comp p hp _ (hpar q hq) _ (hpar q' hq') x hx y (hsub q hq hy) y' (hsub q' hq' hy')
        (by rw [hcar q hq]; exact h2) (by rw [hcar q hq, hcar q' hq']; exact h2.symm.trans h3)]
  · replace hq : q ∈ good := hq
    have hl' : A.IsLift p.1 (par q hq).1 V ψ := by rw [hi q hq]; exact hl
    exact (((hv q hq).comp (hl.2.2.2.1.continuousOn.mono fun r hr => hr.1.1)
      fun r hr => hr.2.1).mul
        ((L.continuousOn_lift p hp _ (hpar q hq) V ψ hl').mono fun r hr =>
          ⟨hr.1, hsub q hq hr.2.1⟩)).congr fun r _ => dif_pos hq

/-- Lifts to which one isomorphism of bundles extends are isomorphic over the identity. -/
theorem isCompatible_unique {L : SpinLift P R} {L₁ : SpinLift Q R} {L₂ : SpinLift Q R'}
    (hτ : P.IsBundleIso Q τ) (h₁ : L.IsCompatible L₁ R τ) (h₂ : L.IsCompatible L₂ R τ) :
    L₁.IsCompatible L₂ R fun _ _ => 1 := by
  obtain ⟨u, hu, hu', hu''⟩ := isCompatible_trans hτ Subset.rfl (isCompatible_symm hτ h₁) h₂
  refine ⟨u, fun p hp q hq x hx y hy h hm => ?_, hu', hu''⟩
  simpa [mul_star_of_isRotation (hτ.2.1 p.1 x ((L₁.isOpen_piece p hp).2 x hx).1.1)]
    using hu p hp q hq x hx y hy h hm

/-- The lift carried along an isomorphism of bundles from a marking by `(U, w)` is a marking by
`(U, w)`. -/
theorem isMarking_of_carried (hτ : P.IsBundleIso Q τ) {L : SpinLift P R} {L' : SpinLift Q R}
    (h : L.IsCompatible L' R τ) (hL : L.IsMarking U w) : L'.IsMarking U w := by
  obtain ⟨e, hm⟩ := hL
  refine ⟨e, fun m hmw => ⟨(hm m hmw).1, fun N hN hmN hNU K hK => ?_⟩⟩
  have hσ := isBundleIso_star hτ
  obtain ⟨K₀, hK₀⟩ := exists_carriedLift (Q := P) (τ := fun i x => star (τ i x)) K
    (fun i => (hσ.1 i).continuousOn.mono fun x hx => hx.1.1)
    (fun i x hx _ => hσ.2.1 i x hx.1) fun i j x y hx hy _ he => hσ.2.2 i j x y hx hy he
  have hs : N \ w ⊆ R := by
    rw [e]
    exact fun p hp => ⟨(hNU hp.1).1, fun h' => h'.elim (hNU hp.1).2 hp.2⟩
  obtain ⟨u, hu, hu', hu''⟩ := isCompatible_trans hσ sdiff_subset
    (isCompatible_trans (isBundleIso_refl Q) hs (isCompatible_mono hs h) hK)
    (isCompatible_mono sdiff_subset hK₀)
  refine (hm m hmw).2 N hN hmN hNU K₀ ⟨u, fun p hp q hq x hx y hy h' hm' => ?_, hu', hu''⟩
  simpa [(hτ.2.1 p.1 x ((L.isOpen_piece p hp).2 x hx).1.1).1]
    using hu p hp q hq x hx y hy h' hm'

/-- **An identification with a marked bundle is a marking.**  Along an isomorphism of bundles a
marking by `(U, w)` is carried to a marking by `(U, w)`, unique up to isomorphism. -/
theorem exists_carriedMarking (hτ : P.IsBundleIso Q τ) {L : SpinLift P R} (hL : L.IsMarking U w) :
    ∃ L' : SpinLift Q R, L.IsCompatible L' R τ ∧ L'.IsMarking U w ∧
      ∀ L'' : SpinLift Q R, L.IsCompatible L'' R τ → L'.IsCompatible L'' R fun _ _ => 1 := by
  obtain ⟨L', hL'⟩ := exists_carriedLift (Q := Q) L
    (fun i => (hτ.1 i).continuousOn.mono fun x hx => hx.1.1)
    (fun i x hx _ => hτ.2.1 i x hx.1) fun i j x y hx hy _ he => hτ.2.2 i j x y hx hy he
  exact ⟨L', hL', isMarking_of_carried hτ hL' hL, fun L'' h => isCompatible_unique hτ hL' h⟩

/-- Every isomorphism out of the bundle of a marked connection is an isomorphism to some marked
connection on its target. -/
theorem exists_isIso_carried (c : MarkedConnection A U w) (hτ : c.bundle.IsBundleIso Q τ) :
    ∃ c' : MarkedConnection A U w, c'.bundle = Q ∧ c.IsIso c' τ := by
  obtain ⟨L', hL', hm, -⟩ := exists_carriedMarking hτ c.isMarking
  exact ⟨⟨Q, Marking.carriedForm τ c.form, Marking.isConnection_carriedForm hτ c.isConnection, L',
    hm⟩, rfl, hτ, Marking.carries_carriedForm hτ, hL'⟩

end GaugeAnalysis.BifoldConnection

end

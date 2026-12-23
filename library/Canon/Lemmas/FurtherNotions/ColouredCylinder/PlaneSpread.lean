/-
Maps of a surface that are radial round marked points.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.ColouredCylinder.PlaneSystem

/-!
# Maps given in the planes

A map on the planes round the marked points and a map of the surface which agree off the discs of
some radius make one map of the surface.

## Main definitions

* `FurtherNotions.ColouredCylinder.PlaneSystem.discs D R`: the closed discs of radius `R`.
* `FurtherNotions.ColouredCylinder.PlaneSystem.spread D A B`: the map put together.
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric

noncomputable section

namespace FurtherNotions.ColouredCylinder.PlaneSystem

variable {S : ClosedOrientedManifold 2} {M : Set S.carrier} (D : PlaneSystem S M)

variable {D} in
/-- The point and the plane are determined. -/
theorem disc_inj {p q : S.carrier} (hp : p ∈ M) (hq : q ∈ M) {v w : EuclideanSpace ℝ (Fin 2)}
    (h : D.disc p v = D.disc q w) : p = q ∧ v = w := by
  obtain rfl := D.eq_of_disc_eq p hp q hq v w h
  exact ⟨rfl, D.injective_disc p h⟩

/-- The centres are the only marked points in the planes. -/
theorem disc_mem_iff {p : S.carrier} (hp : p ∈ M) {v : EuclideanSpace ℝ (Fin 2)} :
    D.disc p v ∈ M ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (disc_inj hp h (D.disc_zero h).symm).2
  · rw [h, D.disc_zero hp]
    exact hp

/-- The closed discs of radius `R` round the marked points. -/
def discs (R : ℝ) : Set S.carrier := ⋃ p ∈ M, D.disc p '' closedBall 0 R

/-- The closed discs form a closed set. -/
theorem isClosed_discs (hM : M.Finite) (R : ℝ) : IsClosed (D.discs R) :=
  hM.isClosed_biUnion fun p _ => ((isCompact_closedBall 0 R).image
    (D.isLocalDiffeomorph_disc p).contMDiff.continuous).isClosed

/-- Membership in the closed discs. -/
theorem disc_mem_discs_iff {p : S.carrier} (hp : p ∈ M) {v : EuclideanSpace ℝ (Fin 2)} {R : ℝ} :
    D.disc p v ∈ D.discs R ↔ ‖v‖ ≤ R := by
  simp only [discs, mem_iUnion]
  refine ⟨?_, fun h => ⟨p, hp, v, by simpa using h, rfl⟩⟩
  rintro ⟨q, hq, w, hw, e⟩
  rw [← (disc_inj hq hp e).2]
  simpa using hw

/-- A point in the closed discs. -/
theorem exists_of_mem_discs {x : S.carrier} {R : ℝ} (h : x ∈ D.discs R) :
    ∃ p ∈ M, ∃ v, ‖v‖ ≤ R ∧ D.disc p v = x := by
  simp only [discs, mem_iUnion] at h
  obtain ⟨p, hp, v, hv, e⟩ := h
  exact ⟨p, hp, v, by simpa using hv, e⟩

open Classical in
/-- The map given by `A` in the planes and by `B` elsewhere. -/
def spread {Y : Type*} (A : S.carrier → EuclideanSpace ℝ (Fin 2) → Y) (B : S.carrier → Y)
    (x : S.carrier) : Y :=
  if h : ∃ q : S.carrier × EuclideanSpace ℝ (Fin 2), q.1 ∈ M ∧ D.disc q.1 q.2 = x then
    A h.choose.1 h.choose.2
  else B x

variable {Y : Type*} {A : S.carrier → EuclideanSpace ℝ (Fin 2) → Y} {B : S.carrier → Y}

/-- The map in the planes. -/
theorem spread_disc {p : S.carrier} (hp : p ∈ M) (v : EuclideanSpace ℝ (Fin 2)) :
    D.spread A B (D.disc p v) = A p v := by
  have h : ∃ q : S.carrier × EuclideanSpace ℝ (Fin 2), q.1 ∈ M ∧ D.disc q.1 q.2 = D.disc p v :=
    ⟨(p, v), hp, rfl⟩
  obtain ⟨h1, h2⟩ := disc_inj h.choose_spec.1 hp h.choose_spec.2
  rw [spread, dif_pos h, h1, h2]

/-- The map off the discs. -/
theorem spread_of_notMem {R : ℝ} (hAB : ∀ p ∈ M, ∀ v, R ≤ ‖v‖ → A p v = B (D.disc p v))
    {x : S.carrier} (hx : x ∉ D.discs R) : D.spread A B x = B x := by
  by_cases h : ∃ q : S.carrier × EuclideanSpace ℝ (Fin 2), q.1 ∈ M ∧ D.disc q.1 q.2 = x
  · obtain ⟨⟨p, v⟩, hp, rfl⟩ := h
    rw [D.spread_disc hp]
    exact hAB p hp v (le_of_not_ge fun hv => hx ((D.disc_mem_discs_iff hp).2 hv))
  · rw [spread, dif_neg h]

/-- Near a point off the discs the map is the given one. -/
theorem spread_eventuallyEq (hM : M.Finite) {R : ℝ}
    (hAB : ∀ p ∈ M, ∀ v, R ≤ ‖v‖ → A p v = B (D.disc p v)) {x : S.carrier}
    (hx : x ∉ D.discs R) : B =ᶠ[𝓝 x] D.spread A B := by
  filter_upwards [(D.isClosed_discs hM R).isOpen_compl.mem_nhds hx] with y hy
  exact (D.spread_of_notMem hAB hy).symm

/-- The map is smooth in the planes where it is given by a smooth map. -/
theorem contMDiffAt_spread {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y]
    {p : S.carrier} (hp : p ∈ M) {v : EuclideanSpace ℝ (Fin 2)}
    (hA : ContMDiffAt (𝓡 2) J ∞ (A p) v) :
    ContMDiffAt (𝓡 2) J ∞ (D.spread A B) (D.disc p v) := by
  have h := D.isLocalDiffeomorph_disc p v
  have h1 : h.localInverse (D.disc p v) = v := h.localInverse_left_inv h.localInverse_mem_target
  have h2 : ContMDiffAt (𝓡 2) J ∞ (A p ∘ h.localInverse) (D.disc p v) :=
    ContMDiffAt.comp _ (by rwa [h1]) h.localInverse_contMDiffAt
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  have hy' : D.disc p (h.localInverse y) = y := hy
  rw [Function.comp_apply, ← D.spread_disc (A := A) (B := B) hp, hy']

/-- The map is a local diffeomorphism in the planes where it is given by one. -/
theorem isLocalDiffeomorphAt_spread {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y]
    [ChartedSpace H' Y] {p : S.carrier} (hp : p ∈ M) {v : EuclideanSpace ℝ (Fin 2)}
    (hA : IsLocalDiffeomorphAt (𝓡 2) J ∞ (A p) v) :
    IsLocalDiffeomorphAt (𝓡 2) J ∞ (D.spread A B) (D.disc p v) :=
  isLocalDiffeomorphAt_of_eventually_comp_eq (D.isLocalDiffeomorph_disc p v) hA
    (Eventually.of_forall fun w => D.spread_disc hp w)

end FurtherNotions.ColouredCylinder.PlaneSystem

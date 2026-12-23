import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart

/-!
# The group of the cover on the flags of the cusps

A deck transformation carries the flags of the cusps at one point to those of the translated
cusps, moved by one element of `PGL_m`.  So the functions of the flags at the corners of a lifted
face or square do not change when the corners are translated.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_smul_cuspFlags`: the element.
-/

open FareySet Filter Topology FockGoncharov
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  {P : Finset M} {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
  {p : X → ↥((P : Set M)ᶜ)} {C : Type*} [CircularOrder C] {G : Type*} [Group G] [MulAction G C]
  [MulAction G X] {cusp : C → Filter X} {ι : Type*} {L : FramedLocalSystem K m P}

/-- **A translation of the cusps moves their flags by one element.** -/
theorem exists_smul_cuspFlags (U : FareySet.IdealTriangulation G p cusp ι) {hp : Continuous p}
    {e : X} {Φ : C → Flag K m} (hΦ : ∀ c, IsCuspFlag L hp (cusp c) e (Φ c)) (g : G) :
    ∃ A : PGL(m, K), ∀ c, Φ (g • c) = A • Φ c := by
  have hcont : Continuous fun z : X => g • z :=
    U.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul g
  have hp' : ∀ z : X, p (g • z) = p z := fun z =>
    U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  refine ⟨liftTransport L hp (g • e) e, fun c => ?_⟩
  have h := ((hΦ c).comp hcont hp').move e
  rw [U.map_smul_cusp] at h
  have := U.cusp_neBot (g • c)
  exact (hΦ (g • c)).unique h

end GarsideBaxter.DonaldsonThomas

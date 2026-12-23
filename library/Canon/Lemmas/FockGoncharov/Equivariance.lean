/-
The charts of ideal triangulations are equivariant under homeomorphisms.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart

/-!
# Equivariance of the charts

A homeomorphism preserving the punctures carries a triangulation and a framed local system to
new ones with the same flags at the corners, hence with the same coordinates.

## Main results

* `FockGoncharov.hasCoordinates_pushforward_iff`: the equivariance.
-/

open Surface Filter Topology
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*}

/-- Paths that agree as functions have the same transport. -/
theorem transport_eq_of_forall {X G : Type*} [TopologicalSpace X] [Group G]
    (ρ : CategoryTheory.Functor (FundamentalGroupoid X) (CategoryTheory.SingleObj G)) {x y x' y' : X} (γ : Path x y)
    (γ' : Path x' y') (hx : x = x') (hy : y = y') (h : ∀ t, γ t = γ' t) :
    transport ρ γ = transport ρ γ' := by
  subst hx hy
  rw [show γ = γ' from Path.ext (funext h)]

/-- The flag at a corner does not change under a homeomorphism of the surface. -/
theorem isCornerFlag_pushforward_iff (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (L : FramedLocalSystem K m P) (f : F) (i : Fin 3)
    (y : idealTriangle) (G : Flag K m) :
    IsCornerFlag (mappedTriangulation h hh T) (L.pushforward h hh) f i y G ↔
      IsCornerFlag T L f i y G := by
  set r := FramedLocalSystem.restrictHomeomorph h hh
  have key : ∀ (p p' : P), (p' : M) = h.symm p → ∀ z,
      transport (L.pushforward h hh).localSystem
          ((trianglePath z y).map ((mappedTriangulation h hh T).faceC f).continuous) •
        (L.pushforward h hh).flag p ((mappedTriangulation h hh T).faceMap f z) =
      transport L.localSystem ((trianglePath z y).map (T.faceC f).continuous) •
        L.flag p' (T.faceMap f z) := by
    intro p p' hp z
    have hw : ∀ w, r.symm ((mappedTriangulation h hh T).faceMap f w) = T.faceMap f w :=
      fun w ↦ r.symm_apply_apply _
    have hflag : (L.pushforward h hh).flag p ((mappedTriangulation h hh T).faceMap f z) =
        L.flag p' (T.faceMap f z) := by
      change L.flag ⟨h.symm p, _⟩ (r.symm _) = _
      rw [hw]
      congr 1
      exact Subtype.ext hp.symm
    rw [hflag]
    congr 1
    change transport L.localSystem
      (((trianglePath z y).map ((mappedTriangulation h hh T).faceC f).continuous).map
        r.symm.continuous) = _
    exact transport_eq_of_forall _ _ _ (hw z) (hw y) fun t ↦ hw _
  constructor
  · rintro ⟨p, hlim, hG⟩
    let p' : P := ⟨h.symm p, (hh _).1 (by simp)⟩
    refine ⟨p', ?_, hG.mono fun z hz ↦ ?_⟩
    · have := (h.symm.continuous.tendsto (p : M)).comp hlim
      simpa [Function.comp_def, mappedTriangulation, FramedLocalSystem.restrictHomeomorph]
        using this
    · rw [hz, key p p' rfl z]
  · rintro ⟨p, hlim, hG⟩
    refine ⟨⟨h p, (hh _).2 p.2⟩, ?_, hG.mono fun z hz ↦ ?_⟩
    · exact (h.continuous.tendsto (p : M)).comp hlim
    · rw [hz, key _ p (by simp) z]

/-- **Equivariance of the chart.**  The pushed forward system has in the chart of the image
triangulation the coordinates of the system in the chart of the triangulation. -/
theorem hasCoordinates_pushforward_iff (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P)
    (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K) :
    HasCoordinates (mappedTriangulation h hh T) σ (L.pushforward h hh) x ↔
      HasCoordinates T σ L x := by
  simp only [HasCoordinates, isCornerFlag_pushforward_iff]
  exact Iff.rfl

end FockGoncharov

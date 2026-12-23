/-
Two pointed curves with the same points are given the same germs at the points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.FamilyChange
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.NormalForm
import Canon.Lemmas.Manifold.ImplantIsotopy
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.Pointed
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ

/-!
# Normal form at the points

Of two pointed curves with the same points one is carried by a diffeomorphism of the marked
surface which fixes the points to a curve with the coordinates of the other near each point.  The
vacua of the carried curve have the dimension of those of the original one.

## Main results

* `LevelVacua.exists_pointedCurve_coord_eventuallyEq`: the carried curve.
-/

open BordismB BordismB.MarkedSurface Filter Set Function Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

open FarTopology.ConformalBlocks

namespace LevelVacua

variable {S : MarkedSurface} {m : ℕ} (D : LevelData)

/-- Vacua of a curve inject into those of an image under a diffeomorphism keeping the labels. -/
theorem finrank_vacua_le_of_isImage {φ : Morphism.MarkedDiffeo S S} {c c' : PointedCurve S m}
    (h : PointedCurve.IsImage φ c c') {l : S.points → D.Label}
    (hl : ∀ p : S.points, l ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p) :
    finrank ℂ (vacua D c l) ≤ finrank ℂ (vacua D c' l) := by
  have := finiteDimensional_vacua D c' l
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (pushForm D φ l l hl).toLinearMap.restrict fun _ hΦ => pushForm_mem_vacua hl h hΦ)
    fun x y e => Subtype.ext ((pushForm D φ l l hl).injective (congrArg Subtype.val e))

/-- **Normal form at the points**: for two curves with the same points there is a curve with the
points and the germs of coordinates of the first and vacua of the dimension of those of the
second. -/
theorem exists_pointedCurve_coord_eventuallyEq {a b : PointedCurve S m} (h : a.point = b.point) :
    ∃ b' : PointedCurve S m, b'.point = a.point ∧
      (∀ i, b'.coord i =ᶠ[𝓝 (a.point i)] a.coord i) ∧
        ∀ l : S.points → D.Label, finrank ℂ (vacua D b' l) = finrank ℂ (vacua D b l) := by
  obtain ⟨φ, hφp, hφc⟩ := PointedCurve.exists_markedDiffeo_coord h
  let ψ : Morphism.MarkedDiffeo S S := ⟨φ.1.symm, φ.2.symm⟩
  have hfix : ∀ p : S.points, φ.1 (p : S.surface.carrier) = p := fun p => by
    have := hφp (.inl p)
    rwa [show a.point (.inl p) = p from a.point_inl p] at this
  have hψ : ∀ i, ψ.1 (a.point i) = a.point i := fun i =>
    φ.1.injective ((φ.1.apply_symm_apply _).trans (hφp i).symm)
  have hψp : ∀ p : S.points, ψ.1 (p : S.surface.carrier) = p := fun p =>
    φ.1.injective ((φ.1.apply_symm_apply _).trans (hfix p).symm)
  have hidx : ∀ i, indexEquiv ψ m i = i := by
    rintro (p | k)
    · exact congrArg Sum.inl (Subtype.ext (hψp p))
    · rfl
  have hb := b.isImage_image ψ
  have hpt : ∀ i, (b.image ψ).point i = a.point i := fun i => by
    have := hb.point_eq i
    rw [hidx i] at this
    rw [this, ← congrFun h i, hψ i]
  refine ⟨b.image ψ, funext hpt, fun i => ?_, fun l => ?_⟩
  · have h1 := hb.coord_eventuallyEq i
    rw [hidx i, ← congrFun h i] at h1
    have ht : Tendsto φ.1 (𝓝 (a.point i)) (𝓝 (a.point i)) := by
      simpa only [hφp i] using φ.1.continuous.tendsto (a.point i)
    filter_upwards [ht.eventually h1, hφc i] with y hy hye
    change (b.image ψ).coord i (φ.1.symm (φ.1 y)) = b.coord i (φ.1 y) at hy
    rw [φ.1.symm_apply_apply] at hy
    exact hy.trans hye
  · have hl : ∀ p : S.points, l ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l p := fun p =>
      congrArg l (Subtype.ext (hψp p))
    refine le_antisymm (finrank_vacua_le_of_isImage D hb.symm fun p => ?_)
      (finrank_vacua_le_of_isImage D hb hl)
    exact congrArg l (Subtype.ext (φ.1.injective ((congrArg φ.1
      (show ψ.1.symm (p : S.surface.carrier) = φ.1 p from rfl)).trans
        (congrArg φ.1 (hfix p)))))

end LevelVacua

end

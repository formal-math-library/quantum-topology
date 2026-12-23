/-
The satellite of a framed link is well defined.
-/
import Canon.Lemmas.Homfly.Satellite.TubeUnique

/-!
# The satellite of a framed link

* `Homfly.existsUnique_satellite`: the links obtained by putting given patterns into the tubes of a
  framed link, for all tubular families of the link, form exactly one isotopy class: the satellite
  with these patterns.
-/

noncomputable section

namespace Homfly

open Set Annulus

/-- A framed link `L` of three-space has exactly one satellite with given patterns `D i` in the
thickened annulus, up to isotopy: there are tubular families of `L`, and the links they form from
the patterns are all isotopic. -/
theorem existsUnique_satellite {k : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k)
    (D : Fin k → ClosedLink region) :
    ∃! S : Quot (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)),
      ∃ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (hE : IsTubularFamily L E), Quot.mk _ (hE.isEmbeddingFamily.push D) = S := by
  obtain ⟨E, hE⟩ := exists_isTubularFamily L
  refine ⟨_, ⟨E, hE, rfl⟩, ?_⟩
  rintro _ ⟨E', hE', rfl⟩
  exact hE'.mk_push_eq hE D

end Homfly

/-
Continuity of the maps of orientation coverings induced by maps with bijective differentials.
-/
import Canon.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Published2.OrientationCover

/-!
# Induced maps of orientation coverings

A map of class `C¹` whose differential is bijective at every point sends a point with an
orientation of the tangent space there to its image with the image of the orientation.  This
defines a continuous map of the orientation coverings.

## Main results

* `Published2.OrientationCover.continuous_mk_congr`: the map of orientation coverings is continuous.
-/

open scoped Manifold Topology
open Module

namespace Published2.OrientationCover

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type v'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- Let `f` be of class `C¹` with bijective differentials.  The map that sends the pair of `y` and
an orientation at `y` to the pair of `f y` and the image of the orientation is continuous. -/
theorem continuous_mk_congr {f : N → M} (hf : ContMDiff J I 1 f)
    (hf' : ∀ y, Function.Bijective (mfderiv J I f y)) :
    Continuous fun ξ : OrientationCover J N => mk (f ξ.proj) (Orientation.congr
      (LinearEquiv.ofBijective (mfderiv J I f ξ.proj).toLinearMap (hf' ξ.proj))
        ξ.localOrientation) := by
  let e (y : N) : TangentSpace J y ≃ₗ[ℝ] TangentSpace I (f y) :=
    LinearEquiv.ofBijective (mfderiv J I f y).toLinearMap (hf' y)
  refine continuous_iff_continuousAt.2 fun ξ₀ =>
    (Manifold.TwistedIBundle.Cover.nhds_hasBasis _).tendsto_right_iff.2 fun V hV => ?_
  have hcar : Manifold.CarriesOrientation (E := E') (E' := E) ξ₀.localOrientation
      (Orientation.congr (e ξ₀.proj) ξ₀.localOrientation) (mfderiv J I f ξ₀.proj) :=
    ⟨e ξ₀.proj, fun _ => rfl, rfl⟩
  have hp : Filter.Tendsto (proj : OrientationCover J N → N) (𝓝 ξ₀) (𝓝 ξ₀.proj) :=
    isLocalHomeomorph_proj.continuous.continuousAt
  filter_upwards [hp.eventually
      (Manifold.Orientation.eventually_exists_congr_eq_of_contMDiffAt (hf ξ₀.proj) hcar),
    hp.eventually (hf.continuous.continuousAt.eventually hV),
    hp.eventually ((chartAt H' ξ₀.proj).open_source.mem_nhds (mem_chart_source H' ξ₀.proj)),
    Manifold.TwistedIBundle.Cover.sheet_mem_nhds ξ₀ Filter.univ_mem] with ξ hC hξV hξ hs
  obtain ⟨C, hC, hCo⟩ := hC
  obtain ⟨-, A, hA, hAo⟩ := hs
  have hD (v : TangentSpace J ξ.proj) : C (A v) =
      tangentCoordChange I (f ξ.proj) (f ξ₀.proj) (f ξ.proj) (e ξ.proj v) := by
    refine (hC (A v)).trans (congrArg _ (congrArg (mfderiv J I f ξ.proj) ?_))
    exact (congrArg _ (hA v)).trans
      ((Manifold.tangentCoordChangeEquiv (I := J) hξ).symm_apply_apply v)
  refine ⟨hξV, (e ξ.proj).symm.trans (A.trans C), fun w => ?_, ?_⟩
  · refine (hD ((e ξ.proj).symm w)).trans (congrArg _ ((e ξ.proj).apply_symm_apply w))
  · refine (Manifold.Orientation.reindex_map_map_eq C.finrank_eq (e ξ.proj) A C
      ((e ξ.proj).symm.trans (A.trans C)) (fun v => ?_) ξ.localOrientation).symm.trans ?_
    · exact congrArg (fun w => C (A w)) ((e ξ.proj).symm_apply_apply v).symm
    · exact (congrArg (Orientation.congr C) hAo).trans hCo

end Published2.OrientationCover

import Canon.Bridge.Proofs.Casson.ReciprocalSurgery

/-!
# Oriented tubes of knots

`Canon.IsOrientedTube o K τ` speaks of an orientation-preserving smooth open embedding `τ` of
`S¹ × ℂ` whose core is the set `K`; `Knot.Tube.PreservesOrientation` speaks of a tubular
neighbourhood of a parametrised link, each of whose solid tori is a map of `ℝ × ℂ` with period `2π`
in the first variable.  The two agree when the circle is read at an angle.

## Main results

* `preservesOrientation_iff_isOrientedTube`: a tubular neighbourhood preserves
  orientation exactly when its solid tori are oriented tubes of the components.
* `isOrientedTube_iff_preservesOrientation`: the oriented tubes of a set are the
  solid tori of the orientation-preserving tubular neighbourhoods of knots with that image.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.OrientedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A tubular neighbourhood `T` of a link in an oriented 3-manifold preserves orientation, in the
sense of `Knot.Tube.PreservesOrientation`, exactly when each of its solid tori, read as a map `τ i`
of `S¹ × ℂ`, is an oriented tube of its component in the sense of `Canon.IsOrientedTube`. -/
theorem preservesOrientation_iff_isOrientedTube {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (o : Manifold.Orientation (𝓡 3) M) (τ : Fin n → Circle × ℂ → M)
    (hτ : ∀ i t w, τ i (Circle.exp t, w) = T i (t, w)) :
    T.PreservesOrientation o ↔ ∀ i, Canon.IsOrientedTube o.toOther (range (L i)) (τ i) := by
  have := L.t2Space
  obtain rfl : τ = T.circleTube := by
    funext i ⟨z, w⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    rw [hτ, T.circleTube_exp]
  refine ⟨T.isOrientedTube_circleTube, fun h i => ?_⟩
  have hi : (h i).tube 0 = T i := T.circleTube_comp_exp i
  exact hi ▸ (h i).preservesOrientation_tube 0

/-- In an oriented Hausdorff 3-manifold the oriented tubes `τ` of a set `K`, in the sense of
`Canon.IsOrientedTube`, are the solid tori of the tubular neighbourhoods of knots with image `K`
which preserve orientation in the sense of `Knot.Tube.PreservesOrientation`. -/
theorem isOrientedTube_iff_preservesOrientation [T2Space M] (o : Canon.ManifoldOrientation (𝓡 3) M)
    (K : Set M) (τ : Circle × ℂ → M) :
    Canon.IsOrientedTube o K τ ↔ ∃ (L : Knot.Link (𝓡 3) M 1) (T : Knot.Tube L),
      L.carrier = K ∧ (∀ t w, T 0 (t, w) = τ (Circle.exp t, w)) ∧
        T.PreservesOrientation (Manifold.Orientation.ofOther o) := by
  refine ⟨fun h => ⟨h.link, h.tube, h.carrier_link, fun _ _ => rfl, h.preservesOrientation_tube⟩,
    ?_⟩
  rintro ⟨L, T, rfl, hτ, hT⟩
  have h := (preservesOrientation_iff_isOrientedTube T _ (fun _ => τ)
    fun i t w => by rw [Subsingleton.elim i 0, hτ]).1 hT 0
  rwa [show L.carrier = range (L 0) from (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans
    (iUnion_const _)]

end Published3.Links.OrientedTube

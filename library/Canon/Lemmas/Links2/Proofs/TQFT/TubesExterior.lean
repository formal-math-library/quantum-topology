import Canon.Bridge.Proofs.TuraevViro.TubesStretching
import Canon.Lemmas.SharedLemmasB.Proofs.TubeExterior

/-!
# The exterior of tubes in a closed oriented 3-manifold in two versions

`FramedLink.tubeExterior` is what is left of a space when the open tubes of a framed link, which
have square sections, are removed. `Canon.TubeExterior.closedTubesExterior` starts from disjoint
smooth tubes with round sections in a closed oriented 3-manifold and makes their exterior an
oriented bordism from the boundary tori to the empty surface. It is the first exterior for the
framed links with such tubes.

## Main results

* `Published2.Links.TubeExterior.exists_homeomorph_tubeExterior`: the bordism is homeomorphic to
  the exterior of each framed link with the same open tubes, keeping the smooth structure and the
  orientation inside and the boundary tori.
* `Published2.Links.TubeExterior.exists_framedLink_eq_tubes`: there is a framed link with the same
  tubes.
-/

noncomputable section

open Set
open scoped Manifold ContDiff unitInterval

namespace Published2.Links.TubeExterior

open Canon Canon.TubeExterior

variable {M : ClosedOrientedManifold 3} {k : ℕ} {t : Fin k → Circle × ℂ → M.carrier}

/-- **The exteriors of tubes agree.** Let `t` be disjoint smooth tubes with round sections in a
closed oriented 3-manifold, and let `L` be a framed link whose open tubes are the open unit tubes
of `t`. Then the exterior `closedTubesExterior` of `t` is homeomorphic to `L.tubeExterior`. On the
boundary the homeomorphism sends the torus with index `i` to the boundary torus of the tube `t i`,
keeping the two angles, and away from the boundary it is an orientation preserving local
diffeomorphism. -/
theorem exists_homeomorph_tubeExterior [Nonempty (Fin k)] (h : IsFramedLinkTubes M.orientation t)
    {L : FramedLink M.carrier} (ν : Fin k ≃ L.ι)
    (hL : ∀ i, L.toFun (ν i) '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1} =
      t i '' {p | ‖p.2‖ < 1}) :
    ∃ Φ : (closedTubesExterior h).carrier ≃ₜ L.tubeExterior,
      (∀ i p, (Φ ((closedTubesExterior h).inCollar (toriIncl i p, 0)) : M.carrier) =
        t i (AddCircle.toCircle (p 1), AddCircle.toCircle (p 0))) ∧
      ∀ x ∈ (collarModel 2).interior (closedTubesExterior h).carrier,
        IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (fun y => (Φ y : M.carrier)) x ∧
          PreservesOrientationAt (closedTubesExterior h).orientation M.orientation
            (fun y => (Φ y : M.carrier)) x := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_closedTubesExterior h
  have hE : (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ = L.tubeExterior :=
    congrArg compl ((iUnion_congr fun i => (hL i).symm).trans (ν.surjective.iUnion_comp fun j =>
      L.toFun j '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1}))
  refine ⟨Φ.trans (.setCongr hE), fun i p => (hΦ _).trans ?_, fun x hx => ?_⟩
  · rw [tubesStretching, ← Manifold.halfLineMk_of_nonpos le_rfl,
      stretchedTubesMap_inCollar (isFramedLinkTubes_closedTubes h) _ le_rfl (by norm_num)]
    refine ((closedBordismDiffeomorph 2 M).symm_apply_apply _).trans ?_
    rw [toriIndex_toriIncl]
    refine congrArg (t i) (Prod.ext ?_ ?_)
    · simp [stretchTori, tubePolar]
    · simp [stretchTori, tubePolar, Manifold.stretchedRadius_zero]
  · rw [show (fun y => ((Φ.trans (.setCongr hE)) y : M.carrier)) = tubesStretching h from funext hΦ]
    exact isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching h hx

/-- Disjoint smooth tubes with round sections in a closed oriented 3-manifold are the tubes of a
framed link, by a homeomorphism `e` of the closed disc with the square that sends the open disc to
the inner points of the square. -/
theorem exists_framedLink_eq_tubes (h : IsFramedLinkTubes M.orientation t) :
    ∃ (L : FramedLink M.carrier) (ν : Fin k ≃ L.ι) (e : ClosedDisc ≃ₜ I × I),
      (∀ i z (w : ClosedDisc), L.toFun (ν i) (z, e w) = t i (z, w)) ∧
      ∀ i, L.toFun (ν i) '' {x | (x.2.1 : ℝ) ∈ Ioo 0 1 ∧ (x.2.2 : ℝ) ∈ Ioo 0 1} =
        t i '' {p | ‖p.2‖ < 1} := by
  obtain ⟨e, he⟩ := SharedLemmasB.exists_homeomorph_closedDisc
  refine ⟨⟨Fin k, fun i => ⟨fun x => t i (x.1, e.symm x.2),
    (h.tube i).isOpenEmbedding.continuous.comp (by fun_prop)⟩, ?_⟩, .refl _, e, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (h.disjoint hij) ⟨_, rfl⟩ ⟨_, hxy.symm⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((h.tube i).isOpenEmbedding.injective hxy)
    exact Prod.ext rfl (Prod.ext h1 (e.symm.injective (Subtype.ext h2)))
  · intro i z w
    exact congrArg (fun v : ClosedDisc => t i (z, v)) (e.symm_apply_apply w)
  · intro i
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x.1, e.symm x.2), (he _).2 (by rwa [e.apply_symm_apply]), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1, e ⟨p.2, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩), (he _).1 hp, ?_⟩
      exact congrArg (fun v : ClosedDisc => t i (p.1, v)) (e.symm_apply_apply _)

end Published2.Links.TubeExterior

end

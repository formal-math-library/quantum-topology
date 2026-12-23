/-
Finger moves of plumbed discs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.SelfCount
import Canon.Lemmas.Links3.Proofs.FourManifold.FingerMove
import Canon.Published3.FourManifold.SurfaceFingerMove

/-!
# Finger moves of plumbed discs

The proof of the disc embedding theorem changes immersed discs by finger moves in charts which miss
their double points and meet them in two planes.  In the coordinates of the official finger moves
these are the official ones.

## Main results

* `Published3.Links.FingerMove.isFingerPushed_iff`
-/

open Set Metric SimplyConnectedFour.Finger
open scoped Manifold

namespace Published3.Links.FingerMove

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D D' : DiscEmbedding.PlumbedDiscs J M ι} {W T : Set M} {e : ℂ × ℂ → M}

/-- The plane that is pushed, in the two kinds of coordinates. -/
theorem mem_plane_iff_exists {q : ℂ × ℂ} : q ∈ plane ↔ ∃ z, coordinates (z, 0) = q := by
  refine ⟨fun h => ⟨⟨q.2.im, q.1.im⟩, ?_⟩, ?_⟩
  · refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext h.1.symm rfl)
    simp [coordinates, h.2]
  · rintro ⟨z, rfl⟩
    exact ⟨by simp [coordinates], by simp [coordinates]⟩

/-- The graph of the finger in the two kinds of coordinates. -/
theorem setX_coordinates (z : ℂ) :
    setX (coordinates (z, 0))
        (fingerProfile (coordinates (z, 0)).1.im (coordinates (z, 0)).2.im) =
      coordinates (z, (1 - fingerProfile z.im z.re : ℝ)) := by
  refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext rfl rfl)
  simp [coordinates, setX]

/-- **Finger moves.**  In a chart that misses the double points of the discs and meets them in two
planes, the finger moves of the proofs are the official ones. -/
theorem isFingerPushed_iff (he : D.IsChartMissing W T e)
    (hsupp : ∀ z, e z ∈ D.support ↔ z.1 = 0 ∨ z ∈ plane) :
    DiscEmbedding.PlumbedDiscs.IsFingerPushed D D' e ↔
      FourManifold.IsFingerMove (fun z => 1 - fingerProfile z.im z.re) (e ∘ coordinates)
        (fun i (x : closedBall (0 : ℂ) 1) => D.toFun i (x, 0)) fun i x => D'.toFun i (x, 0) := by
  have hmem (i) (x : closedBall (0 : ℂ) 1) : D.toFun i (x, 0) ∈ D.support :=
    mem_iUnion.2 ⟨i, x, x.2, rfl⟩
  have hplane (p) : e (coordinates p) ∈ D.support ↔ p.2 = 0 ∨ p.1.im = 0 ∧ p.2.re = 1 := by
    refine (hsupp _).trans ((or_congr (fst_coordinates_eq_zero_iff p)
      (coordinates_mem_graph_iff 1 p)).trans or_comm |>.trans ?_)
    simp
  constructor
  · intro h
    refine ⟨he.isOpenEmbedding.comp coordinates.isOpenEmbedding,
      isFingerProfile isProfile_fingerProfile ⟨-2, 2, by norm_num, fingerProfile_interval⟩,
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨i, x⟩ ⟨p, hp⟩
      exact ⟨p, (hplane p).1 (mem_of_eq_of_mem hp (hmem i x)), hp⟩
    · rintro ⟨i, x⟩ ⟨p, hp⟩ ⟨j, y⟩ - hxy
      have h := he.preimage_unique (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
        hp.symm (hxy.symm.trans hp.symm)
      obtain rfl := congrArg Prod.fst h
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.snd h).symm))
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨i, x, hx, hxp⟩ := mem_iUnion.1 ((hplane p).2 hp)
      exact ⟨⟨i, x, hx⟩, ⟨p, hxp.symm⟩, hxp⟩
    · intro i s z hz
      refine (h.eq_of_mem_plane he.injective (mem_closedBall_zero_iff.1 s.2) hz
        (mem_plane_iff_exists.2 ⟨z, rfl⟩)).trans ?_
      exact congrArg e (setX_coordinates z)
    · intro i s hs
      rcases h (i, s) (mem_closedBall_zero_iff.1 s.2) with ⟨w, hw, hwe, -⟩ | ⟨h', -⟩
      · obtain ⟨z, rfl⟩ := mem_plane_iff_exists.1 hw
        exact absurd hwe (hs z)
      · exact h'
  · intro h a ha
    by_cases hz : ∃ z, D.toFun a.1 (a.2, 0) = e (coordinates (z, 0))
    · obtain ⟨z, hz⟩ := hz
      refine Or.inl ⟨_, mem_plane_iff_exists.2 ⟨z, rfl⟩, hz, ?_⟩
      rw [setX_coordinates]
      exact h.apply_plane a.1 ⟨a.2, mem_closedBall_zero_iff.2 ha⟩ z hz
    · push Not at hz
      refine Or.inr ⟨h.apply_of_ne a.1 ⟨a.2, mem_closedBall_zero_iff.2 ha⟩ hz, fun q hq => ?_⟩
      refine ((hsupp q).1 (hq ▸ hmem a.1 ⟨a.2, mem_closedBall_zero_iff.2 ha⟩)).resolve_right
        fun hp => ?_
      obtain ⟨z, rfl⟩ := mem_plane_iff_exists.1 hp
      exact hz z hq

end Published3.Links.FingerMove

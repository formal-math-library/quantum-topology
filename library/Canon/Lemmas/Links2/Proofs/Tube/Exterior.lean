/-
The exteriors of tubes that the proofs use are the official exteriors of links.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.SingularHomology.TubeExteriorHomotopy
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.ArcEnds
import Canon.WRT.LinkTrace

/-!
# Exteriors of tubes

The official exterior of a link with respect to a tubular neighbourhood `T` is
`Knot.Tube.exterior T`, the complement of the open solid tori.

## Main results

* `Published2.Links.Tube.exterior_circleTube_range`: the exterior of the tubes with indices in a
  set, which the proofs about homology use.
* `Published2.Links.Tube.outside_eq_exterior`: the sphere outside the tube of radius one half of a
  surgery pair, which the proof of the theorem of Gordon and Luecke uses.
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff

namespace Published2.Links.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {m n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The open solid torus of a component, read on the circle. -/
private theorem image_circleTube (T : Knot.Tube L) (i : Fin n) (A : Set ℂ) :
    T.circleTube i '' {p | p.2 ∈ A} = T i '' (univ ×ˢ A) := by
  rw [← T.circleTube_comp_exp i, image_comp]
  refine congrArg (T.circleTube i '' ·) ?_
  ext ⟨z, w⟩
  refine ⟨fun h => ⟨((Complex.arg (z : ℂ) : ℝ), w), ⟨mem_univ _, h⟩, ?_⟩, ?_⟩
  · exact Prod.ext (Circle.exp_arg z) rfl
  · rintro ⟨p, hp, e⟩
    exact e ▸ hp.2

/-- The exterior of the open unit tubes with indices in a set, in the sense of the proofs, is for
the solid tori of an official tubular neighbourhood of a link the official exterior of the sublink
with these indices. -/
theorem exterior_circleTube_range (T : Knot.Tube L) (f : Fin m ↪ Fin n) :
    SingularHomology.TubeRemoval.exterior T.circleTube (range f) = (T.sublink f).exterior := by
  have h : ∀ i, T.circleTube i '' {p | ‖p.2‖ < 1} = T i '' (univ ×ˢ ball 0 1) := fun i => by
    rw [← image_circleTube]
    simp only [mem_ball_zero_iff]
  simp only [SingularHomology.TubeRemoval.exterior, h, biUnion_range]
  rfl

/-- The exterior of all the open unit tubes, in the sense of the proofs, is for the solid tori of
an official tubular neighbourhood of a link the official exterior of the link. -/
theorem exterior_circleTube_univ (T : Knot.Tube L) :
    SingularHomology.TubeRemoval.exterior T.circleTube univ = T.exterior := by
  have h := exterior_circleTube_range T (Embedding.refl _)
  rwa [show range (Embedding.refl (Fin n)) = univ from range_id] at h

open Canon.GordonLuecke in
/-- For every surgery pair in the proof of the theorem of Gordon and Luecke, the sphere outside the
open tube of radius one half is the official exterior of the knot with respect to that tube. -/
theorem outside_eq_exterior (S : SurgeryPair) :
    S.outside = (S.seifert.1.tube.scale (1 / 2) (by norm_num)).exterior := by
  have h : S.tube '' (univ ×ˢ ball 0 (1 / 2)) = S.seifert.1.tube 0 '' (univ ×ˢ ball 0 (1 / 2)) := by
    rw [← image_circleTube, S.seifert.1.circleTube_tube, univ_prod]
    rfl
  refine congrArg compl (h.trans (Eq.trans ?_ (iSup_unique (f := fun i => S.seifert.1.tube.scale (1 / 2) (by norm_num) i ''
      (univ ×ˢ ball 0 1))).symm))
  ext x
  constructor
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, 2 * w), ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · rw [Knot.Tube.scale_apply]
      simp
  · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, ((1 / 2 : ℝ) : ℂ) * w), ⟨mem_univ _, ?_⟩, rfl⟩
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_real]
    norm_num
    linarith

end Published2.Links.Tube

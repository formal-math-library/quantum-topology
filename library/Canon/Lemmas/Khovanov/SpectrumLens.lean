/-
The Khovanov spectrum of a diagram with a lens and of the diagram with the lens smoothed.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Burnside.CubeConvex
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Burnside.FaceSuspension
import Canon.Lemmas.Burnside.RealizationContractible
import Canon.Lemmas.Burnside.RefinementRestrict
import Canon.Lemmas.Burnside.RestrictCancel
import Canon.Lemmas.Burnside.RestrictMaps
import Canon.Lemmas.Khovanov.BurnsideFaceRestrict
import Canon.Lemmas.Khovanov.CubeFaceDegree
import Canon.Lemmas.Khovanov.LensFamilies
import Canon.Lemmas.Khovanov.ResolveTwoFace
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The Khovanov spectrum and a lens with a strand through it

Let four crossings of the oriented diagram code `D` form a lens with a strand through it
(`Diagram.PD.IsLensAt`), and let `Y` be a relabelling of the code obtained from `D` by
smoothing the two crossings of the two strands that bound the lens along the braid
(`Diagram.PD.lensSmoothed`), with an orientation that has one positive and one negative
crossing less than that of `D`.  This file compares the Khovanov spectra of `D` and of `Y` in a
quantum grading `j`.  It is the step on which the invariance of the Khovanov stable homotopy
type under the third Reidemeister move rests: a triangle of three strands, with one strand
pushed once more over another beyond the third, contains such a lens, and the code with the
lens smoothed is the triangle flipped.

Take a Khovanov functor `F'` of `D` and a spatial refinement `R'` of it.  The eight cancelling
families of the lens (`Canon/Lemmas/Khovanov/LensFamilies.lean`) are removed one after the
other: each is closed in what is left, forwards or backwards, and the correspondences along one
crossing pair it with itself, so removing it does not change the realisation up to stable
equivalence (`Canon/Lemmas/Burnside/RestrictCancel.lean`).  What is left lies over the face of
the cube in which the two crossings are smoothed along the braid; this face is the cube of `Y`
(`KhovanovB.CubeFace.exists_isFace_of_iso_resolve_resolve`), and the restriction of `F'` to it
is a Khovanov functor of `Y`.  One of the two smoothed crossings has the `1`-smoothing on the
face, which gives one suspension (`Canon/Lemmas/Burnside/FaceSuspension.lean`), and `D` has one
more negative crossing than `Y`.

## Main results

* `KhovanovB.Lens.qDegree_lift`: quantum gradings on the face.
* `KhovanovB.Lens.exists_stablyEquivalent_of_isLensAt`: some Khovanov spectrum of `D` is
  stably equivalent to some Khovanov spectrum of `Y`.
-/

namespace KhovanovB

namespace Lens

open CategoryTheory Diagram Function ReidemeisterII

variable {D Y : PD} {oD : D.Orientation} {oY : Y.Orientation}

/-- **Quantum gradings on a face with one crossing smoothed by `1`.**  Let the cube of circles
of `Y` be a face of the cube of circles of `D`, without spectator circle, on which exactly one
crossing of `D` outside the face has the `1`-smoothing, and let `D` have one more positive and
one more negative crossing than `Y`.  A generator of `D` that lies over a generator of `Y` has
the same quantum grading, shifted by the numbers of positive and negative crossings. -/
theorem qDegree_lift {f : Y.Crossing → D.Crossing} {ext : Y.State → D.State}
    {φ : Y.Edge → D.Edge}
    (hF : CubeFace.IsFace Y.circleOf (fun c => Y.edgeOf (c, 0)) (fun c => Y.edgeOf (c, 2))
      D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) f ext φ ∅)
    (hp : (Finset.univ.filter fun c => D.sign oD c = 1).card =
      (Finset.univ.filter fun c => Y.sign oY c = 1).card + 1)
    (hn : (Finset.univ.filter fun c => D.sign oD c = -1).card =
      (Finset.univ.filter fun c => Y.sign oY c = -1).card + 1)
    {s : Y.State}
    (hcard : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧ ext s c' = true).card = 1)
    {ℓ : Bool} {l : Y.Circle s → Bool} {l' : D.Circle (ext s) → Bool}
    (hl : CubeFace.Lift Y.circleOf D.circleOf ext φ ∅ ℓ ⟨s, l⟩ ⟨ext s, l'⟩) :
    (EnhancedState.mk (ext s) l').qDegree +
        (Finset.univ.filter fun c => D.sign oD c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign oD c = -1).card =
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => Y.sign oY c = 1).card -
        2 * (Finset.univ.filter fun c => Y.sign oY c = -1).card := by
  classical
  have hq := hl.qDegree hF
  rw [hcard, if_neg Set.not_nonempty_empty, add_zero] at hq
  rw [qDegree_eq_cube, qDegree_eq_cube]
  have hq' : CubeDegree.qDegree (EnhancedState.equivSigma D (EnhancedState.mk (ext s) l')) =
      CubeDegree.qDegree (EnhancedState.equivSigma Y (EnhancedState.mk s l)) + 1 := hq
  rw [hq', hp, hn]
  push_cast
  ring

open Classical in
/-- **The Khovanov spectrum of a lens and of its smoothing.**  Let four crossings of the
oriented code `D` form a lens with a strand through it, let `Y` be a relabelling of `D` with
the two crossings of the strands bounding the lens smoothed along the braid, and let `D` have
one more positive and one more negative crossing than `Y`.  Then, in every quantum grading `j`,
some Khovanov spectrum of `D` is stably equivalent to some Khovanov spectrum of `Y`.

The eight cancelling families of the lens are removed from a spatial refinement of a Khovanov
functor of `D` one after the other; the elements that remain lie over the face of the cube of
`D` that is the cube of `Y`, with one coordinate fixed to `1`, and the restriction to them,
pulled back to the face, is a Khovanov functor of `Y`. -/
theorem exists_stablyEquivalent_of_isLensAt
    {mirror : Bool} {a : Fin 4 → D.Dart} (h : D.IsLensAt mirror a) (hpq : (a 3).1 ≠ (a 0).1)
    (hiso : (D.lensSmoothed mirror (a 0).1 (a 3).1 hpq).Iso Y)
    (hp : (Finset.univ.filter fun c => D.sign oD c = 1).card =
      (Finset.univ.filter fun c => Y.sign oY c = 1).card + 1)
    (hn : (Finset.univ.filter fun c => D.sign oD c = -1).card =
      (Finset.univ.filter fun c => Y.sign oY c = -1).card + 1)
    (j : ℤ) :
    ∃ S T, IsSpectrum D oD {j} S ∧ IsSpectrum Y oY {j} T ∧ S.StablyEquivalent T := by
  obtain ⟨f, r, σ, φ, hF, hσp, hσq, hcases, hpf, hqf, hdart, hover⟩ :=
    CubeFace.exists_isFace_of_iso_resolve_resolve (a 0).1 (a 3).1 hpq mirror (!mirror) hiso.symm
  obtain ⟨F', hF'⟩ := exists_isBurnsideFunctor D oD {j}
  obtain ⟨e', hedge', hlady'⟩ := id hF'
  obtain ⟨R'⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F'
    D.numCrossings le_rfl
  -- the eight cancellations
  have hchain : ∀ k : ℕ, k ≤ 8 → ∃ hP : Burnside.IsConvexFamily F' (rest mirror a e' k),
      R'.realization.StablyEquivalent (R'.restrict hP).realization := by
    intro k
    induction k with
    | zero =>
      intro _
      have key : ∀ P : ∀ v : Burnside.Cube D.numCrossings, Set (F'.obj ⟨v⟩).carrier,
          P = (fun _ => Set.univ) → ∃ hP : Burnside.IsConvexFamily F' P,
            R'.realization.StablyEquivalent (R'.restrict hP).realization := by
        rintro _ rfl
        exact ⟨Burnside.isConvexFamily_univ,
          (R'.restrict_univ_realization_stablyEquivalent _).symm⟩
      exact key _ (rest_zero mirror a)
    | succ k ih =>
      intro hk
      obtain ⟨hPk, sk⟩ := ih (Nat.le_of_succ_le hk)
      have hcl := closed (e := e') hedge' h ⟨k, hk⟩
      have hPQ : Burnside.IsConvexFamily F' fun v =>
          rest mirror a e' k v \ family mirror a e' ⟨k, hk⟩ v := by
        rcases hcl with hc | hc
        · exact Burnside.Cube.isConvexFamily_diff_of_target_mem_edges hPk
            (family_subset_rest mirror a ⟨k, hk⟩) hc
        · exact Burnside.Cube.isConvexFamily_diff_of_source_mem_edges hPk
            (family_subset_rest mirror a ⟨k, hk⟩) hc
      have s := R'.restrict_realization_stablyEquivalent_diff hPk
        (Q := family mirror a e' ⟨k, hk⟩)
        (family_subset_rest mirror a ⟨k, hk⟩) hcl (a (direction ⟨k, hk⟩)).1
        (fun s hs g => existsUnique hedge'
          (fun s c l l' _ hinc => BurnsideEdgePair.qDegree_mem_iff oD {j} s c l l' hinc) h
          ⟨k, hk⟩ s hs g)
        hPQ
      have key : ∀ P : ∀ v : Burnside.Cube D.numCrossings, Set (F'.obj ⟨v⟩).carrier,
          P = (fun v => rest mirror a e' k v \ family mirror a e' ⟨k, hk⟩ v) →
          ∃ hP : Burnside.IsConvexFamily F' P,
            R'.realization.StablyEquivalent (R'.restrict hP).realization := by
        rintro _ rfl
        exact ⟨hPQ, sk.trans s⟩
      exact key _ (rest_succ mirror a ⟨k, hk⟩)
  obtain ⟨hP8, s8⟩ := hchain 8 le_rfl
  -- the elements that remain lie over the face
  have hfp : ∀ s, ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex (a 0).1 = mirror := fun s =>
    (Burnside.Cube.face_obj_apply_of_notMem f σ ⟨s⟩ hpf).trans hσp
  have hfq : ∀ s, ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex (a 3).1 = !mirror := fun s =>
    (Burnside.Cube.face_obj_apply_of_notMem f σ ⟨s⟩ hqf).trans hσq
  have hempty : ∀ w : Burnside.Cube D.numCrossings,
      (∃ i, i ∉ Set.range f ∧ w.vertex i ≠ σ i) →
        IsEmpty ((Burnside.restrict F' _ hP8).obj ⟨w⟩).carrier := by
    rintro w ⟨i, hi, hne⟩
    refine ⟨fun x => ?_⟩
    have hx := (mem_rest_eight_iff h w x.1).1 x.2
    rcases hcases i with rfl | rfl | ⟨c, rfl⟩
    · exact hne (hx.1.trans hσp.symm)
    · exact hne (hx.2.trans hσq.symm)
    · exact hi ⟨c, rfl⟩
  have s9 := Burnside.SpatialRefinement.realization_stablyEquivalent_suspend_pullback_face f σ
    (R'.restrict hP8) hempty
  have hone : ∀ τ : D.State, τ (a 0).1 = mirror → τ (a 3).1 = !mirror →
      (Finset.univ.filter fun i => i ∉ Set.range f ∧ τ i = true).card = 1 := by
    intro τ hτp hτq
    have hset : (Finset.univ.filter fun i => i ∉ Set.range f ∧ τ i = true) =
        {if mirror then (a 0).1 else (a 3).1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hτi⟩
        rcases hcases i with rfl | rfl | ⟨c, rfl⟩
        · rw [hτp] at hτi
          rw [hτi]
          rfl
        · rw [hτq] at hτi
          have hm : mirror = false := by simpa using hτi
          rw [hm]
          rfl
        · exact absurd ⟨c, rfl⟩ hi
      · rintro rfl
        cases mirror
        · exact ⟨hqf, hτq⟩
        · exact ⟨hpf, hτp⟩
    rw [hset, Finset.card_singleton]
  rw [hone σ hσp hσq] at s9
  -- the Khovanov functor of `Y`
  have hFY : IsBurnsideFunctor Y oY {j}
      (Burnside.pullback (Burnside.Cube.face f σ) (Burnside.restrict F' _ hP8)) := by
    refine BurnsideFace.isBurnsideFunctor_pullback_restrict (Burnside.Cube.face f σ) hF hdart
      hover false ?_ e' hedge' hlady' hP8 ?_
    · intro s l l' hl
      have hcard : (Finset.univ.filter fun c' => (∀ c, f c ≠ c') ∧
          ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex c' = true).card = 1 := by
        rw [← hone _ (hfp s) (hfq s)]
        congr 1
        ext c'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range, not_exists]
      rw [qDegree_lift hF hp hn hcard hl]
    · intro s x'
      rw [mem_rest_eight_iff h]
      refine ⟨fun _ => ?_, fun _ => ⟨hfp s, hfq s⟩⟩
      obtain ⟨x, ℓ, hx1, hx⟩ := CubeFace.exists_lift_of_state hF
        ⟨((Burnside.Cube.face f σ).obj ⟨s⟩).vertex,
          (e' ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex x').1⟩ s rfl
      obtain ⟨l, rfl⟩ := exists_eq_mk x hx1
      exact ⟨l, hx.1, hx.2.1, fun w hw => absurd hw (Set.notMem_empty w)⟩
  refine ⟨R'.realization.suspend
      (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign oD c = -1).card : ℤ)),
    ((R'.restrict hP8).pullback (Burnside.Cube.face f σ)).realization.suspend
      (-((Finset.univ.filter fun c : Fin Y.numCrossings => Y.sign oY c = -1).card : ℤ)),
    ⟨F', hF', _, R', rfl⟩, ⟨_, hFY, _, _, rfl⟩, ?_⟩
  have s := (s8.trans s9).suspend
    (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign oD c = -1).card : ℤ))
  have hdeg : ((1 : ℕ) : ℤ) +
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign oD c = -1).card : ℤ) =
      -((Finset.univ.filter fun c : Fin Y.numCrossings => Y.sign oY c = -1).card : ℤ) := by
    rw [hn]
    push_cast
    ring
  rw [Topology.FormalSuspension.suspend_suspend, hdeg] at s
  exact s

end Lens

end KhovanovB

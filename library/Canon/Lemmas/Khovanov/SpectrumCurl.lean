/-
The Khovanov spectrum and the first Reidemeister move.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Burnside.CubeConvex
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Burnside.FaceSuspension
import Canon.Lemmas.Burnside.RealizationContractible
import Canon.Lemmas.Burnside.RefinementPullback
import Canon.Lemmas.Burnside.RefinementRestrict
import Canon.Lemmas.Burnside.RestrictCancel
import Canon.Lemmas.Burnside.RestrictMaps
import Canon.Lemmas.Khovanov.BurnsideCurl
import Canon.Lemmas.Khovanov.BurnsideFaceRestrict
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The Khovanov spectrum of a diagram with a curl

Let the oriented diagram `Y` be the oriented diagram `X` with a curl added.  A Khovanov functor
of `Y` to the Burnside category has a family of surviving elements
(`KhovanovB.BurnsideCurl.survivors`): the other elements cancel in pairs along the edges of the
new crossing, and the surviving ones lie over one face of the cube, where they form a Khovanov
functor of `X`.  On realisations the cancellation is a stable homotopy equivalence
(`Burnside.SpatialRefinement.restrict_realization_stablyEquivalent_diff`), and passing to the
face (`Burnside.SpatialRefinement.realization_stablyEquivalent_suspend_pullback_face`) is one
when the face is the one where the new crossing is resolved by `0`, and a suspension when it is
resolved by `1`; the suspension is made up by the negative crossing that the curl adds in this
case.

## Main results

* `KhovanovB.exists_stablyEquivalent_of_addsOrientedCurl`: some Khovanov spectrum of `X` is
  stably homotopy equivalent to some Khovanov spectrum of `Y`.
-/

namespace KhovanovB

open CategoryTheory Diagram Function Burnside ReidemeisterII CubeCommutes

/-- **The first Reidemeister move.**  Let the oriented code `Y` be the oriented code `X` with a
curl added, of any oriented form.  Then, in every quantum grading `j`, some Khovanov spectrum of
`X` is stably homotopy equivalent to some Khovanov spectrum of `Y`. -/
theorem exists_stablyEquivalent_of_addsOrientedCurl
    {ccw firstOver : Bool} {X Y : Σ D : PD, D.Orientation}
    (h : PD.AddsOrientedCurl ccw firstOver X Y) (j : ℤ) :
    ∃ S T, IsSpectrum X.1 X.2 {j} S ∧ IsSpectrum Y.1 Y.2 {j} T ∧ S.StablyEquivalent T := by
  classical
  obtain ⟨D, o⟩ := X
  obtain ⟨D', o'⟩ := Y
  obtain ⟨d, hd, -, -, hE⟩ := h
  change D'.edge d = D'.rot d at hd
  change D'.ErasesCarrying [d.1] D o'.out o.out at hE
  obtain ⟨f, r, hvia, -⟩ := id hE
  obtain ⟨ext, φ, Z, hC, hdart⟩ := BurnsideCurl.exists_isCurl_loop hd hvia
  -- the states over a state of the smaller code are those of the face functors
  have hext : ext = fun t s => Function.extend f s fun _ => t := by
    funext t s c'
    rcases hC.cases c' with rfl | ⟨c, rfl⟩
    · rw [hC.ext_κ, Function.extend_apply']
      rintro ⟨c, hc⟩
      exact hC.j_ne c hc
    · rw [hC.ext_j, hvia.2.1.extend_apply]
  subst hext
  have hMS' : ∀ (s' : D'.State) (c' : D'.Crossing), s' c' = false →
      MergeOrSplit (D'.circleOf s') (D'.circleOf (update s' c' true))
        (D'.edgeOf (c', 0)) (D'.edgeOf (c', 2)) := isMergeSplit_of_isPlanar D'.isPlanar
  -- a Khovanov functor of the larger code and a refinement of it
  obtain ⟨F', hF'⟩ := exists_isBurnsideFunctor D' o' {j}
  obtain ⟨R'⟩ := nonempty_spatialRefinement (chainLengthLE_cube _) F' D'.numCrossings le_rfl
  obtain ⟨e', hedge', hlady'⟩ := id hF'
  have hP' : ∀ (s : D'.State) (c : D'.Crossing) (l : D'.Circle s → Bool)
      (l' : D'.Circle (update s c true) → Bool),
      incidence D' ⟨s, l⟩ ⟨update s c true, l'⟩ ≠ 0 →
        ((EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D'.sign o' c = 1).card -
            2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ ({j} : Set ℤ) ↔
          (EnhancedState.mk (update s c true) l').qDegree +
              (Finset.univ.filter fun c => D'.sign o' c = 1).card -
            2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card ∈ ({j} : Set ℤ)) :=
    fun s c l l' h0 => by rw [(incidence_ne_zero D'.isPlanar h0).2]
  -- the elements that do not survive cancel
  have huniv : IsConvexFamily F' fun _ => Set.univ := isConvexFamily_univ
  have hclosed := BurnsideCurl.closed_compl_survivors hedge' hC
  have hbij : ∀ (s : D'.State), s d.1 = false →
      ∀ (g : (⟨⟨update s d.1 true⟩⟩ : LocallyDiscrete (Cube D'.numCrossings)) ⟶ ⟨⟨s⟩⟩),
        (∀ x ∈ (BurnsideCurl.survivors e' d (D'.isOver d) ⟨update s d.1 true⟩)ᶜ,
          ∃! t : (F'.map g).carrier, (F'.map g).source t = x ∧
            (F'.map g).target t ∈ (BurnsideCurl.survivors e' d (D'.isOver d) ⟨s⟩)ᶜ) ∧
        (∀ y ∈ (BurnsideCurl.survivors e' d (D'.isOver d) ⟨s⟩)ᶜ,
          ∃! t : (F'.map g).carrier, (F'.map g).target t = y ∧
            (F'.map g).source t ∈
              (BurnsideCurl.survivors e' d (D'.isOver d) ⟨update s d.1 true⟩)ᶜ) :=
    fun s hs g => ⟨fun x hx => BurnsideCurl.existsUnique_source_eq hedge' hC hP' s hs g x hx,
      fun y hy => BurnsideCurl.existsUnique_target_eq hedge' hC hP' s hs g y hy⟩
  have hPQ : IsConvexFamily F' fun v =>
      (Set.univ : Set (F'.obj ⟨v⟩).carrier) \ (BurnsideCurl.survivors e' d (D'.isOver d) v)ᶜ := by
    rcases hclosed with h1 | h2
    · exact Cube.isConvexFamily_diff_of_target_mem_edges huniv (fun v => Set.subset_univ _)
        fun s c hs g t h _ => h1 s c hs g t h
    · exact Cube.isConvexFamily_diff_of_source_mem_edges huniv (fun v => Set.subset_univ _)
        fun s c hs g t h _ => h2 s c hs g t h
  have e1 := (R'.restrict_univ_realization_stablyEquivalent huniv).symm
  have e2 := R'.restrict_realization_stablyEquivalent_diff huniv
    (fun v => Set.subset_univ _)
    (hclosed.imp (fun h1 s c hs g t h _ => h1 s c hs g t h)
      (fun h2 s c hs g t h _ => h2 s c hs g t h)) d.1 hbij hPQ
  -- the survivors lie over the face of the loop
  let fE : Fin D.numCrossings ↪ Fin D'.numCrossings := ⟨f, hvia.2.1⟩
  let σ : Fin D'.numCrossings → Bool := fun _ => D'.isOver d
  have hrange : ∀ i : Fin D'.numCrossings, i ∉ Set.range fE ↔ i = d.1 := by
    intro i
    constructor
    · intro hi
      rcases hC.cases i with h | ⟨c, rfl⟩
      · exact h
      · exact absurd ⟨c, rfl⟩ hi
    · rintro rfl ⟨c, hc⟩
      exact hC.j_ne c hc
  have hempty : ∀ u : Cube D'.numCrossings, (∃ i, i ∉ Set.range fE ∧ u.vertex i ≠ σ i) →
      IsEmpty ((restrict F' _ hPQ).obj ⟨u⟩).carrier := by
    rintro u ⟨i, hi, hne⟩
    rw [(hrange i).1 hi] at hne
    exact ⟨fun x => x.2.2 fun hx => hne hx.1⟩
  have e3 := (R'.restrict hPQ).realization_stablyEquivalent_suspend_pullback_face fE σ hempty
  -- and form a Khovanov functor of the smaller code there
  have hKh : IsBurnsideFunctor D o {j} (pullback (Cube.face fE σ) (restrict F' _ hPQ)) := by
    refine BurnsideFace.isBurnsideFunctor_pullback_restrict (Cube.face fE σ)
      (hC.faceO hMS') hdart hvia.2.2.2.2 (!D'.isOver d) ?_ e' hedge' hlady' hPQ ?_
    · intro s l l' hl
      have hq := BurnsideCurl.qDegree_add_card_sign_lift_loop hd hE hC hl
      exact ⟨fun h => Set.mem_singleton_iff.2 (hq.trans (Set.mem_singleton_iff.1 h)),
        fun h => Set.mem_singleton_iff.2 (hq.symm.trans (Set.mem_singleton_iff.1 h))⟩
    · intro s x'
      have hm := BurnsideCurl.mem_survivors_iff_exists_lift (e' := e') hC s x'
      exact ⟨fun hx => hm.1 (not_not.1 hx.2), fun hx => ⟨Set.mem_univ _, not_not.2 (hm.2 hx)⟩⟩
  -- the suspension of the face is the negative crossing that the curl adds
  have hm : ((Finset.univ.filter fun i => i ∉ Set.range fE ∧ σ i = true).card : ℤ) =
      ((Finset.univ.filter fun c => D'.sign o' c = -1).card : ℤ) -
        ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
    have hn := hE.card_filter_sign (-1)
    have hs := D'.sign_of_edge_eq_rot o' d hd
    have hset : (Finset.univ.filter fun i => i ∉ Set.range fE ∧ σ i = true) =
        if D'.isOver d then {d.1} else ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrange, σ]
      cases D'.isOver d <;> simp
    rw [hset, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases D'.isOver d <;> simp
  refine ⟨((R'.restrict hPQ).pullback (Cube.face fE σ)).realization.suspend
      (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ)),
    R'.realization.suspend
      (-((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card : ℤ)),
    ⟨_, hKh, _, _, rfl⟩, ⟨F', hF', _, R', rfl⟩, ?_⟩
  have e := ((e1.trans (e2.trans e3)).suspend
    (-((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card : ℤ))).symm
  rw [Topology.FormalSuspension.suspend_suspend, hm] at e
  rw [show ((Finset.univ.filter fun c => D'.sign o' c = -1).card : ℤ) -
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) +
      -((Finset.univ.filter fun c : Fin D'.numCrossings => D'.sign o' c = -1).card : ℤ) =
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) by ring] at e
  exact e

end KhovanovB

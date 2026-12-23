import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.Links2.Proofs.Jacobi.GraphDegree
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Lemmas.Links2.Proofs.LMO.Iota
import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Inverse
import Canon.Published2.JacobiDiagram.HomogeneousPart
import Canon.Published2.JacobiDiagram.Resolution

/-!
# Resolving closed Jacobi diagrams into chord diagrams

The proofs resolve the trivalent vertices of a closed Jacobi diagram by STU relations, for every
skeleton and separately for every number of chords.  On a circle this is the official resolution.
On every skeleton the chord diagrams with `n` chords that arise, read as Jacobi diagrams again, are
the official homogeneous part of degree `n`, and this determines them.

## Main statements

* `Published2.Links.Jacobi.closedSpaceEquiv_toClosedJacobiSpace`: the map from chord diagrams to
  closed Jacobi diagrams is the official one.
* `Published2.Links.Jacobi.resolution_eq`: the resolution with `n` chords is the part of degree `n`
  of the official resolution.
* `Published2.Links.Jacobi.eq_resolution_iff`: the resolution on every skeleton.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram
open _root_.ChordDiagram (Space OnCircles otherWords isCode_otherWords)

namespace Published2.Links.Jacobi

variable {m : ℕ}

/-- The legs of a chord diagram on a circle are the places of its word. -/
def circleLegs (w : ChordWord Skeleton.circle (Fin m)) :
    Fin (otherWords w 0).length ≃ Σ x, Fin (w.word x).length :=
  .ofBijective (fun i => ⟨.inl 0, i.cast (List.length_map _)⟩) ⟨fun i j h =>
    Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj h).2), by
    rintro ⟨x | x, p⟩
    · obtain rfl := Subsingleton.elim 0 x
      exact ⟨p.cast (List.length_map _).symm, rfl⟩
    · exact x.elim0⟩

/-- The closed Jacobi diagram of a chord diagram on a circle is the official one. -/
def chordMatching (w : ChordWord Skeleton.circle (Fin m)) :
    Matching ((chordTangle (otherWords w 0)
      (count_eq_two_of_isCode (isCode_otherWords w))).embedSites (isPartialInv_equiv circleSites))
      w.toJacobiDiagram where
  vertex := Equiv.refl (Fin 0)
  leg := (circleLegs w).trans (Equiv.sumEmpty _ (Fin 0)).symm
  mate_apply := by
    rintro (⟨v, -⟩ | i)
    · exact v.elim0
    · refine congrArg (Sum.inr ∘ Sum.inl) ?_
      obtain ⟨h, h'⟩ := (chordPartner_spec (count_eq_two_of_isCode (isCode_otherWords w)) i _).1 rfl
      refine (w.existsUnique_pointName_eq (circleLegs w i)).unique (w.otherPoint_spec _)
        ⟨(circleLegs w).injective.ne h, Fin.val_injective ?_⟩
      exact (List.getElem_map _).symm.trans (h'.trans (List.getElem_map _))
  point := by
    rintro (x | x)
    · obtain rfl := Subsingleton.elim 0 x
      refine List.ext_getElem ?_ fun i h h' => ?_
      · exact (List.length_map _).trans (List.length_finRange.trans ((List.length_map _).trans
          List.length_ofFn.symm))
      · refine (List.getElem_map _).trans (Eq.trans ?_ (List.getElem_ofFn _).symm)
        exact congrArg (Sum.inl ∘ circleLegs w) (List.getElem_finRange _)
    · exact x.elim0
  mem_colour j := j.elim0

variable (R : Type*) [CommRing R] {n : ℕ}

/-- **The map from chord diagrams on a circle to closed Jacobi diagrams** of the proofs is the
official one. -/
theorem closedSpaceEquiv_toClosedJacobiSpace (x : FramedChordSpace R Skeleton.circle n) :
    closedSpaceEquiv R (FramedChordSpace.toClosedJacobiSpace R x) =
      ofChordSpace R (Space.ofFramed 1 n R x) := by
  refine LinearMap.congr_fun (f := (closedSpaceEquiv R).toLinearMap ∘ₗ
    FramedChordSpace.toClosedJacobiSpace R) (g := ofChordSpace R ∘ₗ Space.ofFramed 1 n R)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.ofFramed_ofDiagram, OnCircles.ofOther_mk,
    ofChordSpace_of_mk, FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]
  exact closedSpaceEquiv_mk R (chordMatching w) _

/-- The resolution with `n` chords of a chord diagram with another number of chords is zero. -/
theorem resolution_toClosedJacobiSpace_of_ne {X : Skeleton} (h : m ≠ n)
    (x : FramedChordSpace R X m) :
    ChordResolution.resolution R X n (FramedChordSpace.toClosedJacobiSpace R x) = 0 := by
  refine LinearMap.congr_fun (f := ChordResolution.resolution R X n ∘ₗ
    FramedChordSpace.toClosedJacobiSpace R) (g := 0)
    (FramedChordSpace.linearMap_ext fun D => ?_) x
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  rw [LinearMap.comp_apply, FramedChordSpace.toClosedJacobiSpace, FramedChordSpace.lift_ofDiagram]
  refine (JacobiModule.lift_mk _ _ _ _).trans (dif_neg fun hn => h ?_)
  have key : ∀ {α : Type} [Fintype α] [DecidableEq α] {v : X.Component → List α},
      (∀ a, ∑ c, (v c).count a = 2) → ∑ c, (v c).length = Fintype.card α * 2 := by
    intro α _ _ v hv
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun a _ => hv a, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by
      simpa using (Multiset.sum_count_eq_card (m := (v c : Multiset α)) fun a _ =>
        Finset.mem_univ a).symm
  have h₁ := key w.count_eq_two
  have h₂ := key hn.2
  simp only [List.length_map, List.length_attach, hn.1, ChordResolution.words,
    List.length_ofFn] at h₂
  rw [Fintype.card_fin] at h₁
  exact Nat.eq_of_mul_eq_mul_right two_pos (h₁.symm.trans h₂)

/-- **The resolution of closed Jacobi diagrams into chord diagrams with `n` chords** of the proofs
is, on a circle, the part of degree `n` of the official resolution. -/
theorem resolution_eq (x : ClosedJacobiSpace R Skeleton.circle) :
    ChordResolution.resolution R Skeleton.circle n x =
      Space.toFramed 1 n R (JacobiDiagram.resolveChords R (closedSpaceEquiv R x)) := by
  suffices h : ∀ y : Space R 1, ChordResolution.resolution R Skeleton.circle n
      ((closedSpaceEquiv R).symm (ofChordSpace R y)) = Space.toFramed 1 n R y by
    refine Eq.trans (congrArg _ ?_) (h _)
    exact ((LinearEquiv.symm_apply_eq _).2
      ((JacobiDiagram.resolveChords R).symm_apply_apply (closedSpaceEquiv R x))).symm
  intro y
  refine LinearMap.congr_fun (f := ChordResolution.resolution R Skeleton.circle n ∘ₗ
    (closedSpaceEquiv R).symm.toLinearMap ∘ₗ ofChordSpace R) (Space.hom_ext fun D => ?_) y
  obtain ⟨m, hm⟩ : ∃ m, D.order = m := ⟨_, rfl⟩
  obtain ⟨D, rfl⟩ := OnCircles.exists_ofOther_eq D hm
  refine Eq.trans (congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_))
    (b := ChordResolution.resolution R _ n (FramedChordSpace.toClosedJacobiSpace R
      (FramedChordSpace.ofDiagram R D))) ?_
  · rw [closedSpaceEquiv_toClosedJacobiSpace, Space.ofFramed_ofDiagram]
  rw [Space.toFramed_of]
  by_cases h : m = n
  · subst h
    rw [ChordResolution.resolution_toClosedJacobiSpace, Space.framedOf_ofOther]
  · rw [resolution_toClosedJacobiSpace_of_ne R h, Space.framedOf, dif_neg (h <| hm.symm.trans ·)]

/-- The resolution with `n` chords of a combination `x` of closed diagrams on any skeleton, read as
a combination of Jacobi diagrams again, is the official homogeneous part of degree `n` of `x`. -/
theorem tangleSpaceEquiv_resolution {X : Skeleton} (x : ClosedJacobiSpace R X) :
    tangleSpaceEquiv R X Empty
        (FramedChordSpace.toClosedJacobiSpace R (ChordResolution.resolution R X n x)) =
      JacobiDiagram.homogeneousPart R _ n (tangleSpaceEquiv R X Empty x) := by
  refine LinearMap.congr_fun (f := (tangleSpaceEquiv R X Empty).toLinearMap ∘ₗ
    FramedChordSpace.toClosedJacobiSpace R ∘ₗ ChordResolution.resolution R X n)
    (g := JacobiDiagram.homogeneousPart R _ n ∘ₗ (tangleSpaceEquiv R X Empty).toLinearMap)
    (JacobiModule.linearMap_ext fun D hD => ?_) x
  have hT := tangleSpaceEquiv_mk R (matchingToTangle D hD) hD
  obtain ⟨y, hy⟩ := FramedChordSpace.cls_mem_range_toClosedJacobiSpace (R := R) D rfl
  rw [JacobiSpace.cls_of hD] at hy
  have hdeg : (toTangle D hD).degree = D.degree := by
    rw [← degree_graph, JacobiDiagram.degree, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hT, JacobiDiagram.homogeneousPart, TangleSpace.degreeComponent_of, hdeg, ← hT, ← hy]
  split_ifs with h
  · subst h
    rw [ChordResolution.resolution_toClosedJacobiSpace]
  · rw [resolution_toClosedJacobiSpace_of_ne R h, map_zero, map_zero]

/-- **The resolution on every skeleton**: it is the only combination of chord diagrams with `n`
chords that, read as a combination of Jacobi diagrams, is the official homogeneous part of degree
`n`. -/
theorem eq_resolution_iff {X : Skeleton} (x : ClosedJacobiSpace R X) (y : FramedChordSpace R X n) :
    y = ChordResolution.resolution R X n x ↔
      tangleSpaceEquiv R X Empty (FramedChordSpace.toClosedJacobiSpace R y) =
        JacobiDiagram.homogeneousPart R _ n (tangleSpaceEquiv R X Empty x) := by
  rw [← tangleSpaceEquiv_resolution, EmbeddingLike.apply_eq_iff_eq]
  exact FramedChordSpace.toClosedJacobiSpace_injective.eq_iff.symm

end Published2.Links.Jacobi

end

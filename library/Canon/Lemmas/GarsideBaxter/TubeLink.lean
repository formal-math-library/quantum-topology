import Canon.Lemmas.Coxeter.ArtinKPiOne.TwoDim.Strata
import Canon.Lemmas.GarsideBaxter.Polyhedron.Nerve
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Topology.EilenbergMacLane

/-!
# The covering space of the orbit space through a complex with coset pieces

The covering space over the interior of the Tits cone is covered by open compactly null pieces,
one for each coset of the Artin group of a finite parabolic subgroup. A finitely null complex
covered by finitely null subcomplexes with the same indices therefore makes the covering space
compactly null, and the quotient of such a space by a covering action is an Eilenberg–MacLane
space of the group.

* `GarsideBaxter.SphericalCoset`: the cosets, ordered by inclusion.
* `GarsideBaxter.isCompactlyNull_tubeCover_of_complex`: the link.
* `GarsideBaxter.isEilenbergMacLaneOneB_of_isQuotientCoveringMap`: the `K(π, 1)` conclusion.
-/

open Set Topology CoxeterMatrix

namespace GarsideBaxter

variable {B : Type*} (M : CoxeterMatrix B)

/-- A coset in the Artin group of the Artin group of a finite parabolic subgroup. -/
structure SphericalCoset where
  /-- The indices. -/
  set : Set B
  finite : Finite (M.toCoxeterSystem.parabolicSubgroup set)
  /-- The coset. -/
  coset : M.BraidGroup ⧸ (M.restrictBraidHom set).range

variable {M}

namespace SphericalCoset

/-- The coset of an element. -/
def of (g : M.BraidGroup) (T : Set B) (hT : Finite (M.toCoxeterSystem.parabolicSubgroup T)) :
    SphericalCoset M :=
  ⟨T, hT, g⟩

instance : PartialOrder (SphericalCoset M) where
  le p q := p.set ⊆ q.set ∧ ∀ g : M.BraidGroup, (g : M.BraidGroup ⧸ _) = p.coset →
    (g : M.BraidGroup ⧸ _) = q.coset
  le_refl p := ⟨subset_rfl, fun _ => id⟩
  le_trans p q r h h' := ⟨h.1.trans h'.1, fun g hg => h'.2 g (h.2 g hg)⟩
  le_antisymm := by
    rintro ⟨T, hT, c⟩ ⟨T', hT', c'⟩ h h'
    obtain rfl : T = T' := subset_antisymm h.1 h'.1
    induction c using QuotientGroup.induction_on with | _ g => ?_
    exact congrArg (SphericalCoset.mk T hT) (h.2 g rfl)

/-- The coset of an element is below another exactly when that contains the element and has more
indices. -/
theorem of_le_iff {g : M.BraidGroup} {T : Set B}
    {hT : Finite (M.toCoxeterSystem.parabolicSubgroup T)} {q : SphericalCoset M} :
    of g T hT ≤ q ↔ T ⊆ q.set ∧ (g : M.BraidGroup ⧸ _) = q.coset :=
  ⟨fun h => ⟨h.1, h.2 g rfl⟩,
    fun h => ⟨h.1, fun _ hg => (M.mk_eq_mk_of_subset h.1 hg).trans h.2⟩⟩

/-- The piece of the covering space of a coset. -/
def piece (p : SphericalCoset M) : Set M.TubeCover := M.tubeCoset p.set p.coset

/-- A larger coset has a larger piece. -/
theorem monotone_piece : Monotone (piece (M := M)) := fun _ _ h _ he =>
  ⟨h.2 _ he.1, he.2.trans h.1⟩

end SphericalCoset

variable [Fintype B] [DecidableEq B]

open SphericalCoset Polyhedron in
/-- **The link**: a finitely null complex covered by finitely null subcomplexes indexed by the
spherical cosets, each face lying in a least one, makes the covering space compactly null. -/
theorem isCompactlyNull_tubeCover_of_complex {V : Type*} (Y : PreAbstractSimplicialComplex V)
    (hY : IsFinitelyNull Y) (Yp : SphericalCoset M → PreAbstractSimplicialComplex V)
    (hYmono : Monotone Yp) (hYle : ∀ p, Yp p ≤ Y) (hYnull : ∀ p, IsFinitelyNull (Yp p))
    (hleast : ∀ s ∈ Y.faces, ∃ p, s ∈ (Yp p).faces ∧ ∀ q, s ∈ (Yp q).faces → p ≤ q) :
    IsCompactlyNull (univ : Set M.TubeCover) := by
  refine isCompactlyNull_of_cover (U := piece) (fun p => M.isOpen_tubeCoset _ _)
    (fun p => M.isCompactlyNull_tubeCoset _ p.finite _) monotone_piece
    (fun e => ⟨of e.deck _ e.base.2.2, rfl, subset_rfl⟩) (fun e p q hp hq => ?_) Y hY Yp hYmono
    hYle hYnull hleast
  refine ⟨of e.deck (p.set ∩ q.set)
    (M.finite_parabolicSubgroup_of_subset inter_subset_left p.finite), ?_, ?_,
    ⟨rfl, subset_inter hp.2 hq.2⟩, fun r hrp hrq hr => ?_⟩
  · exact of_le_iff.2 ⟨inter_subset_left, hp.1⟩
  · exact of_le_iff.2 ⟨inter_subset_right, hq.1⟩
  · exact ⟨subset_inter hrp.1 hrq.1, fun g hg =>
      M.mk_eq_mk_of_subset (subset_inter hrp.1 hrq.1) (hg.trans hr.1.symm)⟩

omit [Fintype B] [DecidableEq B] in
/-- The quotient of a compactly null space by a covering action is an Eilenberg–MacLane space of
the group. -/
theorem isEilenbergMacLaneOneB_of_isQuotientCoveringMap {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
    (hnull : IsCompactlyNull (univ : Set E)) : IsEilenbergMacLaneOneB G X := by
  have := hnull.pathConnectedSpace
  have := hnull.simplyConnectedSpace
  refine ⟨hp.surjective.pathConnectedSpace hp.continuous, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hp.surjective x
  refine ⟨⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' G).symm⟩,
    fun n hn => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : NeZero n := ⟨by omega⟩
  exact hp.isCoveringMap.subsingleton_homotopyGroup_base e (hnull.subsingleton_homotopyGroup e)

end GarsideBaxter

/-
Closed oriented manifolds made of two copies of a complex, and oriented doubles.
-/
import Canon.Lemmas.Links2.Proofs.Manifold.PreservesOrientationAt
import Canon.Lemmas.Links2.Proofs.SpaceDouble.DoubleComplex
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoublePieces
import Canon.Published2.SpaceDouble.Oriented

/-!
# Two copies of a complex and oriented doubles

The proofs remove open cells around some vertices of an oriented singular manifold and describe a
closed oriented manifold made of two copies of the rest by the two maps of the copies to it.  They
are the maps of the official double along the boundaries of the cells, with opposite orientations.

## Main results

* `Published2.Links.SpaceDouble.isDoubleCopies_iff`: two maps make a manifold of two copies exactly
  when it is the double through them.
-/

open Filter Set Topology
open Canon.ChainMail Canon.TruncatedGluing

namespace Published2.Links.SpaceDouble

/-- Every point of a double lies in one of the two copies. -/
private theorem exists_copy {X : Type*} {A : Set X} (p : SpaceDouble A) :
    (∃ x, SpaceDouble.inl A x = p) ∨ ∃ x, SpaceDouble.inr A x = p := by
  obtain ⟨x | x⟩ := p
  exacts [.inl ⟨x, rfl⟩, .inr ⟨x, rfl⟩]

variable {V : Type} [DecidableEq V] [Fintype V] (T : Canon.OrientedSingularManifold V) (I : Set V)

/-- The boundaries of the cells of the vertices in `I`, in the complex without the open cells. -/
def cellBoundary : Set (cutSpace T I) := {x | ∃ i ∈ I, x.1 ∈ vertexCell T i}

variable {T I} {D : Canon.ClosedOrientedManifold 3} {h h' : Space T → D.carrier}

/-- The orientations of two copies are compared near the first one, where the fold map is an inverse
of the map of this copy. -/
private theorem preservesOrientationAt_iff {Φ : SpaceDouble (cellBoundary T I) ≃ₜ D.carrier}
    (hΦ : ∀ x, Φ (SpaceDouble.inl _ x) = h x ∧ Φ (SpaceDouble.inr _ x) = h' x)
    {g : D.carrier → Space T} (hg : LeftInvOn g h (offIdeal T I)) {x : cutSpace T I}
    (hx : x ∉ cellBoundary T I) :
    Canon.IsTopologicallyOrientationPreservingAt D.orientation (-D.orientation) (h' ∘ g) (h x) ↔
      LocalDegree.PreservesOrientationAt (Manifold.Orientation.ofOther D.orientation)
        (-Manifold.Orientation.ofOther D.orientation)
        (fun y => Φ (SpaceDouble.inr _ (SpaceDouble.fold _ (Φ.symm y))))
        (Φ (SpaceDouble.inl _ x)) := by
  have : CompactSpace (cutSpace T I) := isCompact_iff_compactSpace.1 isClosed_cutSpace.isCompact
  have hr : Continuous (SpaceDouble.inr (cellBoundary T I)) :=
    continuous_quot_mk.comp continuous_inr
  have hf : Continuous fun y => Φ (SpaceDouble.inr _ (SpaceDouble.fold _ (Φ.symm y))) :=
    Φ.continuous.comp (hr.comp ((continuous_quot_lift _ (continuous_id.sumElim continuous_id)).comp
      Φ.symm.continuous))
  have hU : IsOpen (Φ '' range (SpaceDouble.inr _))ᶜ :=
    ((isCompact_range hr).image Φ.continuous).isClosed.isOpen_compl
  have hfg : h' ∘ g =ᶠ[𝓝 (Φ (SpaceDouble.inl _ x))]
      fun y => Φ (SpaceDouble.inr _ (SpaceDouble.fold _ (Φ.symm y))) := by
    filter_upwards [hU.mem_nhds fun ⟨_, ⟨y, hy⟩, hy'⟩ =>
      hx (inl_eq_inr_iff.1 (Φ.injective (hy ▸ hy').symm)).2] with y hy
    obtain ⟨p, rfl⟩ := Φ.surjective y
    obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := exists_copy p
    · have hz : z.1 ∈ offIdeal T I := fun i hi hzi => hy
        ⟨_, ⟨z, rfl⟩, congrArg Φ (inl_eq_inr_iff (A := cellBoundary T I).2 ⟨rfl, i, hi, hzi⟩).symm⟩
      rw [Φ.symm_apply_apply]
      exact (congrArg (h' ∘ g) (hΦ z).1).trans ((congrArg h' (hg hz)).trans (hΦ z).2.symm)
    · exact absurd ⟨_, ⟨z, rfl⟩, rfl⟩ hy
  rw [← Manifold.Orientation.ofOther_neg, ← LocalDegree.isTopologicallyOrientationPreservingAt_iff
    _ _ (.of_forall fun y => hf.continuousAt), ← (hΦ x).1]
  exact ⟨fun h => h.congr hfg, fun h => h.congr hfg.symm⟩

/-- **Two copies and doubles.**  Two maps make the closed oriented manifold `D` of two copies of the
complex without the open cells exactly when `D` is the official oriented double of it along the
boundaries of the cells, through a homeomorphism that is the two maps on the two copies. -/
theorem isDoubleCopies_iff : IsDoubleCopies T I D h h' ↔
    ∃ Φ : SpaceDouble (cellBoundary T I) ≃ₜ D.carrier,
      (∀ x, Φ (SpaceDouble.inl _ x) = h x ∧ Φ (SpaceDouble.inr _ x) = h' x) ∧
        SpaceDouble.IsOriented (Manifold.Orientation.ofOther D.orientation) Φ := by
  constructor
  · intro hd
    have : CompactSpace (cutSpace T I) := isCompact_iff_compactSpace.1 isClosed_cutSpace.isCompact
    have : CompactSpace (SpaceDouble (cellBoundary T I)) := inferInstanceAs (CompactSpace (Quot _))
    let F : SpaceDouble (cellBoundary T I) → D.carrier :=
      Quot.lift (Sum.elim (fun x => h x) fun x => h' x) fun _ _ ⟨x, hx, hp, hq⟩ => by
        rw [hp, hq]
        exact (hd.eq_iff x x.2 x x.2).2 ⟨rfl, hx⟩
    have hF : Function.Bijective F := by
      constructor
      · intro p q hpq
        obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_copy p <;> obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := exists_copy q
        · exact congrArg _ (Subtype.ext (hd.injOn_left x.2 y.2 hpq))
        · obtain ⟨h1, h2⟩ := (hd.eq_iff x x.2 y y.2).1 hpq
          exact inl_eq_inr_iff.2 ⟨Subtype.ext h1, h2⟩
        · obtain ⟨h1, h2⟩ := (hd.eq_iff y y.2 x x.2).1 hpq.symm
          exact (inl_eq_inr_iff.2 ⟨Subtype.ext h1, h2⟩).symm
        · exact congrArg _ (Subtype.ext (hd.injOn_right x.2 y.2 hpq))
      · intro y
        obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hd.union_eq.symm.subset (mem_univ y)
        exacts [⟨SpaceDouble.inl _ ⟨x, hx⟩, rfl⟩, ⟨SpaceDouble.inr _ ⟨x, hx⟩, rfl⟩]
    let Φ : SpaceDouble (cellBoundary T I) ≃ₜ D.carrier :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
        (continuous_quot_lift _ (hd.continuousOn_left.domRestrict.sumElim
          hd.continuousOn_right.domRestrict))
    have hΦ : ∀ x, Φ (SpaceDouble.inl _ x) = h x ∧ Φ (SpaceDouble.inr _ x) = h' x :=
      fun x => ⟨rfl, rfl⟩
    have hg : LeftInvOn (fun y => (SpaceDouble.fold _ (Φ.symm y)).1) h (offIdeal T I) := fun x hx =>
      congrArg (fun p => (SpaceDouble.fold _ p).1)
        (Φ.symm_apply_apply (SpaceDouble.inl _ ⟨x, offIdeal_subset_cutSpace hx⟩))
    exact ⟨Φ, hΦ, fun x hx => (preservesOrientationAt_iff hΦ hg hx).1
      (hd.reversing _ hg x fun i hi hxi => hx ⟨i, hi, hxi⟩)⟩
  · rintro ⟨Φ, hΦ, ho⟩
    have hl : (cutSpace T I).domRestrict h = Φ ∘ SpaceDouble.inl _ := funext fun x => (hΦ x).1.symm
    have hr : (cutSpace T I).domRestrict h' = Φ ∘ SpaceDouble.inr _ := funext fun x => (hΦ x).2.symm
    constructor
    · exact continuousOn_iff_continuous_domRestrict.2
        (hl ▸ Φ.continuous.comp (continuous_quot_mk.comp continuous_inl))
    · exact continuousOn_iff_continuous_domRestrict.2
        (hr ▸ Φ.continuous.comp (continuous_quot_mk.comp continuous_inr))
    · exact injOn_iff_injective.2 (hl ▸ Φ.injective.comp fun _ _ => congrArg (SpaceDouble.fold _))
    · exact injOn_iff_injective.2 (hr ▸ Φ.injective.comp fun _ _ => congrArg (SpaceDouble.fold _))
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨p, rfl⟩ := Φ.surjective y
      obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := exists_copy p
      exacts [.inl ⟨x, x.2, (hΦ x).1.symm⟩, .inr ⟨x, x.2, (hΦ x).2.symm⟩]
    · intro x hx y hy
      rw [← (hΦ ⟨x, hx⟩).1, ← (hΦ ⟨y, hy⟩).2, Φ.injective.eq_iff, inl_eq_inr_iff, Subtype.mk.injEq]
      rfl
    · exact fun g hg x hx => (preservesOrientationAt_iff hΦ hg
        (x := ⟨x, offIdeal_subset_cutSpace hx⟩) fun ⟨i, hi, hxi⟩ => hx i hi hxi).2
          (ho _ fun ⟨i, hi, hxi⟩ => hx i hi hxi)

end Published2.Links.SpaceDouble

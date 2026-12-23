/-
A compact 3-manifold with two boundary pieces, closed by two caps.
-/
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.GlueCobordism

/-!
# Closing a manifold by two caps

The boundary of a compact connected 3-manifold is cut into two pieces, each of which is also the
boundary of another compact connected 3-manifold.  Gluing both gives a closed manifold.

## Main results

* `FurtherProofs.NearSpheres.exists_isClosedManifold_of_caps`
-/

open Set Function Topology TopManifold

namespace FurtherProofs.NearSpheres

/-- A compact 3-manifold with two boundary pieces lies in a closed 3-manifold, in which two given
manifolds bounded by the pieces fill the rest. -/
theorem exists_isClosedManifold_of_caps {W L V S T : Type} [TopologicalSpace W]
    [TopologicalSpace L] [TopologicalSpace V] [TopologicalSpace S] [TopologicalSpace T]
    [CompactSpace W] [ConnectedSpace W] [CompactSpace L] [ConnectedSpace L] [CompactSpace V]
    [ConnectedSpace V] [Nonempty S] [Nonempty T] (hW : IsTopologicalManifold 3 W)
    (hL : IsTopologicalManifold 3 L) (hV : IsTopologicalManifold 3 V) {s : S → W} {t : T → W}
    (hs : IsEmbedding s) (ht : IsEmbedding t) (hst : Disjoint (range s) (range t))
    (hb : range s ∪ range t = boundary 3 W) {i : S → L} (hi : IsEmbedding i)
    (hib : range i = boundary 3 L) {j : T → V} (hj : IsEmbedding j)
    (hjb : range j = boundary 3 V) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ConnectedSpace N), IsClosedManifold 3 N ∧
      ∃ (w : C(W, N)) (x : C(L, N)) (v : C(V, N)), Injective w ∧ Injective x ∧ Injective v ∧
        range w ∪ range x ∪ range v = univ ∧ (∀ p q, w p = x q ↔ ∃ y, s y = p ∧ i y = q) ∧
        (∀ p q, w p = v q ↔ ∃ y, t y = p ∧ j y = q) ∧ Disjoint (range x) (range v) := by
  -- the first cap
  have hN₀ := isTopologicalManifold_gluedSpace hL hi hib hW hs hst hb
  have hN₀b := boundary_gluedSpace hL hi hib hW hs hst hb
  have ht' := isEmbedding_inr_comp hL hi hib hW hs ht
  have : ConnectedSpace (GluedSpace i s) := connectedSpace_gluedSpace
  -- the second cap
  let t' : T → GluedSpace i s := GluedSpace.inr i s ∘ t
  let z : Empty → GluedSpace i s := Empty.elim
  have hz : range z = ∅ := range_eq_empty z
  have hb' : range t' ∪ range z = boundary 3 (GluedSpace i s) := by rw [hz, union_empty, hN₀b]
  have hd' : Disjoint (range t') (range z) := hz ▸ disjoint_empty _
  have hN := isTopologicalManifold_gluedSpace hV hj hjb hN₀ ht' hd' hb'
  have hNb := boundary_gluedSpace hV hj hjb hN₀ ht' hd' hb'
  rw [range_eq_empty] at hNb
  have hinl : ∀ {p q}, GluedSpace.inl i s p = GluedSpace.inr i s q ↔ _ :=
    GluedSpace.inl_eq_inr_iff hi.injective hs.injective
  have hinr := GluedSpace.inr_injective hi.injective hs.injective
  have hinl' : ∀ {p q}, GluedSpace.inl j t' p = GluedSpace.inr j t' q ↔ _ :=
    GluedSpace.inl_eq_inr_iff hj.injective ht'.injective
  have hinr' := GluedSpace.inr_injective hj.injective ht'.injective
  refine ⟨GluedSpace j t', inferInstance, connectedSpace_gluedSpace,
    isClosedManifold_iff_isTopologicalManifold.2 ⟨hN, inferInstance, hNb⟩,
    ⟨_, GluedSpace.continuous_inr.comp GluedSpace.continuous_inr⟩,
    ⟨_, GluedSpace.continuous_inr.comp GluedSpace.continuous_inl⟩,
    ⟨_, GluedSpace.continuous_inl⟩, hinr'.comp hinr,
    hinr'.comp (GluedSpace.inl_injective hi.injective hs.injective),
    GluedSpace.inl_injective hj.injective ht'.injective, ?_, fun p q => ?_, fun p q => ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact .inr ⟨p, rfl⟩
    · rcases GluedSpace.exists_inl_or_inr q with ⟨p, rfl⟩ | ⟨q, rfl⟩
      exacts [.inl (.inr ⟨p, rfl⟩), .inl (.inl ⟨q, rfl⟩)]
  · refine (hinr'.eq_iff.trans eq_comm).trans (hinl.trans (exists_congr fun y => ?_))
    rw [and_comm, eq_comm, eq_comm (a := q)]
  · refine eq_comm.trans (hinl'.trans (exists_congr fun y => ?_))
    rw [and_comm, eq_comm (a := q)]
    exact and_congr_left' (hinr.eq_iff.trans eq_comm)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    obtain ⟨y, -, hy⟩ := hinl'.1 hq
    obtain ⟨x, -, hx⟩ := hinl.1 hy
    exact disjoint_left.1 hst ⟨x, hx.symm⟩ ⟨y, rfl⟩

end FurtherProofs.NearSpheres

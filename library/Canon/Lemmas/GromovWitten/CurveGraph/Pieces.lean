/-
The contracted curves in a map of a nodal curve.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Vertices
import Canon.Lemmas.GromovWitten.FixedMaps.Pieces

/-!
# The contracted curves of a map

The components that a map of a nodal curve contracts to one vertex make up a nodal curve.  It is
connected, and it becomes a stable curve when the points are marked at which the covers meet it.

## Main definitions

* `GromovWitten.NodalMap.Vertex.piece`: the contracted components at a vertex.
* `GromovWitten.NodalMap.Vertex.genus`: the genus of this curve.

## Main results

* `GromovWitten.NodalMap.IsDissection.exists_stableNodalCurve`: the stable curve.
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.NodalMap

variable {n : ℕ} {A : NodalCurve n} {T : Type*} {f : A.carrier → T} {P : Set T}

namespace Vertex

variable (V : Vertex f P)

theorem isClopen_setOf_contracted : IsClopen {x | x ∈ contracted f ∧ LiesAt f P x V} := by
  have := ChartedSpace.locallyConnectedSpace ℂ A.carrier
  exact isClopen_of_connectedComponent_subset fun x hx y hy =>
    ⟨contracted_of_mem_connectedComponent hx.1 hy, hx.2.of_mem_connectedComponent hy (hx.1 y hy)⟩

/-- The **contracted components** at a vertex. -/
def piece : TopologicalSpace.Opens A.carrier :=
  ⟨{x | x ∈ contracted f ∧ LiesAt f P x V}, V.isClopen_setOf_contracted.2⟩

theorem isOpenEmbedding_piece : IsOpenEmbedding (Subtype.val : V.piece → A.carrier) :=
  V.piece.isOpen.isOpenEmbedding_subtypeVal

theorem isClosed_range_piece : IsClosed (range (Subtype.val : V.piece → A.carrier)) := by
  rw [Subtype.range_val]
  exact V.isClopen_setOf_contracted.1

instance : CompactSpace V.piece :=
  isCompact_iff_compactSpace.1 V.isClopen_setOf_contracted.1.isCompact

/-- The nodes between the contracted components at a vertex. -/
def inner : Set (Sym2 V.piece) :=
  Sym2.map Subtype.val ⁻¹' A.nodePairs

theorem finite_inner : V.inner.Finite :=
  (finite_range _).preimage (Sym2.map.injective Subtype.val_injective).injOn

open scoped Classical in
/-- The **genus of a vertex**: that of the curve of the contracted components there, `0` if there
are none. -/
def genus : ℕ :=
  (∑ᶠ K : ConnectedComponents V.piece, Surface.genus {x // ConnectedComponents.mk x = K}) +
    V.inner.ncard + (if Nonempty V.piece then 1 else 0) - Nat.card (ConnectedComponents V.piece)

/-- A vertex without contracted components has genus `0`. -/
theorem genus_eq_zero [IsEmpty V.piece] : V.genus = 0 := by
  have h : V.inner = ∅ := eq_empty_of_forall_notMem fun z _ => by
    induction z using Sym2.ind with
    | h x y => exact isEmptyElim x
  have : IsEmpty (ConnectedComponents V.piece) := Quot.instIsEmpty
  rw [genus, h, ncard_empty, if_neg (not_nonempty_iff.2 ‹_›), finsum_of_isEmpty, Nat.zero_sub]

end Vertex

namespace IsDissection

variable {E : Type*} {j : E → OnePoint ℂ → A.carrier} (hD : IsDissection f P j) {V : Vertex f P}

include hD

/-- **The nodes connect the contracted components at a vertex.** -/
theorem eq_of_eq_on_inner {F : V.piece → Bool} (hF : Continuous F)
    (hP : ∀ z ∈ V.inner, ∀ x ∈ z, ∀ y ∈ z, F x = F y) (x y : V.piece) : F x = F y := by
  have hK (w : V.piece) {u : A.carrier} (hu : u ∈ connectedComponent w.1) :
      ∃ w' : V.piece, w'.1 = u ∧ F w' = F w := by
    rw [← image_connectedComponent_eq V.isOpenEmbedding_piece V.isClosed_range_piece] at hu
    obtain ⟨w', hw', rfl⟩ := hu
    exact ⟨w', rfl, isPreconnected_connectedComponent.constant hF.continuousOn hw'
      mem_connectedComponent⟩
  let S : Set A.carrier := {u | ∃ w : V.piece, F w = F x ∧
    (w.1 = u ∨ u ∉ contracted f ∧ s(w.1, u) ∈ A.nodePairs)}
  have hS (u) (hu : u ∈ S) (u') (hu' : u' ∈ connectedComponent u) (h : f u' = f u) : u' ∈ S := by
    obtain ⟨w, hw, rfl | ⟨huc, hwu⟩⟩ := hu
    · obtain ⟨w', rfl, hw'⟩ := hK w hu'
      exact ⟨w', hw'.trans hw, .inl rfl⟩
    · obtain ⟨s, rfl⟩ := hD.exists_end huc (hD.apply_eq hwu ▸ w.2.2.1)
      rw [hD.eq_end hu' h]
      exact ⟨w, hw, .inr ⟨huc, hwu⟩⟩
  have hS' (u) (hu : u ∈ S) (u') (hu' : s(u, u') ∈ A.nodePairs) : u' ∈ S := by
    obtain ⟨w, hw, rfl | ⟨huc, hwu⟩⟩ := hu
    · by_cases hc : u' ∈ contracted f
      · let w' : V.piece := ⟨u', hc, hD.liesAt_of_mem_nodePairs w.2.2 hu'⟩
        have hz : s(w, w') ∈ V.inner := hu'
        exact ⟨w', (hP _ hz _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _)).trans hw, .inl rfl⟩
      · exact ⟨w, hw, .inr ⟨hc, hu'⟩⟩
    · exact ⟨w, hw, .inl (eq_of_mem_nodePairs_of_mem (Sym2.eq_swap ▸ hwu) hu')⟩
  obtain ⟨w, hw, h | h⟩ := x.2.2.mem_of_mem hS hS' y.2.2 ⟨x, rfl, .inl rfl⟩
  · rw [← hw, Subtype.ext h]
  · exact absurd y.2.1 h.1

theorem genus_add_card [Decidable (Nonempty V.piece)] :
    V.genus + Nat.card (ConnectedComponents V.piece) =
      (∑ᶠ K : ConnectedComponents V.piece, Surface.genus {x // ConnectedComponents.mk x = K}) +
        V.inner.ncard + if Nonempty V.piece then 1 else 0 := by
  rw [Vertex.genus]
  convert Nat.sub_add_cancel ?_
  split_ifs with h
  · have := card_connectedComponents_le_ncard_add_one V.finite_inner
      fun F hF hP => hD.eq_of_eq_on_inner hF hP
    omega
  · have : IsEmpty (ConnectedComponents V.piece) := ⟨fun K => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe K
      exact h ⟨x⟩⟩
    simp

/-- **The contracted components at a vertex make up a stable curve**, if the points are marked at
which it meets the rest of the domain and every contracted component is stable. -/
theorem exists_stableNodalCurve [Nonempty V.piece]
    (hs : ∀ x ∈ contracted f, 2 < 2 * Surface.genus (connectedComponent x) +
      (A.specialSet ∩ connectedComponent x).ncard) {N : ℕ} {mark : Fin N → V.piece}
    (hmark : Injective mark) (hP : ∀ i, ∀ z ∈ V.inner, mark i ∉ z)
    (hS : ∀ x : V.piece, x.1 ∈ A.specialSet → x ∈ range mark ∨ ∃ z ∈ V.inner, x ∈ z) :
    ∃ (C : StableNodalCurve V.genus N) (E : RiemannSurface.Biholomorph V.piece C.carrier),
      Sym2.map E.toEquiv '' V.inner = C.nodePairs ∧ ∀ i, C.mark i = E.toEquiv (mark i) := by
  classical
  refine StableMappingClass.Moduli.exists_stableNodalCurve V.genus V.inner V.finite_inner
    (fun z hz => ?_) (fun z hz z' hz' x hx hx' => ?_) mark hmark hP
    (fun F hF hP => hD.eq_of_eq_on_inner hF hP) ?_ fun x => ?_
  · obtain ⟨k, hk⟩ := hz
    rw [← Sym2.isDiag_map Subtype.val_injective, ← hk, Sym2.mk_isDiag_iff]
    exact A.node_fst_ne_snd k
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hx'
    rw [Subtype.ext (eq_of_mem_nodePairs_of_mem hz hz')]
  · have h := hD.genus_add_card (V := V)
    rw [if_pos ‹_›] at h
    exact h.symm
  · have h := hs x.1 x.2.1
    rw [← image_connectedComponent_eq V.isOpenEmbedding_piece V.isClosed_range_piece,
      genus_eq_of_homeomorph (V.isOpenEmbedding_piece.isEmbedding.homeomorphImage _).symm] at h
    refine Nat.lt_of_lt_of_le h (Nat.add_le_add_left ?_ _)
    rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ V.piece)))]
    refine ncard_le_ncard ?_ ((((finite_range mark).union
      ((A.finite_specialSet.preimage Subtype.val_injective.injOn).subset ?_)).inter_of_left
        _).image _)
    · rintro _ ⟨hx', x', hx, rfl⟩
      exact ⟨x', ⟨hS x' hx', hx⟩, rfl⟩
    · rintro y ⟨z, hz, hy⟩
      exact .inl (A.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩)

end IsDissection

end GromovWitten.NodalMap

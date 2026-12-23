/-
The contracted curves in a stable map that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Dissection
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Basic

/-!
# The contracted curves of a fixed map

The components that a fixed map contracts to one vertex make up a nodal curve.  It is connected, and
it becomes a stable curve when the points are marked at which the covers meet it.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Numbering.piece`: the contracted components at a vertex.
* `GromovWitten.FixedMaps.StableMap.Numbering.genus`: the genus of this curve.

## Main results

* `GromovWitten.FixedMaps.Dissection.exists_stableNodalCurve`: the stable curve.
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A union of components of a locally connected space is open and closed. -/
theorem isClopen_of_connectedComponent_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {S : Set X} (h : ∀ x ∈ S, connectedComponent x ⊆ S) :
    IsClopen S := by
  have key {T : Set X} (h : ∀ x ∈ T, connectedComponent x ⊆ T) : IsOpen T :=
    isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) (h x hx)
  refine ⟨isOpen_compl_iff.1 (key fun x hx y hy hyS => hx (h y hyS ?_)), key h⟩
  rw [← connectedComponent_eq hy]
  exact mem_connectedComponent

variable {g n d a b e : ℕ} {f : StableMap g n d}

namespace StableMap

theorem contracted_of_mem_connectedComponent {x y : f.curve.carrier} (hx : x ∈ f.contracted)
    (hy : y ∈ connectedComponent x) : y ∈ f.contracted := fun z hz =>
  (hx z (connectedComponent_eq hy ▸ hz)).trans (hx y hy).symm

namespace Numbering

variable (ν : f.Numbering a b e) {v : Fin a ⊕ Fin b}

theorem isClopen_setOf_contracted (v : Fin a ⊕ Fin b) :
    IsClopen {x | x ∈ f.contracted ∧ f.LiesAt x (ν.vertex v)} := by
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  exact isClopen_of_connectedComponent_subset fun x hx y hy =>
    ⟨contracted_of_mem_connectedComponent hx.1 hy, hx.2.of_mem_connectedComponent hy (hx.1 y hy)⟩

/-- The **contracted components** at a vertex. -/
def piece (v : Fin a ⊕ Fin b) : TopologicalSpace.Opens f.curve.carrier :=
  ⟨{x | x ∈ f.contracted ∧ f.LiesAt x (ν.vertex v)}, (ν.isClopen_setOf_contracted v).2⟩

theorem isOpenEmbedding_piece (v : Fin a ⊕ Fin b) :
    IsOpenEmbedding (Subtype.val : ν.piece v → f.curve.carrier) :=
  (ν.piece v).isOpen.isOpenEmbedding_subtypeVal

theorem isClosed_range_piece (v : Fin a ⊕ Fin b) :
    IsClosed (range (Subtype.val : ν.piece v → f.curve.carrier)) := by
  rw [Subtype.range_val]
  exact (ν.isClopen_setOf_contracted v).1

instance : CompactSpace (ν.piece v) :=
  isCompact_iff_compactSpace.1 (ν.isClopen_setOf_contracted v).1.isCompact

/-- The nodes between the contracted components at a vertex. -/
def inner (v : Fin a ⊕ Fin b) : Set (Sym2 (ν.piece v)) :=
  Sym2.map Subtype.val ⁻¹' f.curve.nodePairs

theorem finite_inner (v : Fin a ⊕ Fin b) : (ν.inner v).Finite :=
  (finite_range _).preimage (Sym2.map.injective Subtype.val_injective).injOn

open scoped Classical in
/-- The **genus of a vertex**: that of the curve of the contracted components there, `0` if there
are none. -/
def genus (v : Fin a ⊕ Fin b) : ℕ :=
  (∑ᶠ K : ConnectedComponents (ν.piece v), Surface.genus {x // ConnectedComponents.mk x = K}) +
    (ν.inner v).ncard + (if Nonempty (ν.piece v) then 1 else 0) -
      Nat.card (ConnectedComponents (ν.piece v))

end Numbering

end StableMap

namespace Dissection

variable {ν : f.Numbering a b e} (D : Dissection ν) {v : Fin a ⊕ Fin b}

include D in
/-- **The nodes connect the contracted components at a vertex.** -/
theorem eq_of_eq_on_inner {F : ν.piece v → Bool} (hF : Continuous F)
    (hP : ∀ z ∈ ν.inner v, ∀ x ∈ z, ∀ y ∈ z, F x = F y) (x y : ν.piece v) : F x = F y := by
  have hK (w : ν.piece v) {u : f.curve.carrier} (hu : u ∈ connectedComponent w.1) :
      ∃ w' : ν.piece v, w'.1 = u ∧ F w' = F w := by
    rw [← image_connectedComponent_eq (ν.isOpenEmbedding_piece v) (ν.isClosed_range_piece v)] at hu
    obtain ⟨w', hw', rfl⟩ := hu
    exact ⟨w', rfl, isPreconnected_connectedComponent.constant hF.continuousOn hw'
      mem_connectedComponent⟩
  let T : Set f.curve.carrier := {u | ∃ w : ν.piece v, F w = F x ∧
    (w.1 = u ∨ u ∉ f.contracted ∧ s(w.1, u) ∈ f.curve.nodePairs)}
  have hT (u) (hu : u ∈ T) (u') (hu' : u' ∈ connectedComponent u)
      (h : f.toFun u' = f.toFun u) : u' ∈ T := by
    obtain ⟨w, hw, rfl | ⟨huc, hwu⟩⟩ := hu
    · obtain ⟨w', rfl, hw'⟩ := hK w hu'
      exact ⟨w', hw'.trans hw, .inl rfl⟩
    · obtain ⟨k, rfl⟩ := D.exists_pole huc
        ((StableMap.toFun_eq_of_mem_nodePairs hwu).symm.trans w.2.2.1)
      rw [D.eq_pole hu' h]
      exact ⟨w, hw, .inr ⟨huc, hwu⟩⟩
  have hT' (u) (hu : u ∈ T) (u') (hu' : s(u, u') ∈ f.curve.nodePairs) : u' ∈ T := by
    obtain ⟨w, hw, rfl | ⟨huc, hwu⟩⟩ := hu
    · by_cases hc : u' ∈ f.contracted
      · let w' : ν.piece v := ⟨u', hc, w.2.2.of_mem_nodePairs hu'⟩
        have hz : s(w, w') ∈ ν.inner v := hu'
        exact ⟨w', (hP _ hz _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _)).trans hw, .inl rfl⟩
      · exact ⟨w, hw, .inr ⟨hc, hu'⟩⟩
    · exact ⟨w, hw, .inl (eq_of_mem_nodePairs_of_mem (Sym2.eq_swap ▸ hwu) hu')⟩
  obtain ⟨w, hw, h | h⟩ := x.2.2.mem_of_mem hT hT' y.2.2 ⟨x, rfl, .inl rfl⟩
  · rw [← hw, Subtype.ext h]
  · exact absurd y.2.1 h.1

include D in
theorem genus_add_card [Decidable (Nonempty (ν.piece v))] :
    ν.genus v + Nat.card (ConnectedComponents (ν.piece v)) =
      (∑ᶠ K : ConnectedComponents (ν.piece v), Surface.genus {x // ConnectedComponents.mk x = K}) +
        (ν.inner v).ncard + if Nonempty (ν.piece v) then 1 else 0 := by
  rw [StableMap.Numbering.genus]
  convert Nat.sub_add_cancel ?_
  split_ifs with h
  · have := card_connectedComponents_le_ncard_add_one (ν.finite_inner v)
      fun F hF hP => D.eq_of_eq_on_inner hF hP
    omega
  · have : IsEmpty (ConnectedComponents (ν.piece v)) := ⟨fun K => by
      obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe K
      exact h ⟨x⟩⟩
    simp

include D in
/-- **The contracted components at a vertex make up a stable curve**, if the points are marked at
which it meets the rest of the domain. -/
theorem exists_stableNodalCurve [Nonempty (ν.piece v)] {N : ℕ} {mark : Fin N → ν.piece v}
    (hmark : Injective mark) (hP : ∀ i, ∀ z ∈ ν.inner v, mark i ∉ z)
    (hS : ∀ x : ν.piece v, x.1 ∈ f.curve.specialSet → x ∈ range mark ∨ ∃ z ∈ ν.inner v, x ∈ z) :
    ∃ (C : StableNodalCurve (ν.genus v) N)
      (E : RiemannSurface.Biholomorph (ν.piece v) C.carrier),
      Sym2.map E.toEquiv '' ν.inner v = C.nodePairs ∧ ∀ i, C.mark i = E.toEquiv (mark i) := by
  classical
  refine StableMappingClass.Moduli.exists_stableNodalCurve (ν.genus v) (ν.inner v)
    (ν.finite_inner v) (fun z hz => ?_) (fun z hz z' hz' x hx hx' => ?_) mark hmark hP
    (fun F hF hP => D.eq_of_eq_on_inner hF hP) ?_ fun x => ?_
  · obtain ⟨k, hk⟩ := hz
    rw [← Sym2.isDiag_map Subtype.val_injective, ← hk, Sym2.mk_isDiag_iff]
    exact f.curve.node_fst_ne_snd k
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hx'
    rw [Subtype.ext (eq_of_mem_nodePairs_of_mem hz hz')]
  · have h := D.genus_add_card (v := v)
    rw [if_pos ‹_›] at h
    exact h.symm
  · have h := f.stable x.1 x.2.1
    rw [← image_connectedComponent_eq (ν.isOpenEmbedding_piece v) (ν.isClosed_range_piece v),
      genus_eq_of_homeomorph ((ν.isOpenEmbedding_piece v).isEmbedding.homeomorphImage _).symm] at h
    refine Nat.lt_of_lt_of_le h (Nat.add_le_add_left ?_ _)
    rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ ν.piece v)))]
    refine ncard_le_ncard ?_ ((((finite_range mark).union
      ((f.curve.finite_specialSet.preimage Subtype.val_injective.injOn).subset ?_)).inter_of_left
        _).image _)
    · rintro _ ⟨hx', x', hx, rfl⟩
      exact ⟨x', ⟨hS x' hx', hx⟩, rfl⟩
    · rintro y ⟨z, hz, hy⟩
      exact .inl (f.curve.mem_branchSet_iff_exists_pair.2 ⟨_, hz, Sym2.mem_map.2 ⟨y, hy, rfl⟩⟩)

end Dissection

end GromovWitten.FixedMaps

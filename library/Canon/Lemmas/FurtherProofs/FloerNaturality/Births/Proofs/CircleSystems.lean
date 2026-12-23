/-
Systems of disjoint circles on a based surface, under diffeomorphisms and surgery.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bounds

/-!
# Systems of circles

Finitely many disjoint circles off the basepoint of a surface that do not separate it together are a
system. Surgery on one of them leaves a system of the others.

## Main definitions

* `FurtherProofs.FloerNaturality.BasedSurface.IsCircleSystem`;
* `FurtherProofs.FloerNaturality.Cut.after`: the other circles after surgery.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsCircleSystem.after`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Finitely many disjoint circles off the basepoint that do not separate the surface together. -/
structure BasedSurface.IsCircleSystem (F : BasedSurface) (c : Set (Set F)) : Prop where
  finite : c.Finite
  exists_curve : ∀ S ∈ c, ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = S
  disjoint : c.PairwiseDisjoint id
  notMem : ∀ S ∈ c, F.point ∉ S
  isConnected : IsConnected (⋃₀ c)ᶜ

variable {F F' : BasedSurface} {c : Set (Set F)}

/-- The other circles of a system after surgery on one of them. -/
def Cut.after (K : Cut F) (c : Set (Set F)) : Set (Set K.base) :=
  (K.cap.toFun '' ·) '' (c \ {K.curve.range})

/-- The complement of countably many circles and points is dense. -/
theorem BasedSurface.dense_compl {d : Set (Set F)} (hd : d.Countable) {P : Set F}
    (hP : P.Countable) (h : ∀ S ∈ d, ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = S) :
    Dense (⋃₀ d ∪ P)ᶜ := by
  have := hd.to_subtype
  have := hP.to_subtype
  choose γ hγ using fun S : d => h S S.2
  refine interior_eq_empty_iff_dense_compl.1 (interior_eq_empty_of_subset_curves (I := 𝓡 2)
    (ι := d ⊕ P) (γ := Sum.elim (fun S => (γ S).toFun) fun x _ => x) (s := fun _ => univ)
    (by simp) ?_ ?_)
  · rintro (S | x) t -
    · exact ((γ S).contMDiff_toFun t).of_le (by simp)
    · exact contMDiffAt_const
  · rintro x (⟨S, hS, hx⟩ | hx)
    · obtain ⟨t, ht⟩ := (hγ ⟨S, hS⟩).symm.subset hx
      exact mem_iUnion.2 ⟨.inl ⟨S, hS⟩, t, mem_univ t, ht⟩
    · exact mem_iUnion.2 ⟨.inr ⟨x, hx⟩, 0, mem_univ 0, rfl⟩

namespace BasedSurface.IsCircleSystem

variable (hc : F.IsCircleSystem c)
include hc

/-- The circles are closed. -/
theorem isClosed {S : Set F} (hS : S ∈ c) : IsClosed S := by
  obtain ⟨γ, rfl⟩ := hc.exists_curve S hS
  exact γ.isCompact_range.isClosed

/-- Some of the circles do not separate the surface. -/
theorem isConnected_of_subset {d : Set (Set F)} (hd : d ⊆ c) : IsConnected (⋃₀ d)ᶜ :=
  hc.isConnected.subset_closure (compl_subset_compl.2 (sUnion_subset_sUnion hd)) fun x _ => by
    have h := dense_compl hc.finite.countable (P := ∅) countable_empty hc.exists_curve
    rw [union_empty] at h
    exact h x

/-- Some of the circles are a system. -/
theorem mono {d : Set (Set F)} (hd : d ⊆ c) : F.IsCircleSystem d where
  finite := hc.finite.subset hd
  exists_curve S hS := hc.exists_curve S (hd hS)
  disjoint := hc.disjoint.subset hd
  notMem S hS := hc.notMem S (hd hS)
  isConnected := hc.isConnected_of_subset hd

/-- The surface can be cut along each of the circles. -/
theorem exists_cut {S : Set F} (hS : S ∈ c) : ∃ K : Cut F, K.curve.range = S := by
  obtain ⟨γ, hγ⟩ := hc.exists_curve S hS
  have h := hc.isConnected_of_subset (singleton_subset_iff.2 hS)
  rw [sUnion_singleton, ← hγ] at h
  exact ⟨⟨γ, hγ ▸ hc.notMem S hS, h, γ.nonempty_cutAndCap.some⟩, hγ⟩

/-- Two of the circles do not separate the surface. -/
theorem isConnected_pair {S S' : Set F} (hS : S ∈ c) (hS' : S' ∈ c) : IsConnected (S ∪ S')ᶜ := by
  have h := hc.isConnected_of_subset (pair_subset hS hS')
  rwa [sUnion_pair] at h

/-- A diffeomorphism carries the circles to a system. -/
theorem image (g : Diffeo F F') : F'.IsCircleSystem ((g '' ·) '' c) where
  finite := hc.finite.image _
  exists_curve := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨γ, rfl⟩ := hc.exists_curve S hS
    exact ⟨γ.mapDiffeomorph g.toDiffeomorph, γ.range_mapDiffeomorph _⟩
  disjoint := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩ hne
    exact (disjoint_image_iff g.toDiffeomorph.injective).2
      (hc.disjoint hS hS' fun h => hne (congrArg _ h))
  notMem := by
    rintro _ ⟨S, hS, rfl⟩ ⟨x, hx, h⟩
    exact hc.notMem S hS (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  isConnected := by
    have h : (⋃₀ ((g '' ·) '' c))ᶜ = g '' (⋃₀ c)ᶜ :=
      (congrArg compl (image_sUnion (f := g)).symm).trans
        (image_compl_eq g.toDiffeomorph.bijective).symm
    rw [h]
    exact hc.isConnected.image _ g.toDiffeomorph.continuous.continuousOn

/-- The other circles are off the circle of a cut. -/
theorem subset_compl {K : Cut F} (hK : K.curve.range ∈ c) {S : Set F}
    (hS : S ∈ c \ {K.curve.range}) : S ⊆ K.curve.rangeᶜ :=
  fun _ hx hx' => disjoint_left.1 (hc.disjoint hS.1 hK hS.2) hx hx'

/-- The complement of the other circles is open. -/
theorem isOpen_others (K : Cut F) : IsOpen (⋃₀ (c \ {K.curve.range}))ᶜ := by
  rw [sUnion_eq_biUnion, isOpen_compl_iff]
  exact (hc.finite.subset sdiff_subset).isClosed_biUnion fun S hS => hc.isClosed hS.1

/-- The circle of a cut is off the other circles. -/
theorem subset_others {K : Cut F} (hK : K.curve.range ∈ c) :
    K.curve.range ⊆ (⋃₀ (c \ {K.curve.range}))ᶜ :=
  fun _ hx ⟨_, hS, hx'⟩ => hc.subset_compl hK hS hx' hx

/-- **Surgery on one circle of a system leaves a system of the others.** -/
theorem after {K : Cut F} (hK : K.curve.range ∈ c) : K.base.IsCircleSystem (K.after c) where
  finite := (hc.finite.subset sdiff_subset).image _
  exists_curve := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨γ, rfl⟩ := hc.exists_curve S hS.1
    obtain ⟨γ', -, h⟩ := K.cap.exists_curve_toFun γ (hc.subset_compl hK hS)
    exact ⟨γ', h⟩
  disjoint := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    have h1 := K.cap.leftInvOn.injOn (hc.subset_compl hK hS' hx') (hc.subset_compl hK hS hx) h
    exact disjoint_left.1 (hc.disjoint hS.1 hS'.1 fun h => hne (congrArg _ h)) hx (h1 ▸ hx')
  notMem := by
    rintro _ ⟨S, hS, rfl⟩ ⟨x, hx, h⟩
    exact hc.notMem S hS.1 (K.cap.leftInvOn.injOn (hc.subset_compl hK hS hx) K.notMem h ▸ hx)
  isConnected := by
    have hU : (⋃₀ c)ᶜ ⊆ K.curve.rangeᶜ := compl_subset_compl.2 (subset_sUnion_of_mem hK)
    have hd : Dense (⋃₀ K.after c ∪ K.cap.centres)ᶜ :=
      dense_compl (F := K.base) ((hc.finite.subset sdiff_subset).image _).countable
        (CutAndCap.finite_centres (c := K.cap)).countable fun S' hS' => by
          obtain ⟨S, hS, rfl⟩ := hS'
          obtain ⟨γ, rfl⟩ := hc.exists_curve S hS.1
          obtain ⟨γ', -, h⟩ := K.cap.exists_curve_toFun γ (hc.subset_compl hK hS)
          exact ⟨γ', h⟩
    refine (hc.isConnected.image K.cap.toFun
      (K.cap.contMDiffOn_toFun.continuousOn.mono hU)).subset_closure ?_ fun y _ =>
        closure_mono (fun z hz => ?_) (hd y)
    · rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨S, hS, rfl⟩, z, hz, h⟩
      exact hx ⟨S, hS.1, K.cap.leftInvOn.injOn (hc.subset_compl hK hS hz) (hU hx) h ▸ hz⟩
    · have hz' : z ∉ K.cap.centres := fun h => hz (.inr h)
      refine ⟨K.cap.invFun z, fun ⟨S, hS, hx⟩ => hz (.inl ⟨_, ⟨S, ⟨hS, fun h => ?_⟩, rfl⟩, _, hx,
        K.cap.rightInvOn hz'⟩), K.cap.rightInvOn hz'⟩
      exact K.cap.mapsTo_invFun hz' (mem_singleton_iff.1 h ▸ hx)

end BasedSurface.IsCircleSystem

end FurtherProofs.FloerNaturality

end

/-
Changes of a four-manifold with a map to another one over a part of the target.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Basic
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.LoopPlanes
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.Maps

/-!
# Moves of four-manifolds over a four-manifold

A closed oriented four-manifold with a map to another one is changed over a part `W` of the target:
it is summed with copies of `S² × S²`, and nothing happens to the part of it that lies over the
complement of `W`.  What is standard there stays so.

## Main definitions

* `HandleCalculus.Gompf.AgreeOver`: two manifolds over `N` have the same part over `U`.
* `HandleCalculus.Gompf.IsAdmissible`: the map is an isomorphism of fundamental groups, and turns do
  not bound.
* `HandleCalculus.Gompf.IsMoveOver`: a change over `W`.

## Main results

* `HandleCalculus.Gompf.AgreeOver.isStandardAt`, `HandleCalculus.Gompf.IsMoveOver.isStandardOver`:
  what is standard off the change stays so.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour TurnBounds)
open FurtherTheorems.StableTheory (FourOver InjectiveOnLoops SurjectiveOnPaths)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {A B C : FourOver N.carrier} {U V : Set N.carrier}

/-- Two manifolds over `N` have the same part over `U`: a bijection of the parts, by positive local
diffeomorphisms, respects the maps to `N`. -/
def AgreeOver (A B : FourOver N.carrier) (U : Set N.carrier) : Prop :=
  ∃ φ : A.space.carrier → B.space.carrier, BijOn φ (A.map ⁻¹' U) (B.map ⁻¹' U) ∧
    ∀ x, A.map x ∈ U → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ φ x ∧
      A.space.orientation.PreservesAt B.space.orientation φ x ∧ B.map (φ x) = A.map x

/-- A manifold with a map to `N` that is an isomorphism of fundamental groups; it is connected, and
a turn of its frames does not bound, so its universal cover is spin. -/
structure IsAdmissible (A : FourOver N.carrier) : Prop where
  connectedSpace : ConnectedSpace A.space.carrier
  injectiveOnLoops : InjectiveOnLoops A.map
  surjectiveOnPaths : SurjectiveOnPaths A.map
  not_turnBounds : ∀ x : A.space.carrier, ¬ TurnBounds univ x

/-- The manifold `B` over `N` arises from `A` by a change over `W`: it is a sum of `A` with copies
of `S² × S²`, has the same part over the complement of `W`, and is admissible if `A` is. -/
structure IsMoveOver (W : Set N.carrier) (A B : FourOver N.carrier) : Prop where
  exists_isStabilisation : ∃ n, BordismB.IsStabilisation n A.space B.space
  agreeOver : AgreeOver A B Wᶜ
  isAdmissible : IsAdmissible A → IsAdmissible B

namespace AgreeOver

/-- A manifold agrees with itself. -/
theorem refl (A : FourOver N.carrier) (U : Set N.carrier) : AgreeOver A A U :=
  ⟨id, bijOn_id _, fun x _ => ⟨(Diffeomorph.refl (𝓡∂ 4) A.space.carrier ∞).isLocalDiffeomorph x,
    A.space.orientation.preservesAt_id x, rfl⟩⟩

/-- Two manifolds that agree over a set do so over smaller ones. -/
theorem mono (h : AgreeOver A B V) (hUV : U ⊆ V) : AgreeOver A B U := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨φ, ⟨fun x hx => ?_, hφ.injOn.mono (preimage_mono hUV), fun y hy => ?_⟩,
    fun x hx => h x (hUV hx)⟩
  · rw [mem_preimage, (h x (hUV hx)).2.2]
    exact hx
  · obtain ⟨x, hx, rfl⟩ := hφ.surjOn (hUV hy)
    exact ⟨x, by rwa [mem_preimage, (h x hx).2.2] at hy, rfl⟩

/-- Manifolds that agree one after the other agree. -/
theorem trans (h : AgreeOver A B U) (h' : AgreeOver B C U) : AgreeOver A C U := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  refine ⟨ψ ∘ φ, hψ.comp hφ, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h x hx
  obtain ⟨h1', h2', h3'⟩ := h' (φ x) (hφ.mapsTo hx)
  exact ⟨h1.comp _ _ h1', h2'.comp h2 (h1'.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp)), h3'.trans h3⟩

/-- **What is standard stays so** over an open set over which the manifold does not change. -/
theorem isStandardAt (h : AgreeOver A B U) (hU : IsOpen U) {q : N.carrier} (hq : q ∈ U)
    (hs : IsStandardAt A.map q) : IsStandardAt B.map q := by
  obtain ⟨φ, hφ, h⟩ := h
  refine hs.of_comp (θ := φ) (fun p hp => ?_) fun p' hp' => ?_
  · obtain ⟨h1, h2, -⟩ := h p (hp.symm ▸ hq)
    exact ⟨h1, h2, eventually_of_mem ((hU.preimage A.map.continuous).mem_nhds
      (show A.map p ∈ U from hp.symm ▸ hq)) fun x hx => (h x hx).2.2⟩
  · obtain ⟨p, hp, rfl⟩ := hφ.surjOn (show B.map p' ∈ U from hp'.symm ▸ hq)
    exact ⟨p, (h p hp).2.2.symm.trans hp', rfl⟩

end AgreeOver

namespace IsMoveOver

variable {W W' : Set N.carrier}

/-- Nothing changes. -/
theorem refl (W : Set N.carrier) (A : FourOver N.carrier) : IsMoveOver W A A :=
  ⟨⟨0, BordismB.Equiv.refl _⟩, .refl A _, id⟩

/-- A change over a larger set. -/
theorem mono (h : IsMoveOver W A B) (hW : W ⊆ W') : IsMoveOver W' A B :=
  ⟨h.exists_isStabilisation, h.agreeOver.mono (compl_subset_compl.2 hW), h.isAdmissible⟩

/-- Changes one after the other. -/
theorem trans (h : IsMoveOver W A B) (h' : IsMoveOver W B C) : IsMoveOver W A C := by
  obtain ⟨m, hm⟩ := h.exists_isStabilisation
  obtain ⟨n, hn⟩ := h'.exists_isStabilisation
  exact ⟨⟨m + n, stabilisation_add hm hn⟩, h.agreeOver.trans h'.agreeOver,
    h'.isAdmissible ∘ h.isAdmissible⟩

/-- What is standard off the change stays so. -/
theorem isStandardOver (h : IsMoveOver W A B) (hW : IsClosed W) (hU : Disjoint U W)
    (hs : IsStandardOver A.map U) : IsStandardOver B.map U := fun q hq =>
  h.agreeOver.isStandardAt hW.isOpen_compl (disjoint_left.1 hU hq) (hs q hq)

end IsMoveOver

end HandleCalculus.Gompf

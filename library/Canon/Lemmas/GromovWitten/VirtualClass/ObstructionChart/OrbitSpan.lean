/-
The points that a group moves into an open set.
-/
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Equivariant maps are determined on a part

A group acts on a space.  The points that it moves into an open set `W` are an open invariant set.
A continuous map from `W` that respects the elements which keep points in `W` extends to exactly one
equivariant map of this set.

## Main definitions

* `GromovWitten.orbitSpan`: the points that the group moves into a set.

## Main results

* `GromovWitten.exists_orbitSpan_extension`: the extension of a map.
* `GromovWitten.isOpenMap_of_orbitSpan`: the extension of an open map is open.
-/

open Set Topology

namespace GromovWitten

variable {K Z Y : Type*} [Group K] [MulAction K Z] [MulAction K Y]

variable (K) in
/-- The points that the group moves into the set `W`. -/
def orbitSpan (W : Set Z) : SubMulAction K Z where
  carrier := {z | ∃ k : K, k • z ∈ W}
  smul_mem' k z := fun ⟨l, hl⟩ => ⟨l * k⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

variable {W : Set Z}

/-- The set itself lies in it. -/
theorem subset_orbitSpan : W ⊆ orbitSpan K W := fun z hz => ⟨1, by rwa [one_smul]⟩

/-- Two equivariant maps that agree on the set are equal. -/
theorem eq_of_orbitSpan {χ : K →* K} {F G : orbitSpan K W → Y} (hF : ∀ k z, F (k • z) = χ k • F z)
    (hG : ∀ k z, G (k • z) = χ k • G z)
    (h : ∀ w : W, F ⟨w, subset_orbitSpan w.2⟩ = G ⟨w, subset_orbitSpan w.2⟩) : F = G := by
  funext z
  obtain ⟨k, hk⟩ := z.2
  have h1 := h ⟨_, hk⟩
  change F (k • z) = G (k • z) at h1
  rwa [hF, hG, smul_left_cancel_iff] at h1

variable [TopologicalSpace Z] [ContinuousConstSMul K Z]

instance : ContinuousConstSMul K (orbitSpan K W) :=
  ⟨fun k => ((continuous_const_smul k).comp continuous_subtype_val).subtype_mk _⟩

/-- These points are an open set. -/
theorem isOpen_orbitSpan (hW : IsOpen W) : IsOpen (orbitSpan K W : Set Z) := by
  rw [show (orbitSpan K W : Set Z) = ⋃ k : K, (k • ·) ⁻¹' W from ext fun z => by
    rw [mem_iUnion]
    rfl]
  exact isOpen_iUnion fun k => hW.preimage (continuous_const_smul k)

variable [TopologicalSpace Y] [ContinuousConstSMul K Y]

/-- **Extension of an equivariant map**: a continuous map from an open set that respects the group
extends to all points that the group moves into the set. -/
theorem exists_orbitSpan_extension (hW : IsOpen W) (χ : K →* K) {f : W → Y} (hf : Continuous f)
    (h : ∀ (k : K) (w w' : W), k • w.1 = w'.1 → f w' = χ k • f w) :
    ∃ F : C(orbitSpan K W, Y), (∀ w : W, F ⟨w, subset_orbitSpan w.2⟩ = f w) ∧
      ∀ (k : K) z, F (k • z) = χ k • F z := by
  let F : orbitSpan K W → Y := fun z => (χ z.2.choose)⁻¹ • f ⟨_, z.2.choose_spec⟩
  have key (z : orbitSpan K W) (l : K) (hl : l • z.1 ∈ W) : F z = (χ l)⁻¹ • f ⟨_, hl⟩ := by
    rw [h (l * z.2.choose⁻¹) ⟨_, z.2.choose_spec⟩ ⟨_, hl⟩ (by
      rw [mul_smul, inv_smul_smul]), map_mul, map_inv, mul_smul, inv_smul_smul]
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun z => ?_⟩, fun w => ?_, fun k z => ?_⟩
  · obtain ⟨l, hl⟩ := z.2
    refine ContinuousOn.continuousAt (s := {z : orbitSpan K W | l • z.1 ∈ W}) ?_ ((hW.preimage
      ((continuous_const_smul l).comp continuous_subtype_val)).mem_nhds hl)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun z : {z : orbitSpan K W | l • z.1 ∈ W} =>
      (χ l)⁻¹ • f ⟨l • z.1.1, z.2⟩) ((hf.comp ?_).const_smul _) fun z => (key z.1 l z.2).symm
    exact (((continuous_const_smul l).comp continuous_subtype_val).comp
      continuous_subtype_val).subtype_mk _
  · refine (key _ 1 (by simp)).trans ?_
    simp
  · obtain ⟨l, hl⟩ := (k • z).2
    have hl' : (l * k) • z.1 ∈ W := by rwa [mul_smul]
    refine (key _ l hl).trans (Eq.trans ?_ (congrArg (χ k • ·) (key z (l * k) hl').symm))
    rw [map_mul, mul_inv_rev, mul_smul, smul_inv_smul]
    exact congrArg (fun w => (χ l)⁻¹ • f w) (Subtype.ext (mul_smul l k z.1).symm)

/-- An equivariant map is open if it is so on the set. -/
theorem isOpenMap_of_orbitSpan {χ : K →* K} {F : orbitSpan K W → Y}
    (hF : ∀ k z, F (k • z) = χ k • F z)
    (h : IsOpenMap fun w : W => F ⟨w, subset_orbitSpan w.2⟩) : IsOpenMap F := fun O hO => by
  have h1 : F '' O = ⋃ k : K, (χ k • ·) '' ((fun w : W => F ⟨w, subset_orbitSpan w.2⟩) ''
      {w | k • (⟨w, subset_orbitSpan w.2⟩ : orbitSpan K W) ∈ O}) := by
    ext y
    simp only [mem_iUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := z.2
      refine ⟨k⁻¹, ⟨_, hk⟩, ?_, ?_⟩
      · change k⁻¹ • k • z ∈ O
        rwa [inv_smul_smul]
      · change χ k⁻¹ • F (k • z) = F z
        rw [← hF, inv_smul_smul]
    · rintro ⟨k, w, hw, rfl⟩
      exact ⟨_, hw, hF _ _⟩
  rw [h1]
  exact isOpen_iUnion fun k => isOpenMap_smul (χ k) _ (h _ (hO.preimage
    ((continuous_const_smul k).comp (continuous_subtype_val.subtype_mk _))))

end GromovWitten

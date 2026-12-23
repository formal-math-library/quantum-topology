/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.MapsAlong
import Canon.Lemmas.KTheory.Sections.SkeletaRestrict

/-!
# The classes that come from a group fixing a slice

A map of twistings along `φ : K → G` whose image lies in a slice of an induced part pulls the
groups of the part back isomorphically.  So when the image of a part is fixed by a subgroup that
contains `φ K` and is a slice for it, the classes pulled back from the part induced from the slice
are those that come from the subgroup.

## Main definitions

* `KTheory.CompactOperatorBundle.fixedImage`: the points of an image fixed by a subgroup.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.imageFrom`: the classes from a subgroup.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.bijective_pullK_of_slice`: the slice.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.range_pullK_eq_imageFrom`: the range.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ' : CompactOperatorBundle K X' H P'} {τ : CompactOperatorBundle G X H P} {φ : K →* G}
  {f : X' → X} {Fm : P' → P}

variable (f) in
/-- The points of the image of a set that a subgroup fixes. -/
def fixedImage (L : Subgroup G) (s : Set X') : SubMulAction L X where
  carrier := {x | x ∈ f '' s ∧ ∀ l : L, (l : G) • x = x}
  smul_mem' l x hx := by
    rw [show l • x = x from hx.2 l]
    exact hx

omit [TopologicalSpace G] [Group K] [TopologicalSpace K] [TopologicalSpace X]
  [ContinuousSMul G X] [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] in
/-- A set whose image is fixed maps into the fixed points of its image. -/
theorem mapsTo_fixedImage {L : Subgroup G} {s : Set X'}
    (h : ∀ x ∈ s, ∀ l : L, (l : G) • f x = f x) : Set.MapsTo f s (fixedImage f L s) :=
  fun x hx => ⟨⟨x, hx, rfl⟩, h x hx⟩

omit [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace X] [ContinuousSMul G X]
  [TopologicalSpace X'] [ContinuousSMul K X'] in
/-- The fixed points of the image lie in every part the set maps into. -/
theorem fixedImage_subset {S : SubMulAction G X} {S' : SubMulAction K X'}
    (h : Set.MapsTo f S' S) (L : Subgroup G) :
    (fixedImage f L (S' : Set X') : Set X) ⊆ S := fun _ hx => h.image_subset hx.1

namespace IsBundleMapAlong

variable (hb : IsBundleMapAlong φ τ' τ f Fm)

include hb

/-- A map along a homomorphism into a subgroup, as one for the subgroup. -/
theorem codRestrict (L : Subgroup G) (hL : ∀ k, φ k ∈ L) :
    IsBundleMapAlong (φ.codRestrict L hL) τ' (τ.onSubgroup L) f Fm :=
  ⟨hb.continuous_map, hb.proj_map, hb.map_act, hb.map_smul⟩

omit hb in
/-- A twisting for a subgroup maps to the twisting for the group. -/
theorem subgroup_subtype (τ : CompactOperatorBundle G X H P) (L : Subgroup G) :
    IsBundleMapAlong L.subtype (τ.onSubgroup L) τ id id :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space X] {S : SubMulAction G X} {S' : SubMulAction K X'}

/-- **Pull-back to a slice of an induced part is bijective.** -/
theorem bijective_pullK_of_slice (hφ : Continuous φ) (h : Set.MapsTo f S' S)
    (hs : IsClosedEmbedding (h.restrict f S' S)) [LocallyCompactSpace S]
    (hsurj : ∀ x ∈ S, ∃ g : G, ∃ y ∈ S', g • f y = x)
    (hfib : ∀ (g : G), ∀ y ∈ S', ∀ y' ∈ S', g • f y = f y' → g ∈ Set.range φ)
    (hsum : HasRestrictedSummands φ) (j : ℕ) :
    Function.Bijective (hb.pullK hφ h hs.isProperMap j) := by
  let _ : MulAction K ↥S := MulAction.compHom _ φ
  have : ContinuousSMul K ↥S :=
    ⟨((hφ.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  let _ : MulAction K (τ.frames S) := MulAction.compHom _ φ
  have hbS : IsBundleMap (τ'.restrict S') ((τ.restrict S).comapGroup φ hφ (fun _ _ => rfl)
      (fun _ _ => rfl)) (h.restrict f S' S) (fun p => ⟨Fm p.1, show τ.proj (Fm p.1) ∈ (S : Set X) by
        rw [hb.proj_map]; exact h p.2⟩) :=
    ⟨(hb.continuous_map.comp continuous_subtype_val).subtype_mk _,
      fun p => Subtype.ext (hb.proj_map p.1), fun p u => Subtype.ext (hb.map_act p.1 u),
      fun g p => Subtype.ext (hb.map_smul g p.1)⟩
  have hbij := bijective_suspendedSliceMap hbS (EuclideanSpace ℝ (Fin j)) hs
    (fun x => by
      obtain ⟨g, y, hy, hgy⟩ := hsurj x.1 x.2
      exact ⟨g, ⟨y, hy⟩, Subtype.ext hgy⟩)
    (fun g y y' hg => hfib g y.1 y.2 y'.1 y'.2 (congrArg Subtype.val hg)) hsum
  exact hbij

variable (hφ : Continuous φ) (L : Subgroup G) [CompactSpace L]

open Classical in
/-- **The classes on a part that come from a subgroup** fixing the image of the part. -/
def imageFrom (S' : SubMulAction K X') (j : ℕ) : AddSubgroup (τ'.PartK S' j) :=
  if h : (∀ k, φ k ∈ L) ∧ ∃ hm : Set.MapsTo f S' (fixedImage f L (S' : Set X')),
      IsProperMap (hm.restrict f (S' : Set X') (fixedImage f L (S' : Set X'))) then
    ((hb.codRestrict L h.1).pullK (hφ.subtype_mk _) h.2.1 h.2.2 j).range
  else ⊥

omit [T2Space X] [CompactSpace G] in
/-- The classes from a subgroup are the range of the pull-back from the fixed image. -/
theorem imageFrom_eq (hL : ∀ k, φ k ∈ L) (hm : Set.MapsTo f S' (fixedImage f L (S' : Set X')))
    (hp : IsProperMap (hm.restrict f (S' : Set X') (fixedImage f L (S' : Set X')))) (j : ℕ) :
    hb.imageFrom hφ L S' j = ((hb.codRestrict L hL).pullK (hφ.subtype_mk _) hm hp j).range :=
  dif_pos (c := (∀ k, φ k ∈ L) ∧ ∃ hm : Set.MapsTo f S' (fixedImage f L (S' : Set X')),
    IsProperMap (hm.restrict f (S' : Set X') (fixedImage f L (S' : Set X')))) ⟨hL, hm, hp⟩

variable (hL : ∀ k, φ k ∈ L) (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S))
  (hm : Set.MapsTo f S' (fixedImage f L (S' : Set X')))
  (hmp : IsProperMap (hm.restrict f (S' : Set X') (fixedImage f L (S' : Set X'))))
  (hi : IsClosedEmbedding
    (Set.MapsTo.restrict id (fixedImage f L (S' : Set X') : Set X) S (fixedImage_subset h L)))
  [LocallyCompactSpace S] (hsurj : ∀ x ∈ S, ∃ g : G, ∃ y ∈ S', g • f y = x)
  (hfib : ∀ (g : G), ∀ y ∈ S', ∀ y' ∈ S', g • f y = f y' → g ∈ L)
  (hsum : HasRestrictedSummands L.subtype)

include hL h hp hm hmp hi hsurj hfib hsum

/-- The pull-back from a part is the bijection with the fixed image followed by that from it. -/
private theorem exists_bijective_pullK (j : ℕ) :
    ∃ e : τ.PartK S j →+ (τ.onSubgroup L).PartK (fixedImage f L (S' : Set X')) j,
      Function.Bijective e ∧ ∀ x, hb.pullK hφ h hp j x =
        (hb.codRestrict L hL).pullK (hφ.subtype_mk _) hm hmp j (e x) := by
  refine ⟨(subgroup_subtype τ L).pullK (continuous_subgroupSubtype L) _ hi.isProperMap j,
    (subgroup_subtype τ L).bijective_pullK_of_slice (continuous_subgroupSubtype L) _ hi
      (fun x hx => ?_) (fun g y hy y' hy' hg => ?_) hsum j,
    fun x => (((subgroup_subtype τ L).pullK_pullK (hb.codRestrict L hL)
      (continuous_subgroupSubtype L) (hφ.subtype_mk _) _ hi.isProperMap hm hmp hp j x)).symm⟩
  · obtain ⟨g, y, hy, hgy⟩ := hsurj x hx
    exact ⟨g, f y, hm hy, hgy⟩
  · obtain ⟨z, hz, rfl⟩ := hy.1
    obtain ⟨z', hz', rfl⟩ := hy'.1
    exact ⟨⟨g, hfib g z hz z' hz' hg⟩, rfl⟩

/-- **The classes from a part induced from a fixed slice are those from the subgroup.** -/
theorem range_pullK_eq_imageFrom (j : ℕ) :
    (hb.pullK hφ h hp j).range = hb.imageFrom hφ L S' j := by
  obtain ⟨e, he, hcomp⟩ := exists_bijective_pullK hb hφ L hL h hp hm hmp hi hsurj hfib hsum j
  rw [hb.imageFrom_eq hφ L hL hm hmp j]
  ext y
  refine ⟨fun ⟨x, hx⟩ => ⟨e x, (hcomp x).symm.trans hx⟩, fun ⟨z, hz⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := he.2 z
  exact ⟨x, (hcomp x).trans hz⟩

/-- Pull-back from such a part is injective when it is so from the subgroup. -/
theorem injective_pullK_of_fixed (j : ℕ)
    (hinj : Function.Injective ((hb.codRestrict L hL).pullK (hφ.subtype_mk _) hm hmp j)) :
    Function.Injective (hb.pullK hφ h hp j) := by
  obtain ⟨e, he, hcomp⟩ := exists_bijective_pullK hb hφ L hL h hp hm hmp hi hsurj hfib hsum j
  intro x x' hxx
  exact he.1 (hinj (((hcomp x).symm.trans hxx).trans (hcomp x')))

end IsBundleMapAlong

end KTheory.CompactOperatorBundle

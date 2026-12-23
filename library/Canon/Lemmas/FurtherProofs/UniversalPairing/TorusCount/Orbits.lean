/-
Numbers of orbits, and their comparison for a group and the stabiliser of a vertex.
-/
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Numbers of orbits

A group acts on a set of objects, each of which has some vertices.  When the stabiliser of an object
carries any of its vertices in one orbit to any other one, the orbits of the objects are the orbits
of the stabiliser of a vertex on the objects with this vertex.  These may be described by objects of
another kind, which are known from the stabiliser alone.

## Main definitions

* `UniversalPairing.conjSubgroup`: the action of a group on its subgroups.

## Main results

* `UniversalPairing.ncard_image_orbit_eq`: orbits at one vertex.
* `UniversalPairing.ncard_image_orbit_union`: orbits in two invariant sets.
* `UniversalPairing.ncard_image_orbit_map`: orbits under an equivariant map.
-/

open MulAction Function

namespace UniversalPairing

variable {G Γ Y Y' V : Type*} [Group G] [Group Γ] [MulAction Γ Y] [MulAction G Y'] [MulAction Γ V]

/-- **Orbits at one vertex.**  Let the objects in `Z` have vertices `S y` in the orbit of `v`, which
are permuted transitively by the stabiliser of `y`.  If the relation `r` is an equivariant
correspondence between the objects with the vertex `v` and the set `W`, on which a group acts that
maps onto the stabiliser of `v`, then `Z` has as many orbits as `W`. -/
theorem ncard_image_orbit_eq {f : G →* Γ} {v : V} (hf : f.range = stabilizer Γ v) {S : Y → Set V}
    {Z : Set Y} (hZ : ∀ γ : Γ, ∀ y ∈ Z, γ • y ∈ Z)
    (hS : ∀ γ : Γ, ∀ y ∈ Z, ∀ u ∈ S y, γ • u ∈ S (γ • y))
    (hex : ∀ y ∈ Z, ∃ γ : Γ, γ • v ∈ S y)
    (htr : ∀ y ∈ Z, v ∈ S y → ∀ γ : Γ, γ • v ∈ S y → ∃ h : Γ, h • y = y ∧ h • v = γ • v)
    {W : Set Y'} (r : Y → Y' → Prop) (h1 : ∀ y ∈ Z, v ∈ S y → ∃ w ∈ W, r y w)
    (h2 : ∀ w ∈ W, ∃ y ∈ Z, v ∈ S y ∧ r y w)
    (h3 : ∀ y ∈ Z, ∀ w w', r y w → r y w' → w = w')
    (h4 : ∀ y ∈ Z, ∀ y' ∈ Z, v ∈ S y → v ∈ S y' → ∀ w, r y w → r y' w → y = y')
    (h5 : ∀ y w, r y w → ∀ g : G, r (f g • y) (g • w)) :
    (orbit Γ '' Z).ncard = (orbit G '' W).ncard := by
  have hfv : ∀ g, f g • v = v := fun g => mem_stabilizer_iff.1 (hf.le ⟨g, rfl⟩)
  choose y hyZ hyv hyr using h2
  symm
  refine Set.ncard_congr (fun o ho => orbit Γ (y _ ho.choose_spec.1))
    (fun o ho => ⟨_, hyZ _ _, rfl⟩) (fun o o' ho ho' e => ?_) ?_
  · rw [← ho.choose_spec.2, ← ho'.choose_spec.2]
    have hw := ho.choose_spec.1
    have hw' := ho'.choose_spec.1
    obtain ⟨γ, hγ⟩ : y _ hw' ∈ orbit Γ (y _ hw) := orbit_eq_iff.1 e.symm
    change γ • y _ hw = y _ hw' at hγ
    obtain ⟨h, hh, hhv⟩ := htr _ (hyZ _ hw') (hyv _ hw') γ (hγ ▸ hS γ _ (hyZ _ hw) v (hyv _ hw))
    obtain ⟨g, hg⟩ : h⁻¹ * γ ∈ f.range := by
      rw [hf, mem_stabilizer_iff, mul_smul, ← hhv, inv_smul_smul]
    have h6 : f g • y _ hw = y _ hw' := by
      rw [hg, mul_smul, hγ, inv_smul_eq_iff, hh]
    have h7 := h5 _ _ (hyr _ hw) g
    rw [h6] at h7
    rw [h3 _ (hyZ _ hw') _ _ (hyr _ hw') h7]
    exact (orbit_smul g _).symm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨γ, hγ⟩ := hex z hz
    have hz' := hZ γ⁻¹ z hz
    have hv := hS γ⁻¹ z hz _ hγ
    rw [inv_smul_smul] at hv
    obtain ⟨w, hw, hr⟩ := h1 _ hz' hv
    have ho : orbit G w ∈ orbit G '' W := ⟨w, hw, rfl⟩
    refine ⟨_, ho, ?_⟩
    have hw₁ := ho.choose_spec.1
    obtain ⟨g, hg⟩ : ho.choose ∈ orbit G w := orbit_eq_iff.1 ho.choose_spec.2
    change g • w = _ at hg
    have h6 := h5 _ _ hr g
    rw [hg] at h6
    have h7 := hS (f g) _ hz' v hv
    rw [hfv] at h7
    rw [h4 _ (hyZ _ hw₁) _ (hZ (f g) _ hz') (hyv _ hw₁) h7 _ (hyr _ hw₁) h6, orbit_smul,
      orbit_smul]

/-- The orbits in two invariant sets without common points. -/
theorem ncard_image_orbit_union {Z Z' : Set Y} (hZ : ∀ γ : Γ, ∀ y ∈ Z, γ • y ∈ Z)
    (hd : ∀ y ∈ Z, y ∉ Z') (hfin : (orbit Γ '' (Z ∪ Z')).Finite) :
    (orbit Γ '' (Z ∪ Z')).ncard = (orbit Γ '' Z).ncard + (orbit Γ '' Z').ncard := by
  rw [Set.image_union] at hfin ⊢
  refine Set.ncard_union_eq ?_ (hfin.subset Set.subset_union_left)
    (hfin.subset Set.subset_union_right)
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
  obtain ⟨γ, rfl⟩ : y' ∈ orbit Γ y := orbit_eq_iff.1 e
  exact hd _ (hZ γ y hy) hy'

/-- An injective map that is equivariant over a surjective map of groups keeps the number of
orbits. -/
theorem ncard_image_orbit_map {e : Γ → G} (he : Surjective e) {φ : Y → Y'} (hφ : Injective φ)
    (h : ∀ γ y, φ (γ • y) = e γ • φ y) (Z : Set Y) :
    (orbit G '' (φ '' Z)).ncard = (orbit Γ '' Z).ncard := by
  have h' : ∀ y, orbit G (φ y) = φ '' orbit Γ y := fun y => by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨γ, rfl⟩ := he g
      exact ⟨γ • y, ⟨γ, rfl⟩, h γ y⟩
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      exact ⟨e γ, (h γ y).symm⟩
  have e' : orbit G '' (φ '' Z) = Set.image φ '' (orbit Γ '' Z) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ => h' y
  rw [e', Set.ncard_image_of_injective _ (Set.image_injective.2 hφ)]

section Subgroup

/-- **Conjugation of subgroups.** -/
@[implicit_reducible]
def conjSubgroup (G : Type*) [Group G] : MulAction G (Subgroup G) where
  smul g K := K.map (MulAut.conj g).toMonoidHom
  one_smul K := by
    change K.map _ = K
    rw [map_one]
    exact K.map_id
  mul_smul g k K := by
    change K.map _ = (K.map _).map _
    rw [map_mul, Subgroup.map_map]
    rfl

attribute [local instance] conjSubgroup

theorem mem_smul_subgroup {g x : G} {K : Subgroup G} : x ∈ g • K ↔ g⁻¹ * x * g ∈ K := by
  change x ∈ K.map _ ↔ _
  rw [Subgroup.mem_map_equiv]
  simp

/-- The preimage of a conjugate subgroup. -/
theorem comap_smul_subgroup (f : G →* Γ) (g : G) (K : Subgroup Γ) :
    (f g • K).comap f = g • K.comap f := by
  ext x
  simp only [Subgroup.mem_comap, mem_smul_subgroup, map_mul, map_inv]

/-- The image of a conjugate subgroup. -/
theorem map_smul_subgroup (f : G →* Γ) (g : G) (K : Subgroup G) :
    (g • K).map f = f g • K.map f := by
  change (K.map _).map f = (K.map f).map _
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

/-- A conjugate subgroup fixes the translate of a point. -/
theorem smul_le_stabilizer {γ : Γ} {P : Subgroup Γ} {u : V} (h : P ≤ stabilizer Γ u) :
    γ • P ≤ stabilizer Γ (γ • u) := fun x hx => by
  have := h (mem_smul_subgroup.1 hx)
  rwa [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at this

/-- The conjugates of the common stabiliser of two points. -/
theorem smul_inf_stabilizer (γ : Γ) (p q : V) :
    γ • (stabilizer Γ p ⊓ stabilizer Γ q) = stabilizer Γ (γ • p) ⊓ stabilizer Γ (γ • q) := by
  ext x
  rw [mem_smul_subgroup, Subgroup.mem_inf, Subgroup.mem_inf]
  simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

end Subgroup

end UniversalPairing

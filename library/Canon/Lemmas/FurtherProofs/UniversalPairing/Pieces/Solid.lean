/-
Rigid pieces of a group without fibres.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Unsplit

/-!
# Solid pieces

A fibre of a group is an element that every conjugation carries to itself or to its inverse.  A
solid piece of a group is a rigid piece whose only fibre is the identity.  The hyperbolic pieces of
a closed three-manifold are solid.  The group of a closed Seifert manifold can be a rigid piece, but
it is not solid.

## Main definitions

* `UniversalPairing.IsFibreOf`: the fibres of a subgroup.
* `UniversalPairing.IsSolidPiece`: the solid pieces.

## Main results

* `UniversalPairing.isSolidPiece_map_equiv_iff`: isomorphisms match solid pieces.
* `UniversalPairing.isSolidPiece_map_iff`: the solid pieces of a vertex group.
-/

open MulAction Function

namespace UniversalPairing

variable {G H : Type*} [Group G] [Group H]

/-- **A fibre of a subgroup**: an element of it that is carried by conjugation to itself or to its
inverse. -/
def IsFibreOf (t : G) (K : Subgroup G) : Prop :=
  t ∈ K ∧ ∀ k ∈ K, k * t * k⁻¹ = t ∨ k * t * k⁻¹ = t⁻¹

/-- Injective maps keep fibres. -/
theorem isFibreOf_map_iff {f : H →* G} (hf : Injective f) {K : Subgroup H} {t : H} :
    IsFibreOf (f t) (K.map f) ↔ IsFibreOf t K := by
  have key : ∀ k, f k * f t * (f k)⁻¹ = f t ∨ f k * f t * (f k)⁻¹ = (f t)⁻¹ ↔
      k * t * k⁻¹ = t ∨ k * t * k⁻¹ = t⁻¹ := fun k => by
    simp only [← map_inv, ← map_mul, hf.eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Subgroup.mem_map_iff_mem hf).1 h1, fun k hk => (key k).1 (h2 _ ⟨k, hk, rfl⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨t, h1, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact (key k).2 (h2 k hk)

/-- **A solid piece**: a rigid piece whose only fibre is the identity. -/
structure IsSolidPiece (K : Subgroup G) : Prop where
  /-- The subgroup is a rigid piece. -/
  isRigidPiece : IsRigidPiece K
  /-- Only the identity is a fibre. -/
  eq_one : ∀ t, IsFibreOf t K → t = 1

/-- Only the identity of the image of a subgroup is a fibre if this holds for the subgroup. -/
theorem forall_isFibreOf_map_iff {f : H →* G} (hf : Injective f) {K : Subgroup H} :
    (∀ t, IsFibreOf t (K.map f) → t = 1) ↔ ∀ t, IsFibreOf t K → t = 1 := by
  refine ⟨fun h t ht => hf ((h _ ((isFibreOf_map_iff hf).2 ht)).trans (map_one f).symm),
    fun h t ht => ?_⟩
  obtain ⟨t, -, rfl⟩ := ht.1
  rw [h t ((isFibreOf_map_iff hf).1 ht), map_one]

/-- Isomorphisms match solid pieces. -/
theorem isSolidPiece_map_equiv_iff (e : H ≃* G) {K : Subgroup H} :
    IsSolidPiece (K.map e.toMonoidHom) ↔ IsSolidPiece K :=
  ⟨fun h => ⟨(isRigidPiece_map_equiv_iff e).1 h.1, (forall_isFibreOf_map_iff e.injective).1 h.2⟩,
    fun h => ⟨(isRigidPiece_map_equiv_iff e).2 h.1, (forall_isFibreOf_map_iff e.injective).2 h.2⟩⟩

variable {V : Type} [MulAction G V] {T : SimpleGraph V}

/-- **The solid pieces of a vertex group**: an injective map onto the stabiliser of a vertex
matches solid pieces. -/
theorem isSolidPiece_map_iff (hT : IsCommutativeTree G T) {f : H →* G} (hf : Injective f) {v : V}
    (hv : f.range = stabilizer G v) {K : Subgroup H} :
    IsSolidPiece (K.map f) ↔ IsSolidPiece K :=
  ⟨fun h => ⟨(isRigidPiece_map_iff hT hf hv).1 h.1, (forall_isFibreOf_map_iff hf).1 h.2⟩,
    fun h => ⟨(isRigidPiece_map_iff hT hf hv).2 h.1, (forall_isFibreOf_map_iff hf).2 h.2⟩⟩

end UniversalPairing

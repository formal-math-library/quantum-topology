/-
Layers of standard 1-handles.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyMap
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# Layers of standard 1-handles

A layer of space between two heights `a ≤ 0 ≤ b`, with `t` standard handles centred at the height
zero.  The 4-manifold of its 1-handles is a piece of the thickened 3-dimensional handlebody `M_t`: a
collar below it, a collar above it, or a neighbourhood of it on both sides.

## Main definitions

* `FurtherNotions.RelativeHandlebody.layer`.
* `FurtherNotions.RelativeHandlebody.layerMap`: the inclusion of the 4-manifold of a thinner layer.

## Main results

* `FurtherNotions.RelativeHandlebody.isBodyEmbedding_layer`: a thinner layer lies in a thicker one.
-/

open Set Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The **layer** between the heights `a` and `b`, with the first `t` standard handles at the height
zero. -/
def layer (t : ℕ) (a b : ℝ) : Region where
  carrier := ⟨{p | a < p 2 ∧ p 2 < b},
    (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous).inter
      (isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const)⟩
  feet := standardFeet t 0
  isFeet := isFeet_standardFeet t 0

variable {t : ℕ} {a b a' b' : ℝ}

/-- The points of a layer are those between its two heights. -/
theorem mem_layer_carrier {p : Space} : p ∈ (layer t a b).carrier ↔ a < p 2 ∧ p 2 < b :=
  Iff.rfl

/-- The feet of a layer are the standard feet at the height zero. -/
theorem layer_feet : (layer t a b).feet = standardFeet t 0 :=
  rfl

/-- A thinner layer lies in a thicker one. -/
theorem isBodyEmbedding_layer (ha : a' ≤ a) (hb : b ≤ b') :
    (layer t a b).IsBodyEmbedding (layer t a' b') id where
  contDiff := contDiff_id
  injective := Function.injective_id
  det_pos p := by
    rw [fderiv_id]
    exact one_pos.trans_eq LinearMap.det_id.symm
  mem_carrier _ hp := ⟨ha.trans_lt hp.1, hp.2.trans_le hb⟩
  exists_foot φ hφ := ⟨φ, hφ, fun _ _ _ => rfl⟩
  exists_foot_of_eq φ hφ _ _ _ _ _ _ := ⟨φ, hφ, fun _ _ _ => rfl⟩

variable (t) in
/-- The **inclusion** of the 4-manifold of a thinner layer in that of a thicker one. -/
def layerMap (ha : a' ≤ a) (hb : b ≤ b') : C((layer t a b).Body, (layer t a' b').Body) :=
  ⟨(isBodyEmbedding_layer ha hb).map,
    (isBodyEmbedding_layer ha hb).isLocalDiffeomorph_map.contMDiff.continuous⟩

/-- The inclusion of a thinner layer is an open embedding. -/
theorem isOpenEmbedding_layerMap (ha : a' ≤ a) (hb : b ≤ b') :
    IsOpenEmbedding (layerMap t ha hb) :=
  have h := isBodyEmbedding_layer (t := t) ha hb
  h.isLocalDiffeomorph_map.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective_map

/-- The inclusion of a layer in itself is the identity. -/
theorem layerMap_refl : layerMap t (le_refl a) (le_refl b) = ContinuousMap.id _ := by
  ext x
  obtain ⟨x, rfl⟩ := (layer t a b).surjective_toBody x
  exact congrArg (layer t a b).toBody (Subtype.ext (ext_face
    (by simp [Region.IsBodyEmbedding.mapBack]) (by simp [Region.IsBodyEmbedding.mapBack])))

/-- The inclusions of layers compose. -/
theorem layerMap_layerMap {a'' b'' : ℝ} {ha : a' ≤ a} {hb : b ≤ b'} {ha' : a'' ≤ a'}
    {hb' : b' ≤ b''} (x : (layer t a b).Body) :
    layerMap t ha' hb' (layerMap t ha hb x) = layerMap t (ha'.trans ha) (hb.trans hb') x := by
  obtain ⟨x, rfl⟩ := (layer t a b).surjective_toBody x
  exact congrArg (layer t a'' b'').toBody (Subtype.ext (ext_face
    (by simp [Region.IsBodyEmbedding.mapBack]) (by simp [Region.IsBodyEmbedding.mapBack])))

/-- The 4-manifold of a thinner layer contains the points at its heights. -/
theorem toBody_mem_range_layerMap {ha : a' ≤ a} {hb : b ≤ b'} {x : (layer t a' b').back}
    (hx : face x ∈ (layer t a b).carrier) :
    (layer t a' b').toBody x ∈ range (layerMap t ha hb) :=
  ⟨(layer t a b).toBody ⟨x, hx, x.2.2⟩, congrArg (layer t a' b').toBody (Subtype.ext (ext_face
    (by simp [Region.IsBodyEmbedding.mapBack]) (by simp [Region.IsBodyEmbedding.mapBack])))⟩

end FurtherNotions.RelativeHandlebody

end

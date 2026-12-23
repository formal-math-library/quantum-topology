/-
Motions of the plane with compact support in a set.
-/
import Canon.Lemmas.Topology.ProductIsotopy
import Mathlib.Analysis.Complex.Basic

/-!
# Motions of the plane

A motion of the plane in a set `V` is a family of maps of the plane that is an isotopy from the
identity, supported in a compact part of `V`.

## Main definition

* `Jordan.IsPlaneMotion V τ`: the family `τ` is a motion of the plane in `V`.

## Main results

* `Jordan.isPlaneMotion_iff`: motions are the continuous families of bijections that start at the
  identity and rest off a compact part of `V`.
* `Jordan.IsPlaneMotion.comp`: motions are composed time by time.
-/

open Set Function DecompositionSpace
open scoped unitInterval

namespace Jordan

/-- The family `τ` is an isotopy of the plane from the identity, with compact support in `V`. -/
def IsPlaneMotion (V : Set ℂ) (τ : I → ℂ → ℂ) : Prop :=
  ∃ K ⊆ V, IsCompact K ∧ ∃ Φ : SupportedIsotopy ℂ K, τ = fun t z => Φ.slice t z

variable {V W : Set ℂ} {τ τ' : I → ℂ → ℂ}

/-- **Motions of the plane** are the continuous families of bijections that start at the identity
and rest off a compact part of the set. -/
theorem isPlaneMotion_iff : IsPlaneMotion V τ ↔ Continuous (uncurry τ) ∧ (∀ t, Bijective (τ t)) ∧
    (∀ z, τ 0 z = z) ∧ ∃ K ⊆ V, IsCompact K ∧ ∀ t, ∀ z ∉ K, τ t z = z := by
  constructor
  · rintro ⟨K, hKV, hK, Φ, rfl⟩
    exact ⟨Φ.track.continuous.snd, fun t => (Φ.slice t).bijective, Φ.slice_zero, K, hKV, hK,
      fun t z hz => Φ.slice_of_notMem t hz⟩
  · rintro ⟨hc, hb, h0, K, hKV, hK, hoff⟩
    obtain ⟨Φ, hΦ⟩ := exists_supportedIsotopy_of_isCompact hK hc hb h0 hoff
    exact ⟨K, hKV, hK, Φ, funext fun t => funext fun z => (hΦ t z).symm⟩

namespace IsPlaneMotion

/-- A motion of the plane is continuous. -/
theorem continuous (h : IsPlaneMotion V τ) : Continuous fun p : I × ℂ => τ p.1 p.2 :=
  (isPlaneMotion_iff.1 h).1

/-- The maps of a motion are bijective. -/
theorem bijective (h : IsPlaneMotion V τ) (t : I) : Bijective (τ t) :=
  (isPlaneMotion_iff.1 h).2.1 t

/-- A motion starts at the identity. -/
theorem zero (h : IsPlaneMotion V τ) (z : ℂ) : τ 0 z = z :=
  (isPlaneMotion_iff.1 h).2.2.1 z

/-- A motion rests off a compact part of the set. -/
theorem exists_support (h : IsPlaneMotion V τ) :
    ∃ K ⊆ V, IsCompact K ∧ ∀ t, ∀ z ∉ K, τ t z = z :=
  (isPlaneMotion_iff.1 h).2.2.2

/-- A motion rests off the set. -/
theorem apply_of_notMem (h : IsPlaneMotion V τ) (t : I) {z : ℂ} (hz : z ∉ V) : τ t z = z := by
  obtain ⟨K, hKV, -, Φ, rfl⟩ := h
  exact Φ.slice_of_notMem t fun h => hz (hKV h)

/-- A motion keeps the set. -/
theorem mapsTo (h : IsPlaneMotion V τ) (t : I) : MapsTo (τ t) V V := by
  obtain ⟨K, hKV, -, Φ, rfl⟩ := h
  exact fun z hz => Φ.slice_mem hKV t hz

/-- A motion in a set is one in each larger set. -/
theorem mono (h : IsPlaneMotion V τ) (hVW : V ⊆ W) : IsPlaneMotion W τ :=
  h.imp fun _ hK => ⟨hK.1.trans hVW, hK.2⟩

/-- The motion that rests. -/
theorem id (V : Set ℂ) : IsPlaneMotion V fun _ z => z :=
  ⟨∅, empty_subset V, isCompact_empty, .refl, rfl⟩

/-- Motions are composed time by time. -/
theorem comp (h : IsPlaneMotion V τ) (h' : IsPlaneMotion V τ') :
    IsPlaneMotion V fun t z => τ t (τ' t z) := by
  obtain ⟨hc, hb, h0, K, hKV, hK, hoff⟩ := isPlaneMotion_iff.1 h
  obtain ⟨hc', hb', h0', K', hKV', hK', hoff'⟩ := isPlaneMotion_iff.1 h'
  refine isPlaneMotion_iff.2 ⟨hc.comp (continuous_fst.prodMk hc'), fun t => (hb t).comp (hb' t),
    fun z => (h0 _).trans (h0' z), K ∪ K', union_subset hKV hKV', hK.union hK', fun t z hz => ?_⟩
  exact (congrArg (τ t) (hoff' t z fun h => hz (.inr h))).trans (hoff t z fun h => hz (.inl h))

end IsPlaneMotion

end Jordan

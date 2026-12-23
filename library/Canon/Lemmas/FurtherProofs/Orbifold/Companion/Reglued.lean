/-
Bundles over an orbifold which are changed in small holes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationMap

/-!
# Bundles which are changed in small holes

Let `N` be an open set in an orbifold with a small hole `B` in it.  A section of norm one over the
rest of `N` glues a bundle off the hole to the same bundle over `N`.  On the hole the result may be
another bundle, if the section does not extend over the hole.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsReglued F' F N B`: the bundle `F'` arises from `F` in
  this way.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsReglued.mono`: larger holes.
* `FurtherProofs.Orbifold.QuaternionBundle.isReglued_self`: a bundle arises from itself.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4}

/-- The bundle `F'` is glued from `F` off a part of the hole `B` and from `F` over `N`. -/
def IsReglued (F' : QuaternionBundle T') (F : QuaternionBundle T) (N B : Set M) : Prop :=
  ∃ (Q : Set M) (w : M → ℍ[ℝ]) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b b' : M → FormSpace), Qᶜ ⊆ B ∧
    (∀ x ∈ Q ∩ N, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ F'.IsGlued F Q N w U b b'

/-- **Larger holes.** -/
theorem IsReglued.mono {F' : QuaternionBundle T'} {F : QuaternionBundle T} {N B B' : Set M}
    (h : F'.IsReglued F N B) (hB : B ⊆ B') : F'.IsReglued F N B' :=
  let ⟨Q, w, U, b, b', hQ, hw, h⟩ := h
  ⟨Q, w, U, b, b', hQ.trans hB, hw, h⟩

/-- **Bundles which are not changed.** -/
theorem isReglued_self [I.Boundaryless] (F : QuaternionBundle T) {N : Set M} (hN : IsOpen N)
    (B : Set M) : F.IsReglued F N B := by
  have h {O : Set M} (hO : IsOpen O) := isBundleMap_of_isIdentification (F := F) (F' := F)
    (j := .ofSet O hO) ((F.toMetricBundle.isIdentification_refl.restrOpen hO).of_eqOnSource
      ⟨by simp, fun _ _ => rfl⟩)
  exact ⟨univ, 1, _, _, _, by simp, fun x _ => ⟨isSmooth_one.isSmoothAt x, norm_one⟩, isOpen_univ,
    hN, univ_union N, h isOpen_univ, h hN, fun q _ _ => by simp⟩

end FurtherProofs.Orbifold.QuaternionBundle

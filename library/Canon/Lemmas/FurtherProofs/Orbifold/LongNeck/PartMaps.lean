/-
Isomorphisms of bundles over the parts of a joined four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Pasted
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CommonEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedMaps

/-!
# Isomorphisms over the parts of an orbifold

An isomorphism of two bundles over a four-orbifold is an isomorphism of the bundles over its parts.
On an end which both bundles have it is the identity if it is so at the regular points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isBundleMap_part`
* `FurtherProofs.Orbifold.QuaternionBundle.EndAt.eq_refl_of_regular`
* `FurtherProofs.Orbifold.IsJoin.restrOpen`: shorter necks.
* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.isReindexed`: ends in another order.
-/

open scoped Manifold Quaternion Topology
open Set TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M L R : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace L] [OrbifoldSpace I L]
  [TopologicalSpace R] [OrbifoldSpace I R] {T T' : MetricFrame I M 4}
  {T₁ T₁' : MetricFrame I L 4} {T₂ : MetricFrame I R 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₁ : QuaternionBundle T₁} {F₁' : QuaternionBundle T₁'}
  {F₂ : QuaternionBundle T₂} {a : OpenPartialHomeomorph L M} {O : Opens M}

/-- **Isomorphisms of bundles** are isomorphisms over a part. -/
theorem QuaternionBundle.IsBundleMap.exists_isBundleMap_part {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → FormSpace} (hU : F'.IsBundleMap F (.ofSet O O.isOpen) U (fun _ => 1) b)
    (hT : T₁'.IsIdentification T₁ (.refl L)) (h : F₁.AgreesAlong F.toMetricBundle a)
    (h' : F₁'.AgreesAlong F'.toMetricBundle a) (ha : a.source = univ) {O₁ : Opens L}
    (hO₁ : ∀ x ∈ O₁, a x ∈ O) : ∃ (U₁ : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b₁ : L → FormSpace),
      F₁'.IsBundleMap F₁ (.ofSet O₁ O₁.isOpen) U₁ (fun _ => 1) b₁ ∧
        ∀ x ∈ O₁, lift x ∈ (regular : Set (Cover I L)) → U₁ x = U (a x) := by
  have h1 := h'.isCovered.trans (hU.isCovered.trans h.symm.isCovered)
  have h2 (x : L) : x ∈ a.source := ha ▸ mem_univ x
  refine ((hT.restrOpen O₁.isOpen).of_eqOnSource (i := .ofSet O₁ O₁.isOpen)
    ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap (fun x => hU.map_mul (a x))
      (.of_forall fun x hx => ⟨_, .rfl, _, ?_, ?_, h1⟩)
  · exact ⟨h2 x, hO₁ x hx, a.map_source (h2 x)⟩
  · exact .of_forall fun y => a.left_inv (h2 y)

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- An isomorphism of bundles with the same end is the identity on a slice if it is so at the
regular points. -/
theorem QuaternionBundle.EndAt.eq_refl_of_regular [J.Boundaryless] {N : SliceDatum J} {ε : ℝ}
    {e : F.EndAt N ε} {e' : F'.EndAt N ε} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
    (h : F.IsBundleMap F' (.refl M) U (fun _ => 1) b) {t : ℝ} (ht : 0 < ε * t)
    (he : ∀ y, ∀ᶠ p in 𝓝 (t, y), e.map p = e'.map p)
    (hU : ∀ y, lift (e.map (t, y)) ∈ (regular : Set (Cover I M)) →
      U (e.map (t, y)) = .refl ℝ ℍ[ℝ]) (y : N.Slice) : U (e.map (t, y)) = .refl ℝ ℍ[ℝ] := by
  obtain ⟨a, ha⟩ := slice_mem_automorphisms_of_eventuallyEq he h ht
  obtain ⟨a', ha'⟩ := one_mem N.bundle.automorphisms
  refine congrFun (ha.ext_of_regular ha' fun w hw => hU _ ?_) y
  exact (e.isIdentification.toIsIdentification.isPositive.lift_mem_regular_iff
    ((e.mem_source_map (t, proj w)).2 ht)).2 ⟨trivial, lift_mem_regular_iff.2 hw⟩

variable {η κ κ' : Type*} {B : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W₁ : F₁.Ends (Sum.elim B N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim B N') (Sum.elim (fun _ => -1) ε')} {a' : OpenPartialHomeomorph R M}
  {c : ∀ k, OpenPartialHomeomorph (ℝ × (B k).Slice) M}

omit [I.Boundaryless] in
/-- **The necks may be shorter.** -/
theorem IsJoin.restrOpen (h : IsJoin F W₁ W₂ a a' c) {D : Set M} (hD : IsOpen D)
    (hc : ∀ k y, c k (0, y) ∈ D) :
    IsJoin F W₁ W₂ a a' fun k => (c k).trans (.ofSet D hD) where
  __ := h
  mem_source_neck k y := ⟨h.mem_source_neck k y, hc k y⟩
  agreesAlong_neck k := (h.agreesAlong_neck k).of_eqOn (fun _ h => h.1) fun _ _ => rfl

omit [I.Boundaryless] in
/-- Ends in another order after a change of the bundle. -/
theorem QuaternionBundle.IsRelative.isReindexed {F' : QuaternionBundle T'} {C : Set M}
    (h : F'.IsRelative F C) {W' : F.Ends N' ε'} {W : F.Ends N ε} {e : κ' ≃ κ}
    (hW : W'.IsReindexed W e) (h₁ : ∀ x, 0 < W'.time x → x ∈ C) (h₂ : ∀ x, 0 < W.time x → x ∈ C) :
    (h.ends W' h₁).IsReindexed (h.ends W h₂) e := by
  obtain rfl : N' = fun k => N (e k) := funext hW.slice_eq
  obtain rfl : ε' = fun k => ε (e k) := funext hW.sign_eq
  refine ⟨hW.slice_eq, hW.sign_eq, hW.time_eq, fun k => heq_of_eq ?_⟩
  have h3 := eq_of_heq (hW.endAt_heq k)
  simp only [ends, h3]

end Ends

end FurtherProofs.Orbifold

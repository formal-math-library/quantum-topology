/-
Isomorphisms of bundles over an orbifold extend over thin sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.RemovableMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RemovablePoint
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinCutoff

/-!
# Isomorphisms of bundles over an orbifold off thin sets

Isomorphisms of two bundles of quaternion algebras over an orbifold which keep the connections and
are given off a thin set extend over the set, up to their values at the singular points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isBundleMap_of_isThin`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap IsThin)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {n : ℕ} {T T₁ : MetricFrame I X n} {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁}
  {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin n) (Fin n) ℝ}
  {b A A₁ : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Isomorphisms which keep the connections** extend over a thin set. -/
theorem QuaternionBundle.IsBundleMap.exists_isBundleMap_of_isThin
    (hT : T₁.IsIdentification T (.refl X)) {S : Set X} (hS : IsThin T.cover (proj ⁻¹' S))
    (h : F₁.IsBundleMap F
      ((OpenPartialHomeomorph.refl X).restrOpen Sᶜ (isClosed_of_isThin hS).isOpen_compl) U B b)
    (hA : F.IsConnection A) (hA₁ : F₁.IsConnection A₁)
    (hb : ∀ x ∉ S, formMap (B x) (U x).symm (A x) + b x = A₁ x) :
    ∃ V c, F₁.IsBundleMap F (.refl X) V (fun _ => 1) c ∧
      (∀ x, formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + c x = A₁ x) ∧
        ∀ x ∉ S, lift x ∈ (regular : Set (Cover I X)) → V x = U x := by
  refine h.exists_isBundleMap_of_isClosed hT (isClosed_of_isThin hS) hS.dense_compl hA hA₁ hb
    fun x hx => ?_
  exact hS.exists_isCovered_of_notMem (F := (F.recentre hA.1).onCover)
    (F₁ := (F₁.recentre hA₁.1).onCover) dense_regular (V := fun z => U (proj z))
    (.of_forall fun y hy => h.exists_isBundleMap_ofSet hA hA₁ hb hy)

end FurtherProofs.Orbifold

/-
Four-orbifolds with bundles between closed three-orbifolds with data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Order
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Bordisms over orbifolds

A bordism between families of closed three-orbifolds with data of instanton homology is a
four-orbifold with a bundle, which looks far out like half cylinders over them.  Its metric and its
connection are arbitrary.  As the fibres of bundles over `T` are constant, the bundles of the ends
are compared by their smooth sections.

A bordism may be cut along closed three-orbifolds into two others.  Some of them may be ends at
which the first part comes in and the second goes out.

The slices may have more or less data.  So bordisms are defined for each type of slices with a
metric, a bundle and a perturbation.

## Main definitions

* `FurtherProofs.Orbifold.SliceType 𝒮`: types of closed three-orbifolds with data.
* `FurtherProofs.Orbifold.Bordism N N'`: bordisms.
* `FurtherProofs.Orbifold.Bordism.reindex`: the ends numbered in another way.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism X X' j U`: isomorphisms.
* `FurtherProofs.Orbifold.Bordism.IsComposite X L R`: bordisms which are cut in two.
* `FurtherProofs.Orbifold.Bordism.IsCylinder X`: cylinders.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

/-- The elements of `𝒮` are closed three-orbifolds with data, among them a metric, a bundle and a
perturbation. -/
class SliceType (𝒮 : Type*) where
  /-- The metric, the bundle and the perturbation. -/
  datum : 𝒮 → SliceDatum (𝓡 3)
  /-- Bubbles on the bordisms lose a multiple of this index. -/
  indexStep (𝒮) : ℕ

instance : SliceType FloerSlice where
  datum := FloerSlice.datum
  indexStep := 4

open OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- A bordism from the family `N` to the family `N'`. -/
structure Bordism {ι κ : Type} (N : ι → 𝒮) (N' : κ → 𝒮) where
  /-- The four-orbifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [orbifoldSpace : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Space]
  [t2Space : T2Space Space]
  /-- The orders of the local groups divide `8 / indexStep 𝒮`. -/
  hasIndexStep : HasIndexStep (indexStep 𝒮) (𝓘(ℝ, ℝ).prod (𝓡 3)) Space
  /-- A metric and an orientation. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Space 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  /-- The ends at negative times. -/
  incoming (i : ι) : OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) Space
  /-- The ends at positive times. -/
  outgoing (k : κ) : OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) Space
  source_incoming (i : ι) : (incoming i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (outgoing k).source = {p | 0 < p.1}
  agreesAlong_incoming (i : ι) :
    (datum (N i)).bundle.cylinder.AgreesAlong bundle.toMetricBundle (incoming i)
  agreesAlong_outgoing (k : κ) :
    (datum (N' k)).bundle.cylinder.AgreesAlong bundle.toMetricBundle (outgoing k)
  /-- The ends have no limits in the orbifold. -/
  isClosed_incoming (i : ι) : IsClosed (incoming i '' {p | p.1 ≤ -1})
  isClosed_outgoing (k : κ) : IsClosed (outgoing k '' {p | 1 ≤ p.1})
  disjoint : Pairwise (onFun Disjoint
    (Sum.elim (fun i => (incoming i).target) fun k => (outgoing k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact ((⋃ i, incoming i '' {p | p.1 < -r}) ∪
    ⋃ k, outgoing k '' {p | r < p.1})ᶜ
  /-- Each component of a stratum has an end. -/
  exists_mem_target (U : Set Space) : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U → U.Nonempty →
    ∃ y ∈ U, (∃ i, y ∈ (incoming i).target) ∨ ∃ k, y ∈ (outgoing k).target

namespace Bordism

section

variable {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮}

instance (X : Bordism N N') : TopologicalSpace X.Space := X.topologicalSpace

instance (X : Bordism N N') : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space := X.orbifoldSpace

instance (X : Bordism N N') : T2Space X.Space := X.t2Space

instance (X : Bordism N N') : SigmaCompactSpace X.Space :=
  sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space

/-- The local groups have at most two elements. -/
theorem isLocallyDouble {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N') :
    IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space :=
  hasOrder_two_iff.1 X.hasIndexStep.hasOrder

/-- The same bordism with its ends numbered in another way. -/
def reindex {ι' κ' : Type} (X : Bordism N N') (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    Bordism (fun i => N (e i)) fun k => N' (e' k) where
  Space := X.Space
  hasIndexStep := X.hasIndexStep
  frame := X.frame
  bundle := X.bundle
  incoming i := X.incoming (e i)
  outgoing k := X.outgoing (e' k)
  source_incoming i := X.source_incoming (e i)
  source_outgoing k := X.source_outgoing (e' k)
  agreesAlong_incoming i := X.agreesAlong_incoming (e i)
  agreesAlong_outgoing k := X.agreesAlong_outgoing (e' k)
  isClosed_incoming i := X.isClosed_incoming (e i)
  isClosed_outgoing k := X.isClosed_outgoing (e' k)
  disjoint := by
    have h := X.disjoint.comp_of_injective (Sum.map_injective.2 ⟨e.injective, e'.injective⟩)
    rintro (i | k) (i' | k') hne <;> exact h hne
  isCompact r hr := by
    rw [e.surjective.iUnion_comp fun i => X.incoming i '' {p | p.1 < -r},
      e'.surjective.iUnion_comp fun k => X.outgoing k '' {p | r < p.1}]
    exact X.isCompact r hr
  exists_mem_target U hU hne := by
    obtain ⟨y, hy, h⟩ := X.exists_mem_target U hU hne
    refine ⟨y, hy, h.imp (fun ⟨i, hi⟩ => ⟨e.symm i, ?_⟩) fun ⟨k, hk⟩ => ⟨e'.symm k, ?_⟩⟩
    · rwa [e.apply_symm_apply]
    · rwa [e'.apply_symm_apply]

/-- The homeomorphism `j` of orbifolds and the isomorphism `U` of the bundles are an isomorphism of
bordisms: they are the identity far out on the ends. -/
structure IsIsomorphism (X X' : Bordism N N') (j : OpenPartialHomeomorph X.Space X'.Space)
    (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : X.frame.IsPositive X'.frame j
  map_mul (x : X.Space) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCovered : X.bundle.IsCovered X'.bundle.toMetricBundle j U
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r →
    j (X.incoming i p) = X'.incoming i p ∧ U (X.incoming i p) = .refl ℝ ℍ[ℝ]
  exists_outgoing (k : κ) : ∃ r, ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 →
    j (X.outgoing k p) = X'.outgoing k p ∧ U (X.outgoing k p) = .refl ℝ ℍ[ℝ]

end

section

variable {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮}

/-- The closed three-orbifold `K` is a slice in the middle of the neck `c` of `X`, at which the
outgoing end `e` of `L` meets the incoming end `e'` of `R`. -/
structure IsNeck {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} (X : Bordism N N')
    {K : 𝒮} {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    (left : OpenPartialHomeomorph L X.Space) (right : OpenPartialHomeomorph R X.Space)
    (e : OpenPartialHomeomorph (ℝ × (datum K).Slice) L)
    (e' : OpenPartialHomeomorph (ℝ × (datum K).Slice) R)
    (c : OpenPartialHomeomorph (ℝ × (datum K).Slice) X.Space) : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  agreesAlong : (datum K).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle c
  apply_neg (t : ℝ) (y : (datum K).Slice) : 0 < t → t < 1 → c (-t, y) = left (e (1 / t - 1, y))
  apply_pos (t : ℝ) (y : (datum K).Slice) : 0 < t → t < 1 → c (t, y) = right (e' (1 - 1 / t, y))

variable {η η' : Type} {K : η → 𝒮} {K' : η' → 𝒮}

/-- The bordism `X` is cut into `L` and `R` along the closed three-orbifolds `K`, which are outgoing
ends of `L` and incoming ends of `R`, and `K'`, for which it is the other way round. -/
structure IsComposite (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
    (L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)) (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K'))
    (left : OpenPartialHomeomorph L.Space X.Space) (right : OpenPartialHomeomorph R.Space X.Space)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) X.Space)
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K' k)).Slice) X.Space) : Prop where
  source_left : left.source = univ
  source_right : right.source = univ
  agreesAlong_left : L.bundle.AgreesAlong X.bundle.toMetricBundle left
  agreesAlong_right : R.bundle.AgreesAlong X.bundle.toMetricBundle right
  disjoint : Disjoint left.target right.target
  isNeck (k : η) : X.IsNeck left right (L.outgoing (.inr k)) (R.incoming (.inr k)) (c k)
  isNeck' (k : η') : X.IsNeck right left (R.outgoing (.inr k)) (L.incoming (.inr k)) (c' k)
  disjoint_neck : Pairwise (onFun Disjoint
    (Sum.elim (fun k => (c k).target) fun k => (c' k).target))
  /-- The slices in the middle of the necks are the rest of the orbifold. -/
  compl_eq : (left.target ∪ right.target)ᶜ =
    (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y)
  incoming_inl (i : ι₁) (p : ℝ × (datum (N₁ i)).Slice) : p.1 < 0 →
    X.incoming (.inl i) p = left (L.incoming (.inl i) p)
  incoming_inr (i : ι₂) (p : ℝ × (datum (N₂ i)).Slice) : p.1 < 0 →
    X.incoming (.inr i) p = right (R.incoming (.inl i) p)
  outgoing_inl (k : κ₁) (p : ℝ × (datum (N₁' k)).Slice) : 0 < p.1 →
    X.outgoing (.inl k) p = left (L.outgoing (.inl k) p)
  outgoing_inr (k : κ₂) (p : ℝ × (datum (N₂' k)).Slice) : 0 < p.1 →
    X.outgoing (.inr k) p = right (R.outgoing (.inl k) p)

end

/-- The bordism is the cylinder over `N`. -/
def IsCylinder {N : 𝒮} (X : Bordism (fun _ : Unit => N) fun _ : Unit => N) : Prop :=
  ∃ j : OpenPartialHomeomorph (ℝ × (datum N).Slice) X.Space, j.source = univ ∧ j.target = univ ∧
    (datum N).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle j ∧
      (∀ p, p.1 < 0 → X.incoming () p = j p) ∧ ∀ p, 0 < p.1 → X.outgoing () p = j p

end Bordism

end FurtherProofs.Orbifold

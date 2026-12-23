/-
Four-manifolds with bundles between closed three-manifolds with data of instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Bordisms

A bordism between families of closed three-manifolds with data of instanton homology is a
four-manifold with a bundle, which looks far out like half cylinders over them.  Its metric and its
connection are arbitrary.  As the fibres of bundles over `T` are constant, the bundles of the ends
are compared by their smooth sections.

A bordism may be cut along closed three-manifolds into two others.  Some of them may be ends at
which the first part comes in and the second goes out.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.AgreesAlong F' F j`: bundles with the same sections.
* `FurtherProofs.InstantonKnot.FloerSlice`: closed three-manifolds with data of their homology.
* `FurtherProofs.InstantonKnot.Bordism N N'`: bordisms.
* `FurtherProofs.InstantonKnot.Bordism.reindex`: the ends numbered in another way.
* `FurtherProofs.InstantonKnot.Bordism.IsIsomorphism X X' j U`: isomorphisms.
* `FurtherProofs.InstantonKnot.Bordism.IsComposite X L R`: bordisms which are cut in two.
* `FurtherProofs.InstantonKnot.Bordism.IsCylinder X`: cylinders.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

section Agrees

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partial diffeomorphism `j` keeps the orientation and the smooth sections of the bundles.
Nothing is said about metrics and connections. -/
structure MetricBundle.AgreesAlong (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph M' M) : Prop where
  isPositive : T'.IsPositive T j
  isCovered : F'.IsCovered F j fun _ => .refl ℝ V

end Agrees

/-- A closed three-manifold with a curve and with data of its instanton homology.  It has a frame,
as all closed oriented three-manifolds do by Stiefel's theorem. -/
structure FloerSlice where
  /-- The manifold and the curve. -/
  marked : Marked
  /-- The metric and the perturbation. -/
  data : FloerData marked.orientation marked.curve
  /-- The orientations of the generators. -/
  orientation : OrientationData data
  /-- The degrees of the generators modulo two. -/
  parity : data.CriticalClass → ZMod 2
  isParity : orientation.IsParity parity
  /-- A connection on the bundle. -/
  reference : MarkedConnection data.atlas univ marked.curve
  nonempty_orientedFrame : Nonempty (InstantonFloer.Closed.OrientedFrame marked.orientation)

namespace FloerSlice

variable (N : FloerSlice)

/-- The underlying manifold. -/
abbrev Space : Type := N.marked.Y

/-- The instanton homology. -/
abbrev homology : Type := N.orientation.homology

/-- The part of the homology of one parity. -/
def part (p : ZMod 2) : Submodule ℂ N.homology := N.orientation.degreePart N.parity p

/-- The orthonormal frames. -/
def frame : MetricFrame (𝓡 3) N.Space 3 :=
  (Official.frameCover N.data.metric N.data.isOriented fun i =>
    (N.data.isPositive i).1).toMetricFrame

/-- The bundle of quaternion algebras. -/
def bundle : QuaternionBundle N.frame :=
  Official.quaternionBundle _ _ _ N.reference.isConnection

end FloerSlice

/-- A bordism from the family `N` to the family `N'`. -/
structure Bordism {ι κ : Type} (N : ι → FloerSlice) (N' : κ → FloerSlice) where
  /-- The four-manifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [chartedSpace : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Space]
  [isManifold : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Space]
  [t2Space : T2Space Space]
  /-- A metric and an orientation. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Space 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  /-- The ends at negative times. -/
  incoming (i : ι) : OpenPartialHomeomorph (ℝ × (N i).Space) Space
  /-- The ends at positive times. -/
  outgoing (k : κ) : OpenPartialHomeomorph (ℝ × (N' k).Space) Space
  source_incoming (i : ι) : (incoming i).source = {p | p.1 < 0}
  source_outgoing (k : κ) : (outgoing k).source = {p | 0 < p.1}
  agreesAlong_incoming (i : ι) :
    (N i).bundle.cylinder.AgreesAlong bundle.toMetricBundle (incoming i)
  agreesAlong_outgoing (k : κ) :
    (N' k).bundle.cylinder.AgreesAlong bundle.toMetricBundle (outgoing k)
  /-- The ends have no limits in the manifold. -/
  isClosed_incoming (i : ι) : IsClosed (incoming i '' {p | p.1 ≤ -1})
  isClosed_outgoing (k : κ) : IsClosed (outgoing k '' {p | 1 ≤ p.1})
  disjoint : Pairwise (onFun Disjoint
    (Sum.elim (fun i => (incoming i).target) fun k => (outgoing k).target))
  isCompact (r : ℝ) : 0 ≤ r → IsCompact ((⋃ i, incoming i '' {p | p.1 < -r}) ∪
    ⋃ k, outgoing k '' {p | r < p.1})ᶜ
  /-- Each component has an end. -/
  exists_mem_target (x : Space) : ∃ y ∈ connectedComponent x,
    (∃ i, y ∈ (incoming i).target) ∨ ∃ k, y ∈ (outgoing k).target

namespace Bordism

section

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

instance (X : Bordism N N') : TopologicalSpace X.Space := X.topologicalSpace

instance (X : Bordism N N') : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) X.Space :=
  X.chartedSpace

instance (X : Bordism N N') : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ X.Space := X.isManifold

instance (X : Bordism N N') : T2Space X.Space := X.t2Space

/-- The same bordism with its ends numbered in another way. -/
def reindex {ι' κ' : Type} (X : Bordism N N') (e : ι' ≃ ι) (e' : κ' ≃ κ) :
    Bordism (fun i => N (e i)) fun k => N' (e' k) where
  Space := X.Space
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
  exists_mem_target x := by
    obtain ⟨y, hy, h⟩ := X.exists_mem_target x
    refine ⟨y, hy, h.imp (fun ⟨i, hi⟩ => ⟨e.symm i, ?_⟩) fun ⟨k, hk⟩ => ⟨e'.symm k, ?_⟩⟩
    · rwa [e.apply_symm_apply]
    · rwa [e'.apply_symm_apply]

/-- The diffeomorphism `j` and the isomorphism `U` of the bundles are an isomorphism of bordisms:
they are the identity far out on the ends. -/
structure IsIsomorphism (X X' : Bordism N N') (j : OpenPartialHomeomorph X.Space X'.Space)
    (U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : X.frame.IsPositive X'.frame j
  map_mul (x : X.Space) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCovered : X.bundle.IsCovered X'.bundle.toMetricBundle j U
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (N i).Space, p.1 < -r →
    j (X.incoming i p) = X'.incoming i p ∧ U (X.incoming i p) = .refl ℝ ℍ[ℝ]
  exists_outgoing (k : κ) : ∃ r, ∀ p : ℝ × (N' k).Space, r < p.1 →
    j (X.outgoing k p) = X'.outgoing k p ∧ U (X.outgoing k p) = .refl ℝ ℍ[ℝ]

end

section

variable {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice}

/-- The closed three-manifold `K` is a slice in the middle of the neck `c` of `X`, at which the
outgoing end `e` of `L` meets the incoming end `e'` of `R`. -/
structure IsNeck {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} (X : Bordism N N')
    {K : FloerSlice} {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    (left : OpenPartialHomeomorph L X.Space) (right : OpenPartialHomeomorph R X.Space)
    (e : OpenPartialHomeomorph (ℝ × K.Space) L) (e' : OpenPartialHomeomorph (ℝ × K.Space) R)
    (c : OpenPartialHomeomorph (ℝ × K.Space) X.Space) : Prop where
  source_eq : c.source = Ioo (-1) 1 ×ˢ univ
  agreesAlong : K.bundle.cylinder.AgreesAlong X.bundle.toMetricBundle c
  apply_neg (t : ℝ) (y : K.Space) : 0 < t → t < 1 → c (-t, y) = left (e (1 / t - 1, y))
  apply_pos (t : ℝ) (y : K.Space) : 0 < t → t < 1 → c (t, y) = right (e' (1 - 1 / t, y))

variable {η η' : Type} {K : η → FloerSlice} {K' : η' → FloerSlice}

/-- The bordism `X` is cut into `L` and `R` along the closed three-manifolds `K`, which are outgoing
ends of `L` and incoming ends of `R`, and `K'`, for which it is the other way round. -/
structure IsComposite (X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂'))
    (L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)) (R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K'))
    (left : OpenPartialHomeomorph L.Space X.Space) (right : OpenPartialHomeomorph R.Space X.Space)
    (c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Space) X.Space)
    (c' : ∀ k, OpenPartialHomeomorph (ℝ × (K' k).Space) X.Space) : Prop where
  source_left : left.source = univ
  source_right : right.source = univ
  agreesAlong_left : L.bundle.AgreesAlong X.bundle.toMetricBundle left
  agreesAlong_right : R.bundle.AgreesAlong X.bundle.toMetricBundle right
  disjoint : Disjoint left.target right.target
  isNeck (k : η) : X.IsNeck left right (L.outgoing (.inr k)) (R.incoming (.inr k)) (c k)
  isNeck' (k : η') : X.IsNeck right left (R.outgoing (.inr k)) (L.incoming (.inr k)) (c' k)
  disjoint_neck : Pairwise (onFun Disjoint
    (Sum.elim (fun k => (c k).target) fun k => (c' k).target))
  /-- The slices in the middle of the necks are the rest of the manifold. -/
  compl_eq : (left.target ∪ right.target)ᶜ =
    (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y)
  incoming_inl (i : ι₁) (p : ℝ × (N₁ i).Space) : p.1 < 0 →
    X.incoming (.inl i) p = left (L.incoming (.inl i) p)
  incoming_inr (i : ι₂) (p : ℝ × (N₂ i).Space) : p.1 < 0 →
    X.incoming (.inr i) p = right (R.incoming (.inl i) p)
  outgoing_inl (k : κ₁) (p : ℝ × (N₁' k).Space) : 0 < p.1 →
    X.outgoing (.inl k) p = left (L.outgoing (.inl k) p)
  outgoing_inr (k : κ₂) (p : ℝ × (N₂' k).Space) : 0 < p.1 →
    X.outgoing (.inr k) p = right (R.outgoing (.inl k) p)

end

/-- The bordism is the cylinder over `N`. -/
def IsCylinder {N : FloerSlice} (X : Bordism (fun _ : Unit => N) fun _ : Unit => N) : Prop :=
  ∃ j : OpenPartialHomeomorph (ℝ × N.Space) X.Space, j.source = univ ∧ j.target = univ ∧
    N.bundle.cylinder.AgreesAlong X.bundle.toMetricBundle j ∧
      (∀ p, p.1 < 0 → X.incoming () p = j p) ∧ ∀ p, 0 < p.1 → X.outgoing () p = j p

end Bordism

end FurtherProofs.InstantonKnot

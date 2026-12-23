/-
Four-manifolds with cylindrical ends between framed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Bordisms between framed three-manifolds

A frame of a three-manifold stands for a Riemannian metric and an orientation.  A bordism between
families of closed connected framed three-manifolds is a Riemannian four-manifold whose ends are
half cylinders over them.

A bordism may consist of two others: ends of the first one and ends of the second one overlap in
necks of finite length.  In this way two bordisms are composed, and two ends of one bordism with the
same slice are joined by a bordism from this slice to itself.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice`: closed connected framed three-manifolds.
* `FurtherProofs.MonopoleKnot.FramedSlice.EndOf`: ends with a given slice.
* `FurtherProofs.MonopoleKnot.Bordism Y Y'`: bordisms from the family `Y` to the family `Y'`.
* `FurtherProofs.MonopoleKnot.Bordism.IsOverlap`: manifolds which consist of two others.
* `FurtherProofs.MonopoleKnot.Bordism.IsComposite X L R j j'`: composites.
* `FurtherProofs.MonopoleKnot.Bordism.IsClosure X L R j j'`: two ends are joined.
* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder X c`: products with the line.
* `FurtherProofs.MonopoleKnot.Bordism.IsDiffeomorphism X X' j`: diffeomorphisms which are
  the identity far out on the ends.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- A closed connected three-manifold with a frame, which stands for a metric and an orientation. -/
structure FramedSlice where
  /-- The manifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Slice]
  [isManifold : IsManifold (𝓡 3) ∞ Slice]
  [compactSpace : CompactSpace Slice]
  [t2Space : T2Space Slice]
  [connectedSpace : ConnectedSpace Slice]
  /-- The frame. -/
  frame : Fin 3 → (y : Slice) → TangentSpace (𝓡 3) y
  isLocalFrameOn : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ

namespace FramedSlice

variable (Y : FramedSlice)

instance : TopologicalSpace Y.Slice := Y.topologicalSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y.Slice := Y.chartedSpace

instance : IsManifold (𝓡 3) ∞ Y.Slice := Y.isManifold

instance : CompactSpace Y.Slice := Y.compactSpace

instance : T2Space Y.Slice := Y.t2Space

instance : ConnectedSpace Y.Slice := Y.connectedSpace

/-- The metric. -/
def metric : MetricFrame (𝓡 3) Y.Slice 3 := .ofFrame Y.isLocalFrameOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An end with the slice `Y`, whose times have the sign `ε`. -/
structure EndOf (T : MetricFrame I M 4) (ε : ℝ) where
  /-- The identification of one half of the cylinder with the end. -/
  map : OpenPartialHomeomorph (ℝ × Y.Slice) M
  mem_source_map (p : ℝ × Y.Slice) : p ∈ map.source ↔ 0 < ε * p.1
  isIdentification : Y.metric.cylinder.IsIdentification T map

/-- An end with its slice. -/
@[simps]
def EndOf.toEnd {Y : FramedSlice} {T : MetricFrame I M 4} {ε : ℝ} (e : Y.EndOf T ε)
    (hε : ε * ε = 1) : T.End (𝓡 3) where
  Slice := Y.Slice
  frame := Y.metric
  sign := ε
  sign_mul_self := hε
  map := e.map
  mem_source_map := e.mem_source_map
  isIdentification := e.isIdentification

end FramedSlice

variable {l m n : ℕ}

/-- A bordism from the slices `Y i` to the slices `Y' i`. -/
structure Bordism (Y : Fin m → FramedSlice) (Y' : Fin n → FramedSlice) where
  /-- The four-manifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [chartedSpace : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Space]
  [isManifold : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Space]
  [t2Space : T2Space Space]
  /-- The metric and the orientation. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Space 4
  /-- The incoming ends. -/
  incoming (i : Fin m) : (Y i).EndOf frame (-1)
  /-- The outgoing ends. -/
  outgoing (i : Fin n) : (Y' i).EndOf frame 1
  /-- The time on the ends, up to the sign, extended to the manifold. -/
  time : Space → ℝ
  isEndSystem : IsEndSystem time fun k : Fin m ⊕ Fin n => k.elim
    (fun i => (incoming i).toEnd (by norm_num)) fun i => (outgoing i).toEnd (by norm_num)
  /-- Each component has an end. -/
  exists_pos (x : Space) : ∃ y ∈ connectedComponent x, 0 < time y

namespace Bordism

section

variable {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} (X : Bordism Y Y')

instance : TopologicalSpace X.Space := X.topologicalSpace

instance : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) X.Space := X.chartedSpace

instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ X.Space := X.isManifold

instance : T2Space X.Space := X.t2Space

/-- The incoming ends with their slices. -/
def incomingEnd (i : Fin m) : X.frame.End (𝓡 3) := (X.incoming i).toEnd (by norm_num)

/-- The outgoing ends with their slices. -/
def outgoingEnd (i : Fin n) : X.frame.End (𝓡 3) := (X.outgoing i).toEnd (by norm_num)

end

/-- The places `b t` on a neck at the times of one of length `ℓ`.  Near the ends of the neck they
are those on the halves. -/
structure IsNeckPlace (ℓ : ℝ) (b : ℝ → ℝ) : Prop where
  contDiffAt (t : ℝ) : t ∈ Ioo 0 ℓ → ContDiffAt ℝ ∞ b t
  deriv_pos (t : ℝ) : t ∈ Ioo 0 ℓ → 0 < deriv b t
  eq_left (t : ℝ) : t ∈ Ioc 0 2 → b t = -(1 / (1 + t))
  eq_right (t : ℝ) : t ∈ Ioc 0 2 → b (ℓ - t) = 1 / (1 + t)

/-- The manifold with the metric `T` consists of parts of `L` and `R`: the ends `Φ k` of `L` and
`Φ' k` of `R` overlap in necks. -/
structure IsOverlap {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
    {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {κ : Type*} (Φ : κ → T₁.End (𝓡 3))
    (Φ' : κ → T₂.End (𝓡 3)) (g : ∀ k, (Φ k).Slice ≃ₜ (Φ' k).Slice)
    (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (j : OpenPartialHomeomorph L M)
    (j' : OpenPartialHomeomorph R M) : Prop where
  exists_longNeck : ∃ a a' c s s' r b, IsJoined (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ Φ' g a a' c ∧
    IsEndTime Φ s ∧ IsEndTime Φ' s' ∧ IsStretched Φ Φ' g a a' c r j j' b ∧
      IsNeckPlace (2 * r + 6) b ∧ ∃ X : LongNeck T₁ s T₂ s' T r, X.left = j ∧ X.right = j'

/-- The bordism `X` is the composite of `L` and `R`. -/
structure IsComposite {Y : Fin l → FramedSlice} {Y' : Fin m → FramedSlice}
    {Y'' : Fin n → FramedSlice} (X : Bordism Y Y'') (L : Bordism Y Y') (R : Bordism Y' Y'')
    (j : OpenPartialHomeomorph L.Space X.Space) (j' : OpenPartialHomeomorph R.Space X.Space) :
    Prop extends IsOverlap L.outgoingEnd R.incomingEnd (fun k => .refl (Y' k).Slice) X.frame j j'
    where
  incoming (i : Fin l) (p : ℝ × (Y i).Slice) : p.1 < 0 →
    (X.incoming i).map p = j ((L.incoming i).map p)
  outgoing (i : Fin n) (p : ℝ × (Y'' i).Slice) : 0 < p.1 →
    (X.outgoing i).map p = j' ((R.outgoing i).map p)

/-- In the bordism `X` the first outgoing end of `L` is joined to its first incoming end by `R`. -/
structure IsClosure {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {K : FramedSlice}
    (X : Bordism Y Y') (L : Bordism (Fin.cons K Y) (Fin.cons K Y'))
    (R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K)
    (j : OpenPartialHomeomorph L.Space X.Space) (j' : OpenPartialHomeomorph R.Space X.Space) :
    Prop extends IsOverlap (κ := Bool)
      (fun b => bif b then L.outgoingEnd 0 else L.incomingEnd 0)
      (fun b => bif b then R.incomingEnd 0 else R.outgoingEnd 0)
      (Bool.rec (.refl K.Slice) (.refl K.Slice)) X.frame j j' where
  incoming (i : Fin m) (p : ℝ × (Y i).Slice) : p.1 < 0 →
    (X.incoming i).map p = j ((L.incoming i.succ).map p)
  outgoing (i : Fin n) (p : ℝ × (Y' i).Slice) : 0 < p.1 →
    (X.outgoing i).map p = j ((L.outgoing i.succ).map p)

/-- The components of `X` are the cylinders `c i` over the slices `Y i`. -/
structure IsCylinder {Y : Fin m → FramedSlice} (X : Bordism Y Y)
    (c : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) X.Space) : Prop where
  source_eq (i : Fin m) : (c i).source = univ
  isIdentification (i : Fin m) : (Y i).metric.cylinder.IsIdentification X.frame (c i)
  disjoint : Pairwise (onFun Disjoint fun i => (c i).target)
  iUnion_target : ⋃ i, (c i).target = univ
  exists_shift : ∃ r, ∀ i p, (p.1 < 0 → (X.incoming i).map p = c i (p.1 - r, p.2)) ∧
    (0 < p.1 → (X.outgoing i).map p = c i (p.1 + r, p.2))

/-- The diffeomorphism `j` keeps the orientation and is the identity far out on the ends. -/
structure IsDiffeomorphism {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
    (X X' : Bordism Y Y') (j : OpenPartialHomeomorph X.Space X'.Space) : Prop
    extends X.frame.IsPositive X'.frame j where
  source_eq : j.source = univ
  target_eq : j.target = univ
  exists_incoming (i : Fin m) : ∃ r, 0 ≤ r ∧ ∀ p : ℝ × (Y i).Slice, p.1 < -r →
    j ((X.incoming i).map p) = (X'.incoming i).map p
  exists_outgoing (i : Fin n) : ∃ r, 0 ≤ r ∧ ∀ p : ℝ × (Y' i).Slice, r < p.1 →
    j ((X.outgoing i).map p) = (X'.outgoing i).map p

end Bordism

end FurtherProofs.MonopoleKnot

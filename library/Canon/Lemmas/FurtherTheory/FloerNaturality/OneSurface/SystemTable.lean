/-
Several systems of circles on one Heegaard surface with one set of analytic data.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Diagram
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TripleDiagram.ThirdFamily

/-!
# Tables of systems

Finitely many systems of attaching circles lie in general position on one Heegaard surface of a
based three-manifold, some of them bounding in the lower and the others in the upper handlebody.
They form a multi-diagram.  With data for its polygons every pair of a lower and an upper system is
a diagram with analytic data, and has data for its triangles with every further system.

## Main definitions

* `OneSurface.SystemTable`: the systems, with a complex structure that is generic for the pairs.
* `OneSurface.SystemTable.multiDiagram`: their multi-diagram.
* `OneSurface.SystemTable.record`, `OneSurface.SystemTable.vertex`: the diagrams of the pairs.
* `OneSurface.SystemTable.triangleData`: the data for triangles.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality.OneSurface

/-- Finitely many systems of circles in general position on one Heegaard surface, with a complex
structure for which no sphere passes through a generator of a lower and an upper one. -/
structure SystemTable (X : BasedThreeManifold) (N : ℕ) where
  /-- There are at least two systems. -/
  two_le : 2 ≤ N
  /-- The genus of the surface. -/
  genus : ℕ
  /-- There are circles. -/
  circles_pos : 0 < genus + 1 - 1
  /-- The handlebody of the lower systems. -/
  lowerBody : Set X.carrier
  /-- The handlebody of the upper systems. -/
  upperBody : Set X.carrier
  /-- The surface. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  [nonemptySurface : Nonempty Surface]
  /-- The surface is closed of genus `genus`. -/
  isOfType : _root_.Surface.IsOfType Surface genus 0 0
  /-- The inclusion of the surface in the manifold. -/
  inclusion : Surface → X.carrier
  /-- The systems. -/
  curve : Fin N → Fin (genus + 1 - 1) → Circle → Surface
  /-- The lower systems. -/
  IsLower : Fin N → Prop
  /-- The basepoint. -/
  basepoint : Surface
  /-- It is the basepoint of the manifold. -/
  inclusion_basepoint : inclusion basepoint = X.basepoint
  /-- The circles are smoothly embedded. -/
  curve_isSmoothEmbedding : ∀ i m, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curve i m)
  /-- Distinct circles of one system are disjoint. -/
  curve_disjoint : ∀ i, Pairwise fun m m' => Disjoint (range (curve i m)) (range (curve i m'))
  /-- Circles of different systems are transverse. -/
  transverse : ∀ i j, i ≠ j → ∀ m m' s t, curve i m s = curve j m' t →
    ((starRingEnd ℂ) (velocity (curve i m) s) * velocity (curve j m') t).im ≠ 0
  /-- No point lies on circles of three systems. -/
  no_triple_point : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
    range (curve i m) ∩ range (curve j m') ∩ range (curve l m'') = ∅
  /-- The basepoint lies off all the circles. -/
  basepoint_notMem : ∀ i, basepoint ∉ ⋃ c, range (curve i c)
  /-- The surface without one system is connected. -/
  component : ∀ i, ∀ p ∉ ⋃ c, range (curve i c),
    basepoint ∈ connectedComponentIn (⋃ c, range (curve i c))ᶜ p
  /-- A lower and an upper system form a diagram. -/
  isDiagram : ∀ i j, IsLower i → ¬IsLower j →
    IsComplexHeegaardDiagram X.orientation genus 1 lowerBody upperBody
      (fun m => inclusion ∘ curve i m) (fun m => inclusion ∘ curve j m)
      (fun _ => inclusion basepoint) inclusion
  /-- No holomorphic sphere passes through a generator of a lower and an upper system. -/
  sphere_eq_const : ∀ i j, IsLower i → ¬IsLower j →
    ∀ u v : ℂ → SymmetricProductSpace Surface (genus + 1 - 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (genus + 1 - 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (genus + 1 - 1) → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ curve i) ∩ torus (range ∘ curve j) → ∀ z, u z = u 0

namespace SystemTable

variable {X : BasedThreeManifold} {N : ℕ} (T : SystemTable X N)

instance : TopologicalSpace T.Surface := T.topology

instance : ChartedSpace ℂ T.Surface := T.chartedSpace

instance : RiemannSurface T.Surface := T.riemannSurface

instance : Nonempty T.Surface := T.nonemptySurface

/-- The multi-diagram of the systems. -/
abbrev multiDiagram : MultiDiagram N where
  two_le := T.two_le
  genus := T.genus
  k := 1
  d := T.genus + 1 - 1
  d_add_one := by omega
  d_pos := T.circles_pos
  Surface := T.Surface
  isOfType := T.isOfType
  curve := T.curve
  w _ := T.basepoint
  curve_isSmoothEmbedding := T.curve_isSmoothEmbedding
  curve_disjoint := T.curve_disjoint
  transverse := T.transverse
  no_triple_point := T.no_triple_point
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ := T.basepoint_notMem
  component i p hp := ⟨0, T.component i p hp, fun _ _ => Subsingleton.elim _ _⟩

variable {T} (Δ : MultiAnalyticData T.multiDiagram) {i i' j l : Fin N}

/-- A lower and an upper system are different. -/
theorem ne_of_isLower (hi : T.IsLower i) (hj : ¬T.IsLower j) : i ≠ j := fun h => hj (h ▸ hi)

/-- The diagram with analytic data of a lower and an upper system. -/
abbrev record (hi : T.IsLower i) (hj : ¬T.IsLower j) : AnalyticDiagram X.orientation where
  genus := T.genus
  lowerBody := T.lowerBody
  upperBody := T.upperBody
  Surface := T.Surface
  inclusion := T.inclusion
  lower := T.curve i
  upper := T.curve j
  basepoint := T.basepoint
  isDiagram := T.isDiagram i j hi hj
  sphere_eq_const := T.sphere_eq_const i j hi hj
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ h => h i j
  meetsEveryRegion := (Δ.pairData i j (ne_of_isLower hi hj)).meetsEveryRegion
  basepoint_mem_marked := Δ.w_mem 0
  disjoint_closure := (Δ.pairData i j (ne_of_isLower hi hj)).disjoint_closure

variable {f : Flavour} {s : X.SpinClass}

/-- The vertex of an admissible pair and a generic path. -/
abbrev vertex (hi : T.IsLower i) (hj : ¬T.IsLower j) (hadm : (record Δ hi hj).IsAdmissibleFor f s)
    {J : (record Δ hi hj).StructurePath} (hJ : J ∈ GenericPaths (record Δ hi hj)) :
    FloerVertex X f s where
  diagram := record Δ hi hj
  path := J
  inclusion_basepoint := T.inclusion_basepoint
  isAdmissible := hadm
  mem_generic := hJ

/-- Every region of a closed set of circles contains a marked point. -/
theorem exists_marked_of_subset {A : Set T.Surface} (hA : IsClosed A)
    (hsub : A ⊆ ⋃ i, ⋃ c, range (T.curve i c)) {p : T.Surface} (hp : p ∉ A) :
    ∃ q ∈ Δ.marked, q ∈ connectedComponentIn Aᶜ p := by
  have : LocallyConnectedSpace T.Surface := ChartedSpace.locallyConnectedSpace ℂ T.Surface
  obtain ⟨q, hqA, hqC⟩ := T.multiDiagram.dense_compl_curves.inter_open_nonempty _
    hA.isOpen_compl.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hqC
  refine ⟨m, hm, ?_⟩
  rw [connectedComponentIn_eq hqA]
  exact connectedComponentIn_mono q (compl_subset_compl.2 hsub) hmq

/-- The data for triangles with a third system. -/
abbrev triangleData (hi : T.IsLower i) (hj : ¬T.IsLower j) (hil : i ≠ l) (hjl : j ≠ l) :
    TripleData (record Δ hi hj) where
  third := T.curve l
  isTripleDiagram := isTripleDiagram_of_third (D := record Δ hi hj) (T.curve_isSmoothEmbedding l)
    (T.curve_disjoint l) (T.component l)
  transverse_lower := T.transverse i l hil
  transverse_upper := T.transverse j l hjl
  no_triple_point := T.no_triple_point i j l (ne_of_isLower hi hj) hjl hil
  marked := Δ.marked
  basepoint_mem := Δ.w_mem 0
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ h => ⟨h i j, h j l, h l i⟩
  meetsEveryRegion _ hp := by
    have hcl : ∀ i c, IsClosed (range (T.curve i c)) := fun i c =>
      (isCompact_range (T.curve_isSmoothEmbedding i c).isEmbedding.continuous).isClosed
    exact exists_marked_of_subset Δ (isClosed_iUnion_of_finite fun c =>
      ((hcl i c).union (hcl j c)).union (hcl l c)) (iUnion_subset fun c => union_subset
        (union_subset (fun x hx => mem_iUnion₂.2 ⟨i, c, hx⟩) fun x hx => mem_iUnion₂.2 ⟨j, c, hx⟩)
        fun x hx => mem_iUnion₂.2 ⟨l, c, hx⟩) hp
  disjoint_closure := disjoint_union_right.2 ⟨disjoint_union_right.2
    ⟨Δ.disjoint_closure i, Δ.disjoint_closure j⟩, Δ.disjoint_closure l⟩

variable (T) in
/-- The circles of a system in the manifold. -/
abbrev circles (i : Fin N) : Fin (T.genus + 1 - 1) → Circle → X.carrier :=
  fun m => T.inclusion ∘ T.curve i m

variable (T) in
/-- The pairings of the class `s` with the periodic domains of a lower and an upper system. -/
abbrev pairing (s : X.SpinClass) (i j : Fin N) : (X.carrier → ℤ) → ℤ → Prop := fun P k =>
  HasChernPairing X.orientation T.lowerBody T.upperBody (T.circles i) (T.circles j) P s k

end SystemTable

end FurtherTheory.FloerNaturality.OneSurface

end

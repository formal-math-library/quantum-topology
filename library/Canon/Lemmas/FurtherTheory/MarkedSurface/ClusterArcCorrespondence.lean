/-
The correspondence of cluster variables and tagged arcs of a bordered surface.
-/
import Canon.Lemmas.Supplements.MarkedSurface.TaggedFlip
import Canon.MarkedSurface.SnakeGraph.ClusterArc

/-!
# The correspondence on a bordered surface

Let `(S, M)` be a bordered surface with marked points, `T` an ideal triangulation, possibly with
self-folded triangles, and `S₀` a seed with the signed adjacency matrix of `T`. Then exactly one map
is a correspondence of the cluster variables with the tagged arcs, the one that starts at the tagged
versions of `T` and follows mutations by flips.

## Main results

* `MarkedSurface.IsClusterArcCorrespondence.injective`, `flip`: different variables have different
  labels, and a mutation flips one of them.
* `MarkedSurface.IsClusterArcCorrespondence.eq_taggedVar`: the variable of a tagged arc in a
  development over the cusps.
* `FurtherTheory.MarkedSurface.exists_correspondence`: the correspondence, its uniqueness, the
  graphs and the matrices.
-/

open Set Function Cluster ClusterAlgebra MarkedSurface
open scoped Manifold ContDiff

namespace MarkedSurface.IsClusterArcCorrespondence

open FurtherTheory.MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {M : Finset S} {ι : Type*} [Fintype ι] [DecidableEq ι] {P F : Type*} [CoefficientSemifield P]
  [Field F] [Algebra (MonoidAlgebra ℤ P) F] {S₀ : SemifieldSeed P F ι}
  {T : ι → Arc (𝓡∂ 2) M} {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}

/-- Different cluster variables have different tagged arcs. -/
theorem injective (h : IsClusterArcCorrespondence T S₀ φ) : Injective φ :=
  injOn_univ.1 h.bijOn.injOn

/-- The labels of the variables of a seed are a tagged triangulation. -/
theorem isTaggedTriangulation (h : IsClusterArcCorrespondence T S₀ φ) {U : SemifieldSeed P F ι}
    (hU : S₀.Reachable U) :
    IsTaggedTriangulation (range fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩) := by
  obtain ⟨ψ, hψ⟩ := h.exists_exchangeGraph_iso
  rw [← image_cluster hU]
  exact hψ (SemifieldSeed.SeedClass.mk S₀ U hU) ▸ (ψ _).1.2

/-- A mutation flips one tagged arc: the label of the new variable is new, and with the labels of
the variables that stay it makes up a tagged triangulation. -/
theorem flip (h : IsClusterArcCorrespondence T S₀ φ) {U : SemifieldSeed P F ι}
    (hU : S₀.Reachable U) (k : ι) :
    let γ := φ ⟨U.x k, mem_biUnion hU ⟨k, rfl⟩⟩
    let γ' := φ ⟨(U.mutate k).x k, mem_biUnion (hU.tail ⟨k, rfl⟩) ⟨k, rfl⟩⟩
    let Δ := φ '' {z | z.1 ∈ range U.x}
    γ' ∉ Δ ∧ IsTaggedTriangulation (insert γ' (Δ \ {γ})) := by
  intro γ γ' Δ
  have hU' : S₀.Reachable (U.mutate k) := hU.tail ⟨k, rfl⟩
  have hl : Injective fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ := fun i j e =>
    U.algebraicIndependent.injective (congrArg Subtype.val (h.injective e))
  constructor
  · rintro ⟨z, hz, e⟩
    have := (U.mutate k).x_notMem_range_mutate k
    rw [U.mutate_mutate] at this
    obtain rfl := h.injective e
    exact this hz
  · have := h.isTaggedTriangulation hU'
    rwa [label_mutate hU, FlipSystem.range_update hl, ← image_cluster hU] at this

variable {G C E κ : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [FareySet.IsFareyAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E} [DecidableEq κ]
  (L : FareySet.IdealTriangulation G p cusp κ)

/-- **The variable of a tagged arc** is that of its tagged orbit, in any development over the cusps
in which `S₀` is the seed of the triangulation `T`. -/
theorem eq_taggedVar (h : IsClusterArcCorrespondence T S₀ φ) {hι : L.HasEnoughEdges}
    {D K κ₀ : Type*} [Field K] [Finite D] {H : Farey.Chart D K} {label : Sym2 C → Option κ₀}
    {π : C × C × C → D} {Mod : Farey.CuspModel H G label π} {Ev : H.Evaluation P F}
    (hR : Mod.ExchangeRules Ev) (hco : Ev.coeff = SemifieldSeed.coeff)
    (hseed : Mod.IsTaggedSeed Ev (fun i => (L.arcSystem hι).tag (arcOrbit L (T i))) S₀)
    (z : {z : F // z ∈ S₀.clusterVariables}) :
    z.1 = Mod.taggedVar Ev (taggedOrbit L hι (φ z)) := by
  suffices key : ∀ U (hU : S₀.Reachable U), Mod.IsTaggedSeed Ev
      (taggedOrbit L hι ∘ fun i => φ ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩) U by
    obtain ⟨U, hU, i, hi⟩ := mem_iUnion₂.1 z.2
    obtain rfl : z = ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
    exact congrFun (key U hU).cluster_eq i
  intro U hU
  induction hU with
  | refl =>
    convert hseed using 2 with i
    exact (taggedOrbit_eq_tag_iff L hι _ _).2 (h.isTaggedVersion i _ rfl)
  | @tail U U' hU hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    have hb := taggedOrbit_bijective L hι
    have htri := h.isTaggedTriangulation (hU.tail ⟨k, rfl⟩)
    rw [label_mutate hU, ← isTaggedTriangulation_taggedOrbit_iff L hι, ← range_comp,
      comp_update] at htri
    have := ih.mutate hR hco (hb.1.ne fun e => (h.flip hU k).1 ⟨_, ⟨k, rfl⟩, e.symm⟩) htri
    rwa [← comp_update, ← label_mutate hU] at this

end MarkedSurface.IsClusterArcCorrespondence

namespace FurtherTheory.MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **The correspondence on a bordered surface.** Let `(S, M)` be a bordered surface with marked
points and `S₀` a seed with the signed adjacency matrix of the ideal triangulation `T`. There is one
correspondence, and it is the one map that starts at the tagged versions of `T` and follows
mutations by flips. Every seed has the signed adjacency matrix of the tagged triangulation of its
labels, and a flip of such a triangulation at the label of a variable is the mutation at that
variable. -/
theorem exists_correspondence (hS : IsBordered o M) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
    {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    ∃ φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
      (∀ φ', IsClusterArcCorrespondence T S₀ φ' ↔ φ' = φ) ∧
      (∀ φ' : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M,
        ((∀ i z, z.1 = S₀.x i → IsTaggedVersion T i (φ' z)) ∧
          ∀ U, S₀.Reachable U → ∀ (k : Fin n) z z', z.1 = U.x k → z'.1 = (U.mutate k).x k →
            φ' z' ∉ φ' '' {w | w.1 ∈ range U.x} ∧ IsTaggedTriangulation
              (insert (φ' z') (φ' '' {w | w.1 ∈ range U.x} \ {φ' z}))) ↔ φ' = φ) ∧
      ∀ U, S₀.Reachable U → ∀ l, (∀ i z, z.1 = U.x i → l i = φ z) →
        IsTaggedTriangulation (range l) ∧ IsTaggedSignedAdjacencyMatrix o l U.B ∧
          ∀ k α z, z.1 = (U.mutate k).x k → α ≠ l k →
            IsTaggedTriangulation (range (update l k α)) → α = φ z := by
  obtain ⟨φ, hφ, hbij, ⟨ψ, hψ⟩, hmat⟩ := exists_naming hS hB
  refine ⟨φ, fun φ' => ⟨fun h => (hφ φ').1 ⟨h.isTaggedVersion, fun U hU k => h.flip hU k⟩, ?_⟩,
    fun φ' => ⟨fun h => (hφ φ').1 ⟨h.1, fun U hU k => h.2 U hU k _ _ rfl rfl⟩, fun h => ?_⟩, ?_⟩
  · rintro rfl
    exact ⟨⟨o, hS, hB.choose.isIdealTriangulation.2, hB⟩, ((hφ φ').2 rfl).1, hbij,
      mem_clusterComplex_iff hbij hψ, ⟨ψ, hψ⟩, fun U hU _ _ _ hz hz' =>
        Supplements.isTaggedTriangulation_exchange_iff hS hB.choose (injOn_univ.1 hbij.injOn)
          (fun U hU => (congrArg _ (image_cluster hU)).mpr (hmat U hU).1) hU hz hz'⟩
  · refine ⟨((hφ φ').2 h).1, ?_⟩
    rintro U hU k ⟨_, _⟩ ⟨_, _⟩ rfl rfl
    exact ((hφ φ').2 h).2 U hU k
  · intro U hU l hl
    obtain rfl : l = _ := funext fun i => hl i ⟨U.x i, mem_biUnion hU ⟨i, rfl⟩⟩ rfl
    refine ⟨(hmat U hU).1, (hmat U hU).2.1, ?_⟩
    rintro k α ⟨_, _⟩ rfl
    exact (hmat U hU).2.2 k α

/-- A seed with the signed adjacency matrix of an ideal triangulation has a correspondence. -/
theorem exists_isClusterArcCorrespondence (hS : IsBordered o M) {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
    {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    {S₀ : SemifieldSeed P F (Fin n)} (hB : IsSignedAdjacencyMatrix o T S₀.B) :
    ∃ φ, IsClusterArcCorrespondence T S₀ φ :=
  let ⟨φ, h, _⟩ := exists_correspondence hS hB
  ⟨φ, (h φ).2 rfl⟩

end FurtherTheory.MarkedSurface

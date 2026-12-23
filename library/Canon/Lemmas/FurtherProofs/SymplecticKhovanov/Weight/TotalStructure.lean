/-
The structures on the total space of the discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedPoles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ShiftedPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalComparison
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalSpace
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.VertexOrder

/-!
# Structures on the total space

The discs over the bigon live in the product of an extension of the manifold with planes.  The
structures there are suspensions of a family of structures of the manifold and the planes, sheared
over a box only.  The coordinate of each plane is holomorphic far out and on one disc, and near the
middle line of the bigon the structure is multiplication by `i`.

## Main definitions

* `SymplecticKhovanov.stillPlane ρ`: where the coordinate of a plane is holomorphic.
* `SymplecticKhovanov.IsTotalStructure hj ι s R ρ J O A`: the structure `A` over the family `J`.

## Main results

* `SymplecticKhovanov.IsTotalStructure.isComparison`: the comparison of the pair with itself.
-/

open Set HeegaardFloer EmbeddedKahler Function FloerAnalysis SeidelSmith Metric
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- The points of a plane at a distance larger than `ρ`, and a disc between the line `x + y = 0` and
the shifted cross. -/
def stillPlane (ρ : ℝ) : Set ℂ := ball (-((1 / 4 : ℝ) * (1 + Complex.I))) (1 / 8) ∪ {ζ | ρ < ‖ζ‖}

variable {d N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {s R ρ : ℝ} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}

/-- The structure `A` on the total space is a suspension of the family `J`, with shears over the
part `O` of a box.  The structures of the family are multiplication by `i` off a ball of the
manifold.  The coordinates of the planes are holomorphic far out and near one point between the
edges.  Near the middle line of the bigon the structure is multiplication by `i`. -/
structure IsTotalStructure (hj : IsChartExtension (Fin d → ℂ) j) (ι : M → E) (s R ρ : ℝ)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ)))
    (O : Set ((X × (Fin N → ℂ)) × PlanePair))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)) :
    Prop where
  isTamedFamily : IsTamedFamily (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) J
  coversPlanes : ∀ t, CoversPlanes (stillPlane ρ) (J t)
  isSuspension : IsSuspension (fun t => (isChartExtension_prodMap hj).extendPath (J t)) O A
  mem_planeBox : ∀ p ∈ O, p.1 ∈ Prod.map j id '' planeBox N ι R ρ
  notMem_restRegion : ∀ p ∈ O, p.2 ∉ restRegion
  isHolomorphicFunction : ∀ k, IsHolomorphicFunction (d := d + N + (1 + 1)) A
    {p | p.1.2 k ∈ stillPlane ρ} fun p => p.1.2 k
  eq_complexStructurePath : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (t, p.2) ∈ middleRegion →
    A t p = complexStructurePath (d := d + N + (1 + 1)) _ t p

namespace IsTotalStructure

variable {hj : IsChartExtension (Fin d → ℂ) j} (hA : IsTotalStructure hj ι s R ρ J O A)
  {hs : 0 < s} {hι : IsKahlerEmbedding (d := d) ι} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι η L₀ V deg)
include hA

/-- The coordinates of the planes are holomorphic on smaller parts. -/
theorem isHolomorphicFunction_of_subset {S : Set ℂ} (hS : IsOpen S) (h : S ⊆ stillPlane ρ)
    (k : Fin N) : IsHolomorphicFunction (d := d + N + (1 + 1)) A {p | p.1.2 k ∈ S}
      fun p => p.1.2 k where
  isOpen := hS.preimage ((continuous_apply k).comp (continuous_snd.comp continuous_fst))
  contMDiffOn := (hA.isHolomorphicFunction k).contMDiffOn.mono fun _ hp => h hp
  holomorphic t ht p hp := (hA.isHolomorphicFunction k).holomorphic t ht p (h hp)

include hP

/-- The members of the family are tamed. -/
theorem isTamedPath_family (t : ℝ) : IsTamedPath (L₀ ×ˢ antidiagonal N) V (J t) :=
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  (hA.isTamedFamily.isTamedStructure t).isTamedPath hκ
    (hP.isExactSubset_fst.inducedForm_eq_zero hκ hP.isStraightPair.flattened_fst)
    (hP.isExactSubset_snd.inducedForm_eq_zero hκ hP.isStraightPair.flattened_snd)

/-- The structure is tamed. -/
theorem isTamedPath : IsTamedPath (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (movingSet (fun _ => id) (Prod.map j id '' V)) A :=
  hA.isSuspension.isTamedPath_extendPath _ fun _ => hA.isTamedPath_family hP _

/-- **The bounds in the planes.** -/
theorem norm_plane_le (hρ : 5 ≤ ρ) {x y u}
    (hu : IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u) (z k) : ‖(u z).1.2 k‖ ≤ ρ := by
  refine norm_plane_le_of_isHolomorphicFunction (hA.isHolomorphicFunction_of_subset
    (isOpen_lt continuous_const continuous_norm) subset_union_right) hρ ?_ ?_ hu z k
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  · rintro _ ⟨p, hp, rfl⟩
    exact hP.mem_cross p hp

/-- **The order of the vertices.** -/
theorem vertexOf_le {x y u}
    (hu : IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u) : vertexOf y.1 ≤ vertexOf x.1 := by
  refine vertexOf_le_of_isDiscBetween (c := 1 / 4) (δ := 1 / 8) (by norm_num) (by norm_num)
    (fun k => ?_) ?_ ?_ hu
  · simpa only [mem_ball, dist_eq_norm, sub_neg_eq_add] using
      hA.isHolomorphicFunction_of_subset isOpen_ball subset_union_left k
  · rintro p ⟨⟨q, hq, hqp⟩, -⟩
    exact hqp ▸ hq.2
  · rintro p ⟨-, -, _, ⟨q, hq, rfl⟩, hqp⟩
    exact (show q.2 = p.1.2 from congrArg Prod.snd hqp) ▸ hP.mem_cross q hq

/-- **The comparison of the pair with itself.** -/
theorem isComparison [FiniteDimensional ℂ E]
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hρ : 5 ≤ ρ)
    (hL₀ : ∀ m ∈ L₀, ‖ι m‖ ≤ R) (hV : ∀ p ∈ V, ‖ι p.1‖ ≤ R)
    (h₀ : IsRegularFor (J 0) (L₀ ×ˢ antidiagonal N) V)
    (h₁ : IsRegularFor (J 1) (L₀ ×ˢ antidiagonal N) V)
    (hreg : ∀ x y u, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A x y u → (∃ z, (u z).2 ∉ restRegion) →
        IsRegularDisc 4 A (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
          (movingSet (fun _ => id) (Prod.map j id '' V)) x y u) :
    IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A) := by
  have hκ := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
  have hbox : planeBox N ι R ρ ⊆ planeBox N ι (R + 1) (ρ + 1) := fun q hq =>
    ⟨hq.1.trans (lt_add_one R).le, fun k => (hq.2 k).trans (lt_add_one ρ).le⟩
  exact (isConfinedMotion_of_coversPlanes hι hA.isTamedFamily (fun t t' ht' p k hk =>
    hA.coversPlanes t t' ht' p k (.inr hk)) hρ hP.isCompact hP.isClosed hP.mem_cross (fun _ => id)
      hL₀ hV).isComparison_restrictPath hκ hA.isTamedFamily hP.isStraightPair hP.isExactSubset_fst
        hP.isExactSubset_snd hν hd h₀ h₁ (isChartExtension_prodMap hj) (by
      rw [complexStructurePath_prod]
      exact isAlmostComplexPath_prodPath hX ComplexStructurePath.isAlmostComplexPath_smul_I)
      hA.isSuspension (fun p hp => ⟨image_mono hbox (hA.mem_planeBox p hp),
        hA.notMem_restRegion p hp⟩) hreg

end IsTotalStructure

end SymplecticKhovanov

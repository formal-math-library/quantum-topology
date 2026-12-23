/-
The boundary operator, derivations in the residual fields and test coordinates in every dimension.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.PointOperator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.ContractionProperties
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.Anticommutator
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.PairTests

/-!
# The boundary operator and the residual fields

In every dimension, zero included, odd derivations in the residual fields anticommute with the
boundary operator on formal functionals, and the operator does not see test coordinates.

## Main results

* `FurtherTheorems.BVBFVGluing.boundaryOperator_odd_derivation`
* `FurtherTheorems.BVBFVGluing.boundaryOperator_includeResidual`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open _root_.BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {G : GaugeData n M N}
  {V : Interaction n M ι} {oN : Manifold.Orientation (𝓡 n) N} {s : ℤ}
  {f : List (G.variables ι).Point → StateRing}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An odd derivation in the residual fields anticommutes with the operator of a boundary of
points. -/
theorem pointOperator_odd_derivation [Fintype N] {K : ℕ} (hs : Odd s)
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    {L : GradedMap (G.variables ι) (G.variables ι) s} (hL : MovesResidual L)
    (l : List (G.variables ι).Point) :
    pointOperator G V oN K (derivation L f) l = -derivation L (pointOperator G V oN K f) l := by
  rw [eq_neg_iff_add_eq_zero]
  have h₁ : derivation L (collapseField (wordKernel V G oN K) f) l +
      collapseField (wordKernel V G oN K) (derivation L f) l = 0 := by
    rw [derivation_add_collapseField hs L (isOddKernel_wordKernel hf) l]
    refine (splitSum_congr (Ψ := fun _ _ => 0) fun S T _ => ?_).trans (by simp [splitSum])
    rw [derivation_eq_zero_of_marked (p := fun x => CompositeIndex.block? x.1 = none) L
      (fun x _ y hy => hL.1 x y hy) (fun x hx => hL.2 x hx) (fun m hm => by
        rw [wordKernel, operatorKernel_eq_nil_of_mem V G oN K hm, List.filter_nil,
          listKernelValue_nil]), zero_add]
    refine listKernelValue_eq_zero _ fun e he => ?_
    rcases shape_of_mem_operatorKernel V G oN K (List.mem_filter.1 he).1 with
      h | ⟨inA, J, q, α, h⟩ <;> simp only [h]
    simp [hL.2 (wordPoint inA J q α) (Option.some_ne_none _)]
  have h₂ := derivation_add_constantCollapse (C := pointConstant V G oN K) (φ := offPoint G)
    (fun y x => congrArg (G.variables ι).degree (fst_offPoint y x))
    (fun S y h => by
      obtain ⟨-, -, -, h, -⟩ := exists_face_of_pointConstant_ne_zero h
      exact h) hs L (fun y l => ?_) (fun y x => ?_) f l
  · rw [show (pointOperator G V oN K f : List (G.variables ι).Point → StateRing) =
      collapseField (wordKernel V G oN K) f +
        constantCollapse (pointConstant V G oN K) (offPoint G) f from rfl, derivation_add,
      pointOperator_apply, Pi.add_apply]
    linear_combination h₁ + h₂
  · exact derivation_eq_zero_of_marked
      (p := fun x => CompositeIndex.block? x.1 = none) L (fun x _ y hy => hL.1 x y hy)
      (fun x hx => hL.2 x hx) (fun m hm => pointConstant_eq_zero_of_residual hm y) l
  · by_cases hx : CompositeIndex.block? x.1 = none
    · rw [offPoint_of_block_eq_none y hx]
      exact ((List.map_congr_left fun z hz =>
        offPoint_of_block_eq_none y (hL.1 x z hz)).trans (List.map_id _)).symm
    · rw [hL.2 x hx, hL.2 _ (by rwa [fst_offPoint])]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An odd derivation in the residual fields anticommutes with the boundary operator.** -/
theorem boundaryOperator_odd_derivation (hA : IsClopen G.aPart) (hs : Odd s)
    (hf : f ∈ formalFunctionals (G.variables ι) StateRing)
    {L : GradedMap (G.variables ι) (G.variables ι) s} (hL : MovesResidual L)
    (l : List (G.variables ι).Point) :
    boundaryOperator V G oN (derivation L f) l = -derivation L (boundaryOperator V G oN f) l := by
  ext1 K
  rw [map_neg]
  by_cases hn : n = 0
  · have := finite_of_dim_zero (N := N) hn
    have := Fintype.ofFinite N
    have hLf := killsZeros_of_mem_formalFunctionals (derivation_mem L hf)
    rw [agreeUpTo_boundaryOperator_of_dim_zero V oN hn hLf K l K le_rfl,
      AgreeUpTo.derivation L (agreeUpTo_boundaryOperator_of_dim_zero V oN hn
        (killsZeros_of_mem_formalFunctionals hf) K) l K le_rfl,
      pointOperator_odd_derivation hs hf hL, map_neg]
  · have h := agreeUpTo_boundaryOperator G hA V hn oN K
    rw [h _ l K le_rfl, AgreeUpTo.derivation L (h f) l K le_rfl]
    exact (congrArg _ (truncatedOperator_odd_derivation V hA oN K hn hs hf L hL l)).trans
      (map_neg _ _)

end General

section Tests

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} {inA : T → Bool} {hp : ∀ t, p t ≤ n}
  {β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ}
  {ι : Type}

/-- Taking a field off a point does not see test coordinates. -/
theorem offPoint_includeResidual (y : P.N) (x : (W.gaugeData.variables ι).Point) :
    offPoint (withTests W inA hp β) y (includeResidual W inA hp β x) =
      includeResidual W inA hp β (offPoint W.gaugeData y x) := by
  obtain ⟨⟨b, j, r⟩ | c, v⟩ := x <;> rfl

variable [Fintype ι] (V : Interaction n P.M ι)

/-- The operator of a boundary of points does not see test coordinates. -/
theorem pointOperator_includeResidual [Fintype P.N] (K : ℕ)
    (f : List ((withTests W inA hp β).variables ι).Point → StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    pointOperator (withTests W inA hp β) V P.boundaryOrientation K f
        (l.map (includeResidual W inA hp β)) =
      pointOperator W.gaugeData V P.boundaryOrientation K
        (fun m => f (m.map (includeResidual W inA hp β))) l := by
  simp only [pointOperator_apply, collapseField, constantCollapse,
    splitSum_map _ (degree_includeResidual W)]
  have hi : ∀ m : List ((W.gaugeData.boundaryData W.propagator).variables ι).Point,
      (m.map (boundaryInclusion W.gaugeData W.propagator)).map (includeResidual W inA hp β) =
        m.map (boundaryInclusion (withTests W inA hp β) (withTests W inA hp β).eta) := fun m => by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨⟨_, _, r⟩ | c, v⟩ := x
    · exact (r : Empty).elim
    · rfl
  refine congrArg₂ (· + ·) (splitSum_congr fun S U _ => ?_) (splitSum_congr fun S U _ => ?_)
  · by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
    · obtain ⟨x, hx, hb⟩ := hS
      rw [wordKernel, wordKernel, operatorKernel_eq_nil_of_mem V W.gaugeData P.boundaryOrientation K
          ⟨x, hx, hb⟩, operatorKernel_eq_nil_of_mem V (withTests W inA hp β) P.boundaryOrientation K
          ⟨_, List.mem_map_of_mem hx, (block_includeResidual W x).trans hb⟩]
      rfl
    obtain ⟨S₀, rfl⟩ := exists_map_boundaryInclusion W.gaugeData S fun x hx hb => hS ⟨x, hx, hb⟩
    rw [hi]
    refine (listKernelValue_wordKernel_inclusion (withTests W inA hp β) S₀ _).trans ?_
    refine Eq.trans ?_ (listKernelValue_wordKernel_inclusion W.gaugeData S₀ _).symm
    refine listKernelValue_congr fun c _ => ?_
    exact congrArg f ((congrArg (· ++ U.map (includeResidual W inA hp β)) (hi _).symm).trans
      List.map_append.symm)
  · refine Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) ?_ (congrArg f ?_)
    · by_cases hS : ∃ x ∈ S, CompositeIndex.block? x.1 = none
      · obtain ⟨x, hx, hb⟩ := hS
        rw [pointConstant_eq_zero_of_residual ⟨x, hx, hb⟩, pointConstant_eq_zero_of_residual
          ⟨_, List.mem_map_of_mem hx, (block_includeResidual W x).trans hb⟩]
      obtain ⟨S₀, rfl⟩ := exists_map_boundaryInclusion W.gaugeData S fun x hx hb => hS ⟨x, hx, hb⟩
      rw [hi]
      exact (pointConstant_inclusion (withTests W inA hp β) S₀ y).trans
        (pointConstant_inclusion W.gaugeData S₀ y).symm
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x _ => offPoint_includeResidual W y x

/-- **The boundary operator does not see test coordinates.** -/
theorem boundaryOperator_includeResidual
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (l : List (W.gaugeData.variables ι).Point) :
    boundaryOperator V W.gaugeData P.boundaryOrientation
        (fun m => f (m.map (includeResidual W inA hp β))) l =
      boundaryOperator V (withTests W inA hp β) P.boundaryOrientation f
        (l.map (includeResidual W inA hp β)) := by
  ext1 K
  by_cases hn : n = 0
  · have := finite_of_dim_zero (N := P.N) hn
    have := Fintype.ofFinite P.N
    refine (agreeUpTo_boundaryOperator_of_dim_zero V P.boundaryOrientation hn
      (killsZeros_of_mem_formalFunctionals (comp_includeResidual_mem_formalFunctionals W hf []))
      K l K le_rfl).trans ?_
    rw [agreeUpTo_boundaryOperator_of_dim_zero V P.boundaryOrientation hn
      (killsZeros_of_mem_formalFunctionals hf) K _ K le_rfl, pointOperator_includeResidual]
    rfl
  · exact (agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn _ K _ l K le_rfl).trans
      ((congrArg _ (truncatedOperator_includeResidual W V P.isClopen_aPart K f l).symm).trans
        (agreeUpTo_boundaryOperator (withTests W inA hp β) P.isClopen_aPart V hn _ K f _ K
          le_rfl).symm)

end Tests

end FurtherTheorems.BVBFVGluing

end

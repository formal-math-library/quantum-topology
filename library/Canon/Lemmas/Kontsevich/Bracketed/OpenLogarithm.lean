import Canon.Lemmas.Jacobi.Forest.StrutCommutator
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Lemmas.Kontsevich.Milnor.LogTreeAssembly
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr
import Canon.Lemmas.SkeinStructure.LoopExpansion.ColouredPrimitive

/-!
# Differences of group-like series of diagrams on strands

Where two group-like series of diagrams on `m` strands begin to differ modulo diagrams with a cycle,
their difference comes from a combination of connected diagrams with coloured legs.

## Main results

* `FurtherNotions.BracketedIntegral.component_log_mem_connectedSpan_of_groupLike`: the logarithm.
* `FurtherNotions.BracketedIntegral.exists_connected_sub_mem_cyclePart`: the first difference.
-/

open scoped TensorProduct

noncomputable section

namespace FurtherNotions.BracketedIntegral

open GradedCompletion Jacobi Jacobi.TangleSpace Jacobi.Forest Jacobi.Strands
open SkeinStructure.LoopExpansion.ColouredPrimitive

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- The span of the diagrams with a cycle absorbs stacking on the right. -/
theorem stack_mem_cyclePart_left {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) {x : TangleSpace k κ}
    (hx : x ∈ cyclePart k κ) (y : TangleSpace k κ) : stack k κ hκ x y ∈ cyclePart k κ := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    induction y using TangleSpace.induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hof E =>
      rw [stack_of_of]
      exact Submodule.subset_span
        ⟨_, (Diagram.isReadingMap_sum_inl D.graph E.graph).hasCycle hD, rfl⟩
    | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
    | hsmul c a ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha

/-- The diagrams with coloured legs of an element on strands have its degree. -/
theorem strandSymm_symm_mem_degreePart {d : ℕ} {y : StrandSpace K (Fin m)}
    (hy : y ∈ degreePart K _ d) : (strandSymm K m).symm y ∈ degreePart K _ d :=
  mem_degreePart_of_map_mem (strandSymm K m).toLinearMap
    (fun _ _ hx => symmetrization_mem_degreePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) hx) (strandSymm K m).injective
    (by rwa [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

/-- The diagrams with coloured legs of an element on strands have a cycle when its diagrams do. -/
theorem strandSymm_symm_mem_cyclePart_iff {y : StrandSpace K (Fin m)} :
    (strandSymm K m).symm y ∈ cyclePart K _ ↔ y ∈ cyclePart K _ := by
  obtain ⟨x, rfl⟩ := (strandSymm K m).surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact (symmetrization_mem_cyclePart_iff (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ e => by cases e)).symm

section

variable [Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
  (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk)]

/-- Splitting the diagrams with coloured legs of an element on strands. -/
theorem splitDouble_strandSymm_symm (y : StrandSpace K (Fin m)) :
    splitDouble K (fun _ : Fin m => SiteKind.asterisk) ((strandSymm K m).symm y) =
      TensorProduct.lift
        ((LinearMap.mul K (TangleSpace K fun _ : Fin m => SiteKind.asterisk)).compl₁₂
          (strandSymm K m).symm.toLinearMap (strandSymm K m).symm.toLinearMap)
        (splitTensor K (Fin m) y) := by
  have hno : ∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s ≠ SiteKind.circledAsterisk :=
    fun _ e => by cases e
  have hno' : ∀ s : Fin m, (fun _ : Fin m => SiteKind.interval) s ≠ SiteKind.circledAsterisk :=
    fun _ e => by cases e
  let χ := (strandSymm K m).toLinearMap
  let χ' := (strandSymm K m).symm.toLinearMap
  let μ := LinearMap.mul K (TangleSpace K (fun _ : Fin m => SiteKind.asterisk))
  have hβ : (μ.compl₁₂ χ' χ').compl₁₂ χ χ = μ := LinearMap.ext₂ fun a b =>
    congrArg₂ (fun a b => μ a b) ((strandSymm K m).symm_apply_apply a)
      ((strandSymm K m).symm_apply_apply b)
  have hs : splitMap hno' (μ.compl₁₂ χ' χ') (χ (χ' y)) = splitMap hno μ (χ' y) := by
    have h := splitMap_symmetrizationAlong (k := K) (List.finRange m) (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) hno hno'
      (μ.compl₁₂ χ' χ') (χ' y)
    rw [← symmetrization_eq_symmetrizationAlong] at h
    exact h.trans (congrArg (fun γ => splitMap hno γ (χ' y)) hβ)
  have hχ : χ (χ' y) = y := (strandSymm K m).apply_symm_apply y
  rw [hχ] at hs
  exact hs.symm.trans (map_splitMap hno' (TensorProduct.mk K _ _)
    (TensorProduct.lift (μ.compl₁₂ χ' χ')) y).symm

/-- **The logarithm for disjoint union.** If a series `z` of diagrams with coloured legs comes from
a group-like series on strands, its logarithm is a series of connected diagrams. -/
theorem component_log_mem_connectedSpan_of_groupLike
    {G : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))}
    {z : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.asterisk))}
    (hG : G ∈ groupLikeSeries K (Fin m)) (h0 : component _ 0 z = 1)
    (hz : ∀ d, component _ d z = (strandSymm K m).symm (component _ d G)) (d : ℕ) :
    component _ d (log z) ∈ connectedSpan K (fun _ : Fin m => SiteKind.asterisk) d := by
  refine component_log_mem_connectedSpan (fun _ => rfl) h0 (fun d => ?_) d
  have e : splitTensor K (Fin m) (component _ d G) = ∑ p ∈ Finset.antidiagonal d,
      component _ p.1 G ⊗ₜ component _ p.2 G := by
    have h := congrArg (PowerSeries.coeff d) hG
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, squareSeries,
      PowerSeries.coeff_mul] at h
    refine h.trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_map]
    simp
  rw [hz, splitDouble_strandSymm_symm, e, map_sum, component_mul]
  exact Finset.sum_congr rfl fun p _ => by rw [hz, hz, TensorProduct.lift.tmul]; rfl

end

/-- **The first difference.** Let two group-like series on strands with the constant term `1` agree
modulo diagrams with a cycle below the degree `n`.  Then the difference of their terms of degree `n`
comes, up to diagrams with a cycle, from a combination of connected diagrams with coloured legs. -/
theorem exists_connected_sub_mem_cyclePart
    {G G' : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))}
    (hG : G ∈ groupLikeSeries K (Fin m)) (hG' : G' ∈ groupLikeSeries K (Fin m))
    (h0 : component _ 0 G = 1) (h0' : component _ 0 G' = 1) {n : ℕ}
    (h : ∀ i < n, component _ i G - component _ i G' ∈ cyclePart K _) :
    ∃ c ∈ Submodule.span K {x | ∃ D : TangleDiagram (Fin m), D.graph.Connected ∧ D.degree = n ∧
        x = of K (fun _ : Fin m => SiteKind.asterisk) D},
      (strandSymm K m).symm (component _ n G - component _ n G') - c ∈ cyclePart K _ := by
  have : Fact (∀ s : Fin m, (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.interval ∨
    (fun _ : Fin m => SiteKind.asterisk) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  let o : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval)) →ₗ[K]
      GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.asterisk)) :=
    mapL (strandSymm K m).symm.toLinearMap fun _ _ hy => strandSymm_symm_mem_degreePart hy
  have ho : ∀ d x, component _ d (o x) = (strandSymm K m).symm (component _ d x) := fun d x =>
    component_mapL _ _ d x
  have ho1 : ∀ {x}, component _ 0 x = 1 → component _ 0 (o x) = 1 := fun hx => by
    rw [ho, hx, LinearEquiv.symm_apply_eq]
    exact (symmetrization_of_of_numLegs_le_one K _ _ _ (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      (TangleDiagram.empty (Fin m)) fun _ _ => Nat.zero_le 1).symm
  have hl : ∀ x, x ∈ groupLikeSeries K (Fin m) → component _ 0 x = 1 → ∀ d,
      component _ d (log (o x)) ∈ connectedSpan K (fun _ : Fin m => SiteKind.asterisk) d :=
    fun x hx hx0 => component_log_mem_connectedSpan_of_groupLike hx (ho1 hx0) fun d => ho d x
  have hN : ∀ y, ∀ x ∈ cyclePart K (fun _ : Fin m => SiteKind.asterisk), y * x ∈ cyclePart K _ :=
    fun y x hx => stack_mem_cyclePart_right _ y hx
  have hN' : ∀ y, ∀ x ∈ cyclePart K (fun _ : Fin m => SiteKind.asterisk), x * y ∈ cyclePart K _ :=
    fun y x hx => stack_mem_cyclePart_left _ hx y
  refine ⟨_, sub_mem (hl G hG h0 n) (hl G' hG' h0' n), ?_⟩
  have h1 := component_log_sub_component_sub_mem hN hN' (ho1 h0) (ho1 h0') (d := n) fun i hi => by
    rw [ho, ho, ← map_sub]
    exact strandSymm_symm_mem_cyclePart_iff.2 (h i hi)
  rw [← neg_mem_iff, map_sub, ← ho, ← ho]
  convert h1 using 1
  abel

end FurtherNotions.BracketedIntegral

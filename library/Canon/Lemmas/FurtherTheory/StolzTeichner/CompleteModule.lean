import Canon.Lemmas.FurtherTheory.StolzTeichner.CompleteClifford
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Complete locally convex modules

A topological vector space `E` acts on a vector space `M` by linear maps. If `M` is locally convex
and the action is continuous, then it extends to the completion of `M`. In general `M` has a
universal linear map to a complete locally convex space with a continuous action of `E` that sends
given elements to zero.

## Main results

* `FurtherTheory.exists_moduleCompletion`: the completion.
* `FurtherTheory.exists_completeModule`: the universal complete module.
-/

open Topology UniformSpace

noncomputable section

universe u v

namespace FurtherTheory

/-- A continuous biadditive action on a topological group extends to its completion. -/
theorem exists_completion_action {E M : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
    {φ : E →+ M →+ M} (hφ : Continuous fun p : E × M => φ p.1 p.2) :
    ∃ ψ : E → Completion M → Completion M, (Continuous fun p : E × Completion M => ψ p.1 p.2) ∧
      ∀ a (x : M), ψ a x = φ a x := by
  let f : E →+ M →+ Completion M :=
    (AddMonoidHom.compHom (Completion.toCompl (α := M))).comp φ
  have hf : Continuous fun p : E × M => f p.1 p.2 := (Completion.continuous_coe M).comp hφ
  have de : IsDenseInducing (AddMonoidHom.id E) := ⟨.id, Function.surjective_id.denseRange⟩
  have dm : IsDenseInducing (Completion.toCompl (α := M)) := Completion.isDenseInducing_toCompl M
  refine ⟨fun a x => (de.prodMap dm).extend (fun p : E × M => f p.1 p.2) (a, x),
    de.extend_Z_bilin dm hf, fun a x => ?_⟩
  exact (de.prodMap dm).extend_eq hf (a, x)

variable {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {M : Type v} [AddCommGroup M] [Module ℂ M] (l : E →ₗ[ℂ] M →ₗ[ℂ] M) (R : Set M)

variable {l} in
/-- A continuous action on a locally convex space extends to its completion. -/
theorem exists_moduleCompletion [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul ℂ M]
    [LocallyConvexSpace ℝ M] (hl : Continuous fun p : E × M => l p.1 p.2) :
    ∃ (N : Type v) (_ : AddCommGroup N) (_ : Module ℂ N) (_ : UniformSpace N)
      (_ : IsUniformAddGroup N) (_ : ContinuousSMul ℂ N) (_ : LocallyConvexSpace ℝ N)
      (_ : CompleteSpace N) (_ : T2Space N) (i : M →L[ℂ] N) (l' : E →ₗ[ℂ] N →ₗ[ℂ] N),
      IsDenseInducing i ∧ (Continuous fun p : E × N => l' p.1 p.2) ∧
        ∀ a x, l' a (i x) = i (l a x) := by
  have : UniformContinuousConstSMul ℂ M := uniformContinuousConstSMul_of_continuousConstSMul ..
  let i : M →L[ℂ] Completion M :=
    { toFun := fun x => x
      map_add' := Completion.coe_add
      map_smul' := Completion.coe_smul
      cont := Completion.continuous_coe M }
  have hi : IsDenseInducing i := Completion.isDenseInducing_coe
  have hs : ContinuousSMul ℂ (Completion M) := by
    obtain ⟨ψ, hψ, h⟩ := exists_completion_action (φ := AddMonoidHom.smul (R := ℂ) (M := M))
      continuous_smul
    refine ⟨hψ.congr fun p => ?_⟩
    refine Completion.induction_on p.2 (isClosed_eq (hψ.comp (.prodMk_right p.1))
      (continuous_const_smul p.1)) fun x => ?_
    exact (h _ x).trans (Completion.coe_smul _ _)
  let φ : E →+ M →+ M :=
    { toFun := fun a => (l a).toAddMonoidHom
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  obtain ⟨ψ, hψ, h⟩ := exists_completion_action (φ := φ) hl
  have hc (a) : Continuous (ψ a) := hψ.comp (.prodMk_right a)
  let l' : E →ₗ[ℂ] Completion M →ₗ[ℂ] Completion M := LinearMap.mk₂ ℂ ψ
    (fun a b x => Completion.induction_on x (isClosed_eq (hc _) ((hc a).add (hc b))) fun x => by
      rw [h, h, h, map_add]; exact Completion.coe_add _ _)
    (fun c a x => Completion.induction_on x
      (isClosed_eq (hc _) ((continuous_const_smul c).comp (hc a))) fun x => by
        rw [h, h, ← Completion.coe_smul]; exact congrArg _ (l.map_smul₂ c a x))
    (fun a x y => Completion.induction_on₂ x y
      (isClosed_eq ((hc a).comp continuous_add)
        (((hc a).comp continuous_fst).add ((hc a).comp continuous_snd))) fun x y => by
        rw [h, h, ← Completion.coe_add, h, map_add, Completion.coe_add])
    (fun c a x => Completion.induction_on x
      (isClosed_eq ((hc a).comp (continuous_const_smul c)) ((continuous_const_smul c).comp (hc a)))
      fun x => by
        rw [h, ← Completion.coe_smul, ← Completion.coe_smul, h]
        exact congrArg _ (map_smul (l a) c x))
  exact ⟨Completion M, inferInstance, inferInstance, inferInstance, inferInstance, hs,
    locallyConvexSpace_of_isDenseInducing (i.toLinearMap.restrictScalars ℝ) hi, inferInstance,
    inferInstance, i, l', hi, hψ, h⟩

/-- The locally convex topologies on `M` for which the action is continuous and the given elements
are not separated from zero. -/
structure IsActionTopology (t : TopologicalSpace M) : Prop where
  isTopologicalAddGroup : IsTopologicalAddGroup M
  continuousSMul : ContinuousSMul ℂ M
  locallyConvexSpace : LocallyConvexSpace ℝ M
  continuous : Continuous fun p : E × M => l p.1 p.2
  inseparable : ∀ x ∈ R, Inseparable x 0

omit [IsTopologicalAddGroup E] in
theorem isActionTopology_sInf : IsActionTopology l R (sInf {t | IsActionTopology l R t}) where
  isTopologicalAddGroup := topologicalAddGroup_sInf fun _ h => h.1
  continuousSMul := continuousSMul_sInf fun _ h => h.2
  locallyConvexSpace := .sInf fun _ h => h.3
  continuous := continuous_sInf_rng.2 fun _ h =>
    continuous_le_dom (inf_le_inf le_rfl (induced_mono (sInf_le h))) h.4
  inseparable x hx := nhds_sInf.trans
    ((iInf_congr fun _ => iInf_congr fun h => h.5 x hx).trans nhds_sInf.symm)

/-- **The universal complete module.** The space `M` has a universal linear map to a complete
locally convex space with a continuous action of `E` that sends the elements of `R` to zero. -/
theorem exists_completeModule : ∃ (N : Type v) (_ : AddCommGroup N) (_ : Module ℂ N)
    (_ : UniformSpace N) (_ : IsUniformAddGroup N) (_ : ContinuousSMul ℂ N)
    (_ : LocallyConvexSpace ℝ N) (_ : CompleteSpace N) (_ : T2Space N) (i : M →ₗ[ℂ] N)
    (l' : E →ₗ[ℂ] N →ₗ[ℂ] N), DenseRange i ∧ (Continuous fun p : E × N => l' p.1 p.2) ∧
      (∀ a x, l' a (i x) = i (l a x)) ∧ (∀ x ∈ R, i x = 0) ∧
      ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
        [ContinuousSMul ℂ W] [LocallyConvexSpace ℝ W] [CompleteSpace W] [T2Space W]
        (m : E →ₗ[ℂ] W →ₗ[ℂ] W), (Continuous fun p : E × W => m p.1 p.2) →
          ∀ G : M →ₗ[ℂ] W, (∀ a x, G (l a x) = m a (G x)) → (∀ x ∈ R, G x = 0) →
            ∃ L : N →ₗ[ℂ] W, Continuous L ∧ ∀ x, L (i x) = G x := by
  let U : UniformSpace M := @IsTopologicalAddGroup.rightUniformSpace M _
    (sInf {t | IsActionTopology l R t}) (isActionTopology_sInf l R).1
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ : IsActionTopology l R U.toTopologicalSpace :=
    isActionTopology_sInf l R
  have : IsUniformAddGroup M := isUniformAddGroup_of_addCommGroup
  obtain ⟨N, _, _, _, _, _, _, _, _, i, l', hi, hl', h⟩ := exists_moduleCompletion h₄
  refine ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, i, l', hi.dense, hl', h,
    fun x hx => ((h₅ x hx).map i.continuous).eq.trans (map_zero i),
    fun {W} _ _ _ _ _ _ _ _ m hm G hG hR => ?_⟩
  have hGc : Continuous G := by
    refine continuous_iff_le_induced.2 (sInf_le ⟨topologicalAddGroup_induced G,
      continuousSMul_induced G, .induced (G.restrictScalars ℝ), ?_, fun x hx => ?_⟩)
    · let := TopologicalSpace.induced G inferInstance
      have hGi : Continuous G := continuous_induced_dom
      exact continuous_induced_rng.2 ((hm.comp (continuous_fst.prodMk
        (hGi.comp continuous_snd))).congr fun p => (hG p.1 p.2).symm)
    · let := TopologicalSpace.induced G inferInstance
      exact (IsInducing.induced G).inseparable_iff.1 (by rw [hR x hx, map_zero])
  let g : M →L[ℂ] W := ⟨G, hGc⟩
  exact ⟨g.extend i, (g.extend i).continuous,
    g.extend_eq hi.dense (AddMonoidHom.isUniformInducing_of_isInducing hi.isInducing)⟩

end FurtherTheory

end

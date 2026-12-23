/-
Lifts over the simplices of orthoscheme complexes.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex.Proper
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts over the simplices of an orthoscheme complex

A simplex is a copy of a standard simplex, so a covering map has exactly one continuous section
over it through each point above it.

## Main results

* `Geometry.OrthoschemeComplex.isPreconnected_setOf_support_subset`: simplices are preconnected.
* `Geometry.OrthoschemeComplex.exists_continuousOn_lift`: the section over a simplex.
* `Geometry.OrthoschemeComplex.eqOn_lift`: it is unique.
-/

open Set

namespace Geometry.OrthoschemeComplex

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ} {t : Finset V}

/-- A simplex is preconnected. -/
theorem isPreconnected_setOf_support_subset (ht : t ∈ K.faces) :
    IsPreconnected {q : OrthoschemeComplex K rank | q.weight.support ⊆ t} := by
  obtain ⟨F, hF, -, hr⟩ := exists_continuous_injective_range_eq (rank := rank) ht
  have : Nonempty t := (K.isRelLowerSet_faces ht).1.to_subtype
  exact hr ▸ isPreconnected_range hF

/-- When the ranks are injective on every simplex, the points supported in a finite set of
vertices form a closed set. -/
theorem isClosed_setOf_support_subset (hinj : ∀ t ∈ K.faces, InjOn rank (t : Set V))
    (A : Finset V) : IsClosed {q : OrthoschemeComplex K rank | q.weight.support ⊆ A} := by
  let _ : EMetricSpace (OrthoschemeComplex K rank) :=
    { (inferInstance : PseudoEMetricSpace (OrthoschemeComplex K rank)) with
      eq_of_edist_eq_zero := eq_of_edist_eq_zero hinj }
  exact (isCompact_setOf_support_subset A).isClosed

variable {E : Type*} [TopologicalSpace E] {p : E → OrthoschemeComplex K rank}

/-- Two sections of a covering map over a simplex that agree at a point of it agree on it. -/
theorem eqOn_lift (hp : IsCoveringMap p) (ht : t ∈ K.faces) {f g : OrthoschemeComplex K rank → E}
    (hf : ContinuousOn f {q | q.weight.support ⊆ t})
    (hg : ContinuousOn g {q | q.weight.support ⊆ t})
    (hpf : ∀ q, q.weight.support ⊆ t → p (f q) = q) (hpg : ∀ q, q.weight.support ⊆ t → p (g q) = q)
    {a : OrthoschemeComplex K rank} (ha : a.weight.support ⊆ t) (he : f a = g a) :
    EqOn f g {q | q.weight.support ⊆ t} :=
  hp.eqOn_of_comp_eqOn (isPreconnected_setOf_support_subset ht) hf hg
    (fun q hq => (hpf q hq).trans (hpg q hq).symm) ha he

/-- Over a simplex a covering map has a continuous section through any point above it. -/
theorem exists_continuousOn_lift (hinj : ∀ t ∈ K.faces, InjOn rank (t : Set V))
    (hp : IsCoveringMap p) (ht : t ∈ K.faces) {e : E} (he : (p e).weight.support ⊆ t) :
    ∃ f : OrthoschemeComplex K rank → E, ContinuousOn f {q | q.weight.support ⊆ t} ∧
      (∀ q, q.weight.support ⊆ t → p (f q) = q) ∧ f (p e) = e := by
  classical
  obtain ⟨F, hF, hFi, hr⟩ := exists_continuous_injective_range_eq (rank := rank) ht
  let _ : EMetricSpace (OrthoschemeComplex K rank) :=
    { (inferInstance : PseudoEMetricSpace (OrthoschemeComplex K rank)) with
      eq_of_edist_eq_zero := eq_of_edist_eq_zero hinj }
  have : CompactSpace (stdSimplex ℝ t) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ t)
  have : Nonempty t := (K.isRelLowerSet_faces ht).1.to_subtype
  have hconv := convex_stdSimplex ℝ t
  have : ContractibleSpace (stdSimplex ℝ t) := hconv.contractibleSpace (nonempty_coe_sort.1
    (inferInstance : Nonempty (stdSimplex ℝ t)))
  have : SimplyConnectedSpace (stdSimplex ℝ t) := SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace (stdSimplex ℝ t) := hconv.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ : p e ∈ range F := hr ▸ he
  obtain ⟨L, ⟨hLa, hLp⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨F, hF⟩ a e ha.symm
  set h := (hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph
  refine ⟨fun q => if hq : q ∈ range F then L (h.symm ⟨q, hq⟩) else e, ?_, fun q hq => ?_, ?_⟩
  · rw [← hr, continuousOn_iff_continuous_domRestrict]
    convert L.continuous.comp h.symm.continuous using 1
    funext q
    exact dif_pos q.2
  · have hq' : q ∈ range F := hr ▸ hq
    simp only [dif_pos hq']
    have h1 : p (L (h.symm ⟨q, hq'⟩)) = F (h.symm ⟨q, hq'⟩) := congrFun hLp _
    rw [h1]
    exact congrArg Subtype.val (h.apply_symm_apply ⟨q, hq'⟩)
  · have hq' : p e ∈ range F := hr ▸ he
    simp only [dif_pos hq']
    rw [show h.symm ⟨p e, hq'⟩ = a from h.symm_apply_eq.2 (Subtype.ext ha.symm), hLa]

end Geometry.OrthoschemeComplex

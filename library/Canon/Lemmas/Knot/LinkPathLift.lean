/-
Paths on a link of three-space are reparametrized stretches of its components.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.Lifting

/-!
# Paths on a link

A link is a topological embedding of finitely many circles, so a path on it lifts to a path of
parameters.

## Main results

* `Knot.Link.exists_param_path`: a path on a link has a continuous parameter.
-/

open Set
open scoped Manifold

noncomputable section

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A path on a link is a continuous reparametrization of a stretch of one component. -/
theorem exists_param_path (L : Link 𝓘(ℝ, E) E n) {a b : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx : ContinuousOn x (Icc a b)) (hmem : ∀ t ∈ Icc a b, x t ∈ L.carrier) :
    ∃ (j : Fin n) (ψ : ℝ → ℝ), Continuous ψ ∧ ∀ t ∈ Icc a b, L j (ψ t) = x t := by
  have := Fact.mk Real.two_pi_pos
  let Φ : Fin n × AddCircle (2 * Real.pi) → E := fun p => (L.periodic p.1).lift p.2
  have hΦ : Continuous Φ := continuous_prod_of_discrete_left.2 fun i =>
    continuous_coinduced_dom.2 (L.contMDiff i).continuous
  have hinj : Function.Injective Φ := by
    rintro ⟨i, θ⟩ ⟨j, φ⟩ h
    induction θ using QuotientAddGroup.induction_on with | _ s => ?_
    induction φ using QuotientAddGroup.induction_on with | _ t => ?_
    obtain ⟨rfl, m, hm⟩ := L.injective (show L i s = L j t from h)
    refine Prod.ext rfl ((QuotientAddGroup.eq_iff_sub_mem).2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩))
    rw [zsmul_eq_mul, hm]
  have hemb := hΦ.isClosedEmbedding hinj
  let g : ℝ → Fin n × AddCircle (2 * Real.pi) := fun t =>
    hemb.isEmbedding.toHomeomorph.symm ⟨x (projIcc a b hab t), by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hmem _ (projIcc a b hab t).2)
      exact ⟨(i, s), hs⟩⟩
  have hg : Continuous g := hemb.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hx.domRestrict.comp continuous_projIcc).subtype_mk _)
  have hgΦ : ∀ t, Φ (g t) = x (projIcc a b hab t) := fun t =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hj : ∀ t, (g t).1 = (g a).1 := fun t =>
    PreconnectedSpace.constant inferInstance (continuous_fst.comp hg)
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (g a).2
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts
    ⟨fun t => (g t).2, continuous_snd.comp hg⟩ a s₀ hs₀
  refine ⟨(g a).1, F, F.continuous, fun t ht => ?_⟩
  have h := hgΦ t
  rw [projIcc_of_mem hab ht] at h
  have e : ((F t : ℝ) : AddCircle (2 * Real.pi)) = (g t).2 := congrFun hF t
  rw [← h, ← Prod.mk.eta (p := g t), hj t, ← e]
  rfl

end Knot.Link

end

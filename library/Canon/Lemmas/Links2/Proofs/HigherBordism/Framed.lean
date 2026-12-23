/-
The spaces of framed bordisms, in the proofs and officially.
-/
import Canon.Bridge.Proofs.HigherBord.Natural.Framed
import Canon.Bridge.Proofs.HigherBord.Smoothing.FramedTuples
import Canon.Lemmas.Links2.Proofs.HigherBordism.Families

/-!
# The spaces of framed bordisms

The space `Canon.PBordFr n` of framed `n`-dimensional bordisms of the proofs is made of families
which vary continuously over the topological simplices, the official `HigherBord.PBordFrGamma n n`
of families which vary smoothly over the extended simplices.  The natural map
`HigherBord.framedComparison n` restricts the latter.  It is a bijection of the framed bordisms
without parameters, and a weak equivalence at every level.

## Main results

* `Published2.Links.HigherBordism.toOfDim_bijective`: tuples of framed bordisms without parameters.
* `Published2.Links.HigherBordism.framedComparison_agrees`: the comparison of the two spaces.
-/

open Set CategoryTheory Opposite Simplicial Canon.Bordism HigherBord
open Canon (TopologicalSimplex)

noncomputable section

namespace Published2.Links.HigherBordism

variable {n d : ℕ} {k : Fin d → ℕ}

/-- **Tuples over a point.**  Every tuple of disjoint families over a point is smooth: it comes from
an official tuple. -/
theorem isSmooth_of_point {m : ℕ} (F : ParamFamily n d m k (ExtSimplex 0)) : F.IsSmooth := by
  obtain ⟨N, hN⟩ := F.exists_forall_isParamFamilyIn
  have hconst : ∀ g : ExtSimplex 0 → ℝ, ExtSimplex.IsSmooth g := fun g => by
    rw [show g = fun _ => g (ExtSimplex.vertex 0) from
      funext fun s => congrArg g (ExtSimplex.eq_vertex_zero s)]
    exact ExtSimplex.isSmooth_const _
  have hS := (F.isFibrewiseSubmanifold_total hN).preimage (ExtSimplex.chart 0).symm.continuous
  refine F.isSmooth_of_isSmoothFamilyOn (fun _ _ => hconst _) (fun _ _ => hconst _)
    (fun β => (hN β).eq_zero) (isSmoothFamilyOn_of_equations hS fun p hp => ?_)
  obtain ⟨c, G, hc, hG, -⟩ := exists_isLocalEquation hS hp
  obtain ⟨U, hU, hpU, hSU⟩ := hG.2.2
  refine ⟨Fin c → ℝ, inferInstance, inferInstance, inferInstance, fun q => G q.1, Prod.fst ⁻¹' U,
    hU.preimage continuous_fst, hpU, (hG.1.comp contDiff_fst).contDiffOn, fun q hq hqS => ?_, ?_⟩
  · rw [show q = (q.1, p.2) from Prod.ext rfl (Subsingleton.elim _ _)] at hqS
    exact ((Set.ext_iff.1 hSU q.1).1 ⟨hqS, hq⟩).1
  · refine Nat.le_of_add_le_add_right (b := c) ?_
    rw [add_comm n, hc, ← hG.finrank_ker_add]
    exact le_rfl

/-- A tuple of families pulled back along the identity is itself. -/
theorem pull_id {m : ℕ} {k : Fin n → ℕ} {P : Type} [TopologicalSpace P]
    (F : FramedParamFamily n m k P) {g : C(P, P)} (hg : ∀ x, g x = x) : F.pull g = F := by
  obtain rfl : g = ContinuousMap.id P := ContinuousMap.ext hg
  exact FramedParamFamily.ext' rfl fun _ _ _ => rfl

/-- **Framed bordisms without parameters.**  Over a point restriction is a bijection from the
official tuples of `m` disjoint framed bordisms to those of the proofs, for all numbers of
intervals. -/
theorem toOfDim_bijective (n m : ℕ) (k : Fin n → ℕ) :
    Function.Bijective (FramedTuple.toOfDim (m := m) (k := k) (a := ⦋0⦌)) := by
  let c : C(ExtSimplex 0, TopologicalSimplex 0) := .const _ (stdSimplex.vertex (S := ℝ) (0 : Fin 1))
  have h1 : ∀ x, (stdIncl 0).comp c x = x := fun x =>
    (ExtSimplex.eq_vertex_zero _).trans (ExtSimplex.eq_vertex_zero x).symm
  have h2 : ∀ x, c.comp (stdIncl 0) x = x := fun x =>
    Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
  refine ⟨fun p p' h => FramedTuple.toFamily_injective ?_, fun σ => ?_⟩
  · have h' := congrArg (fun F => F.pull c) (FramedParamFamily.topologicalEquiv.injective h)
    simp only [FramedParamFamily.pull_pull] at h'
    rwa [pull_id _ h1, pull_id _ h1] at h'
  · obtain ⟨p, hp⟩ := FramedTuple.exists_toFamily_eq
      ((FramedParamFamily.topologicalEquiv.symm σ).pull c) (isSmooth_of_point _)
    refine ⟨p, ?_⟩
    rw [FramedTuple.toOfDim, hp, FramedParamFamily.pull_pull, pull_id _ h2, Equiv.apply_symm_apply]

/-- **The spaces of framed bordisms.**  In every dimension `n`, for every number of labels `m` and
all numbers of intervals `K`, the natural map from the official space of framed bordisms to the one
of the proofs is a bijection on vertices, which are the bordisms without parameters, and a weak
equivalence. -/
theorem framedComparison_agrees (n : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    Function.Bijective ((((framedComparison n).app m).app K).app (op ⦋0⦌)) ∧
      HigherCat.IsWeakEquivalence (((framedComparison n).app m).app K) :=
  ⟨toOfDim_bijective n m _, isWeakEquivalence_framedComparison_app n m K⟩

end Published2.Links.HigherBordism

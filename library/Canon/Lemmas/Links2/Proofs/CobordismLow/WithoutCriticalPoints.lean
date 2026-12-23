/-
Surfaces without critical points of the last time, in the proofs and officially.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismLow.Structured.Proofs.Continuous.Model
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed
import Canon.Published2.IndexFiltration.Noncritical

/-!
# Surfaces without critical points of the last time

The proofs on two-dimensional cobordisms filter the surfaces with frames and labels by the critical
points of the last time.  The bottom class asks that no chart of a member, with the given frame as
differential, has a critical point of the last time at its centre.  Officially the bottom stage of
the index filtration asks that the last time is a submersion on each member.  The two conditions are
the same one.

## Main results

* `Published2.Links.CobordismLow.mem_noncritical_iff`: the bottom stage, through tangent spaces.
* `Published2.Links.CobordismLow.mem_noCriticalSub_iff`: the comparison.
-/

open Set CategoryTheory Opposite Simplicial Canon.Bordism HigherBord CobordismLow
open Canon (TopologicalSimplex)
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.DimensionTwo.Generation (noCriticalSub)
open Published2.IndexFiltration (noncritical)

noncomputable section

namespace Published2.Links.CobordismLow

/-- A tuple of disjoint families of bordisms lies in the bottom stage of the index filtration
exactly when the tangent space of each member at each of its points maps onto the last time. -/
theorem mem_noncritical_iff {n d m l : ℕ} {K : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
    (p : (((PBordGamma n (d + 1)).obj m).obj K).obj (op ⦋l⦌)) :
    p ∈ (noncritical n d m K).obj (op ⦋l⦌) ↔ ∀ q ∈ (StablePBordTuple.toFamily p).total,
      SurjectsOntoTimesFrom (paramTangent (StablePBordTuple.toFamily p).total q) (Fin.last d) := by
  have key : ∀ (β : Fin m) (r : ℕ)
      (σ : PBordSimplex r n (d + 1) (fun i => (K.unop i).len) l),
      Total.toInf '' σ.M = PBordGamma.total p β → ∀ x ∈ σ.M,
        paramIncl r ((x.1, x.2.1), x.2.2) ∈ (StablePBordTuple.toFamily p).part β ∧
        paramTangent (StablePBordTuple.toFamily p).total (paramIncl r ((x.1, x.2.1), x.2.2)) =
          (verticalSpace σ.M x).map (inclLinear (d + 1) r).toLinearMap := by
    intro β r σ hσ x hx
    have hpart : (StablePBordTuple.toFamily p).part β = paramBundle (Total.toInf '' σ.M) :=
      congrArg paramBundle hσ.symm
    have hmem : paramIncl r ((x.1, x.2.1), x.2.2) ∈ paramBundle (Total.toInf '' σ.M) := by
      show ((x.1, x.2.1), x.2.2) ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M)
      rw [paramIncl_preimage_paramBundle]
      exact hx
    refine ⟨hpart ▸ hmem, ?_⟩
    rw [ParamFamily.paramTangent_total _ (hpart ▸ hmem), hpart,
      paramTangent_paramIncl (fun _ h _ hj => eq_zero_of_mem_paramBundle h hj),
      paramIncl_preimage_paramBundle]
    exact congrArg (Submodule.map _) (span_tangentConeAt_eq_verticalSpace hx (σ.submersion x hx))
  constructor
  · intro h q hq w
    obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
    obtain ⟨r, σ, -, hσ, hr⟩ := h β
    have hβ' : q ∈ paramBundle (Total.toInf '' σ.M) := (congrArg paramBundle hσ).ge hβ
    obtain ⟨y, rfl⟩ := exists_paramIncl fun j hj => eq_zero_of_mem_paramBundle hβ' hj
    have hy : (y.1.1, y.1.2, y.2) ∈ σ.M := by
      have h' : y ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M) := hβ'
      rwa [paramIncl_preimage_paramBundle] at h'
    obtain ⟨v, hv, hvw⟩ := hr _ hy (fun _ => trivial) fun i => w i
    refine ⟨inclLinear (d + 1) r v, (key β r σ hσ _ hy).2.ge ⟨v, hv, rfl⟩, fun j hj => ?_⟩
    exact hvw ⟨j, le_antisymm (Fin.le_last j) hj⟩
  · intro h β
    obtain ⟨r, hr⟩ := p.2.1
    obtain ⟨σ, hI, hσ⟩ := hr β
    refine ⟨r, σ, hI, hσ, fun x hx _ t => ?_⟩
    obtain ⟨hxβ, hT⟩ := key β r σ hσ x hx
    obtain ⟨e, he, het⟩ := h _ (mem_iUnion.2 ⟨β, hxβ⟩) fun _ => t ⟨_, rfl⟩
    obtain ⟨v, hv, rfl⟩ := hT.le he
    exact ⟨v, hv, fun ⟨i, hi⟩ => by
      obtain rfl : i = Fin.last d := hi
      exact het _ le_rfl⟩

/-- **Surfaces without critical points of the last time.**  Let `σ` be a family, over a topological
simplex, of tuples of disjoint surfaces with frames and labels.  It lies in the bottom class of the
proofs exactly when each of its members is, without frames and labels, officially a tuple in the
bottom stage of the index filtration. -/
theorem mem_noCriticalSub_iff {m : HigherCat.SegalGamma} {K : (Fin 2 → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (σ : ((Opens.fieldBord labelType).obj (m, K)).obj L) :
    noCriticalSub.Mem σ ↔ ∀ s, ∃ p ∈ (noncritical 2 1 m K).obj (op ⦋0⦌), ∀ x,
      (StablePBordTuple.toFamily p).member x = (fieldMembers σ s).base := by
  rw [noCriticalSub, Slices.criticalSub_false_eq]
  have key : ∀ s (p : (((PBordGamma 2 2).obj m).obj K).obj (op ⦋0⦌)) x,
      (StablePBordTuple.toFamily p).member x = (fieldMembers σ s).base → ∀ e,
        ((e, x) ∈ (StablePBordTuple.toFamily p).total ↔ (e, s) ∈ (fieldTuple σ).total) ∧
        paramTangent (StablePBordTuple.toFamily p).total (e, x) =
          paramTangent (fieldTuple σ).total (e, s) := by
    intro s p x h e
    have h' : (StablePBordTuple.toFamily p).member x = (fieldTuple σ).member s := h
    rw [← ParamFamily.mem_union_member, ← ParamFamily.mem_union_member, h',
      ParamFamily.paramTangent_total_eq_span, ParamFamily.paramTangent_total_eq_span, h']
    exact ⟨Iff.rfl, rfl⟩
  constructor
  · intro h s
    obtain ⟨p, hp⟩ := HigherBordism.isSmooth_of_point
      ((fieldTuple σ).pull (.const (ExtSimplex 0) s))
    have hm : ∀ x, (StablePBordTuple.toFamily p).member x = (fieldMembers σ s).base := fun x =>
      congrFun (congrArg ParamFamily.member hp) x
    refine ⟨p, (mem_noncritical_iff p).2 fun q hq => ?_, hm⟩
    obtain ⟨he, hT⟩ := key s p q.2 (hm q.2) q.1
    exact fun w => let ⟨e, hew, hw⟩ := h (q.1, s) (he.1 hq) w; ⟨e, hT.ge hew, hw⟩
  · intro h q hq
    obtain ⟨p, hp, hps⟩ := h q.2
    obtain ⟨he, hT⟩ := key q.2 p (ExtSimplex.vertex 0) (hps _) q.1
    exact fun w => let ⟨e, hew, hw⟩ := (mem_noncritical_iff p).1 hp _ (he.2 hq) w
      ⟨e, hT.le hew, hw⟩

end Published2.Links.CobordismLow

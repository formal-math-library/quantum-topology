import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Product
import Canon.Lemmas.FurtherNotions.FredholmK.LocallyTrivial.Sections
import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Embed

/-!
# Embeddings of locally trivial bundles in product bundles

## Main results

* `FurtherNotions.LocalHilbertBundle.exists_embedding`: a locally trivial twisted Hilbert bundle over a
  paracompact space embeds in a product bundle.
-/

noncomputable section

open KTheory Bundle
open scoped InnerProductSpace

namespace FurtherNotions

namespace Copies

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The unit vectors at the sites span a dense subspace. -/
lemma dense_span_single_single : Dense (Submodule.span ℂ {f : Copies ι (EuclideanSpace ℂ κ) |
    ∃ i j, single i (EuclideanSpace.single j 1) = f} : Set (Copies ι (EuclideanSpace ℂ κ))) := by
  refine dense_span_single.mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, v, rfl⟩
  rw [← (EuclideanSpace.basisFun κ ℂ).sum_repr v, map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, EuclideanSpace.basisFun_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, j, rfl⟩)

lemma inner_single_single (i : ι) (j : κ) (f : Copies ι (EuclideanSpace ℂ κ)) :
    ⟪single i (EuclideanSpace.single j (1 : ℂ)), f⟫_ℂ = f i j := by
  refine (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : ι => EuclideanSpace ℂ κ) i
    (EuclideanSpace.single j (1 : ℂ)) f).trans ?_
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rfl

end Copies

variable {τ : EquivariantTwist}

/-- The phases of the blocks do not depend on the topology of the space. -/
lemma blockPhase_discrete (m : Type) (e : τ.extension.carrier) (x : τ.space)
    (j : (τ.sym ⧸ τ.kernel) × m) : blockPhase τ.discrete m e x j = blockPhase τ m e x j := by
  obtain ⟨n, z, h⟩ := exists_lift_mul_inl τ (cosetStep_mem τ j.1 e)
  refine congrArg (cjNum _) ?_
  show kernelPhase τ.discrete (cosetStep τ j.1 e) _ = _
  rw [h]
  exact (kernelPhase_eq τ.discrete n z _).trans (kernelPhase_eq τ n z _).symm

namespace LocalHilbertBundle

variable (E : LocalHilbertBundle τ)

/-- The vectors induced from a continuous section are continuous. -/
lemma continuous_inducedVectors [Fintype (τ.discrete.sym ⧸ τ.discrete.kernel)]
    {s : τ.space → E.fiber} (hs : Continuous fun x => (⟨x, s x⟩ : Total τ.space E.fiber))
    (j : (τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ)) :
    Continuous fun x => (⟨x, E.inducedVectors (fun _ : Fin 1 => s (basePoint τ j.1 x)) x j⟩ :
      Total τ.space E.fiber) := by
  set r := Complex.ofReal (TwistedHilbertBundle.blockScale τ.discrete)
  have e (x : τ.discrete.space) (v : E.fiber) : (r * (1 / 2)) • v +
      (r * (1 / 2) * FreeFermion.sgn j.2.2) • E.grading x v = r • E.half j.2.2 x v := by
    rw [TwistedHilbertBundle.half_apply, smul_smul, smul_add, smul_smul]
  have h := (continuous_comb_section E.exists_chart hs (E.continuous_grading.comp hs)).congr
    fun x => congrArg (TotalSpace.mk x) (e x (s x))
  exact ((E.continuous_op (cosetSec τ j.1)).comp (h.comp (basePoint τ j.1).continuous)).congr
    fun x => congrArg₂ (fun y (v : E.fiber) => (⟨y, v⟩ : Total τ.space E.fiber))
      (TwistedHilbertBundle.act_basePoint (τ := τ.discrete) j.1 x) (E.op_ofReal_smul _ _ _ _)

/-- **Locally trivial twisted Hilbert bundles embed in product bundles.** -/
theorem exists_embedding [T2Space τ.space] [ParacompactSpace τ.space] [τ.kernel.FiniteIndex] :
    ∃ (H : TwistedHilbertBundle τ) (κ : E.Embedding H), Continuous fun p : τ.space × H.fiber =>
      (⟨p.1, (κ.toFun p.1).adjoint p.2⟩ : Total τ.space E.fiber) := by
  classical
  let i₁ : Fintype (τ.sym ⧸ τ.kernel) := Subgroup.fintypeQuotientOfFiniteIndex
  let i₂ : Fintype (τ.discrete.sym ⧸ τ.discrete.kernel) := i₁
  obtain ⟨ι, s, hs, hs'⟩ := exists_sections E.exists_chart
  let κ : τ.space → E.fiber →L[ℂ]
    Copies ι (EuclideanSpace ℂ ((τ.sym ⧸ τ.kernel) × (Fin 1 × ℤˣ))) := E.embedAt hs'
  have h₁ (x v) : ‖κ x v‖ = ‖v‖ := E.norm_embedAt hs' x v
  have h₂ := continuous_of_dense E.exists_chart h₁ Copies.dense_span_single_single (by
    rintro _ ⟨i, j, rfl⟩
    refine (E.continuous_inducedVectors (hs i) j).congr fun x => congrArg (TotalSpace.mk x) ?_
    refine ext_inner_right ℂ fun v => (E.embedReal_apply hs' x v i j).symm.trans ?_
    rw [ContinuousLinearMap.adjoint_inner_left, Copies.inner_single_single]
    rfl)
  refine ⟨(TwistedHilbertBundle.induced τ).copiesOn ι, ⟨κ, ⟨fun e x v => ?_, fun x v => ?_⟩, h₁,
    h₂.1⟩, h₂.2⟩
  · exact TwistedHilbertBundle.eq_induced_op fun i j => (E.embedAt_op hs' e x v i j).trans
      (congrArg (· * _) (blockPhase_discrete (τ := τ) _ e x j))
  · exact TwistedHilbertBundle.eq_induced_grading (E.embedAt_grading hs' x v)

end LocalHilbertBundle

end FurtherNotions

/-
Localised perturbations of a vertex of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.LocalisedTerms
import Canon.Lemmas.FurtherProofs.SingularCube.VertexTerms

/-!
# Localised perturbations of a vertex

The perturbations in the space at a vertex of a cube of resolutions can be localised at almost all
times of a path of connections over the slice.

## Main result

* `FurtherProofs.SingularCube.VertexSlice.HasTerms.areLocalisable`
-/

open Set SingularInstanton
open scoped Manifold

noncomputable section

namespace FurtherProofs

open Orbifold SingularCube

/-- Finite combinations of the terms are the values of finite combinations of the coefficients. -/
theorem Orbifold.TermSpace.exists_value_eq {N : SliceDatum (𝓡 3)} (V : TermSpace N) (c : ℕ →₀ ℝ) :
    ∃ x ∈ Submodule.span ℝ (range fun k => lp.single 1 k (1 : ℝ)), ∀ A, V.value 0 x A =
      Finsupp.linearCombination ℝ (fun k => (V.term k).toFun A) c := by
  refine ⟨∑ k ∈ c.support, (c k * V.weight k) • lp.single 1 k 1, Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), fun A => funext fun y => ?_⟩
  have h1 (k : ℕ) : (∑ j ∈ c.support, (c j * V.weight j) • lp.single 1 j 1 : SumSpace) k =
      c k * V.weight k := by
    refine (congrFun (lp.coeFn_sum _ _) k).trans ((Finset.sum_apply k _ _).trans ?_)
    simpa [Pi.single_apply] using Or.inl
  rw [TermSpace.value, zero_smul, zero_add, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, tsum_eq_sum (s := c.support) fun k hk => ?_]
  · exact Finset.sum_congr rfl fun k _ => by
      rw [h1, mul_div_cancel_right₀ _ (NNReal.coe_pos.2 (V.weight_pos k)).ne']
      rfl
  · rw [h1, Finsupp.notMem_support_iff.1 hk, zero_mul, zero_div, zero_smul]

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o} {K : FloerSlice}
  {s : P.Crossing → Fin 2} {S : SingularCube.VertexSlice X K s} {V : TermSpace K.datum}
  {F : ℕ → Form → ℝ} {C : ℕ → ℝ}

/-- **The perturbations of a vertex** can be localised. -/
theorem SingularCube.VertexSlice.HasTerms.areLocalisable (h : S.HasTerms V F C) :
    SliceTerm.AreLocalisable {S' : SliceTerm K.datum.bundle |
      ∃ x ∈ Submodule.span ℝ (range fun k => lp.single 1 k (1 : ℝ)), ∀ A,
        K.datum.bundle.IsConnection A → S'.toFun A = V.value 0 x A} := by
  have := S.compactSpace
  have := K.connectedSpace
  obtain ⟨U, o, e, A₀, P, he, hd, hP⟩ := h.exists_areDense
  obtain ⟨_, hg⟩ := S.isTurn.exists_sliceTerm
  choose g _ _ _ hg using hg
  refine S.isTurn.areLocalisable (hd.areLocalisable he) fun S₁ ⟨c, hc⟩ => ?_
  obtain ⟨x, hx', hx⟩ := V.exists_value_eq c
  refine ⟨g S₁, ⟨x, hx', S.isTurn.carry.surjective.forall.2 fun A hA => funext fun y => ?_⟩,
    fun A _ => hg S₁ A⟩
  rw [hg, hx, hc A (S.isTurn.isConnection_carry.1 hA)]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, hP]

end FurtherProofs

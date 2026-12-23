/-
Regular functions on a power of a linear algebraic group.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct
import Canon.FockRosly.Bracket
import Canon.Lemmas.DefectTQFT.FockRosly.FunctionFamilies

/-!
# Regular functions on a power of a group

The algebra of regular functions on the power `G^E` of a linear algebraic group, for a finite set
`E`, is the tensor power of the algebra of regular functions on `G`.

## Main results

* `LinearAlgebraicGroup.exists_piTensorProduct_algEquiv`
-/

open TensorProduct PiTensorProduct DefectTQFT.FockRosly

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- **`O(G^E)` is the tensor power of `O(G)`.**  For a finite set `E` there is an isomorphism of
algebras of `⨂ O(G)`, one factor for each element of `E`, with `powerRegularFunctions G E`, which
sends the tensor of the functions `f e` to the function `g ↦ ∏ f e (g e)`. -/
theorem exists_piTensorProduct_algEquiv {E : Type*} [Fintype E] {O : Subalgebra ℂ (G → ℂ)}
    (hO : ∀ f, f ∈ O ↔ ∃ F ∈ regularFunctions n ℂ, ∀ g : G, f g = F g) :
    ∃ Φ : (⨂[ℂ] _ : E, O) ≃ₐ[ℂ] powerRegularFunctions G E,
      ∀ (f : E → O) (g : E → G), (Φ (tprod ℂ f) : (E → G) → ℂ) g = ∏ e, (f e : G → ℂ) (g e) := by
  classical
  let m : MultilinearMap ℂ (fun _ : E => O) ((E → G) → ℂ) :=
    MultilinearMap.pi fun g => (MultilinearMap.mkPiAlgebra ℂ E ℂ).compLinearMap fun e =>
      (LinearMap.proj (g e)).comp O.val.toLinearMap
  have hm : ∀ f g, m f g = ∏ e, (f e : G → ℂ) (g e) := fun f g => rfl
  let μ : (⨂[ℂ] _ : E, O) →ₐ[ℂ] ((E → G) → ℂ) := liftAlgHom m
    (funext fun g => by simp [hm]) fun x y => funext fun g => by
      simp [hm, Finset.prod_mul_distrib]
  have hμ : ∀ f g, μ (tprod ℂ f) g = ∏ e, (f e : G → ℂ) (g e) := fun f g => by
    simp [μ, hm]
  have hinj : Function.Injective μ := by
    let b := Module.Basis.ofVectorSpace ℂ O
    have hb : LinearIndependent ℂ fun i => (b i : G → ℂ) :=
      b.linearIndependent.map' O.val.toLinearMap
        (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    let B := Basis.piTensorProduct fun _ : E => b
    have hB : ∀ J, μ (B J) = prodFun fun e => (b (J e) : G → ℂ) := fun J => funext fun g => by
      rw [Basis.piTensorProduct_apply, hμ]
      rfl
    have key : ∀ t, Finsupp.linearCombination ℂ
        (fun J : E → _ => prodFun fun e => (b (J e) : G → ℂ)) (B.repr t) = μ t := fun t => by
      conv_rhs => rw [← B.linearCombination_repr t]
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
        Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun J _ => by rw [map_smul, hB]
    exact fun t t' h => B.repr.injective
      (linearIndependent_prodFun hb ((key t).trans (h.trans (key t').symm)))
  have hrange : μ.range = powerRegularFunctions G E := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨t, rfl⟩
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        have h : μ (tprod ℂ f) = ∏ e, fun g : E → G => (f e : G → ℂ) (g e) := funext fun g => by
          rw [hμ, Finset.prod_apply]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, h]
        refine Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun e _ => ?_) r
        obtain ⟨F, hF, h⟩ := (hO _).1 (f e).2
        exact Algebra.subset_adjoin ⟨(e, ⟨F, hF⟩), funext fun g => (h (g e)).symm⟩
      | add x y hx hy => simpa using add_mem hx hy
    · rintro _ ⟨⟨e, F⟩, rfl⟩
      let f : O := ⟨fun g => (F : GL n ℂ → ℂ) g, (hO _).2 ⟨F, F.2, fun g => rfl⟩⟩
      refine ⟨tprod ℂ (Function.update 1 e f), funext fun g => ?_⟩
      change μ _ g = _
      rw [hμ, Finset.prod_eq_single e (fun e' _ h => by simp [h]) (by simp)]
      simp [f]
  exact ⟨(AlgEquiv.ofInjective μ hinj).trans (Subalgebra.equivOfEq _ _ hrange), hμ⟩

end LinearAlgebraicGroup

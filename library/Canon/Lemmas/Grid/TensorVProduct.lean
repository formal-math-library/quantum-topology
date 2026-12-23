import Canon.Grid.TensorV
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The tensor product with the modules `V_c`

The module `V_c` of a component `c` of the link of a grid diagram is free on two generators, here
the functions on the truth values: the generator at `false` has bidegree `(0, 0)`, that at `true`
has Maslov grading `-1` and Alexander multi-grading minus the basis vector of `c`.  The summands
`Grid.Diagram.tensorV` form the tensor product of a bigraded module with copies of these modules:
products of homogeneous elements lie in the sum of their degrees.

## Main results

* `Grid.Diagram.exists_tensorV_equiv_tensorProduct`
* `Grid.Diagram.exists_hatTensorV_equiv_tensorProduct`
-/

open DirectSum TensorProduct

/-- A tensor product of a graded module with a module with a basis of homogeneous elements: the
summand of degree `p` is the product over the basis of the summands of degree `p` minus that of the
element. -/
theorem exists_directSum_pi_equiv_tensorProduct {k : Type*} [CommRing k] {D τ : Type*} [AddGroup D]
    [DecidableEq D] [Fintype τ] [DecidableEq τ] (H : D → Type*) [∀ q, AddCommGroup (H q)]
    [∀ q, Module k (H q)] (δ : τ → D) {W : Type*} [AddCommGroup W] [Module k W]
    (b : Module.Basis τ k W) :
    ∃ Φ : (⨁ p, ∀ T, H (p + δ T)) ≃ₗ[k] (⨁ q, H q) ⊗[k] W, ∀ p T (h : H (p + δ T)),
      Φ (lof k D (fun p => ∀ T, H (p + δ T)) p (Pi.single T h)) =
        lof k D H (p + δ T) h ⊗ₜ[k] b T := by
  let f : (⨁ p, ∀ T, H (p + δ T)) →ₗ[k] (⨁ q, H q) ⊗[k] W :=
    toModule k D _ fun p => LinearMap.lsum k (fun T => H (p + δ T)) k fun T =>
      (TensorProduct.mk k _ W).flip (b T) ∘ₗ lof k D H (p + δ T)
  have hf (p T) (h : H (p + δ T)) : f (lof k D (fun p => ∀ T, H (p + δ T)) p (Pi.single T h)) =
      lof k D H (p + δ T) h ⊗ₜ[k] b T := by
    simp only [f, toModule_lof, LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Fintype.sum_eq_single T fun c hc => by rw [Pi.single_eq_of_ne hc, map_zero, zero_tmul],
      Pi.single_eq_same]
  have key (p T) : DirectSum.component k D H (p + δ T) ∘ₗ Finsupp.lapply T ∘ₗ
      (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap ∘ₗ f =
        LinearMap.proj T ∘ₗ DirectSum.component k D (fun p => ∀ T, H (p + δ T)) p := by
    refine DirectSum.linearMap_ext k fun p' => LinearMap.pi_ext fun T' h => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hf,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul, Finsupp.lapply_apply,
      Finsupp.mapRange_apply, Module.Basis.repr_self, Finsupp.single_apply, LinearMap.proj_apply]
    obtain rfl | hp := eq_or_ne p' p
    · obtain rfl | hT := eq_or_ne T' T
      · rw [if_pos rfl, one_smul, component.lof_self, component.lof_self, Pi.single_eq_same]
      · rw [if_neg hT, zero_smul, map_zero, component.lof_self, Pi.single_eq_of_ne hT.symm]
    · rw [component.of k (M := fun p => ∀ T, H (p + δ T)), dif_neg hp, Pi.zero_apply]
      split_ifs with hT
      · subst hT
        rw [one_smul, component.of, dif_neg fun e => hp (add_right_cancel e)]
      · rw [zero_smul, map_zero]
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · refine (injective_iff_map_eq_zero f).2 fun x hx => DFinsupp.ext fun p => funext fun T => ?_
    have := LinearMap.congr_fun (key p T) x
    simpa [hx] using (show x p T = _ from this.symm)
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro y -
    induction y with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem hy hz
    | tmul v w =>
      rw [← b.sum_repr w, tmul_sum]
      refine sum_mem fun T _ => ?_
      rw [tmul_smul]
      refine Submodule.smul_mem _ _ ?_
      induction v using DirectSum.induction_on with
      | zero => rw [zero_tmul]; exact zero_mem _
      | of q h =>
        obtain ⟨p, rfl⟩ : ∃ p, q = p + δ T := ⟨q - δ T, (sub_add_cancel _ _).symm⟩
        exact ⟨_, hf p T h⟩
      | add v v' hv hv' => rw [add_tmul]; exact add_mem hv hv'

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n)

/-- **The summands of the tensor product with the modules `V_c` form the tensor product**: products
of homogeneous elements lie in the sum of their degrees. -/
theorem exists_tensorV_equiv_tensorProduct (k : Type*) [CommRing k]
    (H : ℤ → (G.Component → ℚ) → ModuleCat k) (m : G.Component → ℕ) :
    ∃ Φ : (⨁ p : ℤ × (G.Component → ℚ), G.tensorV k H m p.1 p.2) ≃ₗ[k]
        (⨁ q : ℤ × (G.Component → ℚ), H q.1 q.2) ⊗[k]
          (⨂[k] _ : (Σ c : G.Component, Fin (m c)), (Bool → k)),
      ∀ (p : ℤ × (G.Component → ℚ)) (T : Finset (Σ c : G.Component, Fin (m c)))
        (h : H (p.1 + T.card) (p.2 + ∑ x ∈ T, Pi.single x.1 1)),
        Φ (lof k _ (fun p : ℤ × (G.Component → ℚ) => G.tensorV k H m p.1 p.2) p
            (Pi.single T h : ∀ T : Finset (Σ c : G.Component, Fin (m c)),
              H (p.1 + T.card) (p.2 + ∑ x ∈ T, Pi.single x.1 1))) =
          lof k _ (fun q : ℤ × (G.Component → ℚ) => H q.1 q.2)
              (p.1 + T.card, p.2 + ∑ x ∈ T, Pi.single x.1 1) h ⊗ₜ[k]
            (⨂ₜ[k] x, Pi.single (decide (x ∈ T)) 1) := by
  classical
  let e : (∀ _ : (Σ c : G.Component, Fin (m c)), Bool) ≃ Finset (Σ c : G.Component, Fin (m c)) :=
    { toFun f := Finset.univ.filter fun x => f x
      invFun T x := decide (x ∈ T)
      left_inv f := funext fun x => by simp
      right_inv T := Finset.ext fun x => by simp }
  let b := (Basis.piTensorProduct fun _ : (Σ c : G.Component, Fin (m c)) =>
    Pi.basisFun k Bool).reindex e
  obtain ⟨Φ, hΦ⟩ := exists_directSum_pi_equiv_tensorProduct (k := k)
    (fun q : ℤ × (G.Component → ℚ) => H q.1 q.2)
    (fun T : Finset (Σ c : G.Component, Fin (m c)) =>
      ((T.card, ∑ x ∈ T, Pi.single x.1 1) : ℤ × (G.Component → ℚ))) b
  refine ⟨Φ, fun p T h => (hΦ p T h).trans ?_⟩
  congr 1
  simp [b, e]

/-- **The modules `Grid.Diagram.hatTensorV` form the tensor product of the hat homology with
`n_c - 1` copies of every `V_c`**: products of homogeneous elements lie in the sum of their
degrees. -/
theorem exists_hatTensorV_equiv_tensorProduct (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (u : G.Component → Fin n) (hu : ∀ c, G.comp (u c) = c) :
    ∃ Φ : (⨁ p : ℤ × (G.Component → ℚ), G.hatTensorV k S u hu p.1 p.2) ≃ₗ[k]
        (⨁ q : ℤ × (G.Component → ℚ), G.gridHomology k S (Finset.univ.image u) q.1 q.2) ⊗[k]
          (⨂[k] _ : (Σ c : G.Component, Fin (G.numO c - 1)), (Bool → k)),
      ∀ (p : ℤ × (G.Component → ℚ)) (T : Finset (Σ c : G.Component, Fin (G.numO c - 1)))
        (h : G.gridHomology k S (Finset.univ.image u) (p.1 + T.card)
          (p.2 + ∑ x ∈ T, Pi.single x.1 1)),
        Φ (lof k _ (fun p : ℤ × (G.Component → ℚ) => G.hatTensorV k S u hu p.1 p.2) p
            (Pi.single T h : ∀ T : Finset (Σ c : G.Component, Fin (G.numO c - 1)),
              G.gridHomology k S (Finset.univ.image u) (p.1 + T.card)
                (p.2 + ∑ x ∈ T, Pi.single x.1 1))) =
          lof k _ (fun q : ℤ × (G.Component → ℚ) =>
              G.gridHomology k S (Finset.univ.image u) q.1 q.2)
              (p.1 + T.card, p.2 + ∑ x ∈ T, Pi.single x.1 1) h ⊗ₜ[k]
            (⨂ₜ[k] x, Pi.single (decide (x ∈ T)) 1) :=
  G.exists_tensorV_equiv_tensorProduct k _ _

end Grid.Diagram

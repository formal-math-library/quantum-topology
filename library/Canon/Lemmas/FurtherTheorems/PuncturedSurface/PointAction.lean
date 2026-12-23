/-
The action of the points of a reductive group on its functions.
-/
import Canon.CharacterStack.Points
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.InvariantTheory.Comodule.Reduction
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.Minors
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.WeightVectors

/-!
# The action of the points on the functions

A point `g` of a connected reductive group acts on its functions by `f ↦ f (· g)`.

## Main definitions and results

* `FurtherTheorems.PuncturedSurface.act`: the action.
* `FurtherTheorems.PuncturedSurface.exists_translate_eq_act`: it stays in the subspaces that are stable
  under the Lie algebra.
* `FurtherTheorems.PuncturedSurface.apply_eq_zero_of_minors`: a point lies in a connected subgroup when
  it stabilises the lines that the subgroup stabilises.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus AffineGroup

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- The action passes to the function in a coefficient of the regular representation. -/
theorem rightAct_regularCoeff (t ψ : Module.Dual ℂ (ClassicalFunctions G))
    (f : ClassicalFunctions G) :
    rightAct G t (regularCoeff ψ f) = regularCoeff ψ (rightAct G t f) :=
  functional_injective G <| LinearMap.ext fun a => by
    rw [functional_regularCoeff, ← evalAt_apply, ← apply_regularCoeff, regularCoeff_evalAt,
      apply_regularCoeff, LinearMap.comp_apply]

/-- The action `f ↦ f (· g)` of a point on the functions. -/
def act (g : Points ℂ (ClassicalFunctions G) ℂ) : Module.End ℂ (ClassicalFunctions G) :=
  rightAct G g.hom.toLinearMap

/-- The action of a point passes to the function in a coefficient of the regular representation. -/
theorem act_regularCoeff (g : Points ℂ (ClassicalFunctions G) ℂ)
    (ψ : Module.Dual ℂ (ClassicalFunctions G)) (f : ClassicalFunctions G) :
    act g (regularCoeff ψ f) = regularCoeff ψ (act g f) :=
  rightAct_regularCoeff _ ψ f

/-- A point acts on the functions by ring maps: products. -/
theorem act_mul (g : Points ℂ (ClassicalFunctions G) ℂ) (f f' : ClassicalFunctions G) :
    act g (f * f') = act g f * act g f' :=
  RightComodule.IsAlgebraCoaction.reynolds_point_mul
    ⟨Bialgebra.comul_one, Bialgebra.comul_mul⟩ g.hom f f'

/-- A point acts on the functions by ring maps: the unit. -/
theorem act_map_one (g : Points ℂ (ClassicalFunctions G) ℂ) :
    act g (1 : ClassicalFunctions G) = 1 := by
  have hP : (RightComodule.self ℂ (ClassicalFunctions G)).IsAlgebraCoaction :=
    ⟨Bialgebra.comul_one, Bialgebra.comul_mul⟩
  exact (hP.point_apply g.hom 1).symm.trans (map_one _)

/-- The value at a product of points. -/
theorem hom_mul_apply (g g' : Points ℂ (ClassicalFunctions G) ℂ) (f : ClassicalFunctions G) :
    (g * g').hom f = g.hom (act g' f) := by
  rw [Points.mul_hom, act, rightAct, RightComodule.reynolds_apply]
  change Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map g.hom g'.hom
    (Coalgebra.comul f)) = g.hom (TensorProduct.rid ℂ _ (g'.hom.toLinearMap.lTensor _
      (Coalgebra.comul f)))
  generalize Coalgebra.comul (R := ℂ) f = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- A product of points acts by the composite. -/
theorem act_mul_apply (g g' : Points ℂ (ClassicalFunctions G) ℂ) (f : ClassicalFunctions G) :
    act (g * g') f = act g (act g' f) :=
  functional_injective G <| LinearMap.ext fun a => by
    have h : ∀ (k : Points ℂ (ClassicalFunctions G) ℂ) (f : ClassicalFunctions G),
        functional G (act k f) a = k.hom (regularCoeff (evalAt G a) f) := fun k f =>
      (apply_regularCoeff k.hom.toLinearMap (evalAt G a) f).symm
    rw [h, h, hom_mul_apply, act_regularCoeff]

/-- The unit acts as the identity. -/
theorem act_one (f : ClassicalFunctions G) : act (1 : Points ℂ (ClassicalFunctions G) ℂ) f = f :=
  (RightComodule.self ℂ (ClassicalFunctions G)).rid_lTensor_counit_coact f

/-- A point and its inverse act inversely to each other. -/
theorem act_inv_act (g : Points ℂ (ClassicalFunctions G) ℂ) (f : ClassicalFunctions G) :
    act g⁻¹ (act g f) = f := by
  rw [← act_mul_apply, inv_mul_cancel, act_one]

/-- The value at a point. -/
theorem functional_act_one (g : Points ℂ (ClassicalFunctions G) ℂ) (f : ClassicalFunctions G) :
    functional G (act g f) 1 = g.hom f := by
  have h := hom_mul_apply 1 g f
  rw [one_mul, Points.one_hom_apply] at h
  exact h.symm

/-- The action of a point on a function is that of an element of `U(𝔤)`, which depends on the
function. -/
theorem exists_translate_eq_act (g : Points ℂ (ClassicalFunctions G) ℂ)
    (f : ClassicalFunctions G) : ∃ a, translate G a f = act g f := by
  have hN : (RightComodule.self ℂ (ClassicalFunctions G)).IsStable
      (LinearMap.range (LinearMap.applyₗ (R := ℂ) f ∘ₗ (translate G).toLinearMap)) := by
    refine (isStable_iff_forall_translate G _).2 ?_
    rintro a _ ⟨b, rfl⟩
    exact ⟨a * b, by simp⟩
  exact hN.reynolds_mem g.hom.toLinearMap ⟨1, by simp⟩

/-- **Chevalley's criterion**: a point lies in the connected subgroup whose Lie algebra contains the
Cartan subalgebra and the vectors `y i` when it preserves the lines of highest weight for the
`y i`. -/
theorem apply_eq_zero_of_minors {S : Subalgebra ℂ (G.envelopingAlgebra ℂ)}
    (hS : ∀ μ, ι G ℂ (lieAlgebra.h G ℂ μ) ∈ S) {y : I → G.lieAlgebra ℂ} {β : I → Λ}
    (hβ : ∀ i, β i ≠ 0) (hyS : ∀ i, ι G ℂ (y i) ∈ S)
    (hy : ∀ i z, ∀ f ∈ weightSpace G ℂ (translate G) z,
      translate G (ι G ℂ (y i)) f ∈ weightSpace G ℂ (translate G) (z + β i))
    {g : Points ℂ (ClassicalFunctions G) ℂ}
    (hg : ∀ x, ∀ D ∈ weightSpace G ℂ (translate G) x, (∀ i, translate G (ι G ℂ (y i)) D = 0) →
      functional G D 1 = 0 → g.hom D = 0)
    {f : ClassicalFunctions G} (hf : ∀ a ∈ S, functional G f a = 0) : g.hom f = 0 := by
  obtain ⟨W, hfW, hW, hWs⟩ := (RightComodule.self ℂ (ClassicalFunctions G)).exists_finite_stable f
  let P : Submodule ℂ (ClassicalFunctions G) := ⨅ a ∈ S, LinearMap.ker (evalAt G a)
  have hP : ∀ u, u ∈ P ↔ ∀ a ∈ S, functional G u a = 0 := fun u => by
    simp [P, Submodule.mem_iInf, evalAt_apply]
  have hst : ∀ s ∈ S, ∀ u ∈ W ⊓ P, translate G s u ∈ W ⊓ P := fun s hs u hu =>
    ⟨(isStable_iff_forall_translate G W).1 hWs s u hu.1, (hP _).2 fun a ha => by
      rw [functional_translate]
      exact (hP u).1 hu.2 _ (mul_mem ha hs)⟩
  have hfin : Module.Finite ℂ (W ⊓ P : Submodule ℂ (ClassicalFunctions G)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨n, w, x, θ, hw, hθw, hθ, hsum⟩ := exists_weightBasis (iSup_weightSpace_translate G)
    (W ⊓ P) fun μ => hst _ (hS μ)
  have key : ∀ j, g.hom (w j) = 0 := fun j => by
    let ψ : Fin n → Module.Dual ℂ (ClassicalFunctions G) :=
      Function.update (fun i => θ i ∘ₗ act g⁻¹) j (evalAt G 1)
    have hψ : ∀ i k, i ≠ j → ψ i (act g (w k)) = if i = k then 1 else 0 := fun i k hij => by
      simp only [ψ, Function.update_of_ne hij, LinearMap.comp_apply, act_inv_act, hθw]
    have hψj : ψ j = evalAt G 1 := Function.update_self ..
    have h := hg _ _ (regularMinor_mem_weightSpace ψ fun k => (hw k).2)
      (fun i => translate_regularMinor_eq_zero ψ (fun k => (hw k).2) hθ (hβ i) (hy i)
        fun k => hsum _ (hst _ (hyS i) _ (hw k).1)) ?_
    · rw [apply_regularMinor] at h
      have hM : (Matrix.of fun i k => ψ i (rightAct G g.hom.toLinearMap (w k))) =
          (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j fun k => g.hom (w k) := by
        ext i k
        by_cases hij : i = j
        · subst hij
          rw [Matrix.updateRow_self, Matrix.of_apply, hψj]
          exact functional_act_one g (w k)
        · rw [Matrix.updateRow_ne hij, Matrix.of_apply, Matrix.one_apply]
          exact hψ i k hij
      rwa [hM, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one,
        Module.End.one_apply] at h
    · rw [← act_one (regularMinor ψ w), functional_act_one, apply_regularMinor]
      refine Matrix.det_eq_zero_of_row_eq_zero j fun k => ?_
      rw [Matrix.of_apply, hψj]
      exact (congrArg (functional G · 1) (act_one (w k))).trans ((hP _).1 (hw k).1.2 1 S.one_mem)
  rw [← hsum f ⟨hfW, (hP f).2 hf⟩, map_sum, Finset.sum_eq_zero]
  exact fun j _ => by rw [map_smul, key, smul_zero]

end FurtherTheorems.PuncturedSurface

end

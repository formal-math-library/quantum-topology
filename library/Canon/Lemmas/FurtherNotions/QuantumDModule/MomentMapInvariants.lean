/-
The action through a quantum moment map on a tensor product, and the operators that commute with
it.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.FurtherNotions.QuantumDModule.MomentMapCommute
import Canon.Lemmas.QuantumGroup.EllipticTowerSites
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion.ActOn

/-!
# The action through a quantum moment map on `Z ⊗ M`

Let `U'` be a comodule algebra over a Hopf algebra `U` and `β` an action of `U'` on a space `M`.
Then `U'` acts on `Z ⊗ M` for every module `Z` over `U`, by `x₁ ⊗ x₂` (`coactAction`).

* `coactAction_tensor`: on `(P ⊗ V) ⊗ M` it is the action on `P ⊗ (V ⊗ M)`.
* `coactAction_comp_rTensor`: it commutes with the endomorphisms of the module `Z`.
* `commute_coactAction_lTensor`: an operator on `V ⊗ M` that commutes with it does so next to `P`.
* `commute_coactAction_actOn`: if `β` is the action through a quantum moment map `U' → D`, it
  commutes with every equivariant matrix over `D` on `V` and `M`.
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius FurtherTheory Hopf

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U U' : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring U'] [Algebra k U']
  (δ : Bialgebra.ComoduleAlgebra k U U') {M : Type*} [AddCommGroup M] [Module k M]

/-- The action of a comodule algebra `U'` on `Z ⊗ M`: `x₁` acts on `Z` and `x₂` on `M`. -/
def coactAction (β : U' →ₐ[k] Module.End k M) (Z : Hopf.FDRep k U) :
    U' →ₐ[k] Module.End k (Z.V ⊗[k] M) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map Z.ρ β).comp δ.coact)

/-- The action on `(P ⊗ V) ⊗ M` is that on `P ⊗ (V ⊗ M)`. -/
theorem coactAction_tensor (β : U' →ₐ[k] Module.End k M) (P V : Hopf.FDRep k U) (x : U') :
    coactAction δ β (P.tensor V) x = (TensorProduct.assoc k P.V V.V M).symm.conj
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map P.ρ (coactAction δ β V) (δ.coact x))) := by
  let a : Module.End k (P.V ⊗[k] (V.V ⊗[k] M)) →ₗ[k] Module.End k ((P.V ⊗[k] V.V) ⊗[k] M) :=
    (TensorProduct.assoc k P.V V.V M).symm.conj.toLinearMap
  let G : U ⊗[k] (U ⊗[k] U') →ₗ[k] Module.End k ((P.V ⊗[k] V.V) ⊗[k] M) :=
    a ∘ₗ ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
      (Algebra.TensorProduct.map P.ρ ((Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
        (Algebra.TensorProduct.map V.ρ β)))).toLinearMap
  have h₁ : ∀ z : U ⊗[k] U', G (δ.coact.toLinearMap.lTensor U z) =
      a (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map P.ρ (coactAction δ β V) z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u y => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have h₂ : ∀ z : U ⊗[k] U',
      G (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map (P.tensor V).ρ β z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul u y =>
      have e : ∀ w : U ⊗[k] U, G (TensorProduct.assoc k U U U' (w ⊗ₜ[k] y)) =
          Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
            (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
              (Algebra.TensorProduct.map P.ρ V.ρ w) ⊗ₜ[k] β y) := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, hz, hw]
        | tmul b c => exact TensorProduct.ext_threefold fun p v m => rfl
      rw [LinearMap.rTensor_tmul, e]
      rfl
  have h := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at h
  exact (h₂ (δ.coact x)).symm.trans ((congrArg G h).trans (h₁ (δ.coact x)))

/-- The action commutes with the homomorphisms of the module `Z`. -/
theorem coactAction_comp_rTensor (β : U' →ₐ[k] Module.End k M) {Z Z' : Hopf.FDRep k U}
    {f : Z.V →ₗ[k] Z'.V} (hf : IsRepHom Z.ρ Z'.ρ f) (x : U') :
    f.rTensor M ∘ₗ coactAction δ β Z x = coactAction δ β Z' x ∘ₗ f.rTensor M := by
  change f.rTensor M ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map Z.ρ β (δ.coact x)) =
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map Z'.ρ β (δ.coact x)) ∘ₗ f.rTensor M
  generalize δ.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  | tmul u y =>
    exact TensorProduct.ext' fun z m =>
      congrArg (· ⊗ₜ[k] β y m) (LinearMap.congr_fun (hf u) z)

/-- An operator on `V ⊗ M` that commutes with the action does so next to a factor `P`. -/
theorem commute_coactAction_lTensor (β : U' →ₐ[k] Module.End k M) (P V : Hopf.FDRep k U)
    {T : Module.End k (V.V ⊗[k] M)} (h : ∀ y, Commute (coactAction δ β V y) T) (x : U') :
    Commute (coactAction δ β (P.tensor V) x)
      ((TensorProduct.assoc k P.V V.V M).symm.conj (T.lTensor P.V)) := by
  rw [coactAction_tensor]
  have e : ∀ z : U ⊗[k] U', Commute (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map P.ρ (coactAction δ β V) z)) (T.lTensor P.V) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add]; exact hz.add_left hw
    | tmul u y =>
      exact TensorProduct.ext' fun p w =>
        congrArg (P.ρ u p ⊗ₜ[k] ·) (LinearMap.congr_fun (h y).eq w)
  exact (e (δ.coact x)).map ((TensorProduct.assoc k P.V V.V M).symm.conjAlgEquiv k).toAlgHom

variable {D : Type*} [Ring D] [Algebra k D] (A : Bialgebra.ModuleAlgebra k U D) (μ : U' →ₐ[k] D)
  (hμ : ∀ x a, μ x * a = LinearMap.mul' k D
    (TensorProduct.map (A.act.toLinearMap.flip a) μ.toLinearMap (δ.coact x)))
  (α : D →ₐ[k] Module.End k M)

include hμ

/-- An equivariant matrix on `V` commutes, as an operator on `V ⊗ M`, with the action through a
quantum moment map. -/
theorem commute_coactAction_actOn (V : Hopf.FDRep k U) {t : Module.End k V.V ⊗[k] D}
    (ht : IsConjugated (actionHom A) (AlgHom.id k D) V.ρ t) (x : U') :
    Commute (coactAction δ (α.comp μ) V x) (actOn k V.V D α t) := by
  have e : ∀ z : U ⊗[k] U', Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map V.ρ (α.comp μ) z) =
        actOn k V.V D α (Algebra.TensorProduct.map V.ρ μ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u y => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  exact (congrArg (Commute · (actOn k V.V D α t)) (e (δ.coact x))).mpr
    ((commute_map_coact A δ μ hμ V.ρ ht x).map (actOn k V.V D α))

end FurtherNotions.QuantumDModule

end

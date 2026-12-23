/-
The Drinfeld morphism, traces and the matrix `s` in the category of finite-dimensional
representations of a Hopf algebra with a braiding given by a two-tensor.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.FDRepDual
import Canon.Lemmas.Hopf.RepDrinfeld
import Canon.TensorCat.Ribbon

/-!
# The Drinfeld morphism and the traces of `Hopf.FDRep` for a braiding given by a two-tensor

Let `A` be a Hopf algebra over a field `k` and let the category `Hopf.FDRep k A` of its
finite-dimensional representations carry a braiding whose components are given by a two-tensor
`R = ∑ α ⊗ β`: `c_{M,N} (x ⊗ y) = ∑ β y ⊗ α x`, the action of `R` followed by the exchange of
the factors.  This is the braiding attached to a universal R-matrix; the statements below take
the braiding as an instance and this description of its components as a hypothesis, so that
they apply to every construction of it.  With `u = ∑ S(β) α` the Drinfeld element of `R`:

* `Hopf.FDRep.drinfeldMorphism_val_of_braiding`: the Drinfeld morphism `M ⟶ M**` of the braided
  category is the action of `u` followed by the canonical map to the double dual;
* `Hopf.FDRep.ribbonTrace_eq_of_braiding`: the trace of `f` with respect to an automorphism `θ`
  of the identity functor is the trace of `u ∘ θ_M ∘ f`;
* `Hopf.FDRep.ribbonTrace_eq_quantumTrace_of_braiding`,
  `Hopf.FDRep.ribbonDim_eq_quantumDim_of_braiding`: when `θ` acts on `M` as an element `w` of
  `A`, trace and dimension are the quantum trace and the quantum dimension at `u w`; for the
  twist of a ribbon element `v`, which acts as `v⁻¹`, this is the balancing element `u v⁻¹`;
* `Hopf.FDRep.sPairing_eq_of_braiding`: the trace of the double braiding of `X` and `Y` is the
  value of `tr_X ⊗ tr_Y` on `Δ(u w) (R₂₁ R)`;
  `Hopf.FDRep.sPairing_eq_quantumCharacter_of_braiding`: when `u w` is group-like this is the
  value of the tensor product of the quantum characters of `X` and `Y` on the monodromy
  `R₂₁ R`.
-/

namespace Hopf

namespace FDRep

universe u v

open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

/-- The Drinfeld morphism of a representation.  For a braiding on the finite-dimensional
representations of a Hopf algebra whose component at `M`, `M*` is `x ⊗ φ ↦ ∑ β φ ⊗ α x`, the
action of a two-tensor `R = ∑ α ⊗ β` followed by the exchange of the factors, the Drinfeld
morphism `M ⟶ M**` is the action of the Drinfeld element `u = ∑ S(β) α` of `R` followed by the
canonical map to the double dual. -/
theorem drinfeldMorphism_val_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R) :
    (TensorCat.drinfeldMorphism M).1 = Module.Dual.eval k M.V ∘ₗ M.ρ (drinfeldElement k R) := by
  rw [← lid_comp_map_contractLeft_comp_map_comm_comp_extTensorRep M.ρ R, ← hβ]
  rfl

/-- The trace of an endomorphism `f` of a representation with respect to an automorphism `θ`
of the identity functor, for a braiding given by a two-tensor `R`: the trace of the composite
of `f`, the component of `θ` and the action of the Drinfeld element of `R`. -/
theorem ribbonTrace_eq_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (f : M ⟶ M) :
    TensorCat.ribbonTrace θ f =
      LinearMap.trace k M.V (M.ρ (drinfeldElement k R) ∘ₗ (θ.hom.app M).1 ∘ₗ f.1) •
        𝟙 (𝟙_ (FDRep k A)) :=
  quantumTrace_val _ _ (by
    rw [comp_val, comp_val, drinfeldMorphism_val_of_braiding R M hβ]
    rfl)

/-- The trace with respect to an automorphism of the identity functor that acts on `M` as an
element `w` of the Hopf algebra is the quantum trace at `u w`, where `u` is the Drinfeld
element of the two-tensor that gives the braiding. -/
theorem ribbonTrace_eq_quantumTrace_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (w : A) (hθ : (θ.hom.app M).1 = M.ρ w) (f : M ⟶ M) :
    TensorCat.ribbonTrace θ f =
      Hopf.quantumTraceB M.ρ (drinfeldElement k R * w) f.1 • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [ribbonTrace_eq_of_braiding R M hβ θ f, hθ, Hopf.quantumTraceB, map_mul]
  rfl

/-- The dimension with respect to an automorphism of the identity functor that acts on `M` as
an element `w` of the Hopf algebra is the quantum dimension at `u w`. -/
theorem ribbonDim_eq_quantumDim_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (M : FDRep k A)
    (hβ : (β_ M (Mᘁ : FDRep k A)).hom.1 =
      (TensorProduct.comm k M.V (Module.Dual k M.V)).toLinearMap ∘ₗ
        extTensorRep M.ρ (dualRep M.ρ) R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (w : A) (hθ : (θ.hom.app M).1 = M.ρ w) :
    TensorCat.ribbonDim θ M =
      Hopf.quantumDim M.ρ (drinfeldElement k R * w) • 𝟙 (𝟙_ (FDRep k A)) :=
  ribbonTrace_eq_quantumTrace_of_braiding R M hβ θ w hθ (𝟙 M)

/-- Exchanging the factors before and after the action of a two-tensor on `W ⊗ V` gives the
action of the flipped two-tensor on `V ⊗ W`. -/
theorem comm_comp_extTensorRep_comp_comm {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (T : A ⊗[k] A) :
    (TensorProduct.comm k W V).toLinearMap ∘ₗ extTensorRep σ ρ T ∘ₗ
        (TensorProduct.comm k V W).toLinearMap =
      extTensorRep ρ σ (TensorProduct.comm k A A T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact TensorProduct.ext' fun x y => rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]

/-- The double braiding of two representations, for a braiding given by a two-tensor `R`, is
the action of the monodromy `R₂₁ R`. -/
theorem braiding_comp_braiding_val_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (hβ : ∀ M N : FDRep k A, (β_ M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R)
    (X Y : FDRep k A) :
    ((β_ X Y).hom ≫ (β_ Y X).hom).1 =
      extTensorRep X.ρ Y.ρ (TensorProduct.comm k A A R * R) := by
  rw [comp_val, hβ, hβ, map_mul, ← comm_comp_extTensorRep_comp_comm]
  rfl

/-- The trace of the double braiding, for a braiding given by a two-tensor `R` and an
automorphism of the identity functor that acts as an element `w`: the entry `s_{X,Y}` is the
value of `tr_X ⊗ tr_Y` on `Δ(u w) (R₂₁ R)`, where `u` is the Drinfeld element of `R`. -/
theorem sPairing_eq_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (hβ : ∀ M N : FDRep k A, (β_ M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (w : A) (hθ : ∀ M : FDRep k A, (θ.hom.app M).1 = M.ρ w)
    (X Y : FDRep k A) :
    TensorCat.sPairing θ X Y =
      LinearMap.mul' k k (TensorProduct.map (LinearMap.trace k X.V ∘ₗ X.ρ.toLinearMap)
        (LinearMap.trace k Y.V ∘ₗ Y.ρ.toLinearMap)
        (Coalgebra.comul (R := k) (drinfeldElement k R * w) *
          (TensorProduct.comm k A A R * R))) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [TensorCat.sPairing, ribbonTrace_eq_quantumTrace_of_braiding R (X ⊗ Y) (hβ _ _) θ w (hθ _),
    ← trace_endTensorEnd_map]
  congr 1
  have h2 : Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map X.ρ Y.ρ (Coalgebra.comul (R := k) (drinfeldElement k R * w) *
        (TensorProduct.comm k A A R * R))) =
      (X ⊗ Y).ρ (drinfeldElement k R * w) ∘ₗ
        extTensorRep X.ρ Y.ρ (TensorProduct.comm k A A R * R) :=
    map_mul (extTensorRep X.ρ Y.ρ) _ _
  rw [Hopf.quantumTraceB, braiding_comp_braiding_val_of_braiding R hβ, h2]
  rfl

/-- The value of `tr_X ⊗ tr_Y` on `(g ⊗ g) T` is the value of the tensor product of the
quantum characters at `g` on `T`. -/
theorem mul'_map_trace_tmul_mul {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (g : A) (T : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map (LinearMap.trace k V ∘ₗ ρ.toLinearMap)
        (LinearMap.trace k W ∘ₗ σ.toLinearMap) (g ⊗ₜ[k] g * T)) =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter ρ g) (quantumCharacter σ g) T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
    rfl
  | add s t hs ht => rw [mul_add, map_add, map_add, hs, ht, map_add, map_add]

/-- The matrix `s` of the representations of a ribbon Hopf algebra.  For a braiding given by a
two-tensor `R` and an automorphism of the identity functor that acts as an element `w` such
that `g = u w` is group-like (for the twist of a ribbon element `v`: `w = v⁻¹` and `g` the
balancing element), the trace of the double braiding of `X` and `Y` is the value on the
monodromy `R₂₁ R` of the tensor product of the quantum characters `x ↦ tr_X (g x)` and
`y ↦ tr_Y (g y)`. -/
theorem sPairing_eq_quantumCharacter_of_braiding [BraidedCategory (FDRep k A)] (R : A ⊗[k] A)
    (hβ : ∀ M N : FDRep k A, (β_ M N).hom.1 =
      (TensorProduct.comm k M.V N.V).toLinearMap ∘ₗ extTensorRep M.ρ N.ρ R)
    (θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)) (w : A) (hθ : ∀ M : FDRep k A, (θ.hom.app M).1 = M.ρ w)
    (hg : IsGroupLikeElem k (drinfeldElement k R * w)) (X Y : FDRep k A) :
    TensorCat.sPairing θ X Y =
      LinearMap.mul' k k (TensorProduct.map (quantumCharacter X.ρ (drinfeldElement k R * w))
        (quantumCharacter Y.ρ (drinfeldElement k R * w))
        (TensorProduct.comm k A A R * R)) • 𝟙 (𝟙_ (FDRep k A)) := by
  rw [sPairing_eq_of_braiding R hβ θ w hθ, hg.comul_eq_tmul_self, mul'_map_trace_tmul_mul]

end FDRep

end Hopf

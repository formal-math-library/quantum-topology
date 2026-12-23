/-
The maps of the coend algebra of the representations of a reductive group to the functions on its
powers.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic
import Canon.Lemmas.FurtherNotions.Proofs.ClassicalPattern.FramedObject
import Canon.Lemmas.QuantumGroup.ClassicalRepCategory.Dual

/-!
# Points and the coend algebra of `Rep(G)`

An equivariant point of `G` with values in the functions on `G ^ (2 g)` gives a map of algebras from
the coend algebra of `Rep(G)`, which sends a representation to its entries at the point.

## Main definitions and results

* `FurtherNotions.ClassicalPattern.pointMap`: the map of algebras.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup AffineGroup
open QuantumGroup.ReductiveDatum.envelopingAlgebra
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

noncomputable section

namespace FurtherNotions.ClassicalPattern

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {g : ℕ}

section Dual

variable (V : ClassicalRep G ℂ) [HasRightDual V]

/-- A vector of the dual of an object as a functional. -/
def dualFunctional : (Vᘁ : ClassicalRep G ℂ).V →ₗ[ℂ] Module.Dual ℂ V.V :=
  TensorProduct.curry (ε_ V (Vᘁ : ClassicalRep G ℂ)).1

/-- The group acts on the functionals as on the dual. -/
theorem isRepHom_dualFunctional :
    Hopf.IsRepHom (Vᘁ : ClassicalRep G ℂ).ρ (Hopf.dualRep V.ρ) (dualFunctional V) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_range_ιLinear G ℂ) ?_
  rintro _ ⟨x, rfl⟩
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  have h := (congrArg (ε_ V (Vᘁ : ClassicalRep G ℂ)).1
    (ClassicalRep.tensorRep_ι Vᘁ V x φ v)).symm.trans
      ((ε_ V (Vᘁ : ClassicalRep G ℂ)).2.apply (ι G ℂ x) (φ ⊗ₜ v))
  refine Eq.trans ?_ (ClassicalRep.dualRep_ι V x _ v).symm
  refine eq_neg_of_add_eq_zero_left ((map_add (ε_ V (Vᘁ : ClassicalRep G ℂ)).1 _ _).symm.trans
    (h.trans ?_))
  exact (congrArg (· * _) (counit_ι G ℂ x)).trans (zero_mul _)

/-- The functions `φ (x v)` of an object with a dual. -/
def dualEntries : (Vᘁ : ClassicalRep G ℂ).V ⊗[ℂ] V.V →ₗ[ℂ] ClassicalFunctions G :=
  haveI := ClassicalRep.finite_of_hasRightDual V
  entries V ∘ₗ (dualFunctional V).rTensor V.V

/-- The value of a function `φ (x v)`. -/
theorem functional_dualEntries (φ : (Vᘁ : ClassicalRep G ℂ).V) (v : V.V)
    (a : G.envelopingAlgebra ℂ) :
    functional G (dualEntries V (φ ⊗ₜ v)) a = dualFunctional V φ (V.ρ a v) :=
  rfl

variable {V}

/-- The entries are natural. -/
theorem dualEntries_map {W : ClassicalRep G ℂ} [HasRightDual W] (f : V ⟶ W)
    (φ : (Wᘁ : ClassicalRep G ℂ).V) (v : V.V) :
    dualEntries W (φ ⊗ₜ f.1 v) = dualEntries V ((fᘁ).1 φ ⊗ₜ v) := by
  refine functional_injective G (LinearMap.ext fun a => ?_)
  rw [functional_dualEntries, functional_dualEntries, ← f.2.apply]
  exact (LinearMap.congr_fun (congrArg Subtype.val (rightAdjointMate_comp_evaluation f))
    (φ ⊗ₜ V.ρ a v)).symm

variable (V)

/-- The entries of a representation at an equivariant point. -/
def pointEntries {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
    (hP : IsEquivariantPoint G g P) : (Vᘁ : ClassicalRep G ℂ) ⊗ V ⟶ framedObject G g :=
  haveI := ClassicalRep.finite_of_hasRightDual V
  ⟨P.hom.toLinearMap ∘ₗ dualEntries V,
    (hP.isRepHom V).comp ((isRepHom_dualFunctional V).tensor (Hopf.IsRepHom.id V.ρ))⟩

/-- The evaluation of a tensor product. -/
theorem dualFunctional_tensor (W : ClassicalRep G ℂ) [HasRightDual W]
    (φ : (Vᘁ : ClassicalRep G ℂ).V) (ψ : (Wᘁ : ClassicalRep G ℂ).V) (v : V.V) (w : W.V) :
    @dualFunctional _ _ _ _ _ _ _ (V ⊗ W) hasRightDualTensor (ψ ⊗ₜ φ) (v ⊗ₜ w) =
      dualFunctional V φ v * dualFunctional W ψ w := by
  have h : ε_ (V ⊗ W) ((Wᘁ : ClassicalRep G ℂ) ⊗ (Vᘁ : ClassicalRep G ℂ)) =
      (α_ _ _ _).hom ≫ (Wᘁ : ClassicalRep G ℂ) ◁ (α_ _ V W).inv ≫
        (Wᘁ : ClassicalRep G ℂ) ◁ (ε_ V (Vᘁ : ClassicalRep G ℂ) ▷ W) ≫
          (Wᘁ : ClassicalRep G ℂ) ◁ (λ_ W).hom ≫ ε_ W (Wᘁ : ClassicalRep G ℂ) := by
    change 𝟙 _ ⊗≫ (Wᘁ : ClassicalRep G ℂ) ◁ (ε_ V (Vᘁ : ClassicalRep G ℂ) ▷ W) ⊗≫
      ε_ W (Wᘁ : ClassicalRep G ℂ) = _
    monoidal
  refine (LinearMap.congr_fun (congrArg Subtype.val h) ((ψ ⊗ₜ φ) ⊗ₜ (v ⊗ₜ w))).trans ?_
  exact map_smul (dualFunctional W ψ) (dualFunctional V φ v) w

/-- The entries of a tensor product are the products of the entries. -/
theorem dualEntries_tensor (W : ClassicalRep G ℂ) [HasRightDual W]
    (φ : (Vᘁ : ClassicalRep G ℂ).V) (v : V.V) (ψ : (Wᘁ : ClassicalRep G ℂ).V) (w : W.V) :
    @dualEntries _ _ _ _ _ _ _ (V ⊗ W) hasRightDualTensor ((ψ ⊗ₜ φ) ⊗ₜ (v ⊗ₜ w)) =
      dualEntries V (φ ⊗ₜ v) * dualEntries W (ψ ⊗ₜ w) := by
  let F : V.V ⊗[ℂ] W.V →ₗ[ℂ] ℂ :=
    @dualFunctional _ _ _ _ _ _ _ (V ⊗ W) hasRightDualTensor (ψ ⊗ₜ φ)
  refine functional_injective G (LinearMap.ext fun a => ?_)
  change F (Hopf.tensorRep V.ρ W.ρ a (v ⊗ₜ w)) = _
  rw [functional_mul, Hopf.tensorRep_apply]
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul b c => exact dualFunctional_tensor V W φ ψ (V.ρ b v) (W.ρ c w)

end Dual

variable {P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g)}
  (hP : IsEquivariantPoint G g P) (F : Canon.CoendAlgebra (ClassicalRep G ℂ))

/-- The entries of all the representations at an equivariant point. -/
def pointCowedge : Canon.CoendCowedge (ClassicalRep G ℂ) where
  pt := framedObject G g
  ι V _ := pointEntries V hP
  dinatural f := ClassicalRep.hom_ext <| TensorProduct.ext' fun φ v =>
    congrArg P.hom (dualEntries_map f φ v)

/-- The map of a coend algebra given by the entries at an equivariant point. -/
def pointDesc : F.pt ⟶ framedObject G g :=
  (F.isUniversal (pointCowedge hP)).choose

@[reassoc (attr := simp)]
theorem ι_pointDesc (V : ClassicalRep G ℂ) [HasRightDual V] :
    F.ι V ≫ pointDesc hP F = pointEntries V hP :=
  (F.isUniversal (pointCowedge hP)).choose_spec.1 V

/-- The entry of the unit object. -/
theorem dualEntries_unit :
    dualEntries (𝟙_ (ClassicalRep G ℂ)) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = 1 := by
  refine functional_injective G (LinearMap.ext fun a => ?_)
  change Coalgebra.counit (R := ℂ) a * (1 : ℂ) * 1 = Coalgebra.counit (R := ℂ) a
  rw [mul_one, mul_one]

/-- The map of algebras given by the entries at an equivariant point. -/
def pointMap : F.toMon ⟶ Mon.mk (framedObject G g) :=
  Mon.Hom.mk' (pointDesc hP F)
    (by
      change F.monObj.one ≫ pointDesc hP F = _
      rw [F.one_ι, Category.assoc, ι_pointDesc]
      refine ClassicalRep.hom_ext (LinearMap.ext_ring ?_)
      exact (congrArg P.hom dualEntries_unit).trans
        ((map_one P.hom).trans (map_one (algebraMap ℂ (FramedRing (ClassicalFunctions G) g))).symm))
    (by
      change F.monObj.mul ≫ pointDesc hP F = _
      refine F.tensor_hom_ext _ _ fun V W _ _ => ?_
      rw [tensorHom_comp_tensorHom_assoc, ι_pointDesc, ι_pointDesc, ← Category.assoc, F.mul_ι]
      refine (Category.assoc _ _ _).trans ((congrArg (Canon.coendMulComponent V W ≫ ·)
        (@ι_pointDesc _ _ _ _ _ _ _ _ _ hP F (V ⊗ W) hasRightDualTensor)).trans ?_)
      refine ClassicalRep.hom_ext (TensorProduct.ext (TensorProduct.ext' fun φ v =>
        TensorProduct.ext' fun ψ w => ?_))
      exact (congrArg P.hom (dualEntries_tensor V W φ v ψ w)).trans (map_mul P.hom _ _))

end FurtherNotions.ClassicalPattern

end

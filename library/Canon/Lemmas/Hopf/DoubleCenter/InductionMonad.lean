/-
The monad of induction along a morphism of bialgebras, and its modules.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.Hopf.RepBraiding

/-!
# Modules over the monad `X ↦ B ⊗_A X`

For a morphism `φ : A → B` of bialgebras over a field, with `B` finite-dimensional, a module over
`Hopf.FDRep.inductionMonad φ` is the same as a representation of `B`: the comparison functor has
an inverse on the nose, and it turns tensor products of representations into tensor products of
modules.

## Main results

* `Hopf.FDRep.inductionMonad_map_inducedMk`, `inductionMonad_μ_inducedMk`,
  `inductionMonad_δ_inducedMk`, `inductionMonad_counit_inducedMk`: the structure maps on classes.
* `Hopf.FDRep.algebraToRep`: the inverse of the comparison functor.
* `Hopf.FDRep.algebraRho_tensor`, `Hopf.FDRep.algebraRho_trivial`: the monoidal structure of
  modules.
-/

universe u v

open TensorProduct

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory

section

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [Bialgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- The unit of the monad is `x ↦ 1 ⊗ x`. -/
theorem inductionMonad_η_apply (X : FDRep k A) (x : X.V) :
    ((inductionMonad φ).η.app X).1 x = inducedMk (φ : A →ₐ[k] B) X 1 x :=
  rfl

/-- The functor of the monad on a class: `b ⊗ x ↦ b ⊗ f x`. -/
theorem inductionMonad_map_inducedMk {X Y : FDRep k A} (f : X ⟶ Y) (b : B) (x : X.V) :
    ((inductionMonad φ).map f).1 (inducedMk (φ : A →ₐ[k] B) X b x) =
      inducedMk (φ : A →ₐ[k] B) Y b (f.1 x) :=
  rfl

/-- The multiplication of the monad on classes: `b ⊗ (c ⊗ x) ↦ b c ⊗ x`. -/
theorem inductionMonad_μ_inducedMk (X : FDRep k A) (b c : B) (x : X.V) :
    ((inductionMonad φ).μ.app X).1
        (inducedMk (φ : A →ₐ[k] B) ((inductionMonad φ).obj X) b
          (inducedMk (φ : A →ₐ[k] B) X c x)) =
      inducedMk (φ : A →ₐ[k] B) X (b * c) x :=
  rfl

/-- The comultiplication of the monad on classes: `b ⊗ (x ⊗ y) ↦ ∑ (b₁ ⊗ x) ⊗ (b₂ ⊗ y)`. -/
theorem inductionMonad_δ_inducedMk (X Y : FDRep k A) (b : B) (x : X.V) (y : Y.V) :
    (Functor.OplaxMonoidal.δ (inductionMonad φ).toFunctor X Y).1
        (inducedMk (φ : A →ₐ[k] B) (X ⊗ Y) b (x ⊗ₜ[k] y)) =
      tensorRep (inducedObj (φ : A →ₐ[k] B) X).ρ (inducedObj (φ : A →ₐ[k] B) Y).ρ b
        (inducedMk (φ : A →ₐ[k] B) X 1 x ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) Y 1 y) :=
  rfl

/-- The counit of the monad on classes: `b ⊗ c ↦ ε(b) c`. -/
theorem inductionMonad_counit_inducedMk (b : B) (c : k) :
    (Functor.OplaxMonoidal.η (inductionMonad φ).toFunctor).1
        (inducedMk (φ : A →ₐ[k] B) (𝟙_ (FDRep k A)) b c) = Coalgebra.counit (R := k) b * c :=
  rfl

variable {φ}

/-- The action of `B` on a module over the monad: `b` acts as `m ↦ r (b ⊗ m)`. -/
noncomputable def algebraRho (M : (inductionMonad φ).Algebra) : B →ₐ[k] Module.End k M.A.V :=
  AlgHom.ofLinearMap
    ((inducedMk (φ : A →ₐ[k] B) M.A).compr₂
      (M.a.1 : InducedSpace (φ : A →ₐ[k] B) M.A →ₗ[k] M.A.V))
    (LinearMap.ext fun m => LinearMap.congr_fun (congrArg Subtype.val M.unit) m)
    (fun b c => LinearMap.ext fun m => by
      have h := LinearMap.congr_fun (congrArg Subtype.val M.assoc)
        (inducedMk (φ : A →ₐ[k] B) ((inductionMonad φ).obj M.A) b
          (inducedMk (φ : A →ₐ[k] B) M.A c m))
      refine h.trans ?_
      exact congrArg M.a.1 (inductionMonad_map_inducedMk φ M.a b (inducedMk _ M.A c m)))

/-- The action of `B` on a module, evaluated. -/
theorem algebraRho_apply (M : (inductionMonad φ).Algebra) (b : B) (m : M.A.V) :
    algebraRho M b m = M.a.1 (inducedMk (φ : A →ₐ[k] B) M.A b m) :=
  rfl

/-- The action of `B` restricts to the action of `A`. -/
theorem algebraRho_comp (M : (inductionMonad φ).Algebra) :
    (algebraRho M).comp (φ : A →ₐ[k] B) = M.A.ρ :=
  AlgHom.ext fun a => LinearMap.ext fun m => by
    rw [AlgHom.comp_apply, algebraRho_apply, ← one_mul ((φ : A →ₐ[k] B) a), inducedMk_mul]
    exact LinearMap.congr_fun (congrArg Subtype.val M.unit) (M.A.ρ a m)

variable (φ) in
/-- The representation of `B` of a module over the monad, and the functor that it gives. -/
noncomputable def algebraToRep : (inductionMonad φ).Algebra ⥤ FDRep k B where
  obj M := { V := M.A.V, ρ := algebraRho M }
  map {M N} f := ⟨f.f.1, fun b => LinearMap.ext fun m => by
    change f.f.1 (algebraRho M b m) = algebraRho N b (f.f.1 m)
    have h := LinearMap.congr_fun (congrArg Subtype.val f.h)
      (inducedMk (φ : A →ₐ[k] B) M.A b m)
    exact h.symm.trans
      (congrArg N.a.1 (inductionMonad_map_inducedMk φ f.f b m))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (φ) in
/-- The comparison functor followed by the inverse is the identity. -/
theorem comparison_algebraToRep :
    Monad.comparison (induceAdjunction (φ : A →ₐ[k] B)) ⋙ algebraToRep φ = 𝟭 _ := by
  have hρ : ∀ M : FDRep k B,
      algebraRho ((Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj M) = M.ρ :=
    fun M => AlgHom.ext fun b => LinearMap.ext fun m => rfl
  refine CategoryTheory.Functor.ext (fun M => ?_) fun M N f => ?_
  · exact congrArg (fun ρ => ({ V := M.V, ρ := ρ } : FDRep k B)) (hρ M)
  · rfl

variable (φ) in
/-- The inverse followed by the comparison functor is the identity. -/
theorem algebraToRep_comparison :
    algebraToRep φ ⋙ Monad.comparison (induceAdjunction (φ : A →ₐ[k] B)) = 𝟭 _ := by
  have hom : ∀ {M M' N N' : (inductionMonad φ).Algebra}, M = M' → N = N' →
      ∀ (f : M ⟶ N) (f' : M' ⟶ N'), HEq f.f.1 f'.f.1 → HEq f f' := by
    rintro M M' N N' rfl rfl f f' h
    exact heq_of_eq (Monad.Algebra.Hom.ext (hom_ext (eq_of_heq h)))
  have obj : ∀ M : (inductionMonad φ).Algebra,
      (Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))).obj ((algebraToRep φ).obj M) = M := by
    intro M
    obtain ⟨⟨V, ρ⟩, a, hu, ha⟩ := M
    have key : ∀ (ρ' : A →ₐ[k] Module.End k V) (_ : ρ' = ρ)
        (a' : (inductionMonad φ).obj { V := V, ρ := ρ' } ⟶ { V := V, ρ := ρ' }) (hu' ha'),
        (∀ b m, a'.1 (inducedMk (φ : A →ₐ[k] B) { V := V, ρ := ρ' } b m) =
          a.1 (inducedMk (φ : A →ₐ[k] B) { V := V, ρ := ρ } b m)) →
        (⟨{ V := V, ρ := ρ' }, a', hu', ha'⟩ : (inductionMonad φ).Algebra) =
          ⟨{ V := V, ρ := ρ }, a, hu, ha⟩ := by
      intro ρ' h a' hu' ha' ha''
      subst h
      obtain rfl : a' = a := hom_ext (inducedSpace_ext _ ha'')
      rfl
    exact key _ (algebraRho_comp (⟨_, a, hu, ha⟩ : (inductionMonad φ).Algebra)) _ _ _
      fun b m => rfl
  exact CategoryTheory.Functor.hext obj fun M N f => hom (obj M) (obj N) _ _ HEq.rfl

/-- The action of a module is a homomorphism of representations of `B`. -/
theorem isRepHom_action (M : (inductionMonad φ).Algebra) :
    IsRepHom (inducedObj (φ : A →ₐ[k] B) M.A).ρ (algebraRho M) M.a.1 := fun b =>
  inducedSpace_ext _ fun c m => by
    change M.a.1 (inducedMk (φ : A →ₐ[k] B) M.A (b * c) m) =
      algebraRho M b (M.a.1 (inducedMk (φ : A →ₐ[k] B) M.A c m))
    rw [← algebraRho_apply, ← algebraRho_apply, map_mul]
    rfl

/-- The action of `B` on a tensor product of modules is the tensor product of the actions. -/
theorem algebraRho_tensor [(inductionMonad φ).IsBimonad] (M N : (inductionMonad φ).Algebra) :
    algebraRho (Monad.Algebra.monoidalCategory.tensorObj M N) =
        tensorRep (algebraRho M) (algebraRho N) := by
  refine AlgHom.ext fun b => TensorProduct.ext' fun m n => ?_
  change TensorProduct.map M.a.1 N.a.1 ((Functor.OplaxMonoidal.δ
    (inductionMonad φ).toFunctor M.A N.A).1
      (inducedMk (φ : A →ₐ[k] B) (M.A ⊗ N.A) b (m ⊗ₜ[k] n))) = _
  rw [inductionMonad_δ_inducedMk]
  refine (LinearMap.congr_fun (IsRepHom.tensor (isRepHom_action M) (isRepHom_action N) b)
    (inducedMk (φ : A →ₐ[k] B) M.A 1 m ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) N.A 1 n)).trans ?_
  refine congrArg (tensorRep (algebraRho M) (algebraRho N) b) ?_
  exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (congrArg Subtype.val M.unit) m)
    (LinearMap.congr_fun (congrArg Subtype.val N.unit) n)

/-- `B` acts on the unit module through its counit. -/
theorem algebraRho_trivial [(inductionMonad φ).IsBimonad] :
    algebraRho ((Monad.Algebra.monoidalCategory (T := (inductionMonad φ))).tensorUnit) =
        trivialRep k B :=
  AlgHom.ext fun b => LinearMap.ext fun c =>
    (inductionMonad_counit_inducedMk φ b c).trans (trivialRep_apply b c).symm

/-- A map that commutes with the actions of `B` is a morphism of modules. -/
theorem algebra_hom_of_isRepHom {M N : (inductionMonad φ).Algebra} (f : M.A ⟶ N.A)
    (hf : IsRepHom (algebraRho M) (algebraRho N) f.1) :
    (inductionMonad φ).map f ≫ N.a = M.a ≫ f :=
  hom_ext (inducedSpace_ext _ fun b m =>
    (congrArg N.a.1 (inductionMonad_map_inducedMk φ f b m)).trans
      (LinearMap.congr_fun (hf b) m).symm)

end

end Hopf.FDRep

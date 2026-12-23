import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection

/-!
# Constructions with quasi-coherent modules

The inverse image and the tensor powers of a quasi-coherent module and the tensor product and direct
sum of two of them are quasi-coherent, as instances, and so are zero modules. For the structure
sheaf see `AlgebraicGeometry.Scheme.Modules.isQuasicoherent_functionsModule`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- The inverse image of a quasi-coherent module is quasi-coherent. -/
instance (f : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent] :
    ((pullback f).obj M).IsQuasicoherent :=
  isQuasicoherent_pullback_obj f M

/-- The tensor product of two quasi-coherent modules is quasi-coherent. -/
instance (M N : X.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (tensorObj M N).IsQuasicoherent :=
  isQuasicoherent_tensorObj M N

/-- The tensor powers of a quasi-coherent module are quasi-coherent. -/
instance isQuasicoherent_tensorPower (M : X.Modules) [M.IsQuasicoherent] :
    ∀ r, (tensorPower M r).IsQuasicoherent
  | 0 => isQuasicoherent_functionsModule
  | r + 1 =>
    have := isQuasicoherent_tensorPower M r
    isQuasicoherent_tensorObj (tensorPower M r) M

open Limits in
/-- The direct sum of two quasi-coherent modules is quasi-coherent. -/
instance (M N : X.Modules) [hM : M.IsQuasicoherent] [hN : N.IsQuasicoherent] :
    (M ⊞ N).IsQuasicoherent := by
  let P : ULift.{u} Bool → X.Modules := fun b => bif b.1 then M else N
  have : ∀ b, (P b).IsQuasicoherent := by rintro ⟨_ | _⟩ <;> assumption
  have := isQuasicoherent_pi P
  let f : ∀ b, M ⊞ N ⟶ P b := fun b => match b with
    | ⟨true⟩ => biprod.fst
    | ⟨false⟩ => biprod.snd
  exact isQuasicoherent_of_iso (M := ∏ᶜ P)
    { hom := biprod.lift (Pi.π P ⟨true⟩) (Pi.π P ⟨false⟩)
      inv := Pi.lift f
      hom_inv_id := Pi.hom_ext _ _ fun b => by
        rw [Category.assoc, Pi.lift_π, Category.id_comp]
        rcases b with ⟨_ | _⟩
        exacts [biprod.lift_snd _ _, biprod.lift_fst _ _]
      inv_hom_id := biprod.hom_ext _ _
        (by rw [Category.assoc, biprod.lift_fst, Pi.lift_π, Category.id_comp])
        (by rw [Category.assoc, biprod.lift_snd, Pi.lift_π, Category.id_comp]) }

/-- A zero module is quasi-coherent. -/
theorem isQuasicoherent_of_isZero {M : X.Modules} (hM : Limits.IsZero M) : M.IsQuasicoherent :=
  have := isQuasicoherent_kernel (𝟙 (functionsModule X))
  isQuasicoherent_of_iso ((Limits.isZero_kernel_of_mono (𝟙 (functionsModule X))).iso hM)

end AlgebraicGeometry.Scheme.Modules

import Canon.Lemmas.HigherFusion.Suspension.ProductUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Uniqueness
import Canon.Lemmas.TensorCat.Suspension.PairingExists

/-!
# The monoidal structure under the delooping of a braided fusion category

Let `B` be a braided fusion category and let `M` and `M'` be monoidal structures on its module
categories for which the inclusion of the delooping is monoidal. Then the identity is monoidal from
`M` to `M'`, and the comparison of the two inclusions is a monoidal transformation over it
(`FurtherNotions.exists_over_inclusion`).
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory MonoidalCategory Limits HigherFusion HigherFusion.Reduction
open FurtherProofs.EmergentFermions
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions

section Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- The components of an equality of pseudofunctors are equivalences. -/
theorem isEquivalence_eqToHom_app {F G : A ⥤ᵖ M} (h : F = G) (a : A) :
    Bicategory.IsEquivalence ((eqToHom h : F ⟶ G).app a) := by
  subst h
  exact IsEquivalence.id _

/-- A transformation into a composite with the identity, along an equality to the identity. -/
theorem eq_comp_eqToHom {K F H : A ⥤ᵖ M} {P : M ⥤ᵖ M} (h : P = Pseudofunctor.id M)
    {θ : K ⟶ H.comp P} {η : K ⟶ F} {ζ : F ⟶ H}
    (hθ : (h ▸ θ : K ⟶ H.comp (Pseudofunctor.id M)) =
      η ≫ ζ ≫ eqToHom (Pseudofunctor.comp_id H).symm) :
    θ = η ≫ ζ ≫ eqToHom ((congrArg H.comp h).trans (Pseudofunctor.comp_id H)).symm := by
  subst h
  exact hθ

end Plain

attribute [local instance] TensorCat.mopPreadditive TensorCat.mopLinear
  TensorCat.mopMonoidalPreadditive TensorCat.mopMonoidalLinear TensorCat.mopIsMultifusion

variable (k : Type w) [Field k] {B : Type (max u v)} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  [TensorCat.IsFusion k B] {M M' : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
  [IsAlgClosed k] [CharZero k]

/-- **The structure under the delooping is unique**: the identity is monoidal between two monoidal
structures for which the inclusion of the delooping is monoidal, compatibly with the inclusions. -/
theorem exists_over_inclusion (H : MonoidalHomomorphism (interchangeDelooping B) M)
    (i : Bicategory.Equivalence H.toPseudofunctor
      (FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Bᴹᵒᵖ)))
    (H' : MonoidalHomomorphism (interchangeDelooping B) M')
    (i' : Bicategory.Equivalence H'.toPseudofunctor
      (FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Bᴹᵒᵖ))) :
    ∃ (L : MonoidalHomomorphism M M') (hL : L.toPseudofunctor = Pseudofunctor.id _)
      (θ : MonoidalTransformation H' (compHomomorphism H L)),
      θ.toStrongTrans = i'.hom ≫ i.inv ≫
        eqToHom ((congrArg H.toPseudofunctor.comp hL).trans (Pseudofunctor.comp_id _)).symm := by
  let o := MonoidalSingleObj.star B
  have hs := SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} (k := k) (A := Bᴹᵒᵖ)
  have hl := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have hD (X Y : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) := (hs.isFiniteSemisimple X Y).1
  have (X Y : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
      ((Pseudofunctor.id (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)).mapFunctor X Y).Additive :=
    inferInstanceAs (𝟭 (X ⟶ Y)).Additive
  have hlin {N : MonoidalBicategory (SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ)}
      (F : MonoidalHomomorphism (interchangeDelooping B) N)
      (j : Bicategory.Equivalence F.toPseudofunctor (Suspension.inclusion k B)) : N.IsLinear k :=
    have ⟨P⟩ := TensorCat.Suspension.nonempty_products.{w, v, u} k B
    have ⟨e⟩ := FurtherTheory.nonempty_equivalence_tensor_of_inclusion.{w, v, u} k P F j
    FurtherTheory.isLinear_of_equivalence (Suspension.isLinear_monoidalBicategory P) e
  have hH (a b) : (H.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    have : ((FurtherTheory.onSingleObj (FurtherTheory.deloopingInclusion k Bᴹᵒᵖ)).mapFunctor
        a b).IsEquivalence := Suspension.inclusion_mapFunctor_isEquivalence k B a b
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence i a b
  have hobj (X : SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
      ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X) := by
    obtain ⟨p, -, ⟨b⟩⟩ := (TensorComparison.isEquivalence_app i o).1
    obtain ⟨r⟩ := nonempty_pointRetraction_trans
      (⟨i.hom.app o, p, b.inv, b.hom, b.inv_hom_id⟩ :
        PointRetraction (H.obj o) (TensorCat.Suspension.regular k Bᴹᵒᵖ))
      (exists_pointRetraction_regular.{w, v, u} k Bᴹᵒᵖ X).choose
    exact ⟨⟨Unit, fun _ => o, fun _ => r.point, fun _ => r.back, fun _ => r.sec, fun _ => r.ret⟩,
      (Fintype.sum_unique _).trans r.sec_ret⟩
  let τ : H'.toPseudofunctor ⟶ H.toPseudofunctor.comp (Pseudofunctor.id _) :=
    i'.hom ≫ i.inv ≫ eqToHom (Pseudofunctor.comp_id _).symm
  obtain ⟨L, hL, θ, hθ⟩ := exists_monoidalTransformation_of_dense (k := k) H H' _ τ
    (fun x => (TensorComparison.isEquivalence_app i' x).1.comp
      ((TensorComparison.isEquivalence_app i x).2.comp (isEquivalence_eqToHom_app _ x))) hobj
    (fun {a b} x => ⟨(H.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((H.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence H H' _ τ) (hlin H i) (hlin H' i')
    fun X Y => have := hD X Y; inferInstance
  exact ⟨L, hL, θ, eq_comp_eqToHom hL hθ⟩

end FurtherNotions

end

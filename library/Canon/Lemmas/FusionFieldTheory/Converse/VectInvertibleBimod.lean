/-
Invertible bimodule categories between vector spaces are trivial.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.SemisimpleFactor
import Canon.Lemmas.FusionFieldTheory.Dualizable.SplitPureTensors
import Canon.Lemmas.FusionFieldTheory.Dualizable.ZigzagObjects
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Invertible bimodule categories between vector spaces

Over an algebraically closed field, let `M ⊠ N ≅ Vect` for bimodule categories between vector
spaces with `M` semisimple.  Some pure tensor `m ⊠ n` is the one-dimensional space and `n` has
scalar endomorphisms, so tensoring with `n` is fully faithful, and it undoes the action on `m`:
`M` is the regular bimodule category.

* `FusionFieldTheory.nonempty_equivalence_regular_of_composite`: **the statement.**
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open TensorCat.FinTensorCat (vect)
open scoped MonoidalLeftAction MonoidalRightAction TensorProduct

noncomputable section

universe w

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- **Invertible bimodule categories between vector spaces are trivial.** The semisimple left
factor of a composite between vector spaces equivalent to the regular bimodule category is
equivalent to the regular one, over an algebraically closed field. -/
theorem nonempty_equivalence_regular_of_composite {M N Z : FinBimodCat k (vect k) (vect k)}
    [IsSemisimple M.carrier] (c : Composite M N Z)
    (Φ : Bicategory.Equivalence Z (regular (vect k))) :
    Nonempty (Bicategory.Equivalence (regular (vect k)) M) := by
  let o : (regular (vect k)).carrier := 𝟙_ (vect k).carrier
  have hΦ : Φ.hom.toFunctor.IsEquivalence := FinBimodCat.isEquivalence_of_equivalence Φ
  have ho : Simple o := inferInstanceAs (Simple (𝟙_ (FGModuleCat.{w} k)))
  let z := Φ.hom.toFunctor.objPreimage o
  let iz : Φ.hom.toFunctor.obj z ≅ o := Φ.hom.toFunctor.objObjPreimageIso o
  have : Simple z := simple_obj Φ.hom.toFunctor.inv o
  have hT : IsDeligneTensorProduct k c.functor.functor := c.isDeligneTensorProduct_vect
  obtain ⟨m, n, hm, hn, ⟨e⟩⟩ := Dualizable.exists_simple_iso_of_scalar_endomorphisms hT
    (fun S _ => Dualizable.exists_eq_smul_id_of_isAlgClosed S) z
  -- the functor `x ↦ x ⊠ n`, read in vector spaces
  let G : M.carrier ⥤ (regular (vect k)).carrier := c.functor.functor.flip.obj n ⋙ Φ.hom.toFunctor
  have hG : IsRightExactLinear k G :=
    (hT.isRightExactBilinear.2 n).comp Φ.hom.isRightExactLinear
  have := hG.1
  have := hG.2.1
  have hlin : Φ.hom.toFunctor.Additive := Φ.hom.isRightExactLinear.1
  have hGff : G.Full ∧ G.Faithful := by
    have hb : ∀ x y : M.carrier, Function.Bijective
        (fun f : x ⟶ y => (c.functor.functor.map f).app n) := by
      intro x y
      obtain ⟨ε, hε⟩ := hT.exists_linearEquiv_hom x y n n
      let l : k ≃ₗ[k] (n ⟶ n) :=
        LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (n ⟶ n) (𝟙 n))
          ⟨fun a b h => smul_left_injective k (id_nonzero n) h, fun f => by
            obtain ⟨a, rfl⟩ := Dualizable.exists_eq_smul_id_of_isAlgClosed (k := k) n f
            exact ⟨a, rfl⟩⟩
      let r : (x ⟶ y) ≃ₗ[k] (x ⟶ y) ⊗[k] (n ⟶ n) :=
        (TensorProduct.rid k (x ⟶ y)).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl k _) l
      have hr : ∀ f, (r ≪≫ₗ ε) f = (c.functor.functor.map f).app n := fun f => by
        have hl : l 1 = 𝟙 n := one_smul k (𝟙 n)
        have h1 : r f = f ⊗ₜ[k] 𝟙 n := by simp [r, hl]
        change ε (r f) = _
        rw [h1, hε]
        simp
      exact funext hr ▸ (r ≪≫ₗ ε).bijective
    exact ⟨⟨fun {x y} g => by
        obtain ⟨g', rfl⟩ := Φ.hom.toFunctor.map_surjective g
        obtain ⟨f, rfl⟩ := (hb x y).2 g'
        exact ⟨f, rfl⟩⟩,
      ⟨fun {x y} {f f'} h => (hb x y).1 (Φ.hom.toFunctor.map_injective h)⟩⟩
  -- the bimodule functor with value `m` at the one-dimensional space
  have := isEquivalence_evalUnit_vect M
  let f := (evalUnit M).objPreimage m
  let ef : f.toFunctor.obj o ≅ m := (evalUnit M).objObjPreimageIso m
  have hf : ∀ V : (regular (vect k)).carrier,
      Nonempty (G.obj (f.toFunctor.obj V) ≅ V) := fun V => ⟨by
    let V' : (vect k).carrier := V
    let unitIso : V' ⊗ 𝟙_ (vect k).carrier ≅ V' := ρ_ V'
    let a : f.toFunctor.obj V ≅ V' ⊙ₗ m :=
      f.toFunctor.mapIso (ρ_ V').symm ≪≫
        (Functor.LeftLinear.μₗIso f.toFunctor V' o).symm ≪≫
        Dualizable.actionRightIso _ ef
    exact G.mapIso a ≪≫ Φ.hom.toFunctor.mapIso
      ((Dualizable.pureTensorLeftIso c _ m n).symm ≪≫ Dualizable.actionRightIso _ e) ≪≫
      (Functor.LeftLinear.μₗIso Φ.hom.toFunctor V' z).symm ≪≫
      Dualizable.actionRightIso _ iz ≪≫ unitIso⟩
  have := f.isRightExactLinear.1
  have := f.isRightExactLinear.2.1
  have : IsSemisimple (regular (vect k)).carrier := fgModuleCat_isSemisimple
  have := hGff.1
  have := hGff.2
  have : f.toFunctor.IsEquivalence :=
    Dualizable.isEquivalence_of_obj_iso (k := k) f.toFunctor G hf fun y =>
      ⟨G.preimageIso (hf (G.obj y)).some⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := exists_inverse_of_isEquivalence f this
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

end

end FusionFieldTheory

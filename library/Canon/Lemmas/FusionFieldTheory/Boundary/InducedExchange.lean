/-
Induced endofunctors of a composite with a free factor.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.PureTensors

/-!
# Induced endofunctors at a free factor

A composite of the regular module category of `E` with `N` is `N`, through `n ↦ 𝟙 ⊠ n`, and the
endofunctor induced by the identity and an endofunctor `g` of `N` acts there by `g`.

* `FusionFieldTheory.Boundary.unitTensor`: `n ↦ 𝟙 ⊠ n`, an equivalence.
* `FusionFieldTheory.Boundary.rightFactorIso`: the action.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction

namespace FusionFieldTheory.Boundary

noncomputable section

universe w

variable {k : Type w} [Field k] {A E : FinTensorCat.{w, w, w + 1} k} {N N' : FinBimodCat k E A}
  {Q Q' : FinBimodCat k (FinTensorCat.vect k) A}

/-- The pure tensors with the unit of `E`. -/
abbrev unitTensor (c : Composite (vectRegular E) N Q) : N.carrier ⥤ Q.carrier :=
  c.functor.functor.obj (𝟙_ E.carrier)

/-- A composite with the regular module category is its second factor. -/
theorem isEquivalence_unitTensor (c : Composite (vectRegular E) N Q) :
    (unitTensor c).IsEquivalence := by
  obtain ⟨Φ, hΦ, ⟨ψ⟩⟩ := (isRelativeDeligneProduct_ofLeftAction N.leftAction_bilinear
    N.isFiniteAbelian.abelian).exists_equivalence c.isRelativeDeligneProduct
  let l : 𝟭 N.carrier ≅ MonoidalLeftAction.actionLeft N.carrier (𝟙_ E.carrier) :=
    NatIso.ofComponents (fun n => (λₗ n).symm) fun f =>
      (MonoidalLeftAction.actionUnitIso_inv_naturality f).symm
  exact Functor.isEquivalence_of_iso (Functor.isoWhiskerRight l Φ.functor ≪≫
    (BalancedFunctor.functorIso ψ).app (𝟙_ E.carrier))

variable {c : Composite (vectRegular E) N Q}

/-- The functor induced by the identity and `g` acts by `g`. -/
@[simps!]
def rightFactorIso {g : N ⟶ N} {H : Q ⟶ Q}
    (e : ∀ (m : (vectRegular E).carrier) (n : N.carrier),
      H.toFunctor.obj (Dualizable.pureTensor c m n) ≅
        Dualizable.pureTensor c ((𝟙 (vectRegular E) : vectRegular E ⟶ _).toFunctor.obj m)
          (g.toFunctor.obj n))
    (he : c.IsInducedIso c (𝟙 _) g H e) :
    unitTensor c ⋙ H.toFunctor ≅ g.toFunctor ⋙ unitTensor c :=
  NatIso.ofComponents (fun n => e (𝟙_ E.carrier) n) fun {n n'} f => by
    let u : (vectRegular E).carrier := 𝟙_ E.carrier
    have hu : ∀ x : N.carrier, (c.functor.functor.map (𝟙 u)).app x = 𝟙 _ := fun x => by
      rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
    let e' : ∀ x : N.carrier, H.toFunctor.obj ((c.functor.functor.obj u).obj x) ⟶
        (c.functor.functor.obj u).obj (g.toFunctor.obj x) := fun x => (e u x).hom
    have h : H.toFunctor.map ((c.functor.functor.map (𝟙 u)).app n ≫
          (c.functor.functor.obj u).map f) ≫ e' n' =
        e' n ≫ (c.functor.functor.map (𝟙 u)).app (g.toFunctor.obj n) ≫
          (c.functor.functor.obj u).map (g.toFunctor.map f) := he.1 (𝟙 u) f
    rw [hu, hu, Category.id_comp, Category.id_comp] at h
    exact h

end

end FusionFieldTheory.Boundary

import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictFamily
import Canon.Lemmas.Links2.Proofs.Strictification.Chains
import Canon.Published2.Bicategory.Strictification.Restriction

/-!
# Families of restrictions and the strictification of a pseudofunctor

The chains of a weak calculus of squares form a diagram of categories.  A family of restrictions on
a chain length is the same as an object of the strictification of this diagram, all of whose
isomorphisms are paths, and a natural family of arrows is the same as a morphism of the
strictification.

## Main definitions

* `Published2.Links.Strictification.familyEquiv`: the comparison of the families.
* `Published2.Links.Strictification.familyHomEquiv`: the comparison of the natural families.
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat.PointedMorita HigherCat.PointedMorita.WeakCalculus

namespace Published2.Links.Strictification

variable {E : WeakCalculus.{u}} {m n : ℕ}

/-- A path is an isomorphism of the category of chains. -/
noncomputable def pathIso {x y : Chain E.toSquareData n} (f : x ⟶ y) (hf : E.IsPath f.val) :
    x ≅ y where
  hom := f
  inv := ⟨E.symmPath hf, (src_symmPath hf).trans f.tgt_val, (tgt_symmPath hf).trans f.src_val⟩
  hom_inv_id := Chain.hom_ext ((comp_symmPath hf _).trans (congrArg _ f.src_val))
  inv_hom_id := Chain.hom_ext ((symmPath_comp hf _).trans (congrArg _ f.tgt_val))

/-- The object of the strictification given by a family. -/
noncomputable def ofFamily (x : E.Family n) :
    Published2.Strictification (chains E.toSquareData) ⦋n⦌ where
  obj _ f := ⟨x.pt f⟩
  iso _ _ f g gf w := pathIso
    ⟨x.cmp g f, x.src_cmp g f, (x.tgt_cmp g f).trans (congrArg x.pt w)⟩ (x.isPath_cmp g f)
  iso_id d f := Chain.hom_ext ((x.cmp_id f).trans (chains_mapId_val _ _ _).symm)
  iso_comp d e k f g h gf hg hgf w₁ w₂ w₃ := by
    subst w₁ w₂ w₃
    exact Chain.hom_ext ((E.comp_congr (chains_mapComp'_val _ _ _ _ _ _) rfl _).trans
      ((E.one_comp' _).trans (x.cmp_comp h g f)))

/-- The arrow of an isomorphism of an object of the strictification does not depend on the name of
the composite. -/
theorem iso_val_congr (X : Published2.Strictification (chains E.toSquareData) ⦋n⦌)
    {d e : SimplexCategory} (f : d ⟶ ⦋n⦌) (g : e ⟶ d) {k k' : e ⟶ ⦋n⦌} (w : g ≫ f = k)
    (w' : g ≫ f = k') :
    Chain.Hom.val (X.iso f g k w).hom = Chain.Hom.val (X.iso f g k' w').hom := by
  subst w w'
  rfl

/-- The families of restrictions on a chain length are the objects of the strictification of the
diagram of the categories of chains all of whose isomorphisms are paths. -/
noncomputable def familyEquiv : E.Family n ≃
    {X : Published2.Strictification (chains E.toSquareData) ⦋n⦌ //
      ∀ ⦃d e : SimplexCategory⦄ (f : d ⟶ ⦋n⦌) (g : e ⟶ d) (gf : e ⟶ ⦋n⦌) (w : g ≫ f = gf),
        E.IsPath (Chain.Hom.val (X.iso f g gf w).hom)} where
  toFun x := ⟨ofFamily x, fun _ _ f g _ _ => x.isPath_cmp g f⟩
  invFun X :=
    { pt θ := (X.1.obj θ).val
      cmp ψ θ := Chain.Hom.val (X.1.iso θ ψ (ψ ≫ θ)).hom
      isPath_cmp ψ θ := X.2 _ _ _ _
      src_cmp ψ θ := Chain.Hom.src_val (X.1.iso θ ψ (ψ ≫ θ)).hom
      tgt_cmp ψ θ := Chain.Hom.tgt_val (X.1.iso θ ψ (ψ ≫ θ)).hom
      cmp_comp χ ψ θ := by
        have h := congrArg Chain.Hom.val
          (X.1.iso_comp θ ψ χ (ψ ≫ θ) (χ ≫ ψ) (χ ≫ ψ ≫ θ) rfl rfl rfl)
        refine ((E.comp_congr (chains_mapComp'_val _ _ _ _ _ _) rfl _).trans
          (E.one_comp' _)).symm.trans (h.trans (iso_val_congr _ _ _ _ _)) }
  left_inv x := rfl
  right_inv X := by
    obtain ⟨⟨obj, iso, h, h'⟩, hX⟩ := X
    refine Subtype.ext ?_
    refine (Published2.Strictification.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
    funext d e f g gf w
    subst w
    exact Iso.ext rfl

/-- The natural families of arrows between two families of restrictions are the morphisms of the
strictification between the corresponding objects. -/
def familyHomEquiv (x y : E.Family n) : {f : E.FamilyHom n // f.dom = x ∧ f.cod = y} ≃
    Published2.Strictification.Hom (familyEquiv x).1 (familyEquiv y).1 where
  toFun f :=
    { app d θ := ⟨f.1.app θ, (f.1.src_app θ).trans (congrArg (·.pt θ) f.2.1),
        (f.1.tgt_app θ).trans (congrArg (·.pt θ) f.2.2)⟩
      naturality d e θ ψ k w := by
        obtain ⟨f, rfl, rfl⟩ := f
        subst w
        exact Chain.hom_ext (f.natural ψ θ).choose_spec.choose_spec.symm }
  invFun φ := ⟨
    { dom := x
      cod := y
      app θ := (φ.app θ).val
      src_app θ := (φ.app θ).src_val
      tgt_app θ := (φ.app θ).tgt_val
      natural ψ θ := ⟨_, _, congrArg Chain.Hom.val (φ.naturality θ ψ (ψ ≫ θ) rfl).symm⟩ },
    rfl, rfl⟩
  left_inv f := by
    obtain ⟨f, rfl, rfl⟩ := f
    rfl
  right_inv φ := rfl

/-- The family of the restrictions of a chain is the object of the strictification that the chain
gives. -/
theorem familyEquiv_of (x : E.Ob n) :
    (familyEquiv (Family.of x)).1 =
      (Published2.Strictification.of (chains E.toSquareData) ⦋n⦌).obj (Chain.mk x) := by
  refine (Published2.Strictification.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
  funext d e f g k w
  subst w
  exact Iso.ext (Chain.hom_ext
    (chains_mapComp'_inv_val E.toSquareData f.op g.op (g ≫ f).op rfl (Chain.mk x)).symm)

/-- Restriction of families is the restriction of the strictification. -/
theorem familyEquiv_restrict (ρ : ⦋m⦌ ⟶ ⦋n⦌) (x : E.Family n) :
    (familyEquiv (x.restrict ρ)).1 =
      (Published2.Strictification.restrict ρ).obj (familyEquiv x).1 :=
  rfl

end Published2.Links.Strictification

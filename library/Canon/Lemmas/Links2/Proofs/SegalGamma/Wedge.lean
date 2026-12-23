import Canon.CobordismLow.Structured.Proofs.Semiadditive.Wedge
import Canon.Lemmas.Links2.SegalGamma.Wedge
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The two wedges of finite pointed sets

The wedge of a finite family of objects of Segal's category `Γ` is formed for families over any
finite set in the proofs (`CobordismLow.Semiadditive.wedge`), with some numbering of the elements of
the wedge, and officially for families over `Fin k`, in lexicographic order.

## Main results

* `wedgeObj_eq`: the wedges are the same object of `Γ`.
* `wedgeIso`: the two wedge functors are isomorphic, for every numbering of the index set.
* `wedgeHomEquiv_eq`, `wedgeAdjunction_homEquiv_eq`: the isomorphism respects the universal
  properties of the two wedges, and so their adjunctions with the diagonal.
-/

open CategoryTheory HigherCat

namespace Published2.Links.SegalGamma

variable {ι : Type} [Fintype ι] {k : ℕ} (e : Fin k ≃ ι)

/-- The families of finite pointed sets over `ι` as families over `Fin k`. -/
abbrev renumber : (ι → SegalGamma) ⥤ (Fin k → SegalGamma) :=
  Pi.comap (fun _ : ι => SegalGamma) e

/-- The wedge of a family is the same finite pointed set in both readings. -/
theorem wedgeObj_eq (S : ι → SegalGamma) :
    CobordismLow.Semiadditive.wedgeObj S =
      (Published2.SegalGamma.wedge k).obj ((renumber e).obj S) :=
  (e.sum_comp fun i => CobordismLow.Semiadditive.rank (S i)).symm

/-- The official universal property of the wedge, for families over `ι`. -/
def homEquiv (S : ι → SegalGamma) (U : SegalGamma) :
    ((renumber e ⋙ Published2.SegalGamma.wedge k).obj S ⟶ U) ≃
      (S ⟶ (CobordismLow.Semiadditive.gammaDiag ι).obj U) :=
  (Published2.SegalGamma.wedgeHomEquiv ((renumber e).obj S) U).trans
    (Equiv.piCongrLeft (fun i => S i ⟶ U) e)

omit [Fintype ι] in
theorem homEquiv_apply (S : ι → SegalGamma) (U : SegalGamma)
    (f : (renumber e ⋙ Published2.SegalGamma.wedge k).obj S ⟶ U) (a : Fin k) :
    homEquiv e S U f (e a) = Published2.SegalGamma.wedgeIncl ((renumber e).obj S) a ≫ f :=
  Equiv.piCongrLeft_apply_apply (fun i => S i ⟶ U) e
    (Published2.SegalGamma.wedgeHomEquiv ((renumber e).obj S) U f) a

/-- The official wedge of families over `ι` is left adjoint to the diagonal. -/
def adjunction :
    renumber e ⋙ Published2.SegalGamma.wedge k ⊣ CobordismLow.Semiadditive.gammaDiag ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv e
      homEquiv_naturality_left_symm := fun {S' S U} f g => by
        refine (homEquiv e S' U).injective (funext fun i => ?_)
        obtain ⟨a, rfl⟩ := e.surjective i
        rw [Equiv.apply_symm_apply, homEquiv_apply]
        have h := homEquiv_apply e S U ((homEquiv e S U).symm g) a
        rw [Equiv.apply_symm_apply] at h
        exact (congrArg (f (e a) ≫ ·) h).trans
          (Published2.SegalGamma.wedgeIncl_comp_map_assoc ((renumber e).map f) a _).symm
      homEquiv_naturality_right := fun {S U U'} f g => by
        refine funext fun i => ?_
        obtain ⟨a, rfl⟩ := e.surjective i
        rw [homEquiv_apply]
        exact (Category.assoc _ f g).symm.trans
          (congrArg (· ≫ g) (homEquiv_apply e S U f a).symm) }

/-- The two wedge functors on the families of finite pointed sets over a finite set `ι` are
isomorphic, for every numbering of `ι`. -/
noncomputable def wedgeIso :
    CobordismLow.Semiadditive.wedge ι ≅ renumber e ⋙ Published2.SegalGamma.wedge k :=
  (CobordismLow.Semiadditive.wedgeAdjunction ι).leftAdjointUniq (adjunction e)

/-- The isomorphism of the wedges respects the two universal properties: a map out of the wedge has
the same restriction to each member in both. -/
theorem wedgeHomEquiv_eq (S : ι → SegalGamma) (U : SegalGamma)
    (f : (Published2.SegalGamma.wedge k).obj ((renumber e).obj S) ⟶ U) (a : Fin k) :
    CobordismLow.Semiadditive.wedgeHomEquiv S U ((wedgeIso e).hom.app S ≫ f) (e a) =
      Published2.SegalGamma.wedgeHomEquiv ((renumber e).obj S) U f a := by
  refine Eq.trans ?_ (homEquiv_apply e S U f a)
  have h : (CobordismLow.Semiadditive.wedgeAdjunction ι).homEquiv S U
      ((wedgeIso e).hom.app S ≫ f) = (adjunction e).homEquiv S U f := by
    rw [Adjunction.homEquiv_naturality_right, wedgeIso,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  rw [CobordismLow.Semiadditive.wedgeAdjunction_homEquiv] at h
  refine (congrFun h (e a)).trans ?_
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The isomorphism of the two wedges over `Fin k` respects their adjunctions with the diagonal. -/
theorem wedgeAdjunction_homEquiv_eq (S : Fin k → SegalGamma) (U : SegalGamma)
    (f : (Published2.SegalGamma.wedge k).obj S ⟶ U) :
    (CobordismLow.Semiadditive.wedgeAdjunction (Fin k)).homEquiv S U
        ((wedgeIso (Equiv.refl (Fin k))).hom.app S ≫ f) =
      (Published2.SegalGamma.wedgeAdjunction k).homEquiv S U f := by
  rw [CobordismLow.Semiadditive.wedgeAdjunction_homEquiv, Published2.SegalGamma.wedgeAdjunction,
    Adjunction.mkOfHomEquiv_homEquiv]
  exact funext fun a => wedgeHomEquiv_eq (Equiv.refl (Fin k)) S U f a

end Published2.Links.SegalGamma

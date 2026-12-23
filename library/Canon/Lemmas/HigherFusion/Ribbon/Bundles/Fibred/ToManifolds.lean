import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Spaces
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Groupoids

/-!
# Constructible bundles in products with given fibres, as constructible bundles

## Main definitions

* `HigherFusion.FibredBundle.toGroupoid D`: the bundles with the fibres `D`, as objects of the
  simplicial groupoid of constructible bundles.
* `HigherFusion.FibredBundle.toManifolds`: the map to the simplicial space of constructible bundles.
-/

open CategoryTheory

noncomputable section

namespace HigherFusion.FibredBundle

open ConstructibleBundle
open HigherCat (diagNerve sigmaDesc)

variable {m n : ℕ} (D : Fin (n + 1) → WalledFibre)

/-- A bundle whose link maps are constructible bundles, with identities, as a chain of
isomorphisms. -/
abbrev constChain (a n : ℕ) (L : SimplexCategoryᵒᵖ)
    (X : {X : ConstructibleBundle (.simplex L.unop.len) n // linkedBundles.holds X}) :
    Fin (a + 1) ⥤ (bundleGroupoid linkedBundles n).obj L :=
  (Functor.const (Fin (a + 1))).obj (⟨⟨X.1, X.2⟩⟩ : Core (ObjectProperty.FullSubcategory _))

/-- The bundles with given fibres, as objects of the simplicial groupoid of constructible
bundles. -/
def toGroupoid : space D ⟶ diagNerve.obj (bundleGroupoid linkedBundles n) where
  app L := TypeCat.ofHom fun b => constChain L.unop.len n L ⟨b.1.toConstructible, b.2⟩
  naturality _ _ _ := rfl

/-- Restrictions along operators of the simplex are those of constructible bundles. -/
theorem toGroupoid_reindex (θ : Fin (m + 1) →o Fin (n + 1)) :
    spaces.map θ D ≫ toGroupoid (D ∘ θ) =
      toGroupoid D ≫ diagNerve.map (groupoidReindex linkedBundles θ) := by
  ext L b : 4
  have h : constChain L.unop.len n L ⟨b.1.toConstructible, b.2⟩ ⋙
      ((groupoidReindex linkedBundles θ).app L).toFunctor =
        constChain L.unop.len m L ⟨b.1.toConstructible.reindex θ, linkedBundles.reindex θ b.2⟩ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
      heq_of_eq (((groupoidReindex linkedBundles θ).app L).toFunctor.map_id _)
  exact (congrArg (constChain L.unop.len m L) (Subtype.ext
    (FibredBundle.toConstructible_reindex b.1 θ _ _))).trans h.symm

/-- The bundles with given fibres, as constructible bundles. -/
def toManifolds :
    spaces.total ⟶ fullBundles linkedBundles ⋙ CobordismProgram.Bisimplicial.diag where
  app N := sigmaDesc fun D => toGroupoid D ≫ (diagBundleGroupoid linkedBundles N).inv
  naturality N N' θ := by
    ext L x : 4
    have h := congrArg (fun f => (diagBundleGroupoid linkedBundles N').inv.app L (f.app L x.2))
      (toGroupoid_reindex x.1 θ.unop.toOrderHom)
    exact h.trans (congrArg (fun f => f.app L ((toGroupoid x.1).app L x.2))
      (diagBundleGroupoid_inv_reindex linkedBundles θ)).symm

end HigherFusion.FibredBundle

end

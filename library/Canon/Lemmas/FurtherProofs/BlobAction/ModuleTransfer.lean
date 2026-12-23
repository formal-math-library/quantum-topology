/-
The action on a complex equivalent to a strict module.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Gauge
import Canon.Lemmas.FurtherProofs.BlobAction.VertexValues

/-!
# Actions on complexes homotopy equivalent to strict modules

Let a differential graded algebra `A`, whose complex is the chains of a simplicial set, act strictly
on `M`, and let `B` be homotopy equivalent to `M`.  If the vertices act on `B` by given chain maps
that agree with the action on `M` up to homotopy, then there is an action of `A` on `B` with exactly
these values on the vertices; it is associative up to homotopy and the first operation of an A∞
module.  Maps of strict modules induce maps that commute with these actions up to homotopy.

## Main results

* `BlobAction.exists_action_of_homotopyEquiv`: the action.
* `BlobAction.nonempty_homotopy_action_naturality`: its naturality.
-/

open CategoryTheory Limits MonoidalCategory DirectSum Simplicial ChainFactorization
open FieldTheoryResults.BlobAction StatementNotions.ChainPairing
open scoped MonObj TensorProduct

universe u

noncomputable section

namespace BlobAction

variable {R : Type u} [CommRing R]

/-- The action on a retract, restricted to an element of degree zero. -/
theorem restrictLeft_transferredAction {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
    {B M : ChainComplex (ModuleCat.{u} R) ℕ} (act : A.X ⊗ M ⟶ M) (i : B ⟶ M) (r : M ⟶ B)
    (x : A.X.X 0) :
    restrictLeft (transferredAction act i r) x = i ≫ restrictLeft act x ≫ r := by
  ext q y
  exact pairing_transferredAction act i r (zero_add q) x y

/-- **The action on a complex equivalent to a strict module**, with given values on the vertices. -/
theorem exists_action_of_homotopyEquiv {K : SSet.{u}}
    [MonObj (K.chainComplex (ModuleCat.of R R))] {B M : ChainComplex (ModuleCat.{u} R) ℕ}
    (act : K.chainComplex (ModuleCat.of R R) ⊗ M ⟶ M)
    (hact : μ[K.chainComplex (ModuleCat.of R R)] ▷ M ≫ act = (α_ _ _ _).hom ≫ _ ◁ act ≫ act)
    (φ : HomotopyEquiv B M) (F : K _⦋0⦌ → (B ⟶ B))
    (hF : ∀ v, Nonempty (Homotopy (F v ≫ φ.hom) (φ.hom ≫ restrictLeft act (simplexChain R v)))) :
    ∃ e : K.chainComplex (ModuleCat.of R R) ⊗ B ⟶ B,
      Nonempty (Homotopy e (transferredAction (A := ⟨K.chainComplex (ModuleCat.of R R)⟩) act
        φ.hom φ.inv)) ∧
      (∀ v, restrictLeft e (simplexChain R v) = F v) ∧
      Nonempty (Homotopy (μ[K.chainComplex (ModuleCat.of R R)] ▷ B ≫ e)
        ((α_ _ _ _).hom ≫ _ ◁ e ≫ e)) ∧
      ∃ m : AInfinityModule ⟨K.chainComplex (ModuleCat.of R R)⟩ B, ∀ (p q : ℕ)
        (a : (K.chainComplex (ModuleCat.of R R)).X p) (b : B.X q),
        m.op 1 ![lof R ℕ (fun l => (K.chainComplex (ModuleCat.of R R)).X l) p a]
            (lof R ℕ (fun l => B.X l) q b) =
          lof R ℕ (fun l => B.X l) (p + q) (e.f (p + q) ((HomologicalComplex.ιTensorObj
            (K.chainComplex (ModuleCat.of R R)) B p q (p + q) rfl).hom (a ⊗ₜ[R] b))) := by
  obtain ⟨e, ⟨he⟩, hv⟩ := exists_homotopy_restrictLeft_eq
    (transferredAction (A := ⟨K.chainComplex (ModuleCat.of R R)⟩) act φ.hom φ.inv) F fun v =>
      ⟨(Homotopy.ofEq (Category.comp_id (F v)).symm).trans
        ((φ.homotopyHomInvId.symm.compLeft (F v)).trans
          ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
            (((hF v).some.compRight φ.inv).trans (Homotopy.ofEq
              ((Category.assoc _ _ _).trans (restrictLeft_transferredAction
                (A := ⟨K.chainComplex (ModuleCat.of R R)⟩) act φ.hom φ.inv _).symm)))))⟩
  exact ⟨e, ⟨he⟩, hv, exists_aInfinityModule_of_homotopy_transferredAction
    (A := ⟨K.chainComplex (ModuleCat.of R R)⟩) act hact φ.homotopyInvHomId e he⟩

/-- **Naturality** of the action on complexes equivalent to strict modules. -/
theorem nonempty_homotopy_action_naturality {A A' : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
    {B M B' M' : ChainComplex (ModuleCat.{u} R) ℕ} (act : A.X ⊗ M ⟶ M) (act' : A'.X ⊗ M' ⟶ M')
    (φ : HomotopyEquiv B M) (φ' : HomotopyEquiv B' M') (α : A.X ⟶ A'.X) (f : M ⟶ M') (g : B ⟶ B')
    (hf : Homotopy ((α ⊗ₘ f) ≫ act') (act ≫ f)) (hg : Homotopy (g ≫ φ'.hom) (φ.hom ≫ f))
    {e : A.X ⊗ B ⟶ B} {e' : A'.X ⊗ B' ⟶ B'}
    (he : Homotopy e (transferredAction act φ.hom φ.inv))
    (he' : Homotopy e' (transferredAction act' φ'.hom φ'.inv)) :
    Nonempty (Homotopy ((α ⊗ₘ g) ≫ e') (e ≫ g)) := by
  -- the inverse equivalences are compatible with the maps as well
  have hinv : Homotopy (f ≫ φ'.inv) (φ.inv ≫ g) :=
    (Homotopy.ofEq (Category.id_comp _).symm).trans <|
      (φ.homotopyInvHomId.symm.compRight (f ≫ φ'.inv)).trans <|
      (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
      ((hg.symm.compRight φ'.inv).compLeft φ.inv).trans <|
      (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
      (φ'.homotopyHomInvId.compLeft (φ.inv ≫ g)).trans (Homotopy.ofEq (Category.comp_id _))
  have h₁ : Homotopy ((α ⊗ₘ g) ≫ A'.X ◁ φ'.hom) (A.X ◁ φ.hom ≫ (α ⊗ₘ f)) :=
    (Homotopy.ofEq (by
      show _ = α ⊗ₘ (g ≫ φ'.hom)
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id])).trans <|
      (HomologicalComplex.mapBifunctorMapHomotopy₂ α hg
        (curriedTensor (ModuleCat.{u} R)) (.down ℕ)).trans <|
      Homotopy.ofEq (by
        show α ⊗ₘ (φ.hom ≫ f) = _
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp])
  exact ⟨(he'.compLeft (α ⊗ₘ g)).trans <|
    (Homotopy.ofEq (by simp only [transferredAction, Category.assoc])).trans <|
    (h₁.compRight (act' ≫ φ'.inv)).trans <|
    (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
    ((hf.compRight φ'.inv).compLeft (A.X ◁ φ.hom)).trans <|
    (Homotopy.ofEq (by simp only [Category.assoc])).trans <|
    (hinv.compLeft (A.X ◁ φ.hom ≫ act)).trans <|
    (Homotopy.ofEq (by simp only [transferredAction, Category.assoc])).trans
      (he.symm.compRight g)⟩

end BlobAction

end

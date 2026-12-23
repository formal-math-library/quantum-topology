import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PatternAlgebra
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone
import Canon.Published2.PatternDiscs

/-!
# Discs in the surface of a gluing pattern

The proofs construct a cocone on the surface of a gluing pattern.  Its value at a family of discs is
the functor that sends labels of the discs to the free module on their product, in the order of the
positions of the discs.  Over the official algebra of the pattern this is, up to a natural
isomorphism, the official functor of as many discs.

## Main definition

* `Published2.Links.FactorizationHomology.patternCoconeValueIso`
-/

open CategoryTheory MonoidalCategory Canon
open Published2.Links.Category (toCoendAlgebra)

noncomputable section

universe w v u

namespace Published2.Links.FactorizationHomology

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- The indices in increasing order. -/
private def indices : (n : ℕ) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (indices n).map Fin.succ

/-- They are the list of all indices of Mathlib. -/
private theorem indices_eq : ∀ n, indices n = List.finRange n
  | 0 => rfl
  | n + 1 => by rw [indices, indices_eq n, List.finRange_succ]

/-- The indices by increasing key are a rearrangement of them. -/
private theorem keyList_perm_indices {K : Type*} [LinearOrder K] {r : ℕ} (κ : Fin r → K) :
    (keyList κ).Perm (indices r) :=
  (List.perm_ext_iff_of_nodup (nodup_keyList κ)
    (indices_eq r ▸ List.nodup_finRange r)).2 fun i => by simp [mem_keyList, indices_eq]

/-- A map of the first factors, with a commuting square of maps of the others. -/
private theorem tensor_square {X Y S T S' T' : A} {a : X ⟶ Y} {s : S ⟶ T} {s' : S' ⟶ T'}
    {p : S ⟶ S'} {q : T ⟶ T'} (h : s ≫ q = p ≫ s') : (a ⊗ₘ s) ≫ Y ◁ q = X ◁ p ≫ (a ⊗ₘ s') := by
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.comp_id, Category.id_comp]

/-- Relabelling a list is natural in the objects. -/
private theorem relabel_naturality {α β : Type*} (e : β → α) {f g : α → A} (η : ∀ a, f a ⟶ g a) :
    ∀ L : List β, tensorListMap η (L.map e) ≫ (tensorListRelabelIso g e L).hom =
      (tensorListRelabelIso f e L).hom ≫ tensorListMap (fun b => η (e b)) L
  | [] => rfl
  | _ :: L => tensor_square (relabel_naturality e η L)

/-- The product of the list of all indices is the product of the tuple. -/
private def tupleIso : ∀ n, tensorListFunctor A (indices n) ≅ tensorTupleFunctor A n
  | 0 => NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  | 1 => NatIso.ofComponents (fun X => ρ_ (X 0)) fun {_ Y} η =>
      (congrArg (· ≫ (ρ_ (Y 0)).hom) (tensorHom_id (η 0) (𝟙_ A))).trans (rightUnitor_naturality _)
  | n + 2 => NatIso.ofComponents
      (fun X => whiskerLeftIso (X 0) (tensorListRelabelIso X Fin.succ (indices (n + 1)) ≪≫
        (tupleIso (n + 1)).app fun i => X i.succ)) fun {X Y} η => tensor_square <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (tupleIso (n + 1)).hom.app fun i => Y i.succ)
        (relabel_naturality Fin.succ η (indices (n + 1)))).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg ((tensorListRelabelIso X Fin.succ (indices (n + 1))).hom ≫ ·)
        ((tupleIso (n + 1)).hom.naturality (X := fun i => X i.succ) (Y := fun i => Y i.succ)
          fun i => η i.succ)).trans (Category.assoc _ _ _).symm

/-- Free modules of the proofs are the official ones. -/
private def freeIso (a : Mon A) : freeModule a ⋙ (algebraEquivMod a).functor ≅ Mod.free a.X :=
  Iso.refl _

variable (k : Type w) [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A] [∀ X : A, (tensorLeft X).IsLeftAdjoint]
  {n : ℕ} (P : Canon.GluingPattern n) (F : Canon.CoendAlgebra A)
  {J : Fin n → (freeModule ((patternEquiv P).algebra (toCoendAlgebra F)) ≅
    freeModule ((patternEquiv P).algebra (toCoendAlgebra F)))}
  (hJ : P.JumpsExchange J) (hmul : ∀ p, ListedMove.IsMultiplicativeJump (J p))
  (hone : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _)

/-- **Discs in the surface of a gluing pattern.**  For every family of `r` discs in the surface of a
gluing pattern, the value of the cocone of the proofs over the official algebra of the pattern is
naturally isomorphic to the official functor of `r` discs, whatever the jumps round the handles are.
The isomorphism brings the labels from the order of the positions of the discs into the order of
their numbers by a positive braid. -/
def patternCoconeValueIso {r : ℕ} (e : DiscEmbeddings P.orientation r) :
    ((P.patternCocone k hJ hmul hone).value r).obj ⟨e⟩ ⋙ (algebraEquivMod _).functor ≅
      PatternDiscs.functor (patternEquiv P) (toCoendAlgebra F) r :=
  Functor.isoWhiskerRight (positiveBraidNatIso A (keyList_perm_indices _) ≪≫ tupleIso r)
    (freeModule _ ⋙ (algebraEquivMod _).functor) ≪≫ Functor.isoWhiskerLeft _ (freeIso _)

end Published2.Links.FactorizationHomology

/-
The region category of one region more is a Deligne product.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BraidedCompletion
import Canon.Lemmas.FurtherTheory.RTDefect.RegionSingle
import Canon.Lemmas.FurtherTheory.RTDefect.RegionSplit
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.HomTensor
import Canon.TensorCat.ProdTwist

/-!
# The region category of one region more

For a region `i` outside `S`, the category of the regions in `S` and `i` is the Deligne product of
`C i` and the category of `S`, with the product braiding and the product twist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided

noncomputable section

universe v u u₁ u₂

namespace FurtherTheory.RTDefect

variable {k : Type v} [Field k]

section Pairs

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]

variable (k) in
/-- The automorphism `θ_X ⊗ θ'_Y` of the pairs. -/
def productTwist (θ : 𝟭 K ≅ 𝟭 K) (θ' : 𝟭 L ≅ 𝟭 L) :
    𝟭 (LinearProduct k K L) ≅ 𝟭 (LinearProduct k K L) :=
  NatIso.ofComponents (fun p => LinearProduct.isoMk (θ.app p.1) (θ'.app p.2)) fun {p q} s => by
    induction s using LinearProduct.hom_induction with
    | add s s' hs hs' =>
      simp only [Functor.id_map] at hs hs' ⊢
      rw [Preadditive.add_comp, Preadditive.comp_add, hs, hs']
    | homMk f g =>
      exact congrArg₂ (LinearProduct.homMk (p := p) (q := q)) (θ.hom.naturality f)
        (θ'.hom.naturality g)

end Pairs

variable {ι : Type} [DecidableEq ι] {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsRibbon (θ i))
  {i : ι} {S : Finset ι}
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- If the families over `S` generate a braided category `L` under direct sums, the region category
of `S` and `i` is the Deligne product of `C i` and `L`. -/
theorem exists_isDeligneProduct_of_generates (hi : i ∉ S)
    (H : FamilyProduct k (fun l : S => C l) ⥤ L) [H.Braided] [H.Additive] [H.Linear k] [H.Full]
    [H.Faithful] (h : ∀ Z : L, ∃ (n : ℕ) (a : Fin n → FamilyProduct k fun l : S => C l)
      (b : Bicone fun j => H.obj (a j)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z))
    {θ' : 𝟭 L ≅ 𝟭 L}
    (hH : ∀ X, H.map ((FamilyProduct.twist fun l : S => θ l).hom.app X) = θ'.hom.app (H.obj X)) :
    ∃ (T : C i × L ⥤ (regionCategory k hθ (insert i S)).Obj) (_ : T.Monoidal),
      IsDeligneProduct k T ∧ IsProdBraided T ∧
        IsProdTwist T (θ i) θ' (regionCategory k hθ (insert i S)).twist := by
  let M := LinearProduct.map k (𝟭 (C i)) H
  let E := Mat_.embedding (LinearProduct k (C i) L)
  have := Mat_.embedding_linear (C := LinearProduct k (C i) L) k
  let J := split k C hi ⋙ M ⋙ E
  have hJ : ∀ Z, ∃ (n : ℕ) (a : Fin n → FamilyProduct k fun l : ↥(insert i S) => C l)
      (b : Bicone fun j => J.obj (a j)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
    intro Z
    obtain ⟨n, a, b, ⟨hb⟩, ⟨e⟩⟩ :=
      LinearProduct.exists_bicone_map_comp_embedding (𝟭 (C i)) H h Z
    obtain ⟨b', hb', hp⟩ := exists_bicone_of_iso (G := fun j =>
      J.obj ((split k C hi).objPreimage (a j)))
      (fun j => (M ⋙ E).mapIso ((split k C hi).objObjPreimageIso (a j)).symm) b hb
    exact ⟨n, _, b', hb', ⟨eqToIso hp ≪≫ e⟩⟩
  obtain ⟨G, _, _, _, hG, ht⟩ := exists_completionEquivalence (k := k) J hJ
  let e := G.asEquivalence
  let _ : e.functor.Braided := ‹G.Braided›
  have : e.functor.Additive := ‹G.Additive›
  have : e.functor.Linear k := ‹G.Linear k›
  let _ := inverseBraided e
  have hT : PreservesTwist e.functor _ _ := ht (θ := FamilyProduct.twist fun l => θ l)
      (θ' := Mat_.twist (productTwist k (θ i) θ')) fun p => by
    refine (congrArg (M ⋙ E).map (split_map_twist θ hi p)).trans ?_
    refine Eq.trans (congrArg E.map ?_) (embedding_map_app (productTwist k (θ i) θ') _)
    exact congrArg (LinearProduct.homMk (p := M.obj (splitObj p)) (q := M.obj (splitObj p)) _)
      (hH (restrict p))
  let B := DeligneProduct.box k (C i) L
  let T := B ⋙ e.inverse
  let hT' : T.Monoidal := inferInstance
  refine ⟨T, hT', (DeligneProduct.isDeligneProduct_box k (C i) L).comp_isEquivalence e.inverse,
    comp_braided_braiding B e.inverse (DeligneProduct.isProdBraided_box k (C i) L), fun X Y => ?_⟩
  refine (hT.inverse e (B.obj (X, Y))).symm.trans (congrArg e.inverse.map ?_)
  exact (embedding_map_app (productTwist k (θ i) θ') (X, Y)).symm

variable (k) in
omit [DecidableEq ι] [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] in
/-- Every object of the category of a region is a direct sum of members of families. -/
theorem exists_bicone_member (j : ι) (Z : C j) :
    ∃ (n : ℕ) (a : Fin n → FamilyProduct k fun l : ({j} : Finset ι) => C l)
      (b : Bicone fun m => (member k C j).obj (a m)), Nonempty b.IsBilimit ∧
        Nonempty (b.pt ≅ Z) := by
  obtain ⟨n, a, b, hb, hZ⟩ := exists_bicone_id Z
  choose p hp using fun m => exists_member_eq (k := k) j (a m)
  obtain rfl : (fun m => (member k C j).obj (p m)) = a := funext hp
  exact ⟨n, p, b, hb, hZ⟩

end FurtherTheory.RTDefect

end

import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.FoldTransport
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The unit object and the tensor product are well defined and satisfy the laws up to equivalence

In an arbitrary symmetric monoidal infinity-category the tensor product is determined up to
natural equivalence and the unit object up to equivalence, and they satisfy the unit laws,
symmetry and associativity up to natural equivalence.

## Main results

* `FoundationalLemmas.areNaturallyEquivalent_of_isTensorProduct`: tensor products are unique.
* `FoundationalLemmas.isTensorProduct_of_areNaturallyEquivalent`: invariance.
* `FoundationalLemmas.nonempty_iso_of_isUnitObject`: unit objects are equivalent.
* `FoundationalLemmas.isUnitObject_of_isInvertibleEdge`: invariance.
* `FoundationalLemmas.areNaturallyEquivalent_const_tensor`,
  `FoundationalLemmas.areNaturallyEquivalent_tensor_const`: the unit laws.
* `FoundationalLemmas.areNaturallyEquivalent_braiding_tensor`: symmetry.
* `FoundationalLemmas.areNaturallyEquivalent_tensor_assoc`: associativity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T T' : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- The underlying infinity-category is a quasicategory. -/
theorem quasicategory_underlying (C : SymmetricMonoidalInfinityCategory.{u}) :
    Quasicategory (underlying C.proj : SSet.{u}) :=
  have := C.isSymmetricMonoidal.isCoCartesianFibration.1
  quasicategory_fibre _ _

/-- The value of a tensor product on a pair of diagrams is the fold of any family of pairs with
these members. -/
theorem areNaturallyEquivalent_tensor_fold (hT : C.IsTensorProduct T) {A : SSet.{u}}
    {W : A ⟶ fibre C.proj (NFin.pt 2)} {P Q : A ⟶ (underlying C.proj : SSet.{u})}
    {F G₀ G₁ : (fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    (hF : IsAssociatedFunctor C.proj (NFin.fold 2) F)
    (hG₀ : IsAssociatedFunctor C.proj (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor C.proj (NFin.rho 2 1) G₁)
    (h₀ : AreNaturallyEquivalent (W ≫ G₀) P) (h₁ : AreNaturallyEquivalent (W ≫ G₁) Q) :
    AreNaturallyEquivalent (lift P Q ≫ T) (W ≫ F) := by
  have := quasicategory_underlying C
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨F', G', hF', hG', h⟩ := hT
  have e₀ := h₀.symm.trans ((hG₀.areNaturallyEquivalent hq rfl (hG' 0)).comp_left W)
  have e₁ := h₁.symm.trans ((hG₁.areNaturallyEquivalent hq rfl (hG' 1)).comp_left W)
  have e := h.comp_left W
  rw [← Category.assoc W (lift _ _) T, comp_lift] at e
  exact ((e₀.prod_lift e₁).comp_right T).trans
    (e.symm.trans ((hF'.areNaturallyEquivalent hq rfl hF).comp_left W))

/-- Every pair of diagrams is the pair of members of a family of pairs, with functors of transport
along the fold and along the two projections. -/
theorem exists_family_of_pair {A : SSet.{u}} (P Q : A ⟶ (underlying C.proj : SSet.{u})) :
    ∃ (W : A ⟶ fibre C.proj (NFin.pt 2))
      (F G₀ G₁ : (fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)),
      IsAssociatedFunctor C.proj (NFin.fold 2) F ∧
        IsAssociatedFunctor C.proj (NFin.rho 2 0) G₀ ∧
        IsAssociatedFunctor C.proj (NFin.rho 2 1) G₁ ∧
        AreNaturallyEquivalent (W ≫ G₀) P ∧ AreNaturallyEquivalent (W ≫ G₁) Q := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (NFin.fold.{u} 2)
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NFin.rho.{u} 2 i)
  obtain ⟨W, hW⟩ := C.isSymmetricMonoidal.exists_family_of_members hG ![P, Q]
  exact ⟨W, F, G 0, G 1, hF, hG 0, hG 1, hW 0, hW 1⟩

/-- Any two tensor products are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isTensorProduct (hT : C.IsTensorProduct T)
    (hT' : C.IsTensorProduct T') : AreNaturallyEquivalent T T' := by
  have := quasicategory_underlying C
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁⟩ := exists_family_of_pair (C := C) (fst _ _) (snd _ _)
  have e := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ h₀ h₁
  have e' := areNaturallyEquivalent_tensor_fold hT' hF hG₀ hG₁ h₀ h₁
  rw [lift_fst_snd, Category.id_comp] at e e'
  exact e.trans e'.symm

/-- A map naturally equivalent to a tensor product is one. -/
theorem isTensorProduct_of_areNaturallyEquivalent (hT : C.IsTensorProduct T)
    (h : AreNaturallyEquivalent T T') : C.IsTensorProduct T' := by
  have := quasicategory_underlying C
  obtain ⟨F, G, hF, hG, hFT⟩ := hT
  exact ⟨F, G, hF, hG, hFT.trans (h.comp_left _)⟩

/-- A unit object is a unit vertex. -/
theorem isUnitVertex_of_isUnitObject {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) : IsUnitVertex C.proj x.1 := by
  obtain ⟨F, z, hF, rfl⟩ := hx
  obtain ⟨e, -, h0, hp, he⟩ := hF.exists_isCoCartesianEdge z
  exact ⟨e, hp, he, h0⟩

/-- Any two unit objects are isomorphic in the homotopy category. -/
theorem nonempty_iso_of_isUnitObject {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) (hy : C.IsUnitObject y) : Nonempty (hoObj x ≅ hoObj y) :=
  (isUnitVertex_of_isUnitObject hx).nonempty_iso C.isSymmetricMonoidal
    (isUnitVertex_of_isUnitObject hy)

/-- A vertex with an invertible edge to a unit object is a unit object. -/
theorem isUnitObject_of_isInvertibleEdge {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) {f : Edge y x} (hf : IsInvertibleEdge f) : C.IsUnitObject y :=
  ((isUnitVertex_of_isUnitObject hx).of_isInvertibleEdge
    C.isSymmetricMonoidal.isCoCartesianFibration.1 hf).isUnitObject C.isSymmetricMonoidal

/-- The unit is neutral on the left. -/
theorem areNaturallyEquivalent_const_tensor (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 (underlying C.proj : SSet.{u})) ≫ T) (𝟙 _) := by
  have := quasicategory_underlying C
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁⟩ :=
    exists_family_of_pair (C := C) (SSet.const x) (𝟙 (underlying C.proj : SSet.{u}))
  exact (areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ h₀ h₁).trans
    (C.isSymmetricMonoidal.areNaturallyEquivalent_fold_unit_left hF hG₀ hG₁
      (isUnitVertex_of_isUnitObject hx) h₀ h₁)

/-- The unit is neutral on the right. -/
theorem areNaturallyEquivalent_tensor_const (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : C.IsUnitObject x) :
    AreNaturallyEquivalent (lift (𝟙 (underlying C.proj : SSet.{u})) (SSet.const x) ≫ T) (𝟙 _) := by
  have := quasicategory_underlying C
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁⟩ :=
    exists_family_of_pair (C := C) (𝟙 (underlying C.proj : SSet.{u})) (SSet.const x)
  exact (areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ h₀ h₁).trans
    (C.isSymmetricMonoidal.areNaturallyEquivalent_fold_unit hF hG₀ hG₁
      (isUnitVertex_of_isUnitObject hx) h₀ h₁)

/-- The tensor product is symmetric. -/
theorem areNaturallyEquivalent_braiding_tensor (hT : C.IsTensorProduct T) :
    AreNaturallyEquivalent (lift (snd _ _) (fst _ _) ≫ T) T := by
  have := quasicategory_underlying C
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁⟩ := exists_family_of_pair (C := C) (fst _ _) (snd _ _)
  obtain ⟨V, hV⟩ := C.isSymmetricMonoidal.exists_family_of_members (n := 2) (G := ![G₀, G₁])
    (fun i => by fin_cases i <;> assumption)
    ![snd (underlying C.proj : SSet.{u}) (underlying C.proj : SSet.{u}), fst _ _]
  have e := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ h₀ h₁
  rw [lift_fst_snd, Category.id_comp] at e
  exact (areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ (hV 0) (hV 1)).trans
    ((C.isSymmetricMonoidal.areNaturallyEquivalent_fold_comm hF hG₀ hG₁
      ((hV 0).trans h₁.symm) ((hV 1).trans h₀.symm)).trans e.symm)

/-- The tensor product is associative on every triple of diagrams. -/
theorem areNaturallyEquivalent_tensor_assoc (hT : C.IsTensorProduct T) {A : SSet.{u}}
    (P Q R : A ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent (lift (lift P Q ≫ T) R ≫ T) (lift P (lift Q R ≫ T) ≫ T) := by
  have := quasicategory_underlying C
  have hp := C.isSymmetricMonoidal
  obtain ⟨W₁, F, G₀, G₁, hF, hG₀, hG₁, a₀, a₁⟩ := exists_family_of_pair (C := C) P Q
  have fam (M : Fin 2 → (A ⟶ (underlying C.proj : SSet.{u}))) :=
    hp.exists_family_of_members (n := 2) (G := ![G₀, G₁])
      (fun i => by fin_cases i <;> assumption) M
  obtain ⟨W₂, b⟩ := fam ![lift P Q ≫ T, R]
  obtain ⟨W₃, c⟩ := fam ![Q, R]
  obtain ⟨W₄, d⟩ := fam ![P, lift Q R ≫ T]
  have e₁ := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ a₀ a₁
  have e₂ := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ (b 0) (b 1)
  have e₃ := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ (c 0) (c 1)
  have e₄ := areNaturallyEquivalent_tensor_fold hT hF hG₀ hG₁ (d 0) (d 1)
  exact e₂.trans ((hp.areNaturallyEquivalent_fold_assoc hF hG₀ hG₁
    ((b 0).trans e₁) ((b 1).trans (c 1).symm) ((c 0).trans a₁.symm)
    ((d 0).trans a₀.symm) ((d 1).trans e₃)).trans e₄.symm)

end FoundationalLemmas

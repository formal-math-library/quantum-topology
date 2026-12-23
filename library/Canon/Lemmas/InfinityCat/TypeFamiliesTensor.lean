import Canon.Lemmas.InfinityCat.TypeFamiliesPush
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The tensor functors of finite families of types

For the nerve of finite families of types, the functor given by the `n`-fold tensor product
in one variable, the other variables being fixed at types `W j`, is the disjoint union with
the disjoint union of the `W j`: every such functor is the nerve of a functor from types to
types that is naturally isomorphic to `X ↦ (Σ j, W j) ⊕ X`.

## Main definitions and results

* `InfinityCat.TypeFam.sumLeft W`: the functor `X ↦ W ⊕ X`.
* `InfinityCat.TypeFam.compSigmaIso`: for a functor `Λ` from types to `n`-tuples of types
  whose member of index `i` is the identity and whose other members are constant at `W j`, up
  to natural isomorphisms, the disjoint union of the members of `Λ X` is `(Σ j, W j) ⊕ X`.
* `InfinityCat.TypeFam.exists_iso_sumLeft_of_isTensorFunctor`: every tensor functor is the
  nerve of a functor naturally isomorphic to `sumLeft (Σ j, W j)`.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

/-- The functor of disjoint union with a fixed type `W`: it sends a type `X` to `W ⊕ X`. -/
def sumLeft (W : Type) : Type ⥤ Type where
  obj X := W ⊕ X
  map φ := ↾(Sum.map id φ)

section Split

variable {n : ℕ} (i : Fin n) (W : {j : Fin n // j ≠ i} → Type) (Λ : Type ⥤ (Fin n → Type))
  (a : Λ ⋙ Pi.eval (fun _ : Fin n => Type) i ≅ 𝟭 Type)
  (b : ∀ j : {j : Fin n // j ≠ i},
    Λ ⋙ Pi.eval (fun _ : Fin n => Type) j.1 ≅ (Functor.const Type).obj (W j))

/-- The map from the disjoint union of the members of `Λ X` to `(Σ j, W j) ⊕ X`, for a functor
`Λ` to `n`-tuples of types whose member of index `i` is isomorphic to the identity and whose
other members are isomorphic to constant functors. -/
def splitFun (X : Type) (x : Σ k, (Λ.obj X) k) : (Σ j, W j) ⊕ X :=
  if h : x.1 = i then Sum.inr (a.hom.app X (h ▸ x.2))
  else Sum.inl ⟨⟨x.1, h⟩, (b ⟨x.1, h⟩).hom.app X x.2⟩

/-- The map from `(Σ j, W j) ⊕ X` to the disjoint union of the members of `Λ X`. -/
def joinFun (X : Type) : (Σ j, W j) ⊕ X → Σ k, (Λ.obj X) k
  | Sum.inl z => ⟨z.1.1, (b z.1).inv.app X z.2⟩
  | Sum.inr x => ⟨i, a.inv.app X x⟩

/-- The map to `(Σ j, W j) ⊕ X` on the member of index `i`. -/
theorem splitFun_self (X : Type) (y : (Λ.obj X) i) :
    splitFun i W Λ a b X ⟨i, y⟩ = Sum.inr (a.hom.app X y) :=
  dif_pos rfl

/-- The map to `(Σ j, W j) ⊕ X` on a member of index `j ≠ i`. -/
theorem splitFun_of_ne (X : Type) (j : {j : Fin n // j ≠ i}) (y : (Λ.obj X) j.1) :
    splitFun i W Λ a b X ⟨j.1, y⟩ = Sum.inl ⟨j, (b j).hom.app X y⟩ :=
  dif_neg j.2

/-- The two maps are inverse to each other: one composite. -/
theorem splitFun_joinFun (X : Type) (z : (Σ j, W j) ⊕ X) :
    splitFun i W Λ a b X (joinFun i W Λ a b X z) = z := by
  rcases z with ⟨j, w⟩ | x
  · refine (splitFun_of_ne i W Λ a b X j _).trans ?_
    exact congrArg (fun t => (Sum.inl ⟨j, t⟩ : (Σ j, W j) ⊕ X))
      (ConcreteCategory.congr_hom ((b j).inv_hom_id_app X) w)
  · refine (splitFun_self i W Λ a b X _).trans ?_
    exact congrArg Sum.inr (ConcreteCategory.congr_hom (a.inv_hom_id_app X) x)

/-- The two maps are inverse to each other: the other composite. -/
theorem joinFun_splitFun (X : Type) (x : Σ k, (Λ.obj X) k) :
    joinFun i W Λ a b X (splitFun i W Λ a b X x) = x := by
  obtain ⟨k, y⟩ := x
  by_cases h : k = i
  · subst h
    rw [splitFun_self]
    exact congrArg (fun t => (⟨k, t⟩ : Σ k, (Λ.obj X) k))
      (ConcreteCategory.congr_hom (a.hom_inv_id_app X) y)
  · rw [splitFun_of_ne i W Λ a b X ⟨k, h⟩ y]
    exact congrArg (fun t => (⟨k, t⟩ : Σ k, (Λ.obj X) k))
      (ConcreteCategory.congr_hom ((b ⟨k, h⟩).hom_inv_id_app X) y)

/-- The map to `(Σ j, W j) ⊕ X` is natural in `X`. -/
theorem splitFun_naturality {X X' : Type} (φ : X ⟶ X') (x : Σ k, (Λ.obj X) k) :
    splitFun i W Λ a b X' ⟨x.1, (Λ.map φ) x.1 x.2⟩ =
      Sum.map id φ (splitFun i W Λ a b X x) := by
  obtain ⟨k, y⟩ := x
  by_cases h : k = i
  · subst h
    rw [splitFun_self, splitFun_self]
    exact congrArg Sum.inr (ConcreteCategory.congr_hom (a.hom.naturality φ) y)
  · rw [splitFun_of_ne i W Λ a b X' ⟨k, h⟩, splitFun_of_ne i W Λ a b X ⟨k, h⟩ y]
    exact congrArg (fun t => (Sum.inl ⟨⟨k, h⟩, t⟩ : (Σ j, W j) ⊕ X'))
      (ConcreteCategory.congr_hom ((b ⟨k, h⟩).hom.naturality φ) y)

/-- For a functor `Λ` from types to `n`-tuples of types whose member of index `i` is
isomorphic to the identity and whose member of index `j ≠ i` is isomorphic to the constant
functor at `W j`, the disjoint union of the members of `Λ X` is isomorphic to `(Σ j, W j) ⊕ X`,
naturally in `X`. -/
def compSigmaIso : Λ ⋙ sigmaFunctor n ≅ sumLeft (Σ j, W j) :=
  NatIso.ofComponents
    (fun X =>
      { hom := ↾splitFun i W Λ a b X
        inv := ↾joinFun i W Λ a b X
        hom_inv_id := ConcreteCategory.hom_ext _ _ (joinFun_splitFun i W Λ a b X)
        inv_hom_id := ConcreteCategory.hom_ext _ _ (splitFun_joinFun i W Λ a b X) })
    (fun φ => ConcreteCategory.hom_ext _ _ (splitFun_naturality i W Λ a b φ))

end Split

/-- Every tensor functor of the nerve of finite families of types, the `n`-fold tensor product
in the variable `i` with the other variables fixed at types `W j`, is the nerve of a functor
naturally isomorphic to the disjoint union with the disjoint union of the `W j`. -/
theorem exists_iso_sumLeft_of_isTensorFunctor (n : ℕ) (i : Fin n)
    (V : {j : Fin n // j ≠ i} → (underlying proj : SSet.{1}) _⦋0⦌)
    (G : (underlying proj : SSet.{1}) ⟶ underlying proj)
    (hG : IsCompatibleWithColimitsOfShape.IsTensorFunctor proj (NFin.rho n) (NFin.fold n) i V G) :
    ∃ Γ : Type ⥤ Type,
      Nonempty (Γ ≅ sumLeft
        (Σ j : {j : Fin n // j ≠ i}, nerveEquiv (underlyingIso.inv.app _ (V j)))) ∧
      G = underlyingIso.inv ≫ nerveMap Γ ≫ underlyingIso.hom := by
  obtain ⟨F, T, L, hF, hT, rfl, hi, hj⟩ := hG
  obtain ⟨ΦT, ⟨eT⟩, rfl⟩ := exists_iso_sigmaFunctor_of_isAssociatedFunctor n hT
  have hΦ := fun j => exists_iso_eval_of_isAssociatedFunctor n j (hF j)
  choose Φ eΦ hΦ using hΦ
  have hΛ := nerveMap_functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso n).inv)
  generalize functorOfNerveMap (underlyingIso.hom ≫ L ≫ (fibreIso n).inv) = Λ at hΛ
  have key : ∀ j, nerveMap (Λ ⋙ Φ j) =
      (underlyingIso.hom ≫ L ≫ F j) ≫ underlyingIso.inv := by
    intro j
    rw [nerveMap_comp', hΛ, hΦ j]
    simp
  obtain ⟨a⟩ : Nonempty (Λ ⋙ Φ i ≅ 𝟭 Type) := by
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key i]
    have h1 := (hi.comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ 𝟙 (underlying proj : SSet.{1})) ≫ underlyingIso.inv =
        nerveMap (𝟭 Type) := by
      rw [Category.comp_id, Iso.hom_inv_id]
      rfl
    rwa [h2] at h1
  have hb : ∀ j : {j : Fin n // j ≠ i}, Nonempty (Λ ⋙ Φ j.1 ≅
      (Functor.const Type).obj (nerveEquiv (underlyingIso.inv.app _ (V j)))) := by
    intro j
    refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
    rw [key j.1]
    have h1 := ((hj j).comp_left underlyingIso.hom).comp_right underlyingIso.inv
    have h2 : (underlyingIso.hom ≫ const (V j)) ≫ underlyingIso.inv = nerveMap
        ((Functor.const Type).obj (nerveEquiv (underlyingIso.inv.app _ (V j)))) := by
      rw [comp_const, const_comp]
      exact ((nerveMap_const _).trans
        (congrArg const (Equiv.symm_apply_apply nerveEquiv _))).symm
    rwa [h2] at h1
  refine ⟨Λ ⋙ ΦT, ⟨Functor.isoWhiskerLeft Λ eT ≪≫ compSigmaIso i _ Λ
    ((Functor.isoWhiskerLeft Λ (eΦ i).some).symm ≪≫ a)
    (fun j => (Functor.isoWhiskerLeft Λ (eΦ j.1).some).symm ≪≫ (hb j).some)⟩, ?_⟩
  rw [nerveMap_comp', hΛ]
  simp

end TypeFam

end InfinityCat

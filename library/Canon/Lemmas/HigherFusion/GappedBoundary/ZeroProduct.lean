/-
Products with zero tensor categories in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.TensorCat.ZeroTensorCat

/-!
# Products with zero cells in `Alg₁(Cat_k)`

* `HigherFusion.TensorCatC.Product.zeroLeft`, `HigherFusion.TensorCatC.Product.zeroRight`: the
  product with a zero tensor category is that category.
* `HigherFusion.BimodCatC.ExternalProduct.ofIsZero`: the product with a zero 1-morphism is zero.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped ZeroObject

universe w v u

variable {k : Type w} [Field k]

/-- A functor of two variables into a finitely cocomplete category with only zero objects is a
Deligne–Kelly product when one of the factors has only zero objects. -/
theorem isDeligneKellyProduct_of_isZero {M : Type u} [Category.{v} M] [Preadditive M]
    [Linear k M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] {P : Type u}
    [Category.{v} P] [Preadditive P] [Linear k P] [HasFiniteColimits P] (T : M ⥤ N ⥤ P)
    (hP : ∀ p : P, IsZero p) (hMN : (∀ m : M, IsZero m) ∨ ∀ n : N, IsZero n) :
    IsDeligneKellyProduct k T := by
  have hT : rexBifunctors k M N P T := isRightExactBilinear_of_forall_isZero T fun _ _ => hP _
  refine ⟨inferInstance, hT, fun L _ _ _ _ => ?_⟩
  have : HasZeroObject L := hasZeroObject_of_hasInitial_object
  have hG : ∀ (G : (rexFunctors k P L).FullSubcategory) (q : P), IsZero (G.obj.obj q) :=
    fun G q => by
      obtain ⟨h₁, -, -⟩ := G.property
      exact G.obj.map_isZero (hP q)
  have hF : ∀ (F : (rexBifunctors k M N L).FullSubcategory) (m : M) (n : N),
      IsZero ((F.obj.obj m).obj n) := fun F m n => by
    rcases hMN with hM | hN
    · obtain ⟨h₁, -, -⟩ := F.property.2 n
      exact (F.obj.flip.obj n).map_isZero (hM m)
    · obtain ⟨h₁, -, -⟩ := F.property.1 m
      exact (F.obj.obj m).map_isZero (hN n)
  have : (restrictRex k L T hT).IsEquivalence :=
    { faithful := ⟨fun {G G'} θ θ' _ => ObjectProperty.hom_ext _
        (by ext q; exact (hG G q).eq_of_src _ _)⟩
      full := ⟨fun {G G'} η => ⟨ObjectProperty.homMk
          { app := fun q => (hG G q).to_ _
            naturality := fun _ _ _ => (hG G _).eq_of_src _ _ },
        ObjectProperty.hom_ext _ (by ext m n; exact (hF _ m n).eq_of_src _ _)⟩⟩
      essSurj := ⟨fun F =>
        ⟨⟨(Functor.const P).obj 0, isRightExactLinear_const_of_isZero (isZero_zero L)⟩,
          ⟨ObjectProperty.isoMk _ (NatIso.ofComponents
            (fun m => NatIso.ofComponents (fun n => (isZero_zero L).iso (hF F m n))
              fun _ => (isZero_zero L).eq_of_src _ _)
            fun _ => by ext n; exact (isZero_zero L).eq_of_src _ _)⟩⟩⟩ }
  exact (restrictRex k L T hT).asEquivalence.core.isEquivalence_functor

namespace TensorCatC.Product

variable {Z C : TensorCatC k}

/-- The first projection presents a zero tensor category as its product with any other. -/
def zeroLeft (h : ∀ z : Z.carrier, IsZero z) : Product Z C Z where
  functor := CategoryTheory.Prod.fst _ _
  monoidal := monoidalFst _ _
  isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ h (Or.inl h)

/-- The second projection presents a zero tensor category as the product of any other with
it. -/
def zeroRight (h : ∀ z : Z.carrier, IsZero z) : Product C Z Z where
  functor := CategoryTheory.Prod.snd _ _
  monoidal := monoidalSnd _ _
  isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ h (Or.inr h)

/-- Two bracketings of a zero triple product are identified by the associativity constraint. -/
theorem isAssociative_of_isZero {C₁ C₂ C₃ E₁₂ E₂₃ W : TensorCatC k}
    (T₁₂ : Product C₁ C₂ E₁₂) (T₂₃ : Product C₂ C₃ E₂₃) (T : Product C₁ E₂₃ W)
    (T' : Product E₁₂ C₃ W) (hW : ∀ x : W.carrier, IsZero x) :
    IsAssociative T₁₂ T₂₃ T T' :=
  ⟨fun _ _ _ => (hW _).iso (hW _), fun _ _ _ => (hW _).eq_of_src _ _,
    fun _ _ _ _ _ _ => (hW _).eq_of_src _ _, (hW _).eq_of_src _ _⟩

/-- A product of a zero tensor category with `vect k` is a right unit presentation. -/
theorem isRightUnit_of_isZero (T : Product Z (TensorCatC.vect k) Z)
    (h : ∀ z : Z.carrier, IsZero z) : IsRightUnit T :=
  ⟨fun _ => (h _).iso (h _), fun _ => (h _).eq_of_src _ _, fun _ _ => (h _).eq_of_src _ _,
    (h _).eq_of_src _ _⟩

/-- A product of `vect k` with a zero tensor category is a left unit presentation. -/
theorem isLeftUnit_of_isZero (T : Product (TensorCatC.vect k) Z Z)
    (h : ∀ z : Z.carrier, IsZero z) : IsLeftUnit T :=
  ⟨fun _ => (h _).iso (h _), fun _ => (h _).eq_of_src _ _, fun _ _ => (h _).eq_of_src _ _,
    (h _).eq_of_src _ _⟩

end TensorCatC.Product

/-- A constant functor presents a zero 1-morphism as the product of two 1-morphisms one of
which is zero. -/
noncomputable def BimodCatC.ExternalProduct.ofIsZero {A₁ A₂ A B₁ B₂ B : TensorCatC k}
    {M : BimodCatC k A₁ B₁} {N : BimodCatC k A₂ B₂} (TA : TensorCatC.Product A₁ A₂ A)
    (TB : TensorCatC.Product B₁ B₂ B) {P : BimodCatC k A B}
    (h : (∀ m : M.carrier, IsZero m) ∨ ∀ n : N.carrier, IsZero n)
    (hP : ∀ p : P.carrier, IsZero p) : BimodCatC.ExternalProduct M N TA TB P :=
  haveI : HasZeroObject P.carrier := hasZeroObject_of_hasInitial_object
  { functor := (Functor.const _).obj ((Functor.const _).obj 0)
    isDeligneKellyProduct := isDeligneKellyProduct_of_isZero _ hP h
    leftIso := fun _ _ _ _ => (hP _).iso (hP _)
    rightIso := fun _ _ _ _ => (hP _).iso (hP _)
    leftIso_naturality := fun _ _ _ _ => (hP _).eq_of_src _ _
    rightIso_naturality := fun _ _ _ _ => (hP _).eq_of_src _ _
    leftIso_associativity := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _
    leftIso_unitality := fun _ _ => (hP _).eq_of_src _ _
    rightIso_associativity := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _
    rightIso_unitality := fun _ _ => (hP _).eq_of_src _ _
    middle := fun _ _ _ _ _ _ => (hP _).eq_of_src _ _ }

end HigherFusion
